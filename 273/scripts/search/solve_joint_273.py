r"""Joint Reserved-Split Solver for Erdős Problem #273.

Combines:
1. @theory-273's System E reservation ({2, 6, 14}, {2, 6}, {2, 6, 8}) & Sophie-Germain schedule.
2. Fast C flat BLS + CSR sparse BLS (with automatic low-RAM greedy fallback when N*nq > 60M).
3. Adaptive per-node CoverTree pruning (gives all unused System O moduli back to System E!).
4. Full Pratt primality certificate export + zero-trust verify_273.py audit!
"""
import ctypes
import json
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import (
    lib_flat, lib_sparse, is_prime, get_divisors, solve_flat_stage, build_sparse_csr
)
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import (
    build_base_primes_and_certs, factorize, find_lucas_witness, verify_solution_json
)


def fast_greedy_sparse_stage(U_lifted: list[int], new_qs: list[int]):
    """Low-RAM vectorized greedy stage when N * nq is too large for full CSR."""
    use_i64 = (len(U_lifted) > 0 and max(U_lifted) < (1 << 62))
    if use_i64:
        U_arr = np.array(U_lifted, dtype=np.int64)
        new_congs = []
        for q in new_qs:
            if len(U_arr) == 0:
                break
            rems = U_arr % q
            uniq, counts = np.unique(rems, return_counts=True)
            best_idx = int(np.argmax(counts))
            best_a = int(uniq[best_idx])
            new_congs.append((q, best_a))
            U_arr = U_arr[rems != best_a]
        return U_arr.tolist(), new_congs
    else:
        U_cur = list(U_lifted)
        new_congs = []
        for q in new_qs:
            if not U_cur:
                break
            cnt = {}
            for u in U_cur:
                r = u % q
                cnt[r] = cnt.get(r, 0) + 1
            best_a = max(cnt.keys(), key=lambda r: cnt[r])
            new_congs.append((q, best_a))
            U_cur = [u for u in U_cur if u % q != best_a]
        return U_cur, new_congs


def solve_sparse_smart(U_prev: list[int], M_prev: int, pp: dict, p: int, used_q: set,
                       forbid_q2: bool = True, n_workers: int = 16, max_sweeps: int = 250):
    t0 = time.time()
    U_lifted = [u + j * M_prev for u in U_prev for j in range(p)]
    M_new = M_prev * p
    pp_new = dict(pp)
    pp_new[p] = pp_new.get(p, 0) + 1
    pe = p ** pp_new[p]

    divs = get_divisors(pp_new)
    new_qs = sorted([
        q for q in divs
        if q % pe == 0 and q >= 2 and (not forbid_q2 or q != 2) and q not in used_q and is_prime(2 * q + 1)
    ])

    N = len(U_lifted)
    nq = len(new_qs)
    if nq == 0:
        print(f"  [Lift *{p:2d}^{pp_new[p]}] new_Q=   0 | unc={N:7,d} (dens={N/M_new:.3e})", flush=True)
        return U_lifted, M_new, pp_new, [], used_q

    # If N * nq > 60M, run fast vectorized greedy first, then optional BLS if small enough!
    if N * nq > 60_000_000:
        U_next, new_congs = fast_greedy_sparse_stage(U_lifted, new_qs)
        new_used = set(used_q) | {q for q, _ in new_congs}
        dt = time.time() - t0
        print(f"  [Greedy *{p:2d}^{pp_new[p]}] {dt:.2f}s | N={N:8,d} | new_Q={nq:4d} (used {len(new_congs):4d}) | unc={len(U_next):7,d} (ratio={len(U_next)/len(U_prev):.3f}, dens={len(U_next)/M_new:.3e})", flush=True)
        return U_next, M_new, pp_new, new_congs, new_used

    t_csr = time.time()
    elem_bucket, nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, bucket_vals = build_sparse_csr(U_lifted, new_qs)
    dt_csr = time.time() - t_csr
    max_nb = int(np.max(nbuckets))

    # Scale workers/sweeps to keep runtime snappy
    if N > 250_000:
        nw, sw = 8, 40
    elif N > 100_000:
        nw, sw = 12, 100
    else:
        nw, sw = n_workers, max_sweeps

    def worker(idx):
        choice_io = np.zeros(nq, dtype=np.uint32)
        cov = np.zeros(N, dtype=np.uint8)
        wt = np.zeros(N, dtype=np.uint32)
        unc_list = np.zeros(N, dtype=np.uint32)
        unc_pos = np.zeros(N, dtype=np.int32)
        scores = np.zeros(max_nb + 1, dtype=np.uint64)
        touched = np.zeros(max_nb + 1, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        best_choice = np.zeros(nq, dtype=np.uint32)
        u_cnt = lib_sparse.bls_sparse_solve(
            N, nq,
            nbuckets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            mod_bucket_base.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_offsets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_elems.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            elem_bucket.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            choice_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, sw, 90000 + idx * 31 + p * 997,
            25 if idx % 2 == 0 else 50,
            0 if idx % 3 == 0 else 2,
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        return u_cnt, choice_io

    with ThreadPoolExecutor(max_workers=nw) as ex:
        results = list(ex.map(worker, range(nw)))
    results.sort(key=lambda x: x[0])
    best_unc, best_choice = results[0]

    covered = np.zeros(N, dtype=np.uint8)
    new_congs = []
    new_used = set(used_q)
    for i, b in enumerate(best_choice.tolist()):
        if b == 0xFFFFFFFF:
            continue
        q = new_qs[i]
        a = int(bucket_vals[i][b])
        new_congs.append((q, a))
        new_used.add(q)
        base_off = int(mod_bucket_base[i])
        s = int(bucket_offsets[base_off + b])
        e = int(bucket_offsets[base_off + b + 1])
        covered[bucket_elems[s:e]] = 1

    U_next = [U_lifted[k] for k in np.nonzero(covered == 0)[0].tolist()]
    assert len(U_next) == best_unc
    dt = time.time() - t0
    print(f"  [BLS    *{p:2d}^{pp_new[p]}] {dt:.2f}s (csr {dt_csr:.2f}s) | N={N:7,d} | new_Q={nq:4d} (used {len(new_congs):4d}) | unc={len(U_next):6,d} (ratio={len(U_next)/len(U_prev):.3f}, dens={len(U_next)/M_new:.3e}) | top3={[r[0] for r in results[:3]]}", flush=True)
    return U_next, M_new, pp_new, new_congs, new_used


def solve_half(name: str, init_pp: dict, init_M: int, ext_schedule: list[int],
               forbidden: set[int], n_flat_sweeps: int = 350, max_N_cap: int = 3_000_000):
    print(f"\n==================== SOLVING {name} (forbidden={len(forbidden)}) ====================", flush=True)
    U, all_congs, used_q = solve_flat_stage(
        init_M, init_pp, forbid_q2=(2 in forbidden), used_init=forbidden,
        n_workers=16, max_sweeps=n_flat_sweeps
    )
    used_q = set(used_q) | set(forbidden)
    M = init_M
    pp = dict(init_pp)

    for p in ext_schedule:
        if not U:
            break
        if len(U) * p > max_N_cap:
            print(f"[{name}] STOPPING before *{p}: N={len(U)*p:,} > cap {max_N_cap:,}!", flush=True)
            break
        U, M, pp, new_congs, used_q = solve_sparse_smart(
            U, M, pp, p, used_q, forbid_q2=(2 in forbidden), n_workers=16, max_sweeps=250
        )
        all_congs.extend(new_congs)
        if not U:
            break

    if U:
        print(f"[{name}] FAILED with {len(U):,} uncovered!", flush=True)
        return None
    tree, pruned_congs, nc, lc = build_adaptive_cover_tree(all_congs)
    max_p = max(2 * q + 1 for q, _ in pruned_congs)
    print(f"*** {name} SOLVED!! pruned_congs={len(pruned_congs)} (from {len(all_congs)}), tree_nodes={nc:,}, leaves={lc:,}, max_p={max_p:,} ***", flush=True)
    return tree, pruned_congs, nc, lc


def solve_system_E_fast(used_O: set[int], reserve_E: set[int]):
    """
    Solve System E (which owns q=2 and reserve_E) WITHOUT wasting flat memory on 0 mod 2!
    Starts at M = 75,600 (or 831,600) with q=2 pre-applied, or directly via sparse stages from M=2!
    Actually, starting flat at M = 75,600 (2^4 * 3^3 * 5^2 * 7) takes only 0.4s, then sparse!
    Wait: at M = 831,600, we can run flat ONLY on unused moduli (only ~10-20 moduli!), which is instant,
    then go into sparse stages where 17, 23, 19, 5^3, 2^7, 3^5, 29, 31 have HUGE unused pools!
    """
    print(f"\n==================== SOLVING System E (reserve_E={sorted(reserve_E)}, used_O={len(used_O)}) ====================", flush=True)
    # Start directly at M = 2 with (2, 0) applied -> U = [1]!
    M = 2
    pp = {2: 1}
    U = [1]
    all_congs = [(2, 0)]
    used_q = set(used_O) | {2}

    # First apply small primes quickly up to M = 2^4 * 3^3 * 5^2 * 7 = 75,600 (or wherever reserve_E lives)
    # Schedule: unlock reserve_E FIRST (3 -> 6, 2^2 -> 2^3 -> 8, 7 -> 14, 5, 3^2 -> 18, ...), then big fresh pools!
    sched_E = [
        3,       # M=6, unlocks q=6 (kills 1/3 of U immediately!)
        2, 2,    # M=24, unlocks q=8 (kills 1/4 of U immediately!)
        7,       # M=168, unlocks q=14!
        3,       # M=504, unlocks q=18, ...
        5,       # M=2520
        2,       # M=5040 (2^4)
        3,       # M=15120 (3^3)
        5,       # M=75600 (5^2)
        11,      # M=831600
        2,       # 2^5
        13,      # 13
        3,       # 3^4
        2,       # 2^6
        7,       # 7^2
        17,      # 17 (HUGE unused pool from System O!!)
        5,       # 5^3 (100% unused!)
        23,      # 23 (100% unused if O finished by 17/23!)
        2,       # 2^7
        19,      # 19 (100% unused!)
        3,       # 3^5
        29,      # 29
        31,      # 31
    ]
    for p in sched_E:
        if not U:
            break
        if len(U) * p > 3_000_000:
            print(f"[System E] STOPPING before *{p}: N={len(U)*p:,} > 3M!", flush=True)
            break
        U, M, pp, new_congs, used_q = solve_sparse_smart(
            U, M, pp, p, used_q, forbid_q2=False, n_workers=16, max_sweeps=250
        )
        all_congs.extend(new_congs)
        if not U:
            break

    if U:
        print(f"[System E] FAILED with {len(U):,} uncovered!", flush=True)
        return None
    tree, pruned_congs, nc, lc = build_adaptive_cover_tree(all_congs)
    max_p = max(2 * q + 1 for q, _ in pruned_congs)
    print(f"*** System E SOLVED!! pruned_congs={len(pruned_congs)} (from {len(all_congs)}), tree_nodes={nc:,}, leaves={lc:,}, max_p={max_p:,} ***", flush=True)
    return tree, pruned_congs, nc, lc


def main():
    # Try @theory-273's top reservations in order of fastest System O convergence!
    for reserve_E in [
        {2, 6, 14},      # eta_O = 1.6605, eta_E = 1.2079! Keeps q=8 in System O!
        {2, 6},          # eta_O = 1.7115, eta_E = 1.0922! Keeps q=8, 14 in System O!
        {2, 6, 8},       # eta_O = 1.5865, eta_E = 1.2826!
    ]:
        print(f"\n\n######################################################################", flush=True)
        print(f"ATTEMPTING FULL ERDŐS #273 WITH RESERVE_E = {sorted(reserve_E)}", flush=True)
        print(f"######################################################################", flush=True)

        init_pp_O = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
        init_M_O = 831_600
        # Put power lifts (3^4, 2^5, 2^6, 7^2) AND Sophie Germain primes (13, 17, 23, 29) cleanly!
        ext_O = [3, 2, 13, 2, 7, 17, 5, 23, 2, 19, 3, 29]
        res_O = solve_half("System O", init_pp_O, init_M_O, ext_O, forbidden=reserve_E, n_flat_sweeps=350)
        if res_O is None:
            continue
        tree_O, pruned_O, nc_O, lc_O = res_O
        used_O = {q for q, _ in pruned_O}
        assert used_O.isdisjoint(reserve_E)

        res_E = solve_system_E_fast(used_O, reserve_E)
        if res_E is None:
            continue
        tree_E, pruned_E, nc_E, lc_E = res_E
        used_E = {q for q, _ in pruned_E}
        assert used_O.isdisjoint(used_E)

        print("\n======================================================================", flush=True)
        print("BOOM!! COMPLETE SOLUTION TO ERDŐS PROBLEM #273 FOUND!!", flush=True)
        print(f"System O: {len(pruned_O)} congs ({nc_O:,} tree nodes)", flush=True)
        print(f"System E: {len(pruned_E)} congs ({nc_E:,} tree nodes)", flush=True)
        print(f"TOTAL:    {len(pruned_O) + len(pruned_E)} congs ({nc_O + nc_E:,} tree nodes)", flush=True)
        print("======================================================================", flush=True)

        all_primes = [2 * q + 1 for q, _ in pruned_O] + [2 * q + 1 for q, _ in pruned_E]
        base_primes = build_base_primes_and_certs(all_primes)

        def format_congs(clist):
            out = []
            for q, r in sorted(clist, key=lambda x: x[0]):
                p = 2 * q + 1
                facs = factorize(p - 1)
                a = find_lucas_witness(p, facs)
                out.append({"q": q, "r": r % q, "a": a, "factors": [[pr, ex] for pr, ex in facs]})
            return out

        sol = {
            "problem": "Erdos #273",
            "mode": "EvenOddCert",
            "summary": {
                "total_congruences": len(pruned_E) + len(pruned_O),
                "even_congruences": len(pruned_E),
                "odd_congruences": len(pruned_O),
                "even_tree_nodes": nc_E,
                "odd_tree_nodes": nc_O,
                "max_prime": max(all_primes),
                "min_prime": min(all_primes),
                "base_primes_count": len(base_primes),
                "reserve_E": sorted(reserve_E),
            },
            "base_primes": base_primes,
            "even_congs": format_congs(pruned_E),
            "odd_congs": format_congs(pruned_O),
            "even_tree": tree_E,
            "odd_tree": tree_O,
        }
        out_path = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\solution_273.json"
        with open(out_path, "w") as f:
            json.dump(sol, f)
        print(f"Exported {out_path}!", flush=True)
        print(json.dumps(sol["summary"], indent=2), flush=True)
        verify_solution_json(out_path, stress_count=500_000)
        return


if __name__ == "__main__":
    main()
