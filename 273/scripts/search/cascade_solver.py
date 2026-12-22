"""Cascade Distortion BLS Solver for Erdős Problem #273!

Uses hierarchical exact class locking:
  Lock 0 mod 2 (2x) -> Lock mod 6 (6x + 1.5x Cunningham = 9x!) -> Lock mod 12 (12x) -> Lock mod 36 (36x) -> 0!
"""
import ctypes
import json
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import is_prime, get_divisors, build_sparse_csr
from test_distortion_bls import solve_weighted_flat
from solve_complete_273 import build_adaptive_cover_tree

lib_sparse = ctypes.CDLL(r"C:\Users\jagge\.t3\projects\erdos-558\273\scripts\search\sparse_engine.dll")
lib_sparse.bls_sparse_weighted.argtypes = [
    ctypes.c_uint32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32),
]
lib_sparse.bls_sparse_weighted.restype = ctypes.c_uint32


def compute_cascade_weights(U_lifted: list[int], M_new: int) -> tuple[np.ndarray, str]:
    """
    Inspect U_lifted and assign distortion weights targeting the FIRST unlocked modulus
    in [2, 3, 4, 6, 9, 12, 18, 36, 5, 10, 15, 30, 8, 24, 72, 7].
    If len(U_lifted) / M_new < 0.002 and len(U_lifted) < 30000, switch to uniform weights!
    """
    N = len(U_lifted)
    if N == 0:
        return np.ones(0, dtype=np.uint32), "empty"
    if N / M_new < 0.0015 and N < 40_000:
        return np.ones(N, dtype=np.uint32), "uniform(kill-all)"

    use_i64 = (max(U_lifted) < (1 << 62))
    U_arr = np.array(U_lifted, dtype=np.int64) if use_i64 else None

    target_chain = [2, 3, 4, 6, 9, 12, 18, 36, 5, 15, 30, 8, 24, 72, 7]
    for mt in target_chain:
        if M_new % mt != 0:
            continue
        if use_i64:
            rems = U_arr % mt
            uniq, cnts = np.unique(rems, return_counts=True)
            if len(uniq) > 1:
                # Sort active residues by count ASCENDING (smallest = easiest to wipe out!)
                order = np.argsort(cnts)
                kill_r = int(uniq[order[0]])
                keep_r = int(uniq[order[-1]])
                bw = np.ones(N, dtype=np.uint32)
                # Give highest weight to smallest class, medium to middle classes, 1 to largest class!
                n_act = len(order)
                for rank, idx in enumerate(order[:-1]):
                    r_val = int(uniq[idx])
                    # rank 0 (smallest) gets 300, rank 1 gets 50, etc.
                    w_val = 300 if rank == 0 else (40 if rank == 1 else 10)
                    bw[rems == r_val] = w_val
                info = f"kill {kill_r} mod {mt} ({int(cnts[order[0]]):,}/{N:,}, {n_act} active, keep {keep_r})"
                return bw, info
        else:
            cnt = Counter(u % mt for u in U_lifted)
            if len(cnt) > 1:
                items = sorted(cnt.items(), key=lambda x: x[1])
                kill_r = items[0][0]
                bw = np.ones(N, dtype=np.uint32)
                w_map = {r: (300 if rank == 0 else (40 if rank == 1 else 10)) for rank, (r, _) in enumerate(items[:-1])}
                for k, u in enumerate(U_lifted):
                    bw[k] = w_map.get(u % mt, 1)
                info = f"kill {kill_r} mod {mt} ({items[0][1]:,}/{N:,}, {len(items)} active)"
                return bw, info

    return np.ones(N, dtype=np.uint32), "uniform(all-locked)"


def solve_sparse_weighted_stage(U_prev, M_prev, pp, p, new_qs, n_workers=12, max_sweeps=150):
    t0 = time.time()
    U_lifted = [u + j * M_prev for u in U_prev for j in range(p)]
    M_new = M_prev * p
    pp_new = dict(pp)
    pp_new[p] = pp_new.get(p, 0) + 1
    N = len(U_lifted)
    nq = len(new_qs)
    if nq == 0:
        return U_lifted, M_new, pp_new, []

    base_wt, target_info = compute_cascade_weights(U_lifted, M_new)

    if N * nq > 75_000_000:
        # Weighted greedy fallback
        use_i64 = (max(U_lifted) < (1 << 62))
        U_arr = np.array(U_lifted, dtype=np.int64)
        bw_arr = base_wt.astype(np.int64)
        chosen = []
        for q in new_qs:
            if len(U_arr) == 0:
                break
            rems = U_arr % q
            uniq, inv = np.unique(rems, return_inverse=True)
            wscores = np.bincount(inv, weights=bw_arr)
            best_a = int(uniq[int(np.argmax(wscores))])
            chosen.append((q, best_a))
            mask = (rems != best_a)
            U_arr = U_arr[mask]
            bw_arr = bw_arr[mask]
        U_next = U_arr.tolist()
        print(f"  [W-Greedy *{p:2d}^{pp_new[p]}] {time.time()-t0:.2f}s | {target_info} | N={N:7,d} | Q={nq:4d} -> unc={len(U_next):6,d} (dens={len(U_next)/M_new:.3e})", flush=True)
        return U_next, M_new, pp_new, chosen

    elem_bucket, nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, bucket_vals = build_sparse_csr(U_lifted, new_qs)
    max_nb = int(np.max(nbuckets))
    nw = n_workers if N <= 150_000 else 8
    sw = max_sweeps if N <= 60_000 else (80 if N <= 250_000 else 30)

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
        u_cnt = lib_sparse.bls_sparse_weighted(
            N, nq,
            nbuckets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            mod_bucket_base.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_offsets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_elems.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            elem_bucket.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            choice_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, sw, 61000 + idx * 41 + p * 997,
            25 if idx % 2 == 0 else 50, 0 if idx % 3 == 0 else 2,
            base_wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        # Recompute wsum
        cov2 = np.zeros(N, dtype=np.uint8)
        for i, b in enumerate(choice_io.tolist()):
            if b == 0xFFFFFFFF:
                continue
            base_off = int(mod_bucket_base[i])
            s = int(bucket_offsets[base_off + b])
            e = int(bucket_offsets[base_off + b + 1])
            cov2[bucket_elems[s:e]] = 1
        rem_idx = np.nonzero(cov2 == 0)[0]
        wsum = int(np.sum(base_wt[rem_idx]))
        return wsum, int(len(rem_idx)), choice_io

    with ThreadPoolExecutor(max_workers=nw) as ex:
        results = list(ex.map(worker, range(nw)))
    results.sort(key=lambda x: (x[0], x[1]))
    wsum, best_unc, best_choice = results[0]

    covered = np.zeros(N, dtype=np.uint8)
    new_congs = []
    for i, b in enumerate(best_choice.tolist()):
        if b == 0xFFFFFFFF:
            continue
        q = new_qs[i]
        a = int(bucket_vals[i][b])
        new_congs.append((q, a))
        base_off = int(mod_bucket_base[i])
        s = int(bucket_offsets[base_off + b])
        e = int(bucket_offsets[base_off + b + 1])
        covered[bucket_elems[s:e]] = 1
    U_next = [U_lifted[k] for k in np.nonzero(covered == 0)[0].tolist()]
    assert len(U_next) == best_unc

    # Report locked small moduli!
    locked = []
    if U_next:
        for mt in [2, 3, 4, 6, 9, 12, 5, 15, 18, 36]:
            if M_new % mt == 0:
                r0 = U_next[0] % mt
                if all(u % mt == r0 for u in U_next):
                    locked.append(f"{r0}%{mt}")
    print(f"  [W-BLS    *{p:2d}^{pp_new[p]}] {time.time()-t0:.2f}s | {target_info} | N={N:7,d} | Q={nq:4d} -> unc={len(U_next):6,d} (dens={len(U_next)/M_new:.3e}) locked={locked}", flush=True)
    return U_next, M_new, pp_new, new_congs


def run_cascade(name, prime_pred, forbid, ext_primes):
    print(f"\n==================== CASCADE SOLVER: {name} ====================", flush=True)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M = 831_600
    qs = sorted([q for q in get_divisors(pp) if q >= 2 and q not in forbid and prime_pred(q)])
    # Stage 0 weights: lock 0 mod 2 (weight 1000 on odd), AND start pushing 2 mod 6 (weight 20)!
    idx = np.arange(M, dtype=np.uint32)
    bw0 = np.ones(M, dtype=np.uint32)
    bw0[(idx % 6) == 2] = 20
    bw0[(idx % 6) == 0] = 20
    bw0[(idx % 2) == 1] = 1000
    U, congs = solve_weighted_flat(M, qs, bw0, n_workers=12, max_sweeps=300)
    used = set(qs) | set(forbid)

    for p in ext_primes:
        if not U:
            break
        if len(U) * p > 2_000_000:
            print(f"  Stopping before *{p}: N={len(U)*p:,}", flush=True)
            break
        pp_try = dict(pp)
        pp_try[p] = pp_try.get(p, 0) + 1
        pe = p ** pp_try[p]
        new_qs = sorted([q for q in get_divisors(pp_try) if q % pe == 0 and q >= 2 and q not in used and prime_pred(q)])
        U, M, pp, new_c = solve_sparse_weighted_stage(U, M, pp, p, new_qs, n_workers=12, max_sweeps=150)
        congs.extend(new_c)
        used |= {q for q, _ in new_c}

    if not U:
        tree, pruned, nc, lc = build_adaptive_cover_tree(congs)
        print(f"*** {name} SOLVED!! pruned={len(pruned)} (from {len(congs)}), tree={nc:,} nodes, S={sum(1/q for q,_ in pruned):.4f}, max_q={max(q for q,_ in pruned):,} ***", flush=True)
        return tree, pruned, nc, lc
    return None


if __name__ == "__main__":
    ext = [2, 3, 2, 13, 7, 2, 17, 5, 3, 23, 2, 19, 29]
    res1 = run_cascade("System O \\ {2, 6, 14}", lambda q: is_prime(2*q+1), {2, 6, 14}, ext)
    if res1:
        with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\cascade_O_no614.json", "w") as f:
            json.dump({"congs": res1[1]}, f)
    res2 = run_cascade("K_E (4k+1 prime)", lambda k: is_prime(4*k+1), set(), ext)
    if res2:
        with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\cascade_KE.json", "w") as f:
            json.dump({"congs": res2[1]}, f)
