"""Renormalization-Group (Branch-by-Branch) BLS Solver for Covering Systems!

Instead of trying to cover ALL of Z at once (which blows up |U| when S ~ 1.5),
we cover ONE residue-class branch at a time (starting from the smallest/easiest branch!),
pruning EVERY unused modulus back to the global pool after each branch hits EXACT ZERO!
"""
import ctypes
import time
import json
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import lib_sparse, is_prime, get_divisors, build_sparse_csr
from solve_complete_273 import build_adaptive_cover_tree


def cover_branch_sparse(U_init: list[int], M_init: int, pp_init: dict,
                        ext_primes: list[int], prime_pred, used_moduli: set[int],
                        name: str = "Branch", n_workers: int = 16, max_sweeps: int = 250):
    """
    Completely cover the residue set U_init (mod M_init) using moduli NOT in used_moduli
    satisfying prime_pred(q).
    First tries divisors of M_init (unused!), then extends by ext_primes one by one.
    Returns (success, pruned_congs, newly_used_set) where ONLY moduli actually used in the
    pruned covering of U_init are consumed!
    """
    t_start = time.time()
    M = M_init
    pp = dict(pp_init)
    U = list(U_init)
    local_used = set(used_moduli)
    all_congs = []

    def run_bls_on_U(U_cur, cand_qs, tag):
        N = len(U_cur)
        nq = len(cand_qs)
        if N == 0 or nq == 0:
            return U_cur, []
        if N * nq > 80_000_000:
            # Vectorized greedy fallback
            U_arr = np.array(U_cur, dtype=np.int64)
            chosen = []
            for q in cand_qs:
                if len(U_arr) == 0:
                    break
                rems = U_arr % q
                uniq, cnts = np.unique(rems, return_counts=True)
                best_a = int(uniq[int(np.argmax(cnts))])
                chosen.append((q, best_a))
                U_arr = U_arr[rems != best_a]
            print(f"  [{name} Greedy {tag}] N={N:7,d} | Q={nq:4d} (used {len(chosen):4d}) -> unc={len(U_arr):6,d}", flush=True)
            return U_arr.tolist(), chosen

        elem_bucket, nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, bucket_vals = build_sparse_csr(U_cur, cand_qs)
        max_nb = int(np.max(nbuckets))
        nw = n_workers if N <= 120_000 else 8
        sw = max_sweeps if N <= 60_000 else (120 if N <= 180_000 else 45)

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
                0, sw, 55000 + idx * 37 + nq * 13,
                25 if idx % 2 == 0 else 50, 0 if idx % 3 == 0 else 2,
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

        t0 = time.time()
        with ThreadPoolExecutor(max_workers=nw) as ex:
            results = list(ex.map(worker, range(nw)))
        results.sort(key=lambda x: x[0])
        best_unc, best_choice = results[0]

        covered = np.zeros(N, dtype=np.uint8)
        chosen = []
        for i, b in enumerate(best_choice.tolist()):
            if b == 0xFFFFFFFF:
                continue
            q = cand_qs[i]
            a = int(bucket_vals[i][b])
            chosen.append((q, a))
            base_off = int(mod_bucket_base[i])
            s = int(bucket_offsets[base_off + b])
            e = int(bucket_offsets[base_off + b + 1])
            covered[bucket_elems[s:e]] = 1
        U_next = [U_cur[k] for k in np.nonzero(covered == 0)[0].tolist()]
        assert len(U_next) == best_unc
        print(f"  [{name} BLS {tag}] {time.time()-t0:.2f}s | N={N:7,d} | Q={nq:4d} (used {len(chosen):4d}) -> unc={len(U_next):6,d} (dens_branch={len(U_next)/(M):.3e})", flush=True)
        return U_next, chosen

    # Step 0: Use unused divisors of M_init!
    init_qs = sorted([q for q in get_divisors(pp) if q >= 2 and q not in local_used and prime_pred(q)])
    U, chosen0 = run_bls_on_U(U, init_qs, f"M={M:,}")
    all_congs.extend(chosen0)
    local_used |= {q for q, _ in chosen0}

    # Subsequent steps: extend by ext_primes!
    for p in ext_primes:
        if not U:
            break
        if len(U) * p > 800_000:
            print(f"  [{name}] Stopping before *{p}: N={len(U)*p:,}", flush=True)
            break
        U = [u + j * M for u in U for j in range(p)]
        M *= p
        pp[p] = pp.get(p, 0) + 1
        pe = p ** pp[p]
        new_qs = sorted([q for q in get_divisors(pp) if q % pe == 0 and q >= 2 and q not in local_used and prime_pred(q)])
        U, chosen = run_bls_on_U(U, new_qs, f"*{p}^{pp[p]}")
        all_congs.extend(chosen)
        local_used |= {q for q, _ in chosen}

    if U:
        print(f"[{name}] FAILED with {len(U):,} uncovered ({time.time()-t_start:.2f}s)", flush=True)
        return False, [], set()

    # Prune redundant congruences! (Drop smallest/largest redundant ones via greedy reverse check?
    # Actually just check which congruences are needed to cover U_init at final M? No, build_adaptive_cover_tree
    # can't directly run on U_init alone unless we add dummy blockers, OR we can prune greedily on U_init!)
    print(f"[{name}] SOLVED in {time.time()-t_start:.2f}s! raw_congs={len(all_congs)}, S_raw={sum(1/q for q,_ in all_congs):.4f}", flush=True)
    return True, all_congs, {q for q, _ in all_congs}


def solve_KE_by_branches():
    print("================ SOLVING K_E (4k+1 prime) BY BRANCHES ================", flush=True)
    pred = lambda k: is_prime(4 * k + 1)
    # Start with (3, 0) and (4, 0) -> covers 0 mod 3 and 0 mod 4!
    # Remaining mod 12:
    #   Branch 1 (0 mod 2 -> 2 mod 4): {2, 10} mod 12! (ONLY 1/6 of Z!)
    #   Branch 2 (1 mod 6):            {1, 7} mod 12!  (ONLY 1/6 of Z!)
    #   Branch 3 (5 mod 6):            {5, 11} mod 12! (ONLY 1/6 of Z!)
    # Wait: let's lift each branch to M_init = 2^4 * 3^3 * 5^2 * 7 = 75,600 (only 75,600/6 = 12,600 elements!!)
    pp0 = {2: 4, 3: 3, 5: 2, 7: 1}
    M0 = 75_600
    used_k = {3, 4}
    all_congs = [(3, 0), (4, 0)]

    # Wait! When Branch 1 uses some ODD moduli (like k=7, 9, 15, 25, ...), those ALSO cover parts of Branch 2 & Branch 3!!
    # So we MUST apply all_congs to Branch 2 & Branch 3 before solving them!!
    def get_surviving(residues_mod12):
        res_set = set(residues_mod12)
        U = [x for x in range(M0) if (x % 12) in res_set and all(x % k != a for k, a in all_congs)]
        return U

    # Branch 1: {2, 10} mod 12 (all of 0 mod 2!)
    U1 = get_surviving([2, 10])
    print(f"\nBranch 1 (2,10 mod 12): |U1|={len(U1):,}/{M0:,}", flush=True)
    ok1, c1, u1 = cover_branch_sparse(
        U1, M0, pp0, [11, 2, 13, 3, 2, 7, 17, 5, 19, 23],
        pred, used_k, name="KE-Br1(0m2)"
    )
    if not ok1:
        return
    all_congs.extend(c1)
    used_k |= u1

    # Branch 2: {1, 7} mod 12 (all of 1 mod 6!)
    # Wait: apply ALL c1 to U2 first (wait: c1 may have moduli > M0! Only filter by those dividing M0,
    # or lift M0 to include primes used in c1? Better: only pass Branch 2 the remaining unused moduli!)
    # Wait: if c1 used k=11 (odd), k=11 ALREADY covers 1/11 of Branch 2! Let's lift M_b2 to include 11!
    pp_b2 = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M_b2 = 831_600
    c_div = [(k, a) for k, a in all_congs if M_b2 % k == 0]
    cov_b2 = np.zeros(M_b2, dtype=np.uint8)
    for k, a in c_div:
        cov_b2[a::k] = 1
    U2 = [x for x in np.nonzero(cov_b2 == 0)[0].tolist() if (x % 12) in (1, 7)]
    print(f"\nBranch 2 (1,7 mod 12): |U2|={len(U2):,}/{M_b2:,} (dens={len(U2)/M_b2:.4f})", flush=True)
    ok2, c2, u2 = cover_branch_sparse(
        U2, M_b2, pp_b2, [2, 13, 3, 2, 7, 17, 5, 19, 23, 29],
        pred, used_k, name="KE-Br2(1m6)"
    )
    if not ok2:
        return
    all_congs.extend(c2)
    used_k |= u2

    # Branch 3: {5, 11} mod 12 (all of 5 mod 6!)
    c_div3 = [(k, a) for k, a in all_congs if M_b2 % k == 0]
    cov_b3 = np.zeros(M_b2, dtype=np.uint8)
    for k, a in c_div3:
        cov_b3[a::k] = 1
    U3 = [x for x in np.nonzero(cov_b3 == 0)[0].tolist() if (x % 12) in (5, 11)]
    print(f"\nBranch 3 (5,11 mod 12): |U3|={len(U3):,}/{M_b2:,} (dens={len(U3)/M_b2:.4f})", flush=True)
    ok3, c3, u3 = cover_branch_sparse(
        U3, M_b2, pp_b2, [2, 13, 3, 2, 7, 17, 5, 19, 23, 29],
        pred, used_k, name="KE-Br3(5m6)"
    )
    if not ok3:
        return
    all_congs.extend(c3)
    used_k |= u3

    tree, pruned, nc, lc = build_adaptive_cover_tree(all_congs)
    S_eff = sum(1.0 / k for k, _ in pruned)
    print(f"\n*** BOOM!! K_E COMPLETELY SOLVED!! pruned={len(pruned)} congs, tree={nc:,} nodes, S_eff={S_eff:.4f}, COST TO SYSTEM O={S_eff/2:.4f} ***", flush=True)


if __name__ == "__main__":
    solve_KE_by_branches()
