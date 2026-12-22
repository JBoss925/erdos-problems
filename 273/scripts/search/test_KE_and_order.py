"""Test 1: Solve System E directly on K_E = {k >= 2 : 4k + 1 prime} (zero odd q used!)
   both WITH k=3 (q=6) and WITHOUT k=3 (q=6 kept for System O!).
   Measure exact cost S_raw = sum 1/(2k) to System O!
Test 2: Test fixed prime order (*13 BEFORE *3^4) for System O with reserve_E = {2, 6}!
"""
import ctypes
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import lib_flat, lib_sparse, is_prime, get_divisors, build_sparse_csr
from solve_complete_273 import build_adaptive_cover_tree


def solve_flat_custom(M: int, qs_py: list[int], n_workers: int = 16, max_sweeps: int = 400):
    qs = np.array(qs_py, dtype=np.uint32)
    nq = len(qs)
    max_q = int(qs[-1])
    S = sum(1.0 / q for q in qs_py)

    def worker(idx):
        as_io = np.zeros(nq, dtype=np.uint32)
        cov = np.zeros(M, dtype=np.uint8)
        wt = np.zeros(M, dtype=np.uint32)
        unc_list = np.zeros(M, dtype=np.uint32)
        unc_pos = np.zeros(M, dtype=np.int32)
        scores = np.zeros(max_q + 1, dtype=np.uint64)
        touched = np.zeros(max_q + 1, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        best_as = np.zeros(nq, dtype=np.uint32)
        u_cnt = lib_flat.bls_cover_solve(
            M, nq,
            qs.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            as_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 33000 + idx * 19, 30 if idx % 2 == 0 else 50, 0 if idx % 3 == 0 else 2,
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_as.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        return u_cnt, as_io

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    results.sort(key=lambda x: x[0])
    best_unc, best_as = results[0]
    cov = np.zeros(M, dtype=np.uint8)
    congs = []
    for q, a in zip(qs_py, best_as.tolist()):
        cov[a::q] = 1
        congs.append((q, a))
    U = np.nonzero(cov == 0)[0].tolist()
    assert len(U) == best_unc
    print(f"  [Flat M={M:,}] {time.time()-t0:.2f}s | |Q|={nq} (S={S:.4f}) | unc={len(U):,} (dens={len(U)/M:.3e}) | top3={[r[0] for r in results[:3]]}", flush=True)
    return U, congs


def solve_sparse_custom(U_prev, M_prev, pp, p, new_qs, n_workers=16, max_sweeps=250):
    t0 = time.time()
    U_lifted = [u + j * M_prev for u in U_prev for j in range(p)]
    M_new = M_prev * p
    pp_new = dict(pp)
    pp_new[p] = pp_new.get(p, 0) + 1
    N = len(U_lifted)
    nq = len(new_qs)
    if nq == 0:
        return U_lifted, M_new, pp_new, []
    elem_bucket, nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, bucket_vals = build_sparse_csr(U_lifted, new_qs)
    max_nb = int(np.max(nbuckets))
    nw = n_workers if N <= 120_000 else 10
    sw = max_sweeps if N <= 60_000 else (120 if N <= 200_000 else 50)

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
            0, sw, 44000 + idx * 31 + p * 997,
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

    with ThreadPoolExecutor(max_workers=nw) as ex:
        results = list(ex.map(worker, range(nw)))
    results.sort(key=lambda x: x[0])
    best_unc, best_choice = results[0]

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
    print(f"  [Sparse *{p:2d}^{pp_new[p]}] {time.time()-t0:.2f}s | N={N:7,d} | new_Q={nq:4d} (used {len(new_congs):4d}) | unc={len(U_next):6,d} (ratio={len(U_next)/len(U_prev):.3f}, dens={len(U_next)/M_new:.3e})", flush=True)
    return U_next, M_new, pp_new, new_congs


def test_KE(forbid_k=None):
    forbid_k = forbid_k or set()
    print(f"\n=== TEST K_E (4k+1 prime, forbid_k={sorted(forbid_k)}) ===", flush=True)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M = 831_600
    divs = get_divisors(pp)
    ks = sorted([k for k in divs if k >= 2 and k not in forbid_k and is_prime(4 * k + 1)])
    U, congs = solve_flat_custom(M, ks, n_workers=16, max_sweeps=350)
    used_k = set(ks) | set(forbid_k)

    for p in [13, 3, 2, 7, 17, 5, 2, 19, 23]:
        if not U or len(U) * p > 600_000:
            break
        pp_try = dict(pp)
        pp_try[p] = pp_try.get(p, 0) + 1
        pe = p ** pp_try[p]
        new_ks = sorted([k for k in get_divisors(pp_try) if k % pe == 0 and k >= 2 and k not in used_k and is_prime(4 * k + 1)])
        U, M, pp, new_c = solve_sparse_custom(U, M, pp, p, new_ks)
        congs.extend(new_c)
        used_k |= {k for k, _ in new_c}
    if not U:
        tree, pruned, nc, lc = build_adaptive_cover_tree(congs)
        S_eff = sum(1.0 / k for k, _ in pruned)
        S_cost_O = S_eff / 2.0
        print(f"*** K_E SOLVED!! pruned={len(pruned)} congs, tree={nc:,} nodes, S_eff={S_eff:.4f}, COST TO SYSTEM O = {S_cost_O:.4f} ***", flush=True)
        return pruned
    return None


def test_O_fixed_order(forbid_q):
    print(f"\n=== TEST System O (forbid_q={sorted(forbid_q)}, *13 BEFORE *3^4!) ===", flush=True)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M = 831_600
    divs = get_divisors(pp)
    qs = sorted([q for q in divs if q >= 2 and q not in forbid_q and is_prime(2 * q + 1)])
    U, congs = solve_flat_custom(M, qs, n_workers=16, max_sweeps=350)
    used_q = set(qs) | set(forbid_q)

    for p in [13, 3, 2, 7, 2, 17, 5, 23, 19]:
        if not U or len(U) * p > 600_000:
            if U:
                print(f"  Stopping before *{p}: N={len(U)*p:,}")
            break
        pp_try = dict(pp)
        pp_try[p] = pp_try.get(p, 0) + 1
        pe = p ** pp_try[p]
        new_qs = sorted([q for q in get_divisors(pp_try) if q % pe == 0 and q >= 2 and q not in used_q and is_prime(2 * q + 1)])
        U, M, pp, new_c = solve_sparse_custom(U, M, pp, p, new_qs)
        congs.extend(new_c)
        used_q |= {q for q, _ in new_c}
    if not U:
        tree, pruned, nc, lc = build_adaptive_cover_tree(congs)
        S_O = sum(1.0 / q for q, _ in pruned)
        print(f"*** System O SOLVED!! pruned={len(pruned)} congs, tree={nc:,} nodes, S_O={S_O:.4f} ***", flush=True)
        return pruned
    return None


if __name__ == "__main__":
    test_KE(forbid_k=set())
    test_O_fixed_order(forbid_q={2, 6})
