"""Direct Hierarchical Sparse BLS Solver for Erdős Problem #273!

Solves for a finite covering system of Z whose moduli are distinct integers m = p - 1 (p >= 5 prime).
Automatically splits every modulus m = 2q optimally between even and odd residues during BLS!
"""
import ctypes
import time
import json
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import (
    lib_flat, lib_sparse, is_prime, get_divisors, build_sparse_csr
)


def solve_flat_direct(M: int, pp: dict, n_workers: int = 20, max_sweeps: int = 500):
    """Flat BLS directly on moduli m | M with m >= 4 and m+1 prime."""
    divs = get_divisors(pp)
    ms_py = sorted([m for m in divs if m >= 4 and is_prime(m + 1)])
    ms = np.array(ms_py, dtype=np.uint32)
    nm = len(ms)
    max_m = int(ms[-1])
    S = sum(1.0 / m for m in ms_py)

    def worker(idx):
        as_io = np.zeros(nm, dtype=np.uint32)
        cov = np.zeros(M, dtype=np.uint8)
        wt = np.zeros(M, dtype=np.uint32)
        unc_list = np.zeros(M, dtype=np.uint32)
        unc_pos = np.zeros(M, dtype=np.int32)
        scores = np.zeros(max_m + 1, dtype=np.uint64)
        touched = np.zeros(max_m + 1, dtype=np.uint32)
        order = np.zeros(nm, dtype=np.int32)
        best_as = np.zeros(nm, dtype=np.uint32)
        u_cnt = lib_flat.bls_cover_solve(
            M, nm,
            ms.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            as_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 77000 + idx * 29, 30 if idx % 2 == 0 else 55, 0 if idx % 3 == 0 else 2,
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
    for m, a in zip(ms_py, best_as.tolist()):
        cov[a::m] = 1
        congs.append((m, a))
    U = np.nonzero(cov == 0)[0].tolist()
    assert len(U) == best_unc
    n_even = sum(1 for u in U if u % 2 == 0)
    n_odd = len(U) - n_even
    print(f"[Direct Flat M={M:,}] {time.time()-t0:.2f}s | |M_Q|={nm} (S={S:.4f}) | unc={len(U):,} (E:{n_even:,}, O:{n_odd:,}, dens={len(U)/M:.3e}) | top4={[r[0] for r in results[:4]]}", flush=True)
    return U, congs, set(ms_py)


def solve_sparse_direct(U_prev: list[int], M_prev: int, pp: dict, p: int, used_m: set, n_workers: int = 16, max_sweeps: int = 300):
    t0 = time.time()
    U_lifted = [u + j * M_prev for u in U_prev for j in range(p)]
    M_new = M_prev * p
    pp_new = dict(pp)
    pp_new[p] = pp_new.get(p, 0) + 1
    pe = p ** pp_new[p]

    divs = get_divisors(pp_new)
    new_ms = sorted([m for m in divs if m % pe == 0 and m >= 4 and m not in used_m and is_prime(m + 1)])

    N = len(U_lifted)
    nm = len(new_ms)
    if nm == 0:
        print(f"[Direct Sparse *{p:2d}^{pp_new[p]}] NO new moduli! |U|={N:,}", flush=True)
        return U_lifted, M_new, pp_new, [], used_m

    t_csr = time.time()
    elem_bucket, nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, bucket_vals = build_sparse_csr(U_lifted, new_ms)
    dt_csr = time.time() - t_csr
    max_nb = int(np.max(nbuckets))

    def worker(idx):
        choice_io = np.zeros(nm, dtype=np.uint32)
        cov = np.zeros(N, dtype=np.uint8)
        wt = np.zeros(N, dtype=np.uint32)
        unc_list = np.zeros(N, dtype=np.uint32)
        unc_pos = np.zeros(N, dtype=np.int32)
        scores = np.zeros(max_nb + 1, dtype=np.uint64)
        touched = np.zeros(max_nb + 1, dtype=np.uint32)
        order = np.zeros(nm, dtype=np.int32)
        best_choice = np.zeros(nm, dtype=np.uint32)
        u_cnt = lib_sparse.bls_sparse_solve(
            N, nm,
            nbuckets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            mod_bucket_base.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_offsets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_elems.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            elem_bucket.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            choice_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 123456 + idx * 37 + p * 1009,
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

    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    results.sort(key=lambda x: x[0])
    best_unc, best_choice = results[0]

    covered = np.zeros(N, dtype=np.uint8)
    new_congs = []
    new_used = set(used_m)
    for i, b in enumerate(best_choice.tolist()):
        if b == 0xFFFFFFFF:
            continue
        m = new_ms[i]
        a = int(bucket_vals[i][b])
        new_congs.append((m, a))
        new_used.add(m)
        base_off = int(mod_bucket_base[i])
        s = int(bucket_offsets[base_off + b])
        e = int(bucket_offsets[base_off + b + 1])
        covered[bucket_elems[s:e]] = 1

    U_next = [U_lifted[k] for k in np.nonzero(covered == 0)[0].tolist()]
    assert len(U_next) == best_unc
    n_even = sum(1 for u in U_next if u % 2 == 0)
    n_odd = len(U_next) - n_even
    dt = time.time() - t0
    print(f"[Direct *{p:2d}^{pp_new[p]}] {dt:.2f}s (csr {dt_csr:.2f}s) | N={N:7,d} | new_M={nm:4d} (used {len(new_congs):4d}) | unc={len(U_next):6,d} (E:{n_even:,}, O:{n_odd:,}, dens={len(U_next)/M_new:.3e}) | top4={[r[0] for r in results[:4]]}", flush=True)
    return U_next, M_new, pp_new, new_congs, new_used


if __name__ == "__main__":
    # Start flat at M = 1,663,200 = 2^5 * 3^3 * 5^2 * 7 * 11 (exact double of 831,600!)
    pp = {2: 5, 3: 3, 5: 2, 7: 1, 11: 1}
    M = 1_663_200
    U, all_congs, used_m = solve_flat_direct(M, pp, n_workers=20, max_sweeps=350)

    ext_schedule = [2, 13, 3, 2, 7, 17, 5, 2, 3, 19, 2, 23, 7, 29, 31, 37]
    for p in ext_schedule:
        if not U:
            break
        if len(U) * p > 800_000:
            print(f"STOPPING before *{p}: N={len(U)*p:,} too large!", flush=True)
            break
        nw = 16 if len(U) * p <= 150_000 else 8
        sw = 250 if len(U) * p <= 50_000 else (120 if len(U) * p <= 200_000 else 40)
        U, M, pp, new_congs, used_m = solve_sparse_direct(U, M, pp, p, used_m, n_workers=nw, max_sweeps=sw)
        all_congs.extend(new_congs)
        if not U:
            print(f"\n*** JACKPOT!! DIRECT ERDŐS #273 COMPLETELY SOLVED!! Total congs={len(all_congs)}, max_p={max(m for m,_ in all_congs)+1} ***", flush=True)
            with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\direct_273_raw.json", "w") as f:
                json.dump({"M": str(M), "pp": pp, "congs": all_congs}, f)
            break
