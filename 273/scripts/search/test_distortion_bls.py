"""Test Distortion-Weighted BLS: force BLS to completely wipe out residue classes
mod small T (e.g. kill 1 mod 2, or kill 1 mod 3, or kill 0..k mod 6/12) so every future
prime gets a HUGE distortion amplification boost!
"""
import ctypes
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from test_KE_and_order import solve_sparse_custom
from solve_complete_273 import build_adaptive_cover_tree

lib = ctypes.CDLL(r"C:\Users\jagge\.t3\projects\erdos-558\273\scripts\search\cover_engine.dll")
lib.bls_cover_weighted.argtypes = [
    ctypes.c_uint32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32),
]
lib.bls_cover_weighted.restype = ctypes.c_uint32


def solve_weighted_flat(M: int, qs_py: list[int], base_wt: np.ndarray, n_workers: int = 12, max_sweeps: int = 250):
    qs = np.array(qs_py, dtype=np.uint32)
    nq = len(qs)
    max_q = int(qs[-1])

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
        u_cnt = lib.bls_cover_weighted(
            M, nq,
            qs.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            as_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 88000 + idx * 23, 30 if idx % 2 == 0 else 50, 0 if idx % 3 == 0 else 2,
            base_wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_as.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        # Compute weighted score
        cov2 = np.zeros(M, dtype=np.uint8)
        for q, a in zip(qs_py, as_io.tolist()):
            cov2[a::q] = 1
        U_idx = np.nonzero(cov2 == 0)[0]
        wsum = int(np.sum(base_wt[U_idx]))
        return wsum, int(len(U_idx)), as_io

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    results.sort(key=lambda x: (x[0], x[1]))
    wsum, unc_cnt, best_as = results[0]
    cov = np.zeros(M, dtype=np.uint8)
    congs = []
    for q, a in zip(qs_py, best_as.tolist()):
        cov[a::q] = 1
        congs.append((q, a))
    U = np.nonzero(cov == 0)[0]
    print(f"  [Weighted Flat M={M:,}] {time.time()-t0:.2f}s | wsum={wsum:,} | unc={len(U):,} (dens={len(U)/M:.4f})", flush=True)
    for m in [2, 3, 4, 6, 12]:
        c = Counter((U % m).tolist())
        print(f"    mod {m:2d}: {len(c)}/{m} -> {dict(sorted(c.items()))}", flush=True)
    return U.tolist(), congs


def make_distortion_weights(M: int, mode: str) -> np.ndarray:
    idx = np.arange(M, dtype=np.uint32)
    bw = np.ones(M, dtype=np.uint32)
    if mode == "kill_odd":
        # Push hard to kill ALL 1 mod 2 (so only 0 mod 2 survives -> 2x boost!)
        bw[(idx % 2) == 1] = 20
    elif mode == "kill_odd_and_1mod3":
        # Kill 1 mod 2 AND 1 mod 3 -> concentrate into 2 mod 6 (or 0 mod 6)!
        bw[(idx % 2) == 1] = 40
        bw[(idx % 6) == 4] = 10
        bw[(idx % 6) == 0] = 10
    elif mode == "cascade_12":
        # Hierarchical weights concentrating toward 0 mod 12:
        # 1 mod 2 -> 64, 2 mod 4 -> 16, 1 mod 3 -> 8, 2 mod 3 -> 4, 0 mod 12 -> 1
        bw[:] = 1
        bw[(idx % 3) == 2] *= 3
        bw[(idx % 3) == 1] *= 6
        bw[(idx % 4) == 2] *= 5
        bw[(idx % 2) == 1] *= 20
    return bw


def test_weighted_pipeline(name, prime_pred, forbid, mode):
    print(f"\n================ {name} (mode={mode}) ================", flush=True)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M = 831_600
    qs = sorted([q for q in get_divisors(pp) if q >= 2 and q not in forbid and prime_pred(q)])
    bw = make_distortion_weights(M, mode)
    U, congs = solve_weighted_flat(M, qs, bw, n_workers=12, max_sweeps=250)
    used = set(qs) | set(forbid)

    for p in [2, 13, 3, 2, 7, 17, 5, 23]:
        if not U or len(U) * p > 600_000:
            if U:
                print(f"  Stopping before *{p}: N={len(U)*p:,}")
            break
        pp_try = dict(pp)
        pp_try[p] = pp_try.get(p, 0) + 1
        pe = p ** pp_try[p]
        new_qs = sorted([q for q in get_divisors(pp_try) if q % pe == 0 and q >= 2 and q not in used and prime_pred(q)])
        U, M, pp, new_c = solve_sparse_custom(U, M, pp, p, new_qs, n_workers=12, max_sweeps=200)
        congs.extend(new_c)
        used |= {q for q, _ in new_c}
    if not U:
        tree, pruned, nc, lc = build_adaptive_cover_tree(congs)
        print(f"*** {name} SOLVED!! pruned={len(pruned)}, tree={nc:,}, S={sum(1/q for q,_ in pruned):.4f} ***", flush=True)


if __name__ == "__main__":
    test_weighted_pipeline("System O \\ {6}", lambda q: is_prime(2 * q + 1), {2, 6}, "kill_odd")
    test_weighted_pipeline("System O \\ {6}", lambda q: is_prime(2 * q + 1), {2, 6}, "cascade_12")
    test_weighted_pipeline("K_E (4k+1 prime)", lambda k: is_prime(4 * k + 1), set(), "kill_odd")
    test_weighted_pipeline("K_E (4k+1 prime)", lambda k: is_prime(4 * k + 1), set(), "cascade_12")
