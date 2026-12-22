"""Zero-Overlap / Maximum-Efficiency Tree Skeleton + C BLS Polish!

Key insight:
  Selfridge's covering closes at S = 1.40 (vs BLS needing S = 1.72) because its small moduli
  are packed with NEAR-ZERO OVERLAP, concentrating surviving residues into clean aligned classes!
  Here we test:
  1. Exhaustive / beam search over small moduli (dividing 360 or 2520) maximizing ZERO-OVERLAP
     packing + subtree collapse (keeping minimum number of active classes mod 12/36/180/360!).
  2. Warm-starting C BLS from the zero-overlap skeleton (fixing or softly anchoring the skeleton!)
     on Pool E-A (M=982,800, S=1.6609) and Pool E (give_8=True, M=982,800, S=1.4320)!
"""
import ctypes
import time
import random
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import is_prime, get_divisors, lib_flat
from true_rg_solver import make_pool_E_pred, get_reduced_moduli, run_sparse_bls_weighted
from solve_E_high_margin import make_pool_EA_pred


def find_zero_overlap_skeleton(M_skel: int, eff_mods: list[tuple[int, int]], n_trials: int = 200):
    """
    Find placements of small moduli dividing M_skel that maximize:
      (a) Zero-overlap coverage (total covered / sum(1/m)), AND
      (b) Concentration (minimum number of surviving residues mod 36/180/360, or minimum |U|!).
    Specifically: place moduli one-by-one using Beam / Randomized Zero-Overlap-First greedy:
    - Prefer residues `a mod m` with 100% efficiency (ZERO overlap with already covered!)
    - Break ties by maximizing alignment (e.g. completely wiping out a residue class mod 6, 12, 18, 36!).
    """
    small_mods = [(m, oq) for m, oq in eff_mods if M_skel % m == 0]
    print(f"Skeleton M_skel={M_skel:,}: {len(small_mods)} moduli (S={sum(1/m for m,_ in small_mods):.4f}): {[m for m,_ in small_mods[:20]]}", flush=True)

    rng = random.Random(273)
    best_U = M_skel + 1
    best_assign = None
    best_zero_ov = -1

    for trial in range(n_trials):
        cov = np.zeros(M_skel, dtype=np.uint8)
        assign = []
        zero_ov_cnt = 0
        # Shuffle moduli with same size or slightly perturb order after smallest 2
        order = list(small_mods)
        if trial > 0:
            # Randomly swap nearby moduli in order to explore different packings
            for i in range(len(order) - 1):
                if rng.random() < 0.25:
                    order[i], order[i+1] = order[i+1], order[i]

        for m, oq in order:
            # Count uncovered in each residue r mod m
            # Fast numpy reshape!
            unc_mat = (cov == 0).reshape(-1, m)
            counts = unc_mat.sum(axis=0)
            max_c = int(counts.max())
            if max_c == 0:
                assign.append((m, 0, oq))
                continue
            full_size = M_skel // m
            if max_c == full_size:
                zero_ov_cnt += 1
            # Among residues achieving max_c (or within 95% of max_c on later trials), pick randomly
            best_rs = np.nonzero(counts == max_c)[0]
            r = int(best_rs[rng.randrange(len(best_rs))])
            cov[r::m] = 1
            assign.append((m, r, oq))

        rem = int(np.sum(cov == 0))
        if rem < best_U:
            best_U = rem
            best_assign = assign
            best_zero_ov = zero_ov_cnt
            if trial < 10 or rem < best_U + 5:
                print(f"  Trial {trial:3d}: rem={rem:5d}/{M_skel:,} (dens={rem/M_skel:.5f}), 100%-disjoint={zero_ov_cnt}/{len(small_mods)}", flush=True)
    return best_assign, best_U


def warm_bls_from_skeleton(M: int, eff_mods: list[tuple[int, int]], skel_assign: list[tuple[int, int, int]],
                           n_workers: int = 16, max_sweeps: int = 600):
    """Warm-start flat BLS on M from skel_assign (filling remaining moduli greedily, then full BLS!)."""
    skel_map = {oq: a for _, a, oq in skel_assign}
    qs_py = [m for m, _ in eff_mods]
    qs = np.array(qs_py, dtype=np.uint32)
    nq = len(qs)
    max_q = int(qs[-1])

    # Build initial assignment array: skeleton placements first, greedy for the rest!
    init_cov = np.zeros(M, dtype=np.uint8)
    init_as = np.zeros(nq, dtype=np.uint32)
    for i, (m, oq) in enumerate(eff_mods):
        if oq in skel_map:
            a = skel_map[oq]
            init_as[i] = a
            init_cov[a::m] = 1
    for i, (m, oq) in enumerate(eff_mods):
        if oq not in skel_map:
            unc_mat = (init_cov == 0).reshape(-1, m)
            counts = unc_mat.sum(axis=0)
            a = int(np.argmax(counts))
            init_as[i] = a
            init_cov[a::m] = 1
    print(f"  Warm-start init unc = {int(np.sum(init_cov == 0)):,}/{M:,} ({np.sum(init_cov==0)/M:.5f})", flush=True)

    def worker(idx):
        as_io = init_as.copy()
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
            1, max_sweeps, 11100 + idx * 31,
            20 if idx % 3 == 0 else (40 if idx % 3 == 1 else 80),
            0 if idx % 4 == 0 else (2 if idx % 4 == 1 else (5 if idx % 4 == 2 else 10)),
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
    print(f"  Warm-BLS ({max_sweeps} sweeps) done in {time.time()-t0:.2f}s | top5={[r[0] for r in results[:5]]} (dens={results[0][0]/M:.5e})", flush=True)
    return results[0]


if __name__ == "__main__":
    pred_EA = make_pool_EA_pred()
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}
    M = 982_800
    eff = get_reduced_moduli(2, pp, {2}, pred_EA)
    skel, rem_s = find_zero_overlap_skeleton(75_600, eff, n_trials=60)
    warm_bls_from_skeleton(M, eff, skel, n_workers=16, max_sweeps=600)
