"""P^+(q) Zero-Cross-Term Partition + True Change-of-Variables Renormalization-Group BLS!

Solves System E FIRST inside @theory-273's Pool E (with exact 2x boost on even q and
native multi-copy support when both odd k and even 2k are in Pool E!), then recycles
ALL unused moduli of Pool E back into Pool O and solves System O!

Key algorithmic engine:
  True Change-of-Variables Renormalization (x = r0 + B * y):
  - At each round, weighted BLS drives all residue classes mod B EXCEPT one (r0 mod B) to 0!
  - If a few stragglers remain outside (r0 mod B), a tiny targeted sparse BLS kills ONLY those stragglers!
  - Then we substitute x = r0 + B * y:
      * M shrinks by factor B!
      * Every unused modulus q maps to q' = q // gcd(q, B) (amplified by gcd(q, B)x!!)!
      * Already-placed congruences intersecting (r0 mod B) map to pre-covered residues on y!
  - Repeat until |U| == 0!!
"""
import ctypes
import json
import math
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import is_prime, get_divisors, build_sparse_csr
from test_distortion_bls import lib as lib_flat_w
from cascade_solver import lib_sparse as lib_sparse_w
from solve_complete_273 import build_adaptive_cover_tree


def max_prime_factor(n: int) -> int:
    mp = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            mp = d
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        mp = n
    return mp


def in_pool_E(q: int, give_8_to_E: bool = False) -> bool:
    """@theory-273's Winning Split #1 Pool E (excluding q=2 which is handled explicitly)."""
    if q == 2:
        return False
    mp = max_prime_factor(q)
    if mp <= 3:
        if q == 8:
            return give_8_to_E
        return (q % 2 == 0)
    # Odd/even alternating P^+(q) primes:
    # Pool E owns P^+(q) in {7, 13, 19, 29, 37, 43, 53, 61, 71, 79, ...}
    # Pool O owns P^+(q) in {5, 11, 17, 23, 31, 41, 47, 59, 67, 73, ...}
    E_primes = {7, 13, 19, 29, 37, 43, 53, 61, 71, 79, 89, 101}
    return mp in E_primes


def get_eff_moduli_for_E(pp: dict, used_q: set, give_8_to_E: bool = False, extra_filter=None):
    """
    On System E's surviving slice y = 2*z + 1 (mod 2):
    - Even q = 2k in Pool E gives effective modulus k on z (with mapping z == a mod k <-> y == 2a+1 mod 2k).
    - Odd q in Pool E gives effective modulus q on z (with mapping z == a mod q <-> y == (2a+1)%q mod q).
    Returns list of (eff_m, orig_q).
    Note: to generate all q whose eff_m divides M_z = prod p^e, we check divisors of 2 * M_z!
    """
    pp2 = dict(pp)
    pp2[2] = pp2.get(2, 0) + 1
    divs = get_divisors(pp2)
    res = []
    for q in divs:
        if q <= 2 or q in used_q:
            continue
        if not in_pool_E(q, give_8_to_E):
            continue
        if not is_prime(2 * q + 1):
            continue
        eff_m = (q // 2) if (q % 2 == 0) else q
        # Check eff_m divides M_z
        M_z = 1
        for p, e in pp.items():
            M_z *= p**e
        if M_z % eff_m != 0:
            continue
        if extra_filter is not None and not extra_filter(eff_m, q):
            continue
        res.append((eff_m, q))
    res.sort()
    return res


def solve_flat_weighted_with_pre(M: int, eff_mods: list[tuple[int, int]], pre_cov: np.ndarray,
                                 base_wt: np.ndarray, n_workers: int = 12, max_sweeps: int = 250):
    """
    Run weighted flat BLS on M with pre_cov (1 = already covered!) encoded by setting base_wt=0?
    Wait: cover_engine.c's bls_cover_weighted counts cov[u]==0! If pre_cov has covered elements,
    we simply pass ONLY uncovered elements via sparse_engine (bls_sparse_weighted) OR if pre_cov is empty,
    use bls_cover_weighted directly!
    """
    qs_py = [m for m, _ in eff_mods]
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
        lib_flat_w.bls_cover_weighted(
            M, nq,
            qs.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            as_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 99100 + idx * 29, 30 if idx % 2 == 0 else 50, 0 if idx % 3 == 0 else 2,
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
        cov2 = pre_cov.copy()
        for m, a in zip(qs_py, as_io.tolist()):
            cov2[a::m] = 1
        U_idx = np.nonzero(cov2 == 0)[0]
        wsum = int(np.sum(base_wt[U_idx]))
        return wsum, int(len(U_idx)), as_io

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    results.sort(key=lambda x: (x[0], x[1]))
    wsum, unc_cnt, best_as = results[0]
    cov = pre_cov.copy()
    chosen = []
    for (m, orig_q), a in zip(eff_mods, best_as.tolist()):
        cov[a::m] = 1
        chosen.append((m, a, orig_q))
    U = np.nonzero(cov == 0)[0].tolist()
    print(f"  [Flat M={M:,}] {time.time()-t0:.2f}s | |Q|={nq} (S={sum(1/m for m,_ in eff_mods):.4f}) | wsum={wsum:,} | unc={len(U):,} (dens={len(U)/M:.4f})", flush=True)
    return U, chosen


def run_sparse_weighted_list(U_list: list[int], eff_mods: list[tuple[int, int]], base_wt: np.ndarray,
                             n_workers: int = 12, max_sweeps: int = 200, tag: str = ""):
    N = len(U_list)
    nq = len(eff_mods)
    if N == 0 or nq == 0:
        return U_list, []
    qs_py = [m for m, _ in eff_mods]
    t0 = time.time()
    elem_bucket, nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, bucket_vals = build_sparse_csr(U_list, qs_py)
    max_nb = int(np.max(nbuckets))
    nw = n_workers if N <= 150_000 else 8
    sw = max_sweeps if N <= 60_000 else (100 if N <= 250_000 else 40)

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
        lib_sparse_w.bls_sparse_weighted(
            N, nq,
            nbuckets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            mod_bucket_base.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_offsets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_elems.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            elem_bucket.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            choice_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, sw, 71000 + idx * 37 + nq * 11,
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
    chosen = []
    for i, b in enumerate(best_choice.tolist()):
        if b == 0xFFFFFFFF:
            continue
        m, orig_q = eff_mods[i]
        a = int(bucket_vals[i][b])
        chosen.append((m, a, orig_q))
        base_off = int(mod_bucket_base[i])
        s = int(bucket_offsets[base_off + b])
        e = int(bucket_offsets[base_off + b + 1])
        covered[bucket_elems[s:e]] = 1
    U_next = [U_list[k] for k in np.nonzero(covered == 0)[0].tolist()]
    print(f"  [Sparse {tag}] {time.time()-t0:.2f}s | N={N:7,d} | Q={nq:4d} (used {len(chosen):4d}) | wsum={wsum:,} | unc={len(U_next):6,d}", flush=True)
    return U_next, chosen


def test_pool_E(give_8_to_E: bool):
    print(f"\n================ TESTING POOL E (give_8_to_E={give_8_to_E}) ================", flush=True)
    # Check effective reciprocal sum of Pool E as we build up M_z!
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}
    M = 1
    for p, e in pp.items():
        M *= p**e
    eff0 = get_eff_moduli_for_E(pp, set(), give_8_to_E)
    print(f"Base M_z={M:,} ({pp}): |Pool_E|={len(eff0)}, S_eff={sum(1/m for m,_ in eff0):.4f}", flush=True)

    # First try UNWEIGHTED flat BLS at M_z = 982,800 (2^4 * 3^3 * 5^2 * 7 * 13 = 982,800 — UNDER 1 MILLION!!)
    # Wait: 2^4 * 3^3 * 5^2 * 7 * 13 = 16 * 27 * 25 * 91 = 982,800!
    bw = np.ones(M, dtype=np.uint32)
    U, chosen0 = solve_flat_weighted_with_pre(M, eff0, np.zeros(M, dtype=np.uint8), bw, n_workers=16, max_sweeps=350)
    used_q = {oq for _, _, oq in chosen0}
    all_chosen = list(chosen0)

    # Now extend by small power lifts + Pool E primes: 2^5, 3^4, 7^2, 2^6, 11 (unlocks 11*13!), 19, 5^3, 29, ...
    for p in [2, 3, 11, 2, 7, 19, 5, 2, 17, 29, 23, 37]:
        if not U:
            break
        if len(U) * p > 800_000:
            print(f"  Stopping before *{p}: N={len(U)*p:,}", flush=True)
            break
        U_lifted = [u + j * M for u in U for j in range(p)]
        M_new = M * p
        pp_new = dict(pp)
        pp_new[p] = pp_new.get(p, 0) + 1
        new_eff = get_eff_moduli_for_E(pp_new, used_q, give_8_to_E)
        if not new_eff:
            U, M, pp = U_lifted, M_new, pp_new
            print(f"  [Lift *{p}^{pp[p]}] Q=0 | unc={len(U):,}", flush=True)
            continue
        bw_s = np.ones(len(U_lifted), dtype=np.uint32)
        U, ch = run_sparse_weighted_list(U_lifted, new_eff, bw_s, n_workers=16, max_sweeps=250, tag=f"*{p}^{pp_new[p]}")
        M, pp = M_new, pp_new
        all_chosen.extend(ch)
        used_q |= {oq for _, _, oq in ch}

    if not U:
        # Map back to original System E congruences on y (with (2, 0) + (q, r) for y == 2z+1)!
        congs_E = [(2, 0)]
        for eff_m, a, orig_q in all_chosen:
            if orig_q % 2 == 0:
                assert orig_q == 2 * eff_m
                r = (2 * a + 1) % orig_q
            else:
                assert orig_q == eff_m
                r = (2 * a + 1) % orig_q
            congs_E.append((orig_q, r))
        tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(congs_E)
        S_cost_O = sum(1.0 / q for q, _ in pruned_E if q != 2)
        print(f"\n*** BOOM!! SYSTEM E SOLVED INSIDE POOL E (give_8_to_E={give_8_to_E})!! ***")
        print(f"  pruned={len(pruned_E)} congs (from {len(congs_E)}), tree={nc_E:,} nodes, raw cost to O={S_cost_O:.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,}", flush=True)
        return tree_E, pruned_E, nc_E, lc_E
    return None


if __name__ == "__main__":
    # Test BOTH give_8_to_E=True (eta_E=1.417!) and give_8_to_E=False (eta_E=1.217!)
    res_true = test_pool_E(give_8_to_E=True)
    if res_true:
        with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_poolE_with8.json", "w") as f:
            json.dump({"congs": res_true[1]}, f)
    res_false = test_pool_E(give_8_to_E=False)
    if res_false:
        with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_poolE_no8.json", "w") as f:
            json.dump({"congs": res_false[1]}, f)
