"""Wild Idea 1A: Exact Empirical Measurement of Low-Density Zero-Growth Copy-Killing
and the Critical Density delta_crit(M_k, r) & Critical Size |U|_crit(M_k, r)
across BOTH prime powers (r = 2, 3, 5, 7) AND fresh primes (r = 11, 13, 17, 19, 23, 29, 37)!"""
import ctypes
import math
import os
import random
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from diag_copy_kill import is_prime, get_divisors, max_prime_factor

DLL_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "wild_sparse_bls.dll")
lib = ctypes.CDLL(DLL_PATH)
lib.bls_sparse_mask.argtypes = [
    ctypes.c_uint32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_uint32),
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32),
]
lib.bls_sparse_mask.restype = ctypes.c_uint32


def build_sparse_csr_fast(U_arr: np.ndarray, qs: list[int]):
    """Build CSR bucket arrays for elements U_arr (int64/uint64) and moduli qs."""
    N = len(U_arr)
    nq = len(qs)
    elem_bucket = np.empty((nq, N), dtype=np.uint32)
    nbuckets = np.empty(nq, dtype=np.uint32)
    mod_bucket_base = np.empty(nq, dtype=np.uint32)
    offsets_list = []
    elems_list = []
    bucket_rem_maps = []  # for each i: array mapping bucket_id -> residue mod q

    cur_base = 0
    cur_elem_off = 0
    for i, q in enumerate(qs):
        rems = U_arr % q
        uniq, inv, cnts = np.unique(rems, return_inverse=True, return_counts=True)
        nb = len(uniq)
        nbuckets[i] = nb
        mod_bucket_base[i] = cur_base
        cur_base += nb + 1
        elem_bucket[i] = inv.astype(np.uint32)
        order = np.argsort(inv, kind="mergesort").astype(np.uint32)
        offs = np.empty(nb + 1, dtype=np.uint32)
        offs[0] = cur_elem_off
        np.cumsum(cnts, out=offs[1:])
        offs[1:] += cur_elem_off
        cur_elem_off += N
        offsets_list.append(offs)
        elems_list.append(order)
        bucket_rem_maps.append(uniq)

    bucket_offsets = np.concatenate(offsets_list) if offsets_list else np.zeros(1, dtype=np.uint32)
    bucket_elems = np.concatenate(elems_list) if elems_list else np.zeros(1, dtype=np.uint32)
    return nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, elem_bucket.ravel(), bucket_rem_maps


def solve_sparse_mask(U_arr: np.ndarray, qs: list[int], active_mask: np.ndarray,
                      n_workers: int = 8, max_sweeps: int = 120):
    """Run CSR sparse zero-weight BLS on active_mask==1 elements."""
    N = len(U_arr)
    nq = len(qs)
    if N == 0 or nq == 0 or int(np.sum(active_mask)) == 0:
        return int(np.sum(active_mask)), np.full(nq, 0xFFFFFFFF, dtype=np.uint32), []

    nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, elem_bucket, bucket_rem_maps = build_sparse_csr_fast(U_arr, qs)
    max_nb = int(np.max(nbuckets))

    def worker(wid: int):
        choice = np.full(nq, 0xFFFFFFFF, dtype=np.uint32)
        cov = np.zeros(N, dtype=np.uint8)
        wt = np.zeros(N, dtype=np.uint32)
        unc_list = np.zeros(N, dtype=np.uint32)
        unc_pos = np.zeros(N, dtype=np.int32)
        scores = np.zeros(max_nb + 2, dtype=np.uint64)
        touched = np.zeros(max_nb + 2, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        best_choice = np.full(nq, 0xFFFFFFFF, dtype=np.uint32)
        unc = lib.bls_sparse_mask(
            N, nq,
            nbuckets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            mod_bucket_base.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_offsets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_elems.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            elem_bucket.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            active_mask.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 777777 * (wid + 1) + 19, 25, (wid % 3) * 3,
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        return int(unc), choice

    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        res = list(ex.map(worker, range(n_workers)))
    best_unc, best_choice = min(res, key=lambda x: x[0])
    return best_unc, best_choice, bucket_rem_maps


def prune_and_shrink_survivor(U_lifted: np.ndarray, qs: list[int], active_mask: np.ndarray,
                              choice: np.ndarray, bucket_rem_maps):
    """Given a 0-uncovered cover of active_mask==1, prune redundant moduli (largest-first,
    or smallest-first to save small moduli for the surviving copy!) and dump all freed moduli
    onto active_mask==0 to shrink the 1 surviving copy!"""
    N = len(U_lifted)
    nq = len(qs)
    cov = np.zeros(N, dtype=np.int32)
    used_idx = []
    # Map choice -> residue
    rems_chosen = []
    for i in range(nq):
        b = int(choice[i])
        if b == 0xFFFFFFFF:
            rems_chosen.append(-1)
            continue
        r = int(bucket_rem_maps[i][b])
        rems_chosen.append(r)
        hit = (U_lifted % qs[i]) == r
        cov[hit] += 1
        used_idx.append(i)

    # Prune smallest qs first (so we free the HIGHEST-DENSITY moduli for the surviving copy!)
    freed = []
    for i in used_idx:
        r = rems_chosen[i]
        hit = (U_lifted % qs[i]) == r
        # Check if removing i leaves any active_mask==1 element with cov==0
        if np.all(cov[hit & (active_mask == 1)] >= 2):
            cov[hit] -= 1
            rems_chosen[i] = -1
            freed.append(i)
    # Also add never-used moduli
    for i in range(nq):
        if int(choice[i]) == 0xFFFFFFFF:
            freed.append(i)

    # Surviving elements in copy r-1 (active_mask == 0 and cov == 0)
    surv_mask = (active_mask == 0) & (cov == 0)
    U_surv = U_lifted[surv_mask]
    before_shrink = len(U_surv)
    if len(U_surv) > 0 and freed:
        freed_qs = [qs[i] for i in freed]
        mask_s = np.ones(len(U_surv), dtype=np.uint8)
        unc_s, ch_s, brm_s = solve_sparse_mask(U_surv, freed_qs, mask_s, n_workers=4, max_sweeps=80)
        return len(freed), before_shrink, unc_s
    return len(freed), before_shrink, before_shrink


def test_copy_kill_threshold(name: str, B: int, pp_M: dict[int, int], r: int, pool_pred,
                             sizes_to_test: list[int], rng_seed: int = 42):
    """
    For base M = prod pp_M and lift factor r (either r | M or fresh r not | M):
    Find ALL new moduli q_eff dividing r*M (with q_eff not | M) from pool_pred (using B).
    Test random low-density subsets U subset Z/MZ of sizes `sizes_to_test`!
    Measure exact critical |U|_crit and delta_crit where killing (r-1) copies succeeds to EXACT ZERO!
    """
    M = 1
    for p, e in pp_M.items():
        M *= p ** e
    # Compute new moduli at r * M
    pp_new = dict(pp_M)
    pp_new[r] = pp_new.get(r, 0) + 1
    pp_tot = dict(pp_new)
    tmp = B
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
        while tmp % p == 0:
            pp_tot[p] = pp_tot.get(p, 0) + 1
            tmp //= p

    M_new = M * r
    new_qs = []
    for q in get_divisors(pp_tot):
        if q <= 2:
            continue
        qe = q // math.gcd(B, q)
        if (M_new % qe == 0) and (M % qe != 0) and pool_pred(q):
            new_qs.append(qe)
    new_qs.sort()
    W_tot = sum(r / m for m in new_qs)
    print(f"\n--- {name} | lift *{r} (v_r={pp_M.get(r,0)}->{pp_new[r]}) | new_qs={len(new_qs)} | sum(r/m)={W_tot:.3f} ---", flush=True)
    if not new_qs:
        print("  (no new moduli!)")
        return

    rng = np.random.default_rng(rng_seed)
    max_pass = 0
    for sz in sizes_to_test:
        if sz * r > 150_000:
            continue
        # Sample sz distinct elements mod M
        U0 = rng.choice(M, size=sz, replace=False).astype(np.int64)
        U0.sort()
        # Lift to r copies: u + j * M for j = 0..r-1
        U_lift = np.concatenate([U0 + j * M for j in range(r)])
        # Active mask: kill copies 0..r-2, keep copy r-1 as weight 0!
        mask = np.ones(len(U_lift), dtype=np.uint8)
        mask[(r - 1) * sz:] = 0
        t0 = time.time()
        unc, ch, brm = solve_sparse_mask(U_lift, new_qs, mask, n_workers=8, max_sweeps=100)
        dt = time.time() - t0
        if unc == 0:
            max_pass = sz
            n_freed, b_sh, a_sh = prune_and_shrink_survivor(U_lift, new_qs, mask, ch, brm)
            status = f"PASS! (freed {n_freed}/{len(new_qs)} mods -> surv {b_sh}->{a_sh}, ratio={a_sh/sz:.2f}x)"
        else:
            status = f"FAIL (unc={unc:,}/{ (r-1)*sz :,})"
        print(f"  |U|={sz:5d} (dens={sz/M:.6f}): {status} [{dt:.2f}s]", flush=True)
        if unc > (r - 1) * sz * 0.15 and sz > 50:
            break


def main():
    # Pool O (full Q \ {2}) to see pure scaling with D(M) first!
    def pred_O_all(q: int) -> bool:
        return q >= 3 and is_prime(2 * q + 1)

    E_primes = {7, 13, 19, 29, 37, 43, 53, 61}
    def pred_E_split1(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        mp = max_prime_factor(q)
        if mp <= 3:
            return (q % 2 == 0)
        return mp in E_primes

    # 1. Measure scaling of |U|_crit and delta_crit as D(M) DOUBLES!
    # Base 1: D = 120 (M = 75,600)
    # Base 2: D = 240 (M = 831,600)
    # Base 3: D = 480 (M = 10,810,800)
    # Base 4: D = 960 (M = 183,783,600)
    # Base 5: D = 1920 (M = 3,491,888,400) -> Wait: M fits in int64!
    print("=== EXPERIMENT 1: HOW DOES |U|_crit(M, r) & delta_crit(M, r) SCALE WITH D(M)? (Pool O) ===", flush=True)
    for label, pp, r in [
        ("D=240 (M=831k)",   {2:4, 3:3, 5:2, 7:1, 11:1}, 13),
        ("D=480 (M=10.8M)",  {2:4, 3:3, 5:2, 7:1, 11:1, 13:1}, 17),
        ("D=960 (M=183.8M)", {2:4, 3:3, 5:2, 7:1, 11:1, 13:1, 17:1}, 19),
        ("D=480 (M=10.8M)",  {2:4, 3:3, 5:2, 7:1, 11:1, 13:1}, 2),
        ("D=960 (M=183.8M)", {2:4, 3:3, 5:2, 7:1, 11:1, 13:1, 17:1}, 2),
        ("D=960 (M=183.8M)", {2:4, 3:3, 5:2, 7:1, 11:1, 13:1, 17:1}, 3),
        ("D=1920 (M=3.49B)", {2:4, 3:3, 5:2, 7:1, 11:1, 13:1, 17:1, 19:1}, 2),
        ("D=1920 (M=3.49B)", {2:4, 3:3, 5:2, 7:1, 11:1, 13:1, 17:1, 19:1}, 23),
    ]:
        test_copy_kill_threshold(label, 1, pp, r, pred_O_all, [10, 25, 50, 100, 250, 500, 1000, 2000])

    print("\n=== EXPERIMENT 2: POOL E SPLIT 1 COPY-KILLING THRESHOLDS ===", flush=True)
    for label, B, pp, r in [
        ("E B=2 M=982k",     2, {2:4, 3:3, 5:2, 7:1, 13:1}, 2),
        ("E B=2 M=982k",     2, {2:4, 3:3, 5:2, 7:1, 13:1}, 3),
        ("E B=2 M=982k",     2, {2:4, 3:3, 5:2, 7:1, 13:1}, 7),
        ("E B=2 M=982k",     2, {2:4, 3:3, 5:2, 7:1, 13:1}, 19),
        ("E B=2*19 M=982k",  38, {2:4, 3:3, 5:2, 7:1, 13:1}, 29),
        ("E B=2*19*29 M=982k", 1102, {2:4, 3:3, 5:2, 7:1, 13:1}, 11),
    ]:
        test_copy_kill_threshold(label, B, pp, r, pred_E_split1, [10, 25, 50, 100, 250, 500, 1000])


if __name__ == "__main__":
    main()
