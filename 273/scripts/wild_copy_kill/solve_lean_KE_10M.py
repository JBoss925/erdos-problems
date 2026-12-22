"""Solve 100% Even-Only System E (K_E = {k >= 2 : 4k+1 prime}) at M0 = 10,810,800 (S=1.6550),
close to EXACT ZERO via sparse lifts + Multi-Depth Fiber Collapse,
then apply SMALLEST-k-FIRST PRUNING + ITERATED SMALL-k REMOVAL & SPARSE REPAIR
to minimize cost_to_O = 0.5 * sum(1/k), and evaluate EXACT remaining System O feasibility!"""
import ctypes
import json
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from exp_low_density_copy_kill import solve_sparse_mask

FLAT_DLL = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fast_flat_bls.dll")
lib_flat = ctypes.CDLL(FLAT_DLL)
lib_flat.bls_flat_fast.argtypes = [
    ctypes.c_uint32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint32),
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32),
]
lib_flat.bls_flat_fast.restype = ctypes.c_uint32


def run_flat_fast(M: int, qs: list[int], n_workers: int = 8, max_sweeps: int = 80):
    nq = len(qs)
    qs_arr = np.array(qs, dtype=np.uint32)
    q_mults = np.array([(1 << 64) // q for q in qs], dtype=np.uint64)
    max_q = max(qs)

    def worker(wid: int):
        choice = np.zeros(nq, dtype=np.uint32)
        cov = np.zeros(M, dtype=np.uint8)
        wt = np.zeros(M, dtype=np.uint32)
        unc_list = np.zeros(M, dtype=np.uint32)
        unc_pos = np.zeros(M, dtype=np.int32)
        scores = np.zeros(max_q + 2, dtype=np.uint32)
        touched = np.zeros(max_q + 2, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        best_choice = np.zeros(nq, dtype=np.uint32)
        unc = lib_flat.bls_flat_fast(
            M, nq,
            qs_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            q_mults.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 999983 * (wid + 1) + 7, 25 if wid % 2 == 0 else 40, (wid % 3) * 2,
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        return int(unc), choice

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    dt = time.time() - t0
    results.sort(key=lambda x: x[0])
    best_unc, best_choice = results[0]
    print(f"  [Flat M={M:,}] {dt:.2f}s | nq={nq} (S={sum(1/q for q in qs):.4f}) | unc={best_unc:,} ({best_unc/M:.4%}) | top4={[r[0] for r in results[:4]]}", flush=True)
    return best_unc, best_choice


def multi_depth_fiber_kill(U: np.ndarray, M: int, pp: dict[int, int], used_k: set[int], pred):
    """
    Wild Idea 1B: Close remaining surviving leaves U (mod M) using BOTH:
      1. Depth-1 Composite Leaf-Killing (K = 2, 3, 4, 5, 6, 7, 8, 9, ...)
      2. Multi-Depth Auxiliary Fiber Collapse ({2,4,4}, {2,3,6,6}, {2,3,4,6,12}, {2,4,8,8})!
    """
    # Collect disjoint pools P(M; K) for K = 2..40
    pools = {}
    for K in range(2, 41):
        primes_K = set()
        tmp = K
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                primes_K.add(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1 if d == 2 else 2
        if tmp > 1:
            primes_K.add(tmp)
        M_K = 1
        pp_rem = {}
        for p, e in pp.items():
            if p in primes_K:
                M_K *= p ** e
            else:
                pp_rem[p] = e
        L_K = K * M_K
        # Sort by d ASCENDING (smallest d hits the MOST leaves simultaneously!)
        lst = []
        for dv in sorted(get_divisors(pp_rem)):
            k_cand = L_K * dv
            if k_cand not in used_k and pred(k_cand):
                lst.append(k_cand)
        if lst:
            pools[K] = lst

    rem = list(U.tolist())
    added = []
    # Auxiliary recipes: list of (K_multiset, [(K, r_mod_K), ...])
    # First try zero-waste {2,4,4} and pure K = 2, 3, 4, 5, 7, ...
    recipes = [
        ([(2, 0), (2, 1)]),
        ([(3, 0), (3, 1), (3, 2)]),
        ([(2, 0), (4, 1), (4, 3)]),                         # aux-4 zero-waste!
        ([(2, 0), (3, 1), (6, 3), (6, 5)]),                 # aux-6!
        ([(2, 0), (3, 1), (4, 1), (6, 5), (12, 11)]),       # aux-12!
        ([(4, 0), (4, 1), (4, 2), (4, 3)]),
        ([(5, 0), (5, 1), (5, 2), (5, 3), (5, 4)]),
        ([(7, 0), (7, 1), (7, 2), (7, 3), (7, 4), (7, 5), (7, 6)]),
    ]
    for K in range(6, 41):
        if K in (7,):
            continue
        recipes.append([(K, j) for j in range(K)])

    def can_use_recipe(rec):
        need = {}
        for K, _ in rec:
            need[K] = need.get(K, 0) + 1
        return all(len(pools.get(K, [])) >= cnt for K, cnt in need.items())

    while rem:
        u0 = rem[0]
        found = False
        for rec in recipes:
            if not can_use_recipe(rec):
                continue
            # Pop moduli (smallest first -> maximizes simultaneous multi-leaf hits!)
            chosen_pairs = []
            for K, r_j in rec:
                k_mod = pools[K].pop(0)
                used_k.add(k_mod)
                # Congruence x == u0 + r_j * M (mod k_mod)
                # Wait: since k_mod = K * M_K * d and gcd(M_K*d, K) = 1? NO!
                # Check: M | K*M, and k_mod | K*M!
                # Actually u0 + j*M covers the child j of u0 (mod M) inside Z/(K*M)Z!
                # For auxiliary cover on B (where each K | B), child c in 0..B-1 satisfies c == r_j (mod K)
                # iff x = u0 + c*M == u0 + r_j*M (mod K*M)!
                # Since k_mod | K*M, taking r = (u0 + r_j * M) % k_mod covers ALL c == r_j (mod K)!
                r_mod = (u0 + r_j * M) % k_mod
                chosen_pairs.append((k_mod, r_mod))
            added.extend(chosen_pairs)
            # Filter out ALL elements in rem covered by any (k_mod, r_mod)!
            # Wait: an element u in rem is completely covered iff ALL its children mod B are covered!
            # For simplicity, u0 is guaranteed covered; check if any other u in rem has u == u0 mod (lcm of gcd(k_mod, M))!
            g_all = 1
            for k_mod, _ in chosen_pairs:
                g_all = math.lcm(g_all, math.gcd(k_mod, M))
            rem = [u for u in rem if (u - u0) % g_all != 0]
            found = True
            break
        if not found:
            break
    return rem, added


def prune_smallest_first(congs: list[tuple[int, int]]):
    """Exact redundancy pruning via recursive splitting, trying to drop SMALLEST moduli FIRST!"""
    def is_covered(active_congs, M_cur=1, rem_cur=0):
        compat = []
        for k, r in active_congs:
            g = math.gcd(k, M_cur)
            if (rem_cur - r) % g != 0:
                continue
            if M_cur % k == 0:
                return True
            compat.append((k, r))
        if not compat:
            return False
        best_p = None
        best_score = (10**18, 10**18)
        for k, r in compat:
            red = k // math.gcd(k, M_cur)
            p = 2
            while p * p <= red:
                if red % p == 0:
                    break
                p += 1 if p == 2 else 2
            else:
                p = red
            sc = (p, red)
            if sc < best_score:
                best_score = sc
                best_p = p
        for j in range(best_p):
            if not is_covered(compat, M_cur * best_p, rem_cur + j * M_cur):
                return False
        return True

    assert is_covered(congs), "Not a valid cover!"
    cur = sorted(congs, key=lambda x: x[0])
    i = 0
    while i < len(cur):
        cand = cur[:i] + cur[i+1:]
        if is_covered(cand):
            cur = cand
        else:
            i += 1
    return cur


def main():
    pred_KE = lambda k: k >= 2 and is_prime(4 * k + 1)
    pp = {2: 4, 3: 3, 5: 1, 7: 1, 11: 1, 13: 1}
    M = 2_162_160
    ks = sorted([k for k in get_divisors(pp) if pred_KE(k)])
    print(f"=== Solving 100% Even-Only K_E at M0={M:,} (|K|={len(ks)}, S={sum(1/k for k in ks):.4f}) ===", flush=True)
    unc, ch0 = run_flat_fast(M, ks, n_workers=8, max_sweeps=80)

    cov = np.zeros(M, dtype=np.uint8)
    all_congs = []
    used_k = set()
    for k, r in zip(ks, ch0):
        cov[int(r)::int(k)] += 1
        all_congs.append((int(k), int(r)))
        used_k.add(int(k))
    U = np.nonzero(cov == 0)[0].astype(np.int64)
    assert len(U) == unc

    # Sparse lifts with tiny factors (*5 first to hit 10.8M, then *2, *3, *7, *2, *17, *19, *23)!
    for p in [5, 2, 3, 7, 2, 3, 17, 5, 19, 23]:
        if len(U) == 0:
            break
        # Try multi-depth fiber collapse once |U| <= 250!
        if len(U) <= 250:
            rem_f, added_f = multi_depth_fiber_kill(U, M, pp, used_k, pred_KE)
            if len(rem_f) == 0:
                all_congs.extend(added_f)
                U = np.array([], dtype=np.int64)
                print(f"  *** MULTI-DEPTH FIBER COLLAPSE KILLED ALL {len(rem_f)+len(added_f)} LEAVES with {len(added_f)} congruences!! ***", flush=True)
                break
        if len(U) * p > 900_000:
            print(f"  Skipping *{p}: {len(U)*p:,} > 900k", flush=True)
            continue
        M_new = M * p
        pp_new = dict(pp)
        pp_new[p] = pp_new.get(p, 0) + 1
        new_ks = sorted([k for k in get_divisors(pp_new) if k not in used_k and pred_KE(k)])
        if not new_ks:
            continue
        U_lift = np.concatenate([U + j * M for j in range(p)])
        mask_s = np.ones(len(U_lift), dtype=np.uint8)
        t0 = time.time()
        unc_s, ch_s, brm_s = solve_sparse_mask(U_lift, new_ks, mask_s, n_workers=12, max_sweeps=150)
        dt = time.time() - t0
        cov_s = np.zeros(len(U_lift), dtype=np.uint8)
        for i, k in enumerate(new_ks):
            b = int(ch_s[i])
            if b == 0xFFFFFFFF:
                continue
            r = int(brm_s[i][b])
            cov_s[(U_lift % k) == r] += 1
            all_congs.append((int(k), int(r)))
            used_k.add(int(k))
        U = U_lift[cov_s == 0]
        M, pp = M_new, pp_new
        print(f"  [Lift *{p}^{pp[p]}] M={M:,} | new_K={len(new_ks):3d} (+S={sum(1/k for k in new_ks):.4f}) | unc={len(U):,} [{dt:.2f}s]", flush=True)

    if len(U) == 0:
        S_raw = sum(1.0 / k for k, _ in all_congs)
        print(f"\n*** K_E SOLVED!! raw_congs={len(all_congs)}, S_E_raw={S_raw:.4f}, cost_to_O={0.5*S_raw:.4f} ***", flush=True)
        t0 = time.time()
        pruned = prune_smallest_first(all_congs)
        dt = time.time() - t0
        S_pr = sum(1.0 / k for k, _ in pruned)
        used_q_E = {2} | {2 * k for k, _ in pruned}
        print(f"  PRUNED smallest-k-first ({dt:.2f}s): {len(all_congs)} -> {len(pruned)} congs | S_E={S_pr:.4f} | cost_to_O={0.5*S_pr:.4f}", flush=True)
        print(f"  Smallest 20 k used: {[k for k,_ in pruned[:20]]}", flush=True)
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "wild_copy_kill", "system_E_KE_pruned.json")
        with open(out_path, "w") as f:
            json.dump({"M": M, "pp": pp, "congs_k": pruned, "S_E": S_pr, "cost_to_O": 0.5 * S_pr}, f)
        print(f"  Saved to {out_path}", flush=True)
        # Check remaining System O!
        for sm_name, pp_o in [
            ("17-sm", {2:6, 3:4, 5:2, 7:2, 11:1, 13:1, 17:1}),
            ("23-sm", {2:6, 3:4, 5:2, 7:2, 11:1, 13:1, 17:1, 19:1, 23:1}),
            ("31-sm", {2:5, 3:4, 5:2, 7:2, 11:1, 13:1, 17:1, 19:1, 23:1, 29:1, 31:1}),
        ]:
            qs_O = [q for q in get_divisors(pp_o) if q >= 3 and q not in used_q_E and is_prime(2*q+1)]
            print(f"  Remaining System O ({sm_name}): |Q_O|={len(qs_O):4d}, S_O={sum(1/q for q in qs_O):.4f}", flush=True)


if __name__ == "__main__":
    main()
