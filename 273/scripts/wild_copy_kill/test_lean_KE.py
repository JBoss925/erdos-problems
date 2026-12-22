"""WILD BREAKTHROUGH: Ultra-Lean Minimum-Cost K_E (100% Even q=2k, 4k+1 prime) Covering System!
Goal: Solve System E using ONLY even moduli q = 2k (4k+1 prime), minimizing sum(1/k)
(so cost to System O is ONLY 0.5 * sum(1/k) ~ 0.60 - 0.70!), and check exact remaining
S_O and BBMST eta_O of Q \\ Q_E_lean!"""
import json
import math
import os
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from test_zero_wt_lock import run_lock_bls
from exp_low_density_copy_kill import solve_sparse_mask


def pred_KE(k: int) -> bool:
    """k >= 2 such that q = 2*k has 2*q + 1 = 4*k + 1 prime!"""
    return k >= 2 and is_prime(4 * k + 1)


def solve_KE_lean(forbid_k: set[int] = frozenset(), label: str = "full K_E"):
    """Solve K_E avoiding `forbid_k`, then prune smallest-k-first to minimize sum(1/k)!"""
    # Base M0 = 2^4 * 3^3 * 5^2 * 7 * 11 = 831,600 (or *13? Check S first!)
    for bl, pp in [
        ("360,360", {2:3, 3:2, 5:1, 7:1, 11:1, 13:1}),
        ("831,600", {2:4, 3:3, 5:2, 7:1, 11:1}),
        ("982,800", {2:4, 3:3, 5:2, 7:1, 13:1}),
    ]:
        ks = [k for k in get_divisors(pp) if pred_KE(k) and k not in forbid_k]
        print(f"  [{label}] Base {bl}: |K_E|={len(ks):3d}, S_E={sum(1/k for k in ks):.4f}", flush=True)

    # Pick M0 = 982,800 (2^4*3^3*5^2*7*13)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}
    M = 982_800
    ks = sorted([k for k in get_divisors(pp) if pred_KE(k) and k not in forbid_k])
    mask = np.ones(M, dtype=np.uint8)
    unc, _, ch0, dt = run_lock_bls(M, ks, mask, n_workers=12, max_sweeps=80)
    print(f"  [{label}] Stage 0 (M={M:,}, |K|={len(ks)}, S={sum(1/k for k in ks):.4f}): unc={unc:,} [{dt:.2f}s]", flush=True)

    cov = np.zeros(M, dtype=np.uint8)
    all_congs = []
    used_k = set()
    for k, r in zip(ks, ch0):
        cov[int(r)::int(k)] += 1
        all_congs.append((int(k), int(r)))
        used_k.add(int(k))
    U = np.nonzero(cov == 0)[0].astype(np.int64)

    # Sparse lifts with tiny factors!
    for p in [2, 3, 7, 11, 2, 3, 5, 17, 19, 23, 29]:
        if len(U) == 0:
            break
        if len(U) * p > 800_000:
            continue
        M_new = M * p
        pp_new = dict(pp)
        pp_new[p] = pp_new.get(p, 0) + 1
        new_ks = sorted([k for k in get_divisors(pp_new) if k not in used_k and k not in forbid_k and pred_KE(k)])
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
        print(f"    [Lift *{p}^{pp[p]}] M={M:,} | new_K={len(new_ks):3d} | unc={len(U):,} [{dt:.2f}s]", flush=True)

    if len(U) == 0:
        S_raw = sum(1.0 / k for k, _ in all_congs)
        print(f"  *** [{label}] SOLVED!! raw_congs={len(all_congs)}, S_E_raw={S_raw:.4f}, cost_to_O={0.5*S_raw:.4f} ***", flush=True)
        # Prune SMALLEST-k-FIRST using adaptive CoverTree-style recursive check!
        return all_congs, M, pp
    return None, M, pp


def prune_congs_smallest_first(congs: list[tuple[int, int]]):
    """Exact redundancy pruning via recursive splitting (works for ANY huge M!)
    testing removal of SMALLEST moduli FIRST to minimize sum(1/k)!"""
    def is_covered(active_congs, M_cur=1, rem_cur=0):
        # Check if any cong covers (M_cur, rem_cur) completely
        # Filter to congs compatible with (M_cur, rem_cur)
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
        # Pick prime p dividing (k // gcd(k, M_cur)) of smallest reduced modulus
        best_p = None
        best_score = (10**18, 10**18)
        for k, r in compat:
            red = k // math.gcd(k, M_cur)
            # smallest prime factor of red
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

    # Verify full cover first!
    assert is_covered(congs), "Input is not a valid cover!"
    # Sort smallest-k-first so we greedily try removing the MOST EXPENSIVE moduli first!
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
    # Test 1: Full K_E (minimizing sum 1/k via smallest-first pruning!)
    # Test 2: K_E WITHOUT {4} (so System O keeps q=8!)
    # Test 3: K_E WITHOUT {3} (so System O keeps q=6!)
    # Test 4: K_E WITHOUT {4, 7} (so System O keeps q=8, 14!)
    for label, forbid in [
        ("full K_E", set()),
        ("K_E \\ {4} (O keeps q=8)", {4}),
        ("K_E \\ {3} (O keeps q=6)", {3}),
        ("K_E \\ {4, 7}", {4, 7}),
    ]:
        print(f"\n================ {label} ================", flush=True)
        congs, M, pp = solve_KE_lean(forbid, label)
        if congs is not None:
            t0 = time.time()
            pruned = prune_congs_smallest_first(congs)
            dt = time.time() - t0
            S_pr = sum(1.0 / k for k, _ in pruned)
            used_q_E = {2} | {2 * k for k, _ in pruned}
            print(f"  PRUNED smallest-first ({dt:.2f}s): {len(congs)} -> {len(pruned)} congs | S_E={S_pr:.4f} | cost_to_O={0.5*S_pr:.4f}", flush=True)
            print(f"  Smallest 15 k used: {[k for k,_ in pruned[:15]]}", flush=True)
            # Check remaining S_O on 17-smooth, 23-smooth, 31-smooth!
            for sm_name, pp_o in [
                ("17-sm", {2:6, 3:4, 5:2, 7:2, 11:1, 13:1, 17:1}),
                ("23-sm", {2:6, 3:4, 5:2, 7:2, 11:1, 13:1, 17:1, 19:1, 23:1}),
                ("31-sm", {2:5, 3:4, 5:2, 7:2, 11:1, 13:1, 17:1, 19:1, 23:1, 29:1, 31:1}),
            ]:
                qs_O = [q for q in get_divisors(pp_o) if q >= 3 and q not in used_q_E and is_prime(2*q+1)]
                print(f"    Remaining System O ({sm_name}): |Q_O|={len(qs_O):4d}, S_O={sum(1/q for q in qs_O):.4f}", flush=True)


if __name__ == "__main__":
    main()
