r"""Balanced Sieve-Then-Funnel (r=3) with FULL C BLS on small M_A + fresh-prime-first lifts.
Also prints exact S_amp_EXACT_on_UA diagnostics for Pool E-1b and Conservation-Optimal Pool O (r=3, r=5).
"""
import math
import time
import numpy as np
from collections import Counter

from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import max_prime_factor, make_pool_O_pred, get_reduced_moduli, run_sparse_bls_weighted
from test_KE_and_order import solve_flat_custom
from funnel_solver import prune_sublattice_congs
from recursive_funnel import make_pool_E_extended


def make_pool_O_conservation():
    """Conservation-optimal Pool O (#116): 100% odd q + even q NOT in Pool E-1b (give_8=True)."""
    pred_E = make_pool_E_extended(give_8_to_E=True)
    def pred_O(q):
        if q <= 2:
            return False
        return not pred_E(q)
    return pred_O


def diag_exact_funnel_O():
    pred_O = make_pool_O_conservation()
    print("=== DIAGNOSTIC: Conservation-Optimal Pool O (complement of Pool E-1b give_8=True) ===", flush=True)
    # Test r=3 (q=3 kills 0 mod 3)
    pp_A3 = {2: 4, 5: 2, 7: 1, 11: 1}  # 30,800
    M_A3 = 30800
    eff_A3 = [(qe, oq) for qe, oq in get_reduced_moduli(1, pp_A3, {3}, pred_O) if qe % 3 != 0]
    U_A3, _ = solve_flat_custom(M_A3, [qe for qe, _ in eff_A3], n_workers=8, max_sweeps=250)
    used3 = {3} | {oq for _, oq in eff_A3}
    inv3 = pow(3, -1, M_A3)
    U_w3 = [((u - 1) * inv3) % M_A3 for u in U_A3]
    max_hit3 = {g: max(Counter(u % g for u in U_w3).values()) / len(U_w3) for g in get_divisors(pp_A3)}
    for lbl, pp_w in [
        ("P<=17", {2: 5, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1}),
        ("P<=31", {2: 5, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 23: 1, 31: 1}),
        ("P<=59", {2: 5, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 23: 1, 31: 1, 41: 1, 47: 1, 59: 1}),
    ]:
        eff_3 = [(qe, oq) for qe, oq in get_reduced_moduli(3, pp_w, used3, pred_O) if oq % 3 == 0]
        s_n = sum(1 / qe for qe, _ in eff_3)
        s_e = sum(max_hit3[math.gcd(qe, M_A3)] / (qe // math.gcd(qe, M_A3)) for qe, _ in eff_3)
        print(f"  Pool O r=3 ({lbl}): |U_A|={len(U_A3)}/{M_A3} (eps={len(U_A3)/M_A3:.4f}) | 3|m cnt={len(eff_3):5d} | S_amp_naive={s_n:.4f} | S_amp_EXACT={s_e:.4f} (per branch={s_e/2:.4f})", flush=True)

    # Test r=5 (q=5 kills 0 mod 5, leaving 4 classes!)
    pp_A5 = {2: 4, 3: 3, 7: 1, 11: 1}  # 33,264
    M_A5 = 33264
    eff_A5 = [(qe, oq) for qe, oq in get_reduced_moduli(1, pp_A5, {5}, pred_O) if qe % 5 != 0]
    U_A5, _ = solve_flat_custom(M_A5, [qe for qe, _ in eff_A5], n_workers=8, max_sweeps=250)
    used5 = {5} | {oq for _, oq in eff_A5}
    inv5 = pow(5, -1, M_A5)
    U_w5 = [((u - 1) * inv5) % M_A5 for u in U_A5]
    max_hit5 = {g: max(Counter(u % g for u in U_w5).values()) / len(U_w5) for g in get_divisors(pp_A5)}
    for lbl, pp_w in [
        ("P<=17", {2: 5, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1}),
        ("P<=31", {2: 5, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 23: 1, 31: 1}),
    ]:
        eff_5 = [(qe, oq) for qe, oq in get_reduced_moduli(5, pp_w, used5, pred_O) if oq % 5 == 0]
        s_n = sum(1 / qe for qe, _ in eff_5)
        s_e = sum(max_hit5[math.gcd(qe, M_A5)] / (qe // math.gcd(qe, M_A5)) for qe, _ in eff_5)
        print(f"  Pool O r=5 ({lbl}): |U_A|={len(U_A5)}/{M_A5} (eps={len(U_A5)/M_A5:.4f}) | 5|m cnt={len(eff_5):5d} | S_amp_naive={s_n:.4f} | S_amp_EXACT={s_e:.4f} (per branch={s_e/4:.4f})", flush=True)


def run_balanced_stf_E():
    print("\n=== BALANCED SIEVE-THEN-FUNNEL (r=3, FULL C BLS) ON POOL E-1b (give_8=True) ===", flush=True)
    pred_E = make_pool_E_extended(give_8_to_E=True)

    # Phase A: M_A = 2^4 * 5^2 * 7 * 13 = 36,400 (NO 3!)
    pp_A = {2: 4, 5: 2, 7: 1, 13: 1}
    M_A = 36400
    used_A = {2, 6}
    eff_A = [(qe, oq) for qe, oq in get_reduced_moduli(2, pp_A, used_A, pred_E) if qe % 3 != 0]
    U_A, ch_A = solve_flat_custom(M_A, [qe for qe, _ in eff_A], n_workers=16, max_sweeps=300)
    used_A |= {oq for _, oq in eff_A}
    print(f"[Phase A] M_A={M_A:,}, |Q_A|={len(eff_A)}, |U_A|={len(U_A):,} (eps={len(U_A)/M_A:.4f})", flush=True)

    # Collect ALL 3|m moduli up to P <= 61 and partition them 50/50 by greedy balancing of exact_on_UA!
    inv3 = pow(3, -1, M_A)
    U_w0 = sorted([((u - 1) * inv3) % M_A for u in U_A])
    max_hit = {g: max(Counter(u % g for u in U_w0).values()) / len(U_w0) for g in get_divisors(pp_A)}

    pp_full = {2: 5, 3: 3, 5: 2, 7: 2, 13: 1, 19: 1, 29: 1, 37: 1, 43: 1, 53: 1, 61: 1}
    all_3m = [(qe, oq) for qe, oq in get_reduced_moduli(6, pp_full, used_A, pred_E) if oq % 3 == 0]
    # Compute exact_on_UA weight for each modulus and sort descending
    scored = []
    for qe, oq in all_3m:
        g = math.gcd(qe, M_A)
        wt = max_hit[g] / (qe // g)
        scored.append((wt, qe, oq))
    scored.sort(key=lambda x: -x[0])

    # Greedy balanced 2-partition (giving slightly more to B or exact 50/50!)
    pool_B, pool_C = set(), set()
    sB, sC = 0.0, 0.0
    for wt, qe, oq in scored:
        if sB <= sC:
            pool_B.add(oq)
            sB += wt
        else:
            pool_C.add(oq)
            sC += wt
    print(f"[50/50 Split of 3|m up to P<=61] |B|={len(pool_B)} (S_exact={sB:.4f}), |C|={len(pool_C)} (S_exact={sC:.4f})", flush=True)
    print(f"  Smallest in B: {sorted(pool_B)[:10]}", flush=True)
    print(f"  Smallest in C: {sorted(pool_C)[:10]}", flush=True)

    def run_branch(rem3, allowed_set, label):
        U_cur = sorted([((u - rem3) * inv3) % M_A for u in U_A])
        M_w = M_A
        pp_w = dict(pp_A)
        used_loc = set(used_A)
        # Step 0: lift by *3 (so M_w = 109,200, |U_w| = 53,805 -> SUPER FAST FULL C BLS!!)
        lift_sched = [3, 3, 2, 7, 19, 29, 37, 43, 53, 61]
        for p in lift_sched:
            if not U_cur:
                break
            if len(U_cur) * p > 450_000:
                print(f"  [{label}] Stopping before *{p}: N={len(U_cur)*p:,}", flush=True)
                break
            U_lifted = [u + j * M_w for u in U_cur for j in range(p)]
            M_w *= p
            pp_w[p] = pp_w.get(p, 0) + 1
            new_eff = [(qe, oq) for qe, oq in get_reduced_moduli(6, pp_w, used_loc, pred_E) if oq in allowed_set]
            if not new_eff:
                U_cur = U_lifted
                continue
            bw = np.ones(len(U_lifted), dtype=np.uint32)
            U_cur, ch = run_sparse_bls_weighted(U_lifted, new_eff, bw, n_workers=16, max_sweeps=250, tag=f"{label}*{p}^{pp_w[p]}")
            used_loc |= {oq for _, _, oq in ch}
            dens = len(U_cur) / M_w
            print(f"    -> [{label}*{p}^{pp_w[p]}] |U|={len(U_cur):,}/{M_w:,} (dens={dens:.6f}, rel_UA={dens/(len(U_A)/M_A):.5f})", flush=True)
        return len(U_cur)

    uB = run_branch(1, pool_B, "Branch-B(1mod3)")
    uC = run_branch(2, pool_C, "Branch-C(2mod3)")
    print(f"\n[RESULT Balanced STF r=3] Branch B unc={uB:,}, Branch C unc={uC:,}", flush=True)


if __name__ == "__main__":
    diag_exact_funnel_O()
    run_balanced_stf_E()
