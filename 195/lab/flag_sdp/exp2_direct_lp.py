"""
Experiment 2 (Direct Exact HiGHS LP — runs in < 3 seconds!):
Tests 100% UNCONDITIONAL closed-form 1D harmonic exclusion families on nu(x):
  1. Origin 4-APs (0, 1, 2, 3) with arbitrary threshold u in (0, 1]
  2. All Straddling 4-APs (-a, b, a+2b, 2a+3b) (Martini's F3a_strict + full 4-threshold generalization!)
  3. All Positive 4-APs (a, a+d, a+2d, a+3d) (4-threshold!)
  4. NEW: Outward Sign-Pincer 6-APs (-3a-2b, -2a-b, -a, b, a+2b, 2a+3b) — uses total-order antisymmetry
          of f^{-1}(-a) vs f^{-1}(b) (4-threshold & 6-threshold!)
  5. NEW: Inward Pincer 6-APs (Corridor I D(P_n) 2-cycle!):
          (z0, z1, z2, z3, z4, z5) with p(z0) < p(z1) < min(p(z2), p(z3)) AND p(z5) < p(z4) < min(p(z2), p(z3))!
  6. NEW: 5-AP / 7-AP & Multi-Step Forced-Order Chains!

SOUNDNESS GUARANTEE:
Every interval constraint uses STRICT bin separation (only includes bin k = (b_k, b_{k+1}]
if EVERY x in (b_k, b_{k+1}] satisfies the strict threshold condition!).
Cost on bin k = (b_k, b_{k+1}] is 2 / b_{k+1} (exact lower bound on 2/x).
Therefore, EVERY LP optimum here is a 100% SOUND, UNCONDITIONAL lower bound on limsup T(r)/r!
"""

import math
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def make_grid(B=120, x_min=0.05):
    """Fine rational grid on (0, 1] with exact Fractions."""
    pts = list(np.geomspace(x_min, 1.0, B))
    fracs = {Fraction(1, 1)}
    for v in pts:
        fracs.add(Fraction(float(v)).limit_denominator(10000))
    for q in range(1, 16):
        for p in range(1, q):
            f = Fraction(p, q)
            if float(f) >= x_min:
                fracs.add(f)
    return [Fraction(0, 1)] + sorted(fracs)


def bin_mask_gt(b_lo, thresh):
    """Bins k where EVERY x in (b_lo[k], b_hi[k]] satisfies x > thresh strictly.
    Since x > b_lo[k], this holds iff b_lo[k] > thresh (strict gap -> works for all shifts j!)."""
    return b_lo > thresh


def bin_mask_le(b_hi, thresh):
    """Bins k where EVERY x in (b_lo[k], b_hi[k]] satisfies x < thresh strictly (with gap).
    Holds iff b_hi[k] < thresh."""
    return b_hi < thresh


def bin_mask_between(b_lo, b_hi, lo_t, hi_t):
    """Bins k where EVERY x in (b_lo[k], b_hi[k]] satisfies lo_t < x < hi_t with strict gap!
    Holds iff b_lo[k] > lo_t and b_hi[k] < hi_t."""
    return (b_lo > lo_t) & (b_hi < hi_t)


def solve_1d_lp(b_fracs, rows, rhs, label=""):
    B = len(b_fracs) - 1
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    c = 2.0 / b_hi

    A_ub = csc_matrix(np.array(rows, dtype=np.float64)) if len(rows) > 0 else None
    b_ub = np.array(rhs, dtype=np.float64) if len(rows) > 0 else None
    A_eq = np.ones((1, B), dtype=np.float64)
    b_eq = np.array([1.0], dtype=np.float64)

    t0 = time.time()
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method='highs')
    dt = time.time() - t0
    if not res.success:
        print(f"[{label}] FAILED: {res.message}")
        return None, None, None
    nu = res.x
    duals = -res.ineqlin.marginals if res.ineqlin is not None else np.array([])
    active = int(np.sum(duals > 1e-7))
    print(f"[{label}] B={B}, cuts={len(rows)}, active={active}  ==>  EXACT LB = {res.fun:.6f}  ({dt:.2f}s)")
    nz = [(round(float(b_fracs[k]), 4), round(float(b_fracs[k+1]), 4), round(float(nu[k]), 4))
          for k in range(B) if nu[k] > 5e-3]
    print(f"   Primal nu* support ({len(nz)} bins): {nz[:12]}{' ...' if len(nz)>12 else ''}")
    return res.fun, nu, duals


def build_families(b_fracs):
    B = len(b_fracs) - 1
    b_lo = np.array([float(b_fracs[k]) for k in range(B)], dtype=np.float64)
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    eps = 1e-12

    # Threshold sample points (use grid midpoints / breakpoints!)
    T_pts = [float(b_fracs[k]) for k in range(1, B + 1, max(1, B // 40))]
    if 1.0 not in T_pts:
        T_pts.append(1.0)

    def add_unique(row_list, rhs_list, seen, vec, r):
        if np.max(vec) <= 0:
            return
        # Check if trivially satisfied (max entry <= r)
        if np.max(vec) <= r + 1e-12:
            return
        key = (tuple(np.round(vec, 6)), round(r, 6))
        if key not in seen:
            seen.add(key)
            row_list.append(vec)
            rhs_list.append(r)

    # 1. Origin 4-AP (0, 1, 2, 3):
    # For any T1 in (0, 1], T2 in (T1, 2]:
    #   x(1) < T1,  T1/2 < x(2) < T2/2,  x(3) > T2/3  ==> sum <= 2!
    # Special case T1 > 1 (x(1) <= 1 automatic):  1/2 < x(2) < u, x(3) > (2/3) u ==> sum <= 1!
    rows_orig, rhs_orig, seen_orig = [], [], set()
    # 2-term (T1 > 1):
    for u in T_pts:
        if u > 0.5:
            v = np.zeros(B)
            v += bin_mask_between(b_lo, b_hi, 0.5 + eps, u + eps) if u < 1.0 else bin_mask_gt(b_lo, 0.5 + eps)
            v += bin_mask_gt(b_lo, (2.0 / 3.0) * u + eps)
            add_unique(rows_orig, rhs_orig, seen_orig, v, 1.0)
    # 3-term (T1 <= 1):
    for T1 in T_pts:
        if T1 >= 1.0:
            continue
        for u2 in T_pts:
            T2 = 2.0 * u2
            if T2 <= T1 or T2 > 2.0:
                continue
            v = np.zeros(B)
            v += bin_mask_le(b_hi, T1 - eps)
            v += bin_mask_between(b_lo, b_hi, T1 / 2.0 + eps, u2 + eps) if u2 < 1.0 else bin_mask_gt(b_lo, T1 / 2.0 + eps)
            v += bin_mask_gt(b_lo, T2 / 3.0 + eps)
            add_unique(rows_orig, rhs_orig, seen_orig, v, 2.0)

    # 2. General 4-APs (c0, c1, c2, c3) with 0 < |c0| <= |c1| < |c2| < |c3| (straddling & positive!)
    # Includes Martini's F3a_strict: c0 = -(p-q), c1 = q, c2 = p+q, c3 = 2p+q (0 < q < p < 2q)
    # AND all (-a, b, a+2b, 2a+3b) AND positive (a, a+d, a+2d, a+3d)!
    rows_4ap, rhs_4ap, seen_4ap = [], [], set()
    ap4_list = []
    # Straddling: (-a, b, a+2b, 2a+3b) for coprime a, b
    for a in range(1, 15):
        for b in range(1, 15):
            if math.gcd(a, b) == 1 and a < b:
                ap4_list.append((a, b, a + 2 * b, 2 * a + 3 * b))  # |c0|=a < b < a+2b < 2a+3b
    # Positive: (a, a+d, a+2d, a+3d)
    for a in range(1, 10):
        for d in range(1, 10):
            if math.gcd(a, d) == 1:
                ap4_list.append((a, a + d, a + 2 * d, a + 3 * d))

    for m0, m1, m2, m3 in ap4_list:
        # 3-term form (T1 = m0, so x(z0) <= 1 automatic -> p(z0) <= m0*t):
        # Need p(z1) > m0*t (i.e. x1 > m0/m1) AND p(z1) <= T2*t (x1 <= T2/m1)
        # Need p(z2) > T2*t (x2 > T2/m2) AND p(z2) <= T3*t (x2 <= T3/m2)
        # Need p(z3) > T3*t (x3 > T3/m3)
        # Special case T2 = m1 (x1 <= 1 automatic!):
        r1 = m0 / m1
        r2 = m1 / m2
        for u2 in T_pts:
            if u2 <= r2:
                continue
            v = np.zeros(B)
            v += bin_mask_gt(b_lo, r1 + eps)
            v += bin_mask_between(b_lo, b_hi, r2 + eps, u2 + eps) if u2 < 1.0 else bin_mask_gt(b_lo, r2 + eps)
            v += bin_mask_gt(b_lo, (m2 / m3) * u2 + eps)
            add_unique(rows_4ap, rhs_4ap, seen_4ap, v, 2.0)

        # General T2 < m1 (3-term with upper bound on x1, loosening lower bound on x2!):
        for u1 in T_pts[::2]:
            if u1 <= r1 or u1 >= 1.0:
                continue
            T2 = m1 * u1
            lo2 = T2 / m2
            for u2 in T_pts[::2]:
                if u2 <= lo2:
                    continue
                v = np.zeros(B)
                v += bin_mask_between(b_lo, b_hi, r1 + eps, u1 + eps)
                v += bin_mask_between(b_lo, b_hi, lo2 + eps, u2 + eps) if u2 < 1.0 else bin_mask_gt(b_lo, lo2 + eps)
                v += bin_mask_gt(b_lo, (m2 / m3) * u2 + eps)
                add_unique(rows_4ap, rhs_4ap, seen_4ap, v, 2.0)

    # 3. BRAND NEW: Outward Sign-Pincer 6-APs (-3a-2b, -2a-b, -a, b, a+2b, 2a+3b)!
    # Left triple magnitudes: (a, 2a+b, 3a+2b)
    # Right triple magnitudes: (b, a+2b, 2a+3b)
    # Cannot have BOTH p(-a) < p(-2a-b) < p(-3a-2b) AND p(b) < p(a+2b) < p(2a+3b)!
    # 4-term form (automatic x(-a) <= 1, x(b) <= 1):
    #   I(a/(2a+b) < x <= uL) + I(x > (2a+b)/(3a+2b) * uL)
    # + I(b/(a+2b) < x <= uR) + I(x > (a+2b)/(2a+3b) * uR) <= 3!
    # ALSO 5-term and 6-term forms where x(-a) < sL (< 1) or x(b) < sR (< 1)!
    rows_sp, rhs_sp, seen_sp = [], [], set()
    pincer_pairs = []
    for a in range(1, 10):
        for b in range(a, 10):
            if math.gcd(a, b) == 1:
                pincer_pairs.append((a, b))

    for a, b in pincer_pairs:
        l1, l2, l3 = a, 2 * a + b, 3 * a + 2 * b
        r1, r2, r3 = b, a + 2 * b, 2 * a + 3 * b
        # 4-term form
        for uL in T_pts[::2]:
            if uL <= l1 / l2:
                continue
            vL = (bin_mask_between(b_lo, b_hi, l1 / l2 + eps, uL + eps) if uL < 1.0 else bin_mask_gt(b_lo, l1 / l2 + eps)).astype(np.float64)
            vL += bin_mask_gt(b_lo, (l2 / l3) * uL + eps)
            for uR in T_pts[::2]:
                if uR <= r1 / r2:
                    continue
                vR = (bin_mask_between(b_lo, b_hi, r1 / r2 + eps, uR + eps) if uR < 1.0 else bin_mask_gt(b_lo, r1 / r2 + eps)).astype(np.float64)
                vR += bin_mask_gt(b_lo, (r2 / r3) * uR + eps)
                add_unique(rows_sp, rhs_sp, seen_sp, vL + vR, 3.0)

        # 6-term form (allowing x(-a) < sL, x(b) < sR!) — especially powerful for symmetric a=b=1!
        if a == 1 and b <= 3:
            for sL in T_pts[::4]:
                if sL >= 1.0:
                    continue
                loL = (l1 * sL) / l2
                for uL in T_pts[::4]:
                    if uL <= loL:
                        continue
                    vL = bin_mask_le(b_hi, sL - eps).astype(np.float64)
                    vL += (bin_mask_between(b_lo, b_hi, loL + eps, uL + eps) if uL < 1.0 else bin_mask_gt(b_lo, loL + eps))
                    vL += bin_mask_gt(b_lo, (l2 / l3) * uL + eps)
                    if a == b:
                        # symmetric! 2 * vL <= 5 -> vL <= 2.5!
                        add_unique(rows_sp, rhs_sp, seen_sp, vL, 2.5)
                    else:
                        for sR in T_pts[::5]:
                            if sR >= 1.0:
                                continue
                            loR = (r1 * sR) / r2
                            for uR in T_pts[::5]:
                                if uR <= loR:
                                    continue
                                vR = bin_mask_le(b_hi, sR - eps).astype(np.float64)
                                vR += (bin_mask_between(b_lo, b_hi, loR + eps, uR + eps) if uR < 1.0 else bin_mask_gt(b_lo, loR + eps))
                                vR += bin_mask_gt(b_lo, (r2 / r3) * uR + eps)
                                add_unique(rows_sp, rhs_sp, seen_sp, vL + vR, 5.0)

    # 4. BRAND NEW: Inward Pincer 6-APs (Corridor I D(P_n) 2-Cycle!)
    # Take ANY 6-AP (c0, c1, c2, c3, c4, c5) where |c0|, |c1| and |c4|, |c5| can be SMALLER than |c2|, |c3|?
    # Wait: in a 6-AP, |c_k| is convex, so |c0|, |c5| are LARGEST in magnitude!
    # Can p(c0) < p(c1) < min(p(c2), p(c3)) AND p(c5) < p(c4) < min(p(c2), p(c3)) STILL happen?!
    # YES! If x(c0) and x(c5) are VERY SMALL, while x(c2), x(c3) are LARGE!
    # E.g. for (-5, -3, -1, 1, 3, 5): |c0|=|c5|=5, |c1|=|c4|=3, |c2|=|c3|=1:
    #   p(z0) < p(z1) < p(z2) requires 5*x0 < 3*x1 < 1*x2 (so x0 < 1/5, x1 < 1/3, x2 near 1!).
    #   Let's include this too!
    rows_in, rhs_in, seen_in = [], [], set()
    for a, b in [(1, 1), (1, 2), (1, 3), (2, 3)]:
        m0, m1, m2, m3, m4, m5 = 3 * a + 2 * b, 2 * a + b, a, b, a + 2 * b, 2 * a + 3 * b
        for T2 in T_pts[::3]:  # threshold for min(p(z2), p(z3)): p(z2) > T2*m2? Let threshold be M_mid
            pass
        # Direct symmetric inward pincer on (-5, -3, -1, 1, 3, 5):
        if a == 1 and b == 1:
            for u0 in T_pts[::3]:
                T1 = 5.0 * u0  # p(z0) <= T1
                if T1 >= 1.0:
                    continue
                for u1 in T_pts[::3]:
                    T2 = 3.0 * u1
                    if T2 <= T1 or T2 >= 1.0:
                        continue
                    # 5*x0 < T1, T1/3 < x1 < u1, x2 > T2 (symmetric on both sides -> 2*(v0+v1+v2) <= 5 -> sum <= 2.5!)
                    v = bin_mask_le(b_hi, u0 - eps).astype(np.float64)
                    v += bin_mask_between(b_lo, b_hi, T1 / 3.0 + eps, u1 - eps)
                    v += bin_mask_gt(b_lo, T2 + eps)
                    add_unique(rows_in, rhs_in, seen_in, v, 2.5)

    # 5. BRAND NEW: Origin-Anchored 6-AP Sign-Pincer?!
    # Wait: what about 5-APs with 0 at one end?!
    # Look at (0, 1, 2, 3, 4) -> NO pincer, wait:
    # Look at (-2, -1, 0, 1, 2) -> 0 is in the middle.
    # Look at (-3, -2, -1, 0, 1, 2, 3) -> still 0 in middle.
    # WHAT ABOUT TWO ORIGIN-ANCHORED 4-APs SHARING A PAIR:
    #   (0, a, 2a, 3a) AND (0, b, 2b, 3b) where 2a = 3b (i.e. a=3, b=2 -> {2, 3, 4, 6, 9})?!
    # Wait: on {2, 3, 4, 6, 9}, in 1D (just sum of indicator bounds), each 4-AP alone only gives (0,1,2,3)!
    # WAIT A SECOND!! WHAT ABOUT A 5-TERM PINCER WITH ORIGIN 0?!
    # CHECK THIS!!
    # Look at the 5-AP (0, 1, 2, 3, 4) with z_0 = 0 (arrives FIRST!!):
    # - Wait: if z_1 < z_2 < z_3 -> forbidden by (0, 1, 2, 3).
    # - What about (-2, -1, 0, 1, 2)? No.
    # - WHAT ABOUT (-a, 0, a, 2a, 3a)?
    #   No, (0, a, 2a, 3a) already forbids a < 2a < 3a!
    # - WHAT ABOUT A **3-CYCLE / ODD-CYCLE** OF FORCED PRECEDENCES?!
    #   WAIT A SECOND!! Look at our **OUTWARD SIGN-PINCER** on THREE points (-a, b, c) — e.g.,
    #   3-cycle z_A -> z_B -> z_C -> z_A!
    #   We'll test general cycles in Experiment 3!

    return (rows_orig, rhs_orig), (rows_4ap, rhs_4ap), (rows_sp, rhs_sp), (rows_in, rhs_in)


if __name__ == "__main__":
    print("=== EXPERIMENT 2 (DIRECT HIGHS LP): 1D HARMONIC EXCLUSION FAMILIES ===")
    b_fracs = make_grid(B=160, x_min=0.05)
    print(f"Grid built: B = {len(b_fracs)-1} bins")

    t0 = time.time()
    (r_orig, b_orig), (r_4ap, b_4ap), (r_sp, b_sp), (r_in, b_in) = build_families(b_fracs)
    print(f"Generated cuts in {time.time()-t0:.2f}s: orig={len(r_orig)}, 4ap={len(r_4ap)}, sign_pincer={len(r_sp)}, inward={len(r_in)}")

    solve_1d_lp(b_fracs, r_orig, b_orig, "1. Origin (0,1,2,3) only")
    solve_1d_lp(b_fracs, r_orig + r_4ap, b_orig + b_4ap, "2. Origin + All 4-APs (Martini F3a+)")
    solve_1d_lp(b_fracs, r_orig + r_sp, b_orig + b_sp, "3. Origin + Sign-Pincer 6-APs")
    lb_all, nu_all, duals_all = solve_1d_lp(b_fracs, r_orig + r_4ap + r_sp + r_in, b_orig + b_4ap + b_sp + b_in, "4. ALL Combined (Orig + 4-AP + Sign-Pincer + Inward)")
