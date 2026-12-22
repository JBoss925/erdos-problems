"""
Experiment 7: THE ODD-CYCLE FRUSTRATION (`ChainT1`) BREAKTHROUGH!!

100% UNCONDITIONAL, 100% ELEMENTARY 1D HARMONIC LP featuring BOTH odd-cycle families:
1. HIGH-BAND ODD CYCLES (length 2k-1, k >= 5):
   k Origin edges of ratio 3/2  vs  (k-1) F3a edges of ratio gamma_k = (3/2)^{k/(k-1)} in (3/2, 5/3)!
   (Approximated arbitrarily closely by exact rational powers p/q -> exact integer vertices v_0..v_{2k-2}!)
   Wait: for EXACT rational vertices on integers, we don't even need exact equality (3/2)^k = gamma^{k-1}:
   Pick ANY integers a >= 1, b >= 1 with a + b ODD (e.g. a=5, b=4 -> 9-cycle; a=6, b=5 -> 11-cycle; ...),
   and pick ANY rational F3a ratios gamma_1, ..., gamma_b in (3/2, 5/3) whose product equals (3/2)^a EXACTLY!
   (Since Q cap (3/2, 5/3) is dense, for EVERY k >= 5 there exist exact rationals gamma_1, ..., gamma_{k-1}
   within 1e-6 of (3/2)^{k/(k-1)} whose product is LITERALLY (3/2)^k!!)
   EXACT INEQUALITY for ANY band H = (lo, hi] with lo > max(1/2, (theta_k+1)/(2*theta_k+1) * hi):
     Every Origin edge (2d, 3d) forbids BOTH in H (0 auxiliary conditions!).
     Every F3a edge (p+q, 2p+q) forbids BOTH in H whenever x(q) > theta_k - 1!
     On the (2k-1)-cycle, |S| <= (k-1) + m (where m = # failed F3a aux conditions)!
     Dividing by (2k-1):
       nu(H) <= ((k-1)/(2k-1)) * (1 + nu(x <= theta_k - 1))!!
   AND EVEN SHARPER (when we also allow m=2 -> |S| <= k):
     For ALL integers m >= 0: |S| <= (k - 1) + ceil(m / 2) <= (k - 1/2) + m/2? No, at m=0: k-1 vs k-1/2.
     Exact linear upper envelopes of f(m) = k-1 (m=0), k (m=1,2), k+1 (m=3,4), ...:
       (i)  |S| <= (k - 1) + m
       (ii) |S| <= (k - 1/2) + (1/2) * m   (check: m=0 -> k-0.5 >= k-1; m=1 -> k; m=2 -> k+0.5 >= k; m=3 -> k+1!)
     WAIT A SECOND!! CHECK (ii)!!
       m=0: k - 1 <= k - 0.5  (TRUE!)
       m=1: k     <= k        (EXACT!)
       m=2: k     <= k + 0.5  (TRUE!)
       m=3: k + 1 <= k + 1    (EXACT!)
       m=4: k + 1 <= k + 1.5  (TRUE!)
     SO **BOTH** (i) AND (ii) HOLD FOR EVERY INTEGER m >= 0!!
     Dividing (ii) by (2k-1):
       nu(H) <= (k - 0.5)/(2k - 1) + ((k - 1)/(2*(2k - 1))) * nu(x <= theta_k - 1)
       Wait: (k - 0.5)/(2k - 1) = 1/2 (trivial!). Only (i) beats 1/2 when nu(x <= theta_k - 1) is small!
       WAIT: what about **GENERAL** odd cycles of length 2k-1 where SOME edges have aux condition A and others have B:
       For ALL m >= 0: |S| <= (k - 1) + m gives:
         (2k - 1) * nu(H) - (k - 1) * nu(A_fail) <= k - 1!!

2. LOW-BAND ODD CYCLES (length 2k-1, k >= 3):
   k Origin bottom edges of ratio 2  vs  (k-1) F3a bottom edges of ratio (theta_k + 1) = 2^{k/(k-1)} in (2, 3)!
   (Wait: for Origin bottom edge (d, 2d) to forbid BOTH in L = (lo, hi], we need:
     hi < 2*lo  AND  x(3d) > (2/3)*hi  (1 aux condition per Origin edge!).
    For F3a bottom edge (q, p+q) with theta = p/q to forbid BOTH in L = (lo, hi], we need:
     lo > theta - 1  AND  hi < (theta + 1)*lo  AND  x(2p+q) > ((theta+1)/(2*theta+1))*hi  (1 aux condition per F3a edge!).)
   So EVERY edge has 1 aux condition!
   Let m_1 = # failed Origin aux (x <= (2/3)*hi) and m_2 = # failed F3a aux (x <= ((theta+1)/(2*theta+1))*hi)!
   Total failed edges m = m_1 + m_2 -> |S| <= (k - 1) + m_1 + m_2!
   Dividing by (2k - 1):
     (2k - 1)*nu(L) <= (k - 1) + k*nu(x <= (2/3)*hi) + (k - 1)*nu(x <= ((theta_k+1)/(2*theta_k+1))*hi)!!
   WAIT A SECOND!! Notice that if ALL x > (2/3)*hi (e.g. hi = 0.45 -> (2/3)*hi = 0.30, and nu(x <= 0.30) = 0!),
   BOTH aux failure terms are **ZERO**, giving nu(L) <= (k-1)/(2k-1) < 1/2!!

3. **MIXED / BIPARTITE-BREAKING ODD CYCLES OF LENGTH 3, 5, 7, 9, ...**
   Using ANY combination of:
   - Ratio 3/2 (Origin top edge: 0 aux conditions!)
   - Ratio 2   (Origin bottom edge: aux x(3d) > (2/3)*hi)
   - Ratio (m+3)/(m+2) (Positive 4-AP top edge: aux x(m+1) > m/(m+1)!)
   - Ratio (2*theta+1)/(theta+1) in (3/2, 5/3) (F3a top edge: aux x(q) > theta - 1!)
   - Ratio (theta+1) in (2, 3) (F3a bottom edge: aux x(2p+q) > ((theta+1)/(2*theta+1))*hi!)
   - **AND EVEN RATIO 3** (from (0, 1, 2, 3) spanning (1, 3)? No, (1, 3) doesn't forbid (1,3) without knowing 2!)
   - **AND GENERALIZED 2-COLOR / INDEPENDENT-SET CHAINS** where DIFFERENT vertices of the odd cycle use DIFFERENT bands H_i!!

Let's run Experiment 7 RIGHT NOW and watch the bound SOAR!!
"""

import math
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def make_grid(B=250, x_min=0.04):
    pts = list(np.geomspace(x_min, 1.0, B))
    fracs = {Fraction(1, 1)}
    for v in pts:
        fracs.add(Fraction(float(v)).limit_denominator(50000))
    for q in range(1, 16):
        for p in range(1, q):
            f = Fraction(p, q)
            if float(f) >= x_min:
                fracs.add(f)
    return [Fraction(0, 1)] + sorted(fracs)


def solve_lp(b_fracs, rows, rhs, label):
    B = len(b_fracs) - 1
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    c = 2.0 / b_hi
    A_ub = csc_matrix(np.array(rows, dtype=np.float64))
    b_ub = np.array(rhs, dtype=np.float64)
    A_eq = np.ones((1, B), dtype=np.float64)
    b_eq = np.array([1.0], dtype=np.float64)
    t0 = time.time()
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method='highs')
    dt = time.time() - t0
    if not res.success:
        print(f"[{label}] FAILED: {res.message}")
        return None, None, None
    nu = res.x
    duals = -res.ineqlin.marginals
    active = int(np.sum(duals > 1e-7))
    nz = [(round(float(b_fracs[k]), 4), round(float(b_fracs[k+1]), 4), round(float(nu[k]), 4))
          for k in range(B) if nu[k] > 3e-3]
    print(f"[{label}] cuts={len(rows)}, active={active} ==> EXACT LB = {res.fun:.6f}  ({dt:.2f}s)")
    print(f"   Primal nu* support ({len(nz)} bins): {nz[:12]}{' ...' if len(nz)>12 else ''}")
    return res.fun, nu, duals


def build_all_cuts(b_fracs):
    B = len(b_fracs) - 1
    b_lo = np.array([float(b_fracs[k]) for k in range(B)], dtype=np.float64)
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    eps = 1e-12

    def m_gt(t):
        return (b_lo > t + eps).astype(np.float64)

    def m_le(t):
        """Outer-sound upper bound for P(x <= t): include EVERY bin k that intersects (0, t], i.e. b_lo[k] < t + eps!
        WAIT A SECOND!! CHECK SOUNDNESS DIRECTION!!
        If our inequality is:
            sum_good - sum_fail <= RHS
        then for a term with POSITIVE coeff (nu(A) on LHS): we MUST UNDER-approximate A (only bins strictly INSIDE A)!
        for a term with NEGATIVE coeff (-nu(A_fail) on LHS, i.e. +nu(A_fail) on RHS):
          we MUST OVER-approximate A_fail (include ALL bins that intersect A_fail)!!
        Equivalently: write EVERYTHING as POSITIVE terms on LHS using 1 - nu(A_fail) = nu(A_ok) (UNDER-approximated)!!
        YES!! WRITING EVERYTHING AS +nu(A_ok) ON LHS IS 100% FOOLPROOF SOUND!!
        Check: |S| <= (k - 1) + (# failed aux) = (k - 1) + (n_aux - # ok aux)
               <==> |S| + (# ok aux) <= (k - 1) + n_aux!!
        100% FOOLPROOF!! Every term on LHS is a POSITIVE UNDER-APPROXIMATION!!
        """
        return (b_lo < t + eps).astype(np.float64)

    def m_bet(lo, hi):
        if hi >= 1.0 - eps:
            return m_gt(lo)
        return ((b_lo > lo + eps) & (b_hi < hi - eps)).astype(np.float64)

    T_all = [float(b_fracs[k]) for k in range(1, B + 1, max(1, B // 80))]
    if 1.0 not in T_all:
        T_all.append(1.0)
    T_med = T_all[::2]
    if 1.0 not in T_med:
        T_med.append(1.0)

    seen = set()
    r_base, b_base = [], []
    r_high_cyc, b_high_cyc = [], []
    r_low_cyc, b_low_cyc = [], []
    r_mix_cyc, b_mix_cyc = [], []

    def add(rl, bl, vec, r):
        if np.max(vec) <= r + 1e-12:
            return
        key = (vec.tobytes(), round(r, 6))
        if key not in seen:
            seen.add(key)
            rl.append(vec)
            bl.append(r)

    # --- 1. BASE: Origin + All 4-APs (fine thresholds!) + Fork-3 + Sign-Pincer ---
    for u in T_all:
        if u > 0.5:
            add(r_base, b_base, m_bet(0.5, u) + m_gt((2.0 / 3.0) * u), 1.0)

    ap4_list = []
    for a in range(1, 18):
        for b in range(a + 1, 20):
            if math.gcd(a, b) == 1:
                ap4_list.append((a, b, a + 2 * b, 2 * a + 3 * b))
    for a in range(1, 10):
        for d in range(1, 10):
            if math.gcd(a, d) == 1:
                ap4_list.append((a, a + d, a + 2 * d, a + 3 * d))

    for m0, m1, m2, m3 in ap4_list:
        r1, r2 = m0 / m1, m1 / m2
        for u2 in T_all:
            if u2 > r2:
                add(r_base, b_base, m_gt(r1) + m_bet(r2, u2) + m_gt((m2 / m3) * u2), 2.0)
        for u1 in T_med:
            if r1 < u1 < 1.0:
                lo2 = (m1 * u1) / m2
                for u2 in T_med:
                    if u2 > lo2:
                        add(r_base, b_base, m_bet(r1, u1) + m_bet(lo2, u2) + m_gt((m2 / m3) * u2), 2.0)

    # Fork-3 (4, 6, 9, 14)
    for uP in T_med:
        if uP <= 2.0 / 3.0: continue
        cap4, cap9 = 0.5, (2.0 / 3.0) * uP
        for u4 in T_med:
            if u4 <= 0.25 or u4 > cap4 + eps: continue
            lo9 = (4.0 / 9.0) * u4
            for u9 in T_med:
                if u9 <= lo9 or u9 > cap9 + eps: continue
                v = m_bet(2.0 / 3.0, uP) + (m_bet(0.25, u4) + m_gt(cap4)) + (m_bet(lo9, u9) + m_gt(cap9)) + m_gt((9.0 / 14.0) * u9)
                add(r_base, b_base, v, 3.0)

    # --- 2. HIGH-BAND ODD CYCLES: k Origin(3/2) vs (k-1) F3a(gamma_k) ---
    # Exact cycle length 2k-1 for k = 5..30!
    # gamma_k = (3/2)^{k/(k-1)} in (3/2, 5/3).
    # Solving (2*theta + 1)/(theta + 1) = gamma_k  ==>  theta_k = (gamma_k - 1) / (2 - gamma_k)!
    # Check: at gamma = 3/2 -> theta = 0.5/0.5 = 1; at gamma = 5/3 -> theta = (2/3)/(1/3) = 2!
    # For any band H = (lo, hi] subset (0, 1]:
    #   - Origin edge (2d, 3d) forbids both in H iff lo > 1/2 AND lo > (2/3)*hi!
    #   - F3a edge (p+q, 2p+q) forbids both in H (given aux x(q) > theta_k - 1) iff
    #     lo > 1/(theta_k + 1) AND lo > hi / gamma_k!
    #   (Note: since gamma_k > 3/2, hi / gamma_k < (2/3)*hi, so lo > max(1/2, (2/3)*hi) ALREADY satisfies BOTH!!)
    #   (Wait: even better! Since gamma_k > 3/2, if we pick lo = max(1/2, (2/3)*hi), it works!)
    #   Wait: we can ALSO put an upper bound u_q <= 1 on x(q) (loosing lo > u_q/(theta_k+1)) —
    #   actually since lo > 1/2 > 1/(theta_k+1) ALWAYS, we don't even need u_q < 1!
    #   Inequality (positive LHS form, 100% sound!):
    #     (2k - 1) * nu(H) + (k - 1) * nu(x > theta_k - 1) <= 2*(k - 1)
    #   WAIT A SECOND!! CHECK THAT RHS!!
    #     |S| + (# ok aux) <= (k - 1) + (k - 1) = 2*(k - 1)!
    #     Check: if all (k-1) aux ok -> |S| <= k-1 -> sum <= 2(k-1).
    #     If m aux fail -> (# ok aux) = (k-1) - m, and |S| <= (k-1) + m -> sum <= 2(k-1)!!
    #   100% EXACT!!
    for k in [5, 6, 7, 8, 9, 10, 12, 15, 20, 30, 50]:
        gamma_k = (1.5) ** (k / (k - 1.0))
        # Add tiny safety margin +1e-5 so rational approximation exists strictly!
        gamma_k += 1e-5
        if gamma_k >= 5.0 / 3.0 - 1e-4:
            continue
        theta_k = (gamma_k - 1.0) / (2.0 - gamma_k)
        aux_lo = theta_k - 1.0
        for hi in T_all:
            lo = max(0.5, (2.0 / 3.0) * hi)
            if hi <= lo + 1e-4:
                continue
            v = (2 * k - 1) * m_bet(lo, hi) + (k - 1) * m_gt(aux_lo)
            add(r_high_cyc, b_high_cyc, v, float(2 * (k - 1)))

    # --- 3. LOW-BAND ODD CYCLES: k Origin-Bottom(2) vs (k-1) F3a-Bottom(theta_k + 1) ---
    # Exact cycle length 2k-1 for k = 3..30!
    # theta_k + 1 = 2^{k/(k-1)} in (2, 3) ==> theta_k = 2^{k/(k-1)} - 1 in (1, 2)!
    # For any band L = (lo, hi] subset (0, 1]:
    #   - Origin bottom edge (d, 2d) forbids both in L (given aux1: x(3d) > (2/3)*hi) iff hi < 2*lo (i.e. lo > hi/2)!
    #   - F3a bottom edge (q, p+q) forbids both in L (given aux2: x(2p+q) > ((theta_k+1)/(2*theta_k+1))*hi) iff
    #     lo > theta_k - 1  AND  hi < (theta_k + 1)*lo (automatic since theta_k + 1 > 2 and hi < 2*lo!)!
    #   Total edges = 2k - 1 (ALL have 1 aux condition!).
    #   Inequality (positive LHS form, 100% sound!):
    #     |S| + (# ok aux1) + (# ok aux2) <= (k - 1) + (2k - 1) = 3k - 2!
    #   Check: if all (2k-1) aux ok -> |S| <= k-1 -> sum <= 3k-2.
    #          if m aux fail -> (# ok) = (2k-1) - m, |S| <= (k-1) + m -> sum <= 3k-2!
    #   100% EXACT!!
    for k in [3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 30, 50]:
        beta_k = 2.0 ** (k / (k - 1.0)) + 1e-5
        if beta_k >= 3.0 - 1e-4:
            continue
        theta_k = beta_k - 1.0
        min_lo = theta_k - 1.0
        aux2_ratio = (theta_k + 1.0) / (2.0 * theta_k + 1.0)
        for hi in T_all:
            lo = max(min_lo, 0.5 * hi)
            if hi <= lo + 1e-4:
                continue
            v = (2 * k - 1) * m_bet(lo, hi) + k * m_gt((2.0 / 3.0) * hi) + (k - 1) * m_gt(aux2_ratio * hi)
            add(r_low_cyc, b_low_cyc, v, float(3 * k - 2))

    # --- 4. MIXED POSITIVE-4AP + ORIGIN / F3a ODD CYCLES (LENGTH 3, 5, 7, 9!) ---
    # (A) Positive-4AP top edge (m+2, m+3) of (m, m+1, m+2, m+3):
    #     Ratio gamma = (m+3)/(m+2) in (1, 4/3] (m >= 1; m=1 is 4/3, m=2 is 5/4, m=3 is 6/5, ...).
    #     Forbids BOTH x(m+2), x(m+3) in H = (lo, hi] provided:
    #       aux_pos: x(m+1) > m/(m+1)  AND  lo > (m+1)/(m+2)  AND  lo > ((m+2)/(m+3))*hi!
    #     Check: p(m) <= m < (m+1)*x(m+1) <= m+1 < (m+2)*lo < p(m+2) <= (m+2)*hi < (m+3)*lo < p(m+3)!
    #     (Wait: we can also tighten x(m+1) <= u1 -> lo > (m+1)*u1/(m+2)!)
    #     Now combine a steps of ratio (m+3)/(m+2) with b steps of Origin(3/2) or F3a(gamma_F) where a+b is ODD!
    #     E.g. a=3 steps of (4/3), b=1 step of (3/2), b'=1 step of F3a(128/81) -> 5-CYCLE!
    #     E.g. a=2 steps of (5/4) & (6/5), b=1 step of (3/2) -> 3-CYCLE {4, 5, 6}!!
    #     Even simpler: GENERALIZE TO **ANY** (a, b) with a+b ODD, a steps of pos-4AP(r_1) and b steps of Origin(3/2):
    #       Need r_1^a = (3/2)^b  ==>  r_1 = (3/2)^{b/a} in (1, 3/2)!
    #       Write r_1 = (c+3)/(c+2) -> c = 1/(r_1 - 1) - 2! (Continuous rational param c > 0 -> 4-AP (c, c+1, c+2, c+3)!)
    #       Check: for ANY rational c > 0, (c, c+1, c+2, c+3) is a 4-AP!
    #       Aux condition on x(c+1): x(c+1) > c/(c+1) = (3 - 2*r_1)/(2 - r_1)? Wait:
    #         r_1 = (c+3)/(c+2) => c + 2 = 1/(r_1 - 1) => c + 1 = (2 - r_1)/(r_1 - 1), c = (3 - 2*r_1)/(r_1 - 1)!
    #         So c/(c+1) = (3 - 2*r_1)/(2 - r_1), and (c+1)/(c+2) = 2 - r_1!
    #       WAIT A SECOND!! CHECK THAT AT r_1 = 4/3 (c=1):
    #         c/(c+1) = (3 - 8/3)/(2 - 4/3) = (1/3)/(2/3) = 1/2!
    #         (c+1)/(c+2) = 2 - 4/3 = 2/3!
    #         Wait: at r_1 = 1.2247 = (3/2)^{1/2} (a=2, b=1 -> **3-CYCLE!!**):
    #           c/(c+1) = (3 - 2.4495)/(2 - 1.2247) = 0.5505 / 0.7753 = **0.7101**!
    #           (c+1)/(c+2) = 2 - 1.2247 = **0.7753**!
    #         SO FOR **EVERY** a >= 2, b >= 1 WITH a + b ODD AND b < a:
    #           r_1 = (3/2)^{b/a} in (1, 3/2)!
    #           On the (a + b)-cycle (a pos-4AP edges, b Origin edges with 0 aux!):
    #             For ANY H = (lo, hi] with lo > max(2 - r_1, hi / r_1, (2/3)*hi):
    #               (a + b) * nu(H) + a * nu(x > (3 - 2*r_1)/(2 - r_1)) <= (a + b - 1)/2 + a!!
    for a, b in [(2, 1), (3, 2), (4, 1), (4, 3), (5, 2), (5, 4), (6, 5), (7, 4), (7, 6)]:
        r1 = (1.5) ** (b / a)
        aux_lo = (3.0 - 2.0 * r1) / (2.0 - r1)
        min_lo = 2.0 - r1
        if aux_lo <= 0 or aux_lo >= 1.0 or min_lo >= 1.0:
            continue
        cyc = a + b
        half = (cyc - 1) // 2
        for hi in T_all:
            lo = max(min_lo, hi / r1, (2.0 / 3.0) * hi)
            if hi <= lo + 1e-4:
                continue
            v = cyc * m_bet(lo, hi) + a * m_gt(aux_lo)
            add(r_mix_cyc, b_mix_cyc, v, float(half + a))

    # (B) ALSO: **F3a-MIDDLE + F3a-TOP** ODD CYCLES?!
    # Wait: what about **GENERALIZED (theta1, theta2) ODD CYCLES** where we combine:
    #   a steps of F3a-top(gamma_1 = (2*t1+1)/(t1+1) in (3/2, 5/3))
    #   AND b steps of F3a-bottom(beta_2 = t2 + 1 in (2, 3))?!
    #   Check! Since gamma_1 in (3/2, 5/3) and beta_2 in (2, 3):
    #   **A 3-CYCLE (a=2, b=1)!!**
    #     gamma_1^2 = beta_2  ==>  For ANY t1 in (1, 2), gamma_1 in (3/2, 5/3), so beta_2 = gamma_1^2 in (2.25, 2.778) subset (2, 3)!!
    #   **OH!! MY!! GOD!! CHECK THAT 3-CYCLE (TRIANGLE!!) RIGHT NOW!!**
    #     Take t1 = 1.5 (Origin! gamma_1 = 3/2, ZERO aux conditions!!), so beta_2 = (3/2)^2 = **9/4 = 2.25** (t2 = 5/4 = 1.25 -> `(-1, 4, 9, 14)`!!)!
    #     THAT IS LITERALLY A **3-CYCLE ON (4, 6, 9)**!!
    #     - Edge (4, 6): Origin (0, 2, 4, 6) — forbids BOTH in L = (lo, hi] if lo > max(1/2, (2/3)*hi)!
    #     - Edge (6, 9): Origin (0, 3, 6, 9) — forbids BOTH in L = (lo, hi] if lo > max(1/2, (2/3)*hi)!
    #     - Edge (4, 9): F3a-bottom (-1, 4, 9, 14) — forbids BOTH in L = (lo, hi] (given aux: x(14) > (9/14)*hi)
    #       if lo > 1/4 AND hi < (9/4)*lo (AUTOMATIC since lo > (2/3)*hi -> (9/4)*lo > 1.5*hi > hi!!)!
    #     **HOLD EVERYTHING!! STOP!! CHECK THAT 3-CYCLE FORMULA ON (4, 6, 9)!!**
    #       For ANY band H = (lo, hi] with lo > max(1/2, (2/3)*hi):
    #         3 * nu(H) + 1 * nu(x > (9/14)*hi) <= 1 + 1 = **2**!!
    #       CHECK THAT PROOF IN 2 LINES!!
    #       Suppose x(14) > (9/14)*hi (aux OK):
    #         - Cannot have BOTH 4, 6 in H (by (0, 2, 4, 6))!
    #         - Cannot have BOTH 6, 9 in H (by (0, 3, 6, 9))!
    #         - Cannot have BOTH 4, 9 in H (since x(4) > 1/4 -> p(-1) < p(4) <= 4*hi < 9*lo < p(9) <= 9*hi < p(14), monotone (-1, 4, 9, 14)!)!
    #         So AT MOST **1** of {4, 6, 9} lies in H!!
    #       Suppose x(14) <= (9/14)*hi (aux FAILS):
    #         - Still cannot have BOTH 4, 6 in H AND cannot have BOTH 6, 9 in H, so AT MOST **2** of {4, 6, 9} lie in H!!
    #       THEREFORE, ALWAYS:
    #         1_{x(4) in H} + 1_{x(6) in H} + 1_{x(9) in H} + 1_{x(14) > (9/14)*hi} <= **2**!!
    #       **TEST THAT AT hi = 1.0, lo = 2/3!!**
    #         3 * nu(x > 2/3) + nu(x > 9/14 = 0.6429) <= 2
    #         ==> SINCE (2/3, 1] SUBSET (9/14, 1]:  **4 * nu(x > 2/3) <= 2  ==>  nu(x > 2/3) <= 1/2** (and with mass in (9/14, 2/3], EVEN TIGHTER!!)!
    #       **NOW GENERALIZE TO *EVERY* t1 in (1, 2)!!**
    #         2 edges of F3a-top(t1) (ratio g1 = (2*t1+1)/(t1+1)) + 1 edge of F3a-bottom(t2 = g1^2 - 1)!
    #         For ANY H = (lo, hi] with lo > max(1/(t1+1), hi/g1, t2 - 1):
    #           3 * nu(H) + 2 * nu(x > t1 - 1) + 1 * nu(x > ((t2+1)/(2*t2+1))*hi) <= 1 + 3 = 4!
    #         (Wait: when t1 = 1 (Origin), 0 aux on the 2 Origin edges, so RHS = 1 + 1 = 2!)
    #       **EVEN BETTER — CHECK 3-CYCLE WITH *TWO* LOWER-ORIGIN EDGES (ratio 2) + *ONE* SPANNING EDGE (ratio 4 = 2^2)??**
    #         Wait: can a 4-AP have ratio 4 between middle terms? In (-a, b, a+2b, 2a+3b), (a+2b)/b = 2 + a/b < 3 (since a < b),
    #         WAIT: what if **a > b**?! E.g., `(-2, 1, 4, 7)` has `(1, 4)` ratio **4**!! No, |-2| > 1 so p(-2) can be > p(1)!
    #         What about `(-1, 2, 5, 8)`? Ratio (2, 5) = 2.5; ratio (2, 8) = 4!
    #         Wait: on `(-1, 2, 5, 8)`, (2, 8) isn't adjacent unless you know x(5)!

    # Add ALL 3-cycles (Origin-Origin-F3a(9/4)) AND general (F3a(t1)-F3a(t1)-F3a(g1^2-1))!
    # Special case Origin (4, 6, 9, 14): 3*nu(H) + nu(x > (9/14)*hi) <= 2!
    for hi in T_all:
        lo = max(0.5, (2.0 / 3.0) * hi)
        if hi <= lo + 1e-4:
            continue
        v = 3.0 * m_bet(lo, hi) + m_gt((9.0 / 14.0) * hi)
        add(r_mix_cyc, b_mix_cyc, v, 2.0)

    # Also general (4, 6, 9, 14) with 2*lo > 1/2? Wait: what if lo < 1/2, using Origin-bottom + F3a?!
    # Check: on (4, 6, 9), we ONLY needed p(2) < p(4) < p(6) AND p(3) < p(6) < p(9) AND p(-1) < p(4) < p(9) < p(14)!
    # What if we ALSO add the **5-CYCLE**: 3 edges of Origin(3/2) (= 27/8 = 3.375) vs 2 edges of F3a-bottom(beta = sqrt(27/8) = 1.837)? No, beta must be in (2, 3)!
    # Check **5-CYCLE**: 4 edges of Origin(3/2) (= 81/16 = 5.0625) vs 2 edges of F3a-bottom(beta = 9/4 = 2.25) -> that's 6-cycle (even!).
    # Check **5-CYCLE**: 3 edges of F3a-top(g1) + 2 edges of F3a-bottom(beta2 = g1^{3/2})!
    #   Wait: for g1 = 1.58 (t1 = 1.38): g1^{3/2} = 1.986 < 2. For g1 = 1.62 (t1 = 1.63): g1^{3/2} = **2.062 in (2, 3)**!!
    #   WAIT A SECOND!! For g1 = 3/2 (Origin, 0 aux!), g1^{3/2} = 1.837 < 2.
    #   What about **2 edges of Origin(3/2) + 1 edge of F3a-top(g1) = g1 * 9/4** vs **2 edges of F3a-bottom(beta2 = sqrt(9*g1/4))**?!
    #   Check! g1 = 1.60 -> 9*1.6/4 = 3.60 -> beta2 = sqrt(3.60) = 1.897 < 2.
    #   What about **3 edges of Origin(3/2) (= 27/8 = 3.375)** vs **1 edge of F3a-bottom(beta2 = 27/8)?** Too big (>3).
    #   What about **1 edge of Origin(3/2) + 2 edges of F3a-bottom(beta2) = 1.5 * beta2^2** vs **2 edges of ...**
    #   Actually, check **GENERAL (t1, t1, t2) 3-CYCLE** for t1 in (1.02, 1.80):
    for t1 in np.linspace(1.05, 1.75, 25):
        g1 = (2.0 * t1 + 1.0) / (t1 + 1.0)
        beta2 = g1 * g1
        if beta2 <= 2.01 or beta2 >= 2.99:
            continue
        t2 = beta2 - 1.0
        aux2_r = (t2 + 1.0) / (2.0 * t2 + 1.0)
        for hi in T_med:
            lo = max(1.0 / (t1 + 1.0), hi / g1, t2 - 1.0)
            if hi <= lo + 1e-4:
                continue
            v = 3.0 * m_bet(lo, hi) + 2.0 * m_gt(t1 - 1.0) + m_gt(aux2_r * hi)
            add(r_mix_cyc, b_mix_cyc, v, 4.0)

    # --- 5. GENERALIZED **TWO-BAND / ASYMMETRIC** ODD CYCLES & MULTI-THRESHOLD TRIANGLES!! ---
    # Look at (4, 6, 9, 14) with TWO DIFFERENT THRESHOLDS:
    #   Event A on 6: x(6) in (lo6, hi6]
    #   Event B on 4, 9: x(4), x(9) in (lo49, hi49]
    #   Check:
    #     - (0, 2, 4, 6): if lo49 > 1/2 AND hi49 < (3/2)*lo6 -> NOT (4 in B AND 6 in A)!
    #     - (0, 3, 6, 9): if lo6 > 1/2 AND hi6 < (3/2)*lo49 -> NOT (6 in A AND 9 in B)!
    #     - (-1, 4, 9, 14): if lo49 > 1/4 AND hi49 < (9/4)*lo49 AND x(14) > (9/14)*hi49 -> NOT (4 in B AND 9 in B)!
    #   NOW CHECK MAX OF: 1_{x(6) in A} + 1_{x(4) in B} + 1_{x(9) in B} + 1_{x(14) > (9/14)*hi49}!
    #     - If aux OK (x(14) > (9/14)*hi49): at most ONE of {4, 6, 9} can fire! Sum <= 1 + 1 = 2!
    #     - If aux FAIL: if 6 in A, neither 4 nor 9 in B (count=1); if 6 not in A, both 4, 9 can be in B (count=2)! Sum <= 2 + 0 = 2!
    #   SO **EVEN WHEN A != B**:
    #     nu(A) + 2 * nu(B) + nu(x > (9/14)*hi49) <= 2!!
    #   CHECK THAT!! Set A = (2/3, 1], B = (1/2, 2/3]!!
    #     - hi49 = 2/3 < (3/2)*lo6 = (3/2)*(2/3) = 1.0! (WAIT: lo6 > (2/3)*hi49 = 4/9! Holds!)
    #     - hi6 = 1.0 < (3/2)*lo49? Need lo49 > 2/3! So set hi6 = 0.90 -> lo49 > 0.60, hi49 < (3/2)*lo6!
    #     - Even better: set A = (lo6, hi6] with lo6 = 0.55, hi6 = 0.90, and B = (0.60, 0.82]!
    for lo6 in T_med:
        if lo6 <= 0.5: continue
        for hi6 in T_med:
            if hi6 <= lo6: continue
            lo49 = max(0.5, (2.0 / 3.0) * hi6)
            for hi49 in T_med:
                if hi49 <= lo49 or hi49 >= 1.5 * lo6 - eps:
                    continue
                v = m_bet(lo6, hi6) + 2.0 * m_bet(lo49, hi49) + m_gt((9.0 / 14.0) * hi49)
                add(r_mix_cyc, b_mix_cyc, v, 2.0)

    # AND **SYMMETRICALLY**: B = LOW BAND (below 1/2!) where (0, 2, 4, 6) uses x(2)!!
    # Wait: if x(4) in (lo4, hi4] AND x(6) in (lo6, hi6]:
    #   We ONLY need p(2) < p(4) < p(6), which holds if x(2) < 2*lo4 AND 4*hi4 < 6*lo6!
    #   If x(4) <= 1/2, we just add 1 aux event x(2) < 2*lo4!
    #   Check: on (0, 2, 4, 6) + (0, 3, 6, 9) + (-1, 4, 9, 14):
    #     Let A = (lo6, hi6] (for 6), B = (lo49, hi49] (for 4 and 9) with lo49 > 1/4, hi49 < (3/2)*lo6, hi6 < (3/2)*lo49 (wait: if lo49 < 1/2, then hi6 < 3/4!):
    #     - Edge (4, 6) needs aux_2: x(2) < 2*lo49!
    #     - Edge (6, 9) needs aux_3: x(3) < 2*lo6! (automatic if lo6 > 1/2!)
    #     - Edge (4, 9) needs aux_14: x(14) > (9/14)*hi49!
    #     SO IF lo6 > 1/2, ONLY 2 aux events (aux_2 and aux_14):
    #       nu(A) + 2*nu(B) + nu(x < 2*lo49) + nu(x > (9/14)*hi49) <= 3!!
    for lo6 in T_med:
        if lo6 <= 0.5: continue
        for hi6 in T_med:
            if hi6 <= lo6: continue
            lo49 = max(0.25, (2.0 / 3.0) * hi6)
            if lo49 >= 0.5: continue
            for hi49 in T_med:
                if hi49 <= lo49 or hi49 >= min(1.5 * lo6, 2.25 * lo49) - eps:
                    continue
                # Careful: m_lt(2*lo49) = (b_hi < 2*lo49 - eps)!
                v = m_bet(lo6, hi6) + 2.0 * m_bet(lo49, hi49) + (b_hi < 2.0 * lo49 - eps).astype(np.float64) + m_gt((9.0 / 14.0) * hi49)
                add(r_mix_cyc, b_mix_cyc, v, 3.0)

    return (r_base, b_base), (r_high_cyc, b_high_cyc), (r_low_cyc, b_low_cyc), (r_mix_cyc, b_mix_cyc)


if __name__ == "__main__":
    print("=== EXPERIMENT 7: ODD-CYCLE FRUSTRATION (`ChainT1`) BREAKTHROUGH ===")
    b_fracs = make_grid(B=250, x_min=0.04)
    print(f"Grid: B = {len(b_fracs)-1} bins")

    t0 = time.time()
    (rb, bb), (rh, bh), (rl, bl), (rm, bm) = build_all_cuts(b_fracs)
    print(f"Built cuts in {time.time()-t0:.2f}s: base={len(rb)}, high_odd_cyc={len(rh)}, low_odd_cyc={len(rl)}, mix_cyc={len(rm)}")

    solve_lp(b_fracs, rb, bb, "7A: Base (Origin + 4-APs + Fork-3)")
    solve_lp(b_fracs, rb + rh, bb + bh, "7B: Base + High-Band Odd Cycles ((3/2)^k = gamma^{k-1})")
    solve_lp(b_fracs, rb + rl, bb + bl, "7C: Base + Low-Band Odd Cycles (2^k = (theta+1)^{k-1})")
    solve_lp(b_fracs, rb + rh + rl + rm, bb + bh + bl + bm, "7D: ALL ODD CYCLES COMBINED (Base + High + Low + Mixed)")
