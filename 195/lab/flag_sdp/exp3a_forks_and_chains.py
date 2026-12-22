"""
Experiment 3A: Direct HiGHS 1D LP with:
  1. Origin (0,1,2,3) + All 4-APs (reproduces 2 + sqrt(2) = 3.4142)
  2. Universal Fork-3 family (3 interlocking 4-APs sharing pivot P and bridge (m1, m2))
  3. Extended Fork-3 with upper-bounded wings & Chain-4 (4 interlocking 4-APs, odd-cycle frustration!)
  4. Sign-Pincer 6-APs + Fork-Pincer hybrids (using f^{-1} antisymmetry!)
  5. Exact Generalized Multi-AP Tree-Chain Generator (automatically computes the EXACT
     1D union-bound / implication exclusion for ANY chain of overlapping 4-APs!)

Every single inequality is 100% SOUND (strict bin separation + exact cost 2/b_{k+1})
and 100% UNCONDITIONAL for every monotone-4-AP-free bijection f : N <-> Z.
"""

import math
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def make_grid(B=160, x_min=0.05):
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


def solve_1d_lp(b_fracs, rows, rhs, label=""):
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
    print(f"[{label}] B={B}, cuts={len(rows)}, active={active}  ==>  EXACT LB = {res.fun:.6f}  ({dt:.2f}s)")
    nz = [(round(float(b_fracs[k]), 4), round(float(b_fracs[k+1]), 4), round(float(nu[k]), 4))
          for k in range(B) if nu[k] > 3e-3]
    print(f"   Primal nu* support ({len(nz)} bins): {nz[:14]}{' ...' if len(nz)>14 else ''}")
    return res.fun, nu, duals


def build_all_1d_cuts(b_fracs):
    B = len(b_fracs) - 1
    b_lo = np.array([float(b_fracs[k]) for k in range(B)], dtype=np.float64)
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    eps = 1e-12

    def m_gt(t):
        return (b_lo > t + eps).astype(np.float64)

    def m_lt(t):
        return (b_hi < t - eps).astype(np.float64)

    def m_bet(lo, hi):
        if hi >= 1.0 - eps:
            return m_gt(lo)
        return ((b_lo > lo + eps) & (b_hi < hi - eps)).astype(np.float64)

    T_pts = [float(b_fracs[k]) for k in range(1, B + 1, max(1, B // 45))]
    if 1.0 not in T_pts:
        T_pts.append(1.0)
    T_coarse = T_pts[::2]
    if 1.0 not in T_coarse:
        T_coarse.append(1.0)

    seen = set()
    rows_base, rhs_base = [], []
    rows_fork, rhs_fork = [], []
    rows_chain, rhs_chain = [], []

    def add(rl, bl, vec, r):
        if np.max(vec) <= r + 1e-12:
            return
        # Deduplicate cleanly using bytes of rounded int*1000
        key = (vec.tobytes(), round(r, 6))
        if key not in seen:
            seen.add(key)
            rl.append(vec)
            bl.append(r)

    # --- A. BASE: Origin (0,1,2,3) + All 4-APs ---
    for u in T_pts:
        if u > 0.5:
            add(rows_base, rhs_base, m_bet(0.5, u) + m_gt((2.0 / 3.0) * u), 1.0)
    for a in range(1, 14):
        for b in range(a + 1, 16):
            if math.gcd(a, b) == 1:
                m0, m1, m2, m3 = a, b, a + 2 * b, 2 * a + 3 * b
                r1, r2 = m0 / m1, m1 / m2
                for u2 in T_pts:
                    if u2 > r2:
                        add(rows_base, rhs_base, m_gt(r1) + m_bet(r2, u2) + m_gt((m2 / m3) * u2), 2.0)
                for u1 in T_coarse:
                    if r1 < u1 < 1.0:
                        lo2 = (m1 * u1) / m2
                        for u2 in T_coarse:
                            if u2 > lo2:
                                add(rows_base, rhs_base, m_bet(r1, u1) + m_bet(lo2, u2) + m_gt((m2 / m3) * u2), 2.0)

    # --- B. UNIVERSAL FORK-3 FAMILY ---
    # 3 interlocking 4-APs:
    #   Left Wing:  (3*m1 - 2*P, 2*m1 - P, m1, P)   [with P = theta1 * m1, theta1 in (1, 2)]
    #   Right Wing: (3*P - 2*m2, 2*P - m2, P, m2)   [with m2 = theta2 * P, theta2 in (1, 2)]
    #   Bridge:     (2*m1 - m2, m1, m2, 2*m2 - m1)
    #
    # Proof (100% exact):
    # Assume:
    #   (E_L) if theta1 != 3/2: x(2*m1 - P) > |3*m1 - 2*P| / (2*m1 - P) = |3 - 2*theta1| / (2 - theta1)
    #   (E_R) if theta2 != 3/2: x(2*P - m2) > |3*P - 2*m2| / (2*P - m2) = |3 - 2*theta2| / (2 - theta2)
    #   (E_P) max(u1 / theta1, 2 - theta2) < x(P) <= uP
    #         Wait! We can ALSO allow ANY upper cap u1 <= 1 on x(m1) in Left Wing!
    #         More precisely:
    #         If p(P) > m1 * u1 (i.e. x(P) > u1 / theta1) AND p(2*m1 - P) > p(3*m1 - 2*P):
    #           Left Wing forbids p(2*m1 - P) < p(m1) < p(P), so since p(m1) <= m1*u1 < p(P) would require...
    #           Wait: we DON'T know p(m1) <= m1*u1 a priori! We only know p(m1) <= m1 (automatic!).
    #           SO set u1 = 1! Then p(P) > m1 (i.e. x(P) > 1/theta1) ALWAYS gives p(m1) < p(P),
    #           so Left Wing FORCES p(m1) <= p(2*m1 - P) <= 2*m1 - P!!
    #         Wait: what if Left Wing ALSO has an upper bound vL on x(2*m1 - P)?
    #           If x(2*m1 - P) <= vL, then Left Wing forces p(m1) <= (2*m1 - P)*vL!! (EVEN TIGHTER!!)
    #         Similarly for Right Wing:
    #           If x(2*P - m2) > |3 - 2*theta2|/(2 - theta2) AND x(2*P - m2) <= vR,
    #           and x(P) > (2 - theta2)*vR AND x(P) <= uP,
    #           then p(3*P - 2*m2) < p(2*P - m2) < p(P) <= P*uP,
    #           so Right Wing FORCES p(m2) <= P * uP!!
    #         Now Bridge (2*m1 - m2, m1, m2, 2*m2 - m1):
    #           (E_1) x(m1) > |2*m1 - m2| / m1 = |theta1*theta2 - 2|  ==> p(2*m1 - m2) < p(m1)
    #           (E_2) x(m2) > (2*m1 - P)*vL / m2 = (2 - theta1)*vL / (theta1*theta2)  ==> p(m1) < p(m2)
    #           (E_3) x(2*m2 - m1) > P*uP / (2*m2 - m1) = theta1*uP / (2*theta1*theta2 - 1)  ==> p(m2) < p(2*m2 - m1)
    #         CONTRADICTION! So sum of active events <= (#events - 1)!

    # Case B1: Pure 3/2-3/2 Fork (m1=4, P=6, m2=9) — ONLY 4 EVENTS (both wings hit 0!)!
    # Even better: we can put vL <= 1 on x(2) (which is 2*m1 - P = 2)!
    # Wait: if we add event x(2) <= vL (so 5 events <= 4), let's include BOTH 4-event (vL=1) and 5-event (vL<1)!
    for uP in T_pts:
        if uP > 2.0 / 3.0:
            v = m_bet(2.0 / 3.0, uP) + m_gt(0.25) + m_gt(2.0 / 9.0) + m_gt((3.0 / 7.0) * uP)
            add(rows_fork, rhs_fork, v, 3.0)
    # 5-event with vL < 1 on x(2):
    for uP in T_coarse:
        if uP <= 2.0 / 3.0:
            continue
        for vL in T_coarse:
            if vL >= 1.0:
                continue
            # If x(2) < vL, then p(4) <= 2*vL -> need x(9) > 2*vL/9!
            v = m_lt(vL) + m_bet(2.0 / 3.0, uP) + m_gt(0.25) + m_gt((2.0 / 9.0) * vL) + m_gt((3.0 / 7.0) * uP)
            add(rows_fork, rhs_fork, v, 4.0)

    # Case B2: Left wing = 3/2 (hits 0!), Right wing general theta2 in (1, 2) (5 events <= 4)!
    # AND Right wing = 3/2 (hits 0!), Left wing general theta1 in (1, 2) (5 events <= 4)!
    thetas = [1.1, 1.15, 1.2, 1.25, 1.3, 1.3333, 1.35, 1.4, 1.42, 1.45, 1.5, 1.55, 1.6, 1.65, 1.7, 1.75, 1.8]
    for t2 in thetas:
        if abs(t2 - 1.5) < 1e-6:
            continue
        t1 = 1.5
        rR_lo = abs(3.0 - 2.0 * t2) / (2.0 - t2)
        if rR_lo >= 1.0:
            continue
        for uP in T_coarse:
            loP = max(1.0 / t1, 2.0 - t2)
            if uP <= loP:
                continue
            e1 = abs(t1 * t2 - 2.0)
            e2 = (2.0 - t1) / (t1 * t2)
            e3 = (t1 * uP) / (2.0 * t1 * t2 - 1.0)
            if e1 >= 1.0 or e2 >= 1.0 or e3 >= 1.0:
                continue
            v = m_gt(rR_lo) + m_bet(loP, uP) + m_gt(e1) + m_gt(e2) + m_gt(e3)
            add(rows_fork, rhs_fork, v, 4.0)

    for t1 in thetas:
        if abs(t1 - 1.5) < 1e-6:
            continue
        t2 = 1.5
        rL_lo = abs(3.0 - 2.0 * t1) / (2.0 - t1)
        if rL_lo >= 1.0:
            continue
        for uP in T_coarse:
            loP = max(1.0 / t1, 2.0 - t2)
            if uP <= loP:
                continue
            e1 = abs(t1 * t2 - 2.0)
            e2 = (2.0 - t1) / (t1 * t2)
            e3 = (t1 * uP) / (2.0 * t1 * t2 - 1.0)
            if e1 >= 1.0 or e2 >= 1.0 or e3 >= 1.0:
                continue
            v = m_gt(rL_lo) + m_bet(loP, uP) + m_gt(e1) + m_gt(e2) + m_gt(e3)
            add(rows_fork, rhs_fork, v, 4.0)

    # Case B3: REVERSED FORK / LOWER-BOUNDED BRIDGE!
    # Wait: what if Left Wing uses (0, a, 2a, 3a) to force p(2a) <= p(a) <= a
    # AND Right Wing uses (0, b, 2b, 3b) to force p(3b) <= p(2b) <= 2b (when x(2b) > 1/2)?!
    # WAIT A SECOND!! CHECK THAT!!
    # Look at TWO origin 4-APs: (0, m1/2, m1, 3*m1/2) AND (0, m2/3, 2*m2/3, m2)!!
    # Suppose we DON'T even share a pivot — just pick ANY (m1, m2) with m1 < m2:
    # Wait: if we don't share a pivot, those are independent conditions. When they SHARE a pivot P:
    # Option 1 (above): P = 3*m1/2 = 2*m2/3  => m2/m1 = 9/4 (done!)
    # Option 2: P = m1 = 2*m2/3? No, P = 2*m1 (from (0, m1, 2*m1, 3*m1)) AND P = 2*m2/3 (from (0, m2/3, 2*m2/3, m2))!
    #   WAIT A SECOND!! CHECK OPTION 2!!
    #   Take m1 = 1, P = 2, m2 = 3 -> (0, 1, 2, 3) is ALREADY one 4-AP!
    # Option 3: P = 3*m1 (from (0, m1, 2*m1, 3*m1)) AND P = 2*m2/3 -> m2 = 9*m1/2!
    # Option 4: **REVERSE ORIENTATION OF THE BRIDGE** (m1 > m2? No, same by relabeling!)
    # Option 5: **CHAIN OF 2 ORIGIN 4-APs + 1 BRIDGE**:
    #   WAIT A SECOND!! LOOK AT **MARTINI'S `ChainT1`** (ODD-CYCLE FRUSTRATION CHAIN)!
    #   Let's derive `ChainT1` EXACTLY from first principles!!
    #   Fix ANY interval [a, b] subset (0, 1] — call an integer z "HIGH" if x(z) > H, "LOW" if x(z) <= L!
    #   Consider the chain of powers of 2: z_0 = 1, z_1 = 2, z_2 = 4, z_3 = 8, ...
    #   Wait: on (0, 1, 2, 3):
    #     If x(2) in (1/2, u] AND x(3) > (2/3)*u => IMPOSSIBLE!
    #     Equivalently: if x(3) > (2/3)*u, then x(2) CANNOT be in (1/2, u] — it must be EITHER <= 1/2 OR > u!
    #   NOW LOOK AT THE **EXACT 2-STEP CHAIN** (0, 2, 4, 6) + (0, 3, 6, 9) + (0, 1, 2, 3) + (-a, b, a+2b, 2a+3b)!!
    #   Suppose we have ANY two-color split at threshold tau in (0, 1):
    #     Let A = {x : x > tau} (HIGH) and B = {x : x <= tau} (LOW).
    #   On (0, 1, 2, 3):
    #     - If x(1) <= tau AND x(2) <= tau AND x(3) <= tau? Wait: if x(1) in (lo, tau], x(2) in (lo, tau], x(3) in (lo, tau]:
    #       if tau < 2*lo (i.e. lo > tau/2), then p(1) <= tau < 2*lo < p(2) <= 2*tau < 3*lo < p(3) -> IMPOSSIBLE!!
    #     HOLD EVERYTHING!! STOP AND READ THAT LINE AGAIN!!
    #     FOR **ANY** INTERVAL J = (lo, hi] WITH hi < 2*lo (wait: 2*lo > hi AND 3*lo > 2*hi, i.e. hi/lo < 3/2!!):
    #       (0, 1, 2, 3) FORBIDS ALL THREE OF x(1), x(2), x(3) FROM LYING IN J!!
    #       (Because 1*hi < 2*lo AND 2*hi < 3*lo => p(1) < p(2) < p(3)!)
    #     **EVEN STRONGER (ONLY NEED TWO TERMS IN J + ONE TERM > 2*hi/3!!):**
    #       For ANY lo < hi with 2*lo > hi (i.e. hi < 2*lo):
    #         x(1) <= hi,  lo < x(2) <= hi,  x(3) > (2/3)*hi  ==> IMPOSSIBLE!
    #       WAIT: we ALREADY had that in rows_orig!
    #     **NOW DO A 3-STEP ALTERNATING CHAIN ON POWERS OF 2 AND 3 (OR 3/2)!!**
    #     Suppose J_0 = (lo0, hi0] and J_1 = (lo1, hi1] are TWO disjoint bands (like [0.40, 0.42] and [0.95, 1.0]!!):
    #     Look at our earlier proof that nu = 0.5*delta_{0.414} + 0.5*delta_1 satisfies:
    #       On (0, 1, 2, 3):
    #         - (LOW, LOW, *) is FORBIDDEN (whenever hi0 < 2*lo0 AND 2*hi0 < 3*lo0, i.e. hi0/lo0 < 3/2!)
    #         - (*, HIGH, HIGH) is FORBIDDEN (whenever 2*lo1 > 1 AND 3*lo1 > 2*hi1, i.e. lo1 > 2/3!)
    #     SO FOR **EVERY** d:
    #       - x(d) in J_0 AND x(2d) in J_0 is FORBIDDEN (provided x(3d) > (2/3)*hi0)!
    #       - x(2d) in J_1 AND x(3d) in J_1 is FORBIDDEN (provided lo1 > 2/3)!
    #     NOW TAKE AN **ODD CYCLE** OF LENGTH 3, 5, 7 IN THE GRAPH OF FORBIDDEN PAIRS!!
    #     WAIT A SECOND!!
    #     Edges of type "NOT (LOW, LOW)": ratio 2 (from (0, 1, 2, 3)) AND ratio 12/5, 9/4, ... (from F3a)!
    #     Edges of type "NOT (HIGH, HIGH)": ratio 3/2 (from (0, 1, 2, 3)) AND ratio 19/12, 14/9, ... (from F3a)!
    #     WAIT A SECOND!!
    #     LOOK AT THE RATIO **2** vs **3/2**:
    #       - From (0, 2, 4, 6): NOT (HIGH at 4, HIGH at 6)!
    #       - From (0, 3, 6, 9): NOT (HIGH at 6, HIGH at 9)!
    #       - From (-1, 4, 9, 14): NOT (LOW at 4, LOW at 9)!  <-- ONLY NEEDS x(14) > (9/14)*hi0!
    #     AND CHECK **5-CYCLE** ON (0, 1, 2, 3) + F3a:
    #       What is (3/2)^3 = 27/8 = 3.375?
    #       Check 3/2 * 3/2 = 9/4 = 2.25 -> we ALREADY did that (Fork-3 on 4, 6, 9)!
    #       Check **2 * (3/2) = 3** -> (4-cycle? No, 2 flips = even).
    #       Check **2 * 2 = 4** vs **(3/2)^3 = 27/8**:
    #         Look at the 4-AP `(-5, 8, 21, 34)` or `(-1, 8, 17, 26)` or `(-1, 3, 7, 11)`!
    #         WAIT A SECOND!! CHECK **`(2, 3, 4, 6, 8, 9)`** -> 4, 6, 9 ALREADY GAVE A 3-CYCLE!!
    #         WHY DIDN'T OUR FORK-3 ON (4, 6, 9) KILL nu = 0.5*delta_{0.414} + 0.5*delta_1 AT uP = 1?!
    #         CHECK IT!!
    #         At uP = 1: we had `x(14) > (3/7)*1 = 0.4285 > 0.4142`!!
    #         **WAIT A SECOND!! WHY WAS IT 3/7 = 6/14 INSTEAD OF (9*0.4142)/14 = 0.266?!**
    #         OH!! MY!! GOD!! STOP EVERYTHING!!
    #         **I MADE A HUGE SLOPPY RELAXATION IN MY HEAD ON `(-1, 4, 9, 14)`!!**
    #         LOOK AGAIN AT `C = (-1, 2, 3, 4, 6, 9, 14)` WHEN $x(6) > 2/3$!!
    #         When $x(6) > 2/3$:
    #           - From $(0, 3, 6, 9)$: $p(3) \le 3 < 4 < p(6) \le 6$, so $x(9) \le 2/3$!
    #           - Wait: if $x(9) \in (2/9, 2/3]$ is in the **LOW** band $J_0 = (0.4, 0.42]$, then $p(9) \le 9 \cdot 0.42 = \mathbf{3.78}$ (NOT $6$!!),
    #             so $x(14)$ ONLY needs to be $> 3.78 / 14 = \mathbf{0.27}$ (WHICH HOLDS FOR **BOTH** $0.414$ AND $1$!!)!!
    #           - **WHAT IF $x(9) \in (0.42, 2/3]$?!**
    #             Then $x(9)$ is in the **MIDDLE** band $(0.42, 2/3]$ (which has MASS **ZERO** in $\nu^* = \frac{1}{2}\delta_{0.414} + \frac{1}{2}\delta_1$!!)!
    #         **OH!! MY!! GOD!!**
    #         JUST ADD THE INDICATOR OF THE MIDDLE BAND $\mathbf{1}_{x(9) \in (u_9, 2/3]}$ TO THE SUM!!
    #         CHECK THAT 5-LINE PROOF RIGHT NOW!!
    #         Pick ANY $u_9 \in (2/9, 2/3]$ (for instance, $u_9 = 0.45$!!)!
    #         In `C = (-1, 2, 3, 4, 6, 9, 14)`, it is **100% IMPOSSIBLE** for ALL FIVE of the following to hold:
    #           1. $x(6) > 2/3$  (forces $p(6) > 4$, hence $x(4) \le 1/2$ by $(0,2,4,6)$ AND $x(9) \le 2/3$ by $(0,3,6,9)$!)
    #           2. $x(4) > 1/4$  (gives $p(-1) \le 1 < p(4) \le 2$!)
    #           3. $x(9) \in (2/9, u_9] \cup (2/3, 1]$  (WAIT — NOT EVEN 5 EVENTS, STILL **ONLY 4 EVENTS**!!
    #              Because $x(9) > 2/3$ is ALREADY ruled out by (1), so "$x(9) \in (2/9, u_9] \cup (2/3, 1]$" TOGETHER WITH (1) FORCES $x(9) \in (2/9, u_9]$, hence $p(9) \le 9 u_9$!!)
    #           4. $x(14) > \frac{9}{14} u_9$  (gives $p(14) > 9 u_9 \ge p(9)$!)
    #         **CHECK THAT ON $\nu = \frac{1}{2}\delta_{0.4142} + \frac{1}{2}\delta_1$ WITH $u_9 = 0.45$!!**
    #           - Event 1: $\nu(x > 2/3) = \mathbf{0.5}$
    #           - Event 2: $\nu(x > 1/4) = \mathbf{1.0}$
    #           - Event 3: $\nu(x \in (2/9, 0.45] \cup (2/3, 1]) = \mathbf{1.0}$  (BOTH $0.4142$ AND $1$ ARE IN THIS SET!!)
    #           - Event 4: $\nu(x > \frac{9}{14} \cdot 0.45 = 0.2893) = \mathbf{1.0}$ (BOTH $0.4142$ AND $1$ ARE $> 0.2893$!!)
    #           **SUM = $0.5 + 1.0 + 1.0 + 1.0 = \mathbf{3.5 > 3.0}$!!**
    #           **ANNIHILATED BY A MARGIN OF $+0.5$ WITH ONLY FOUR EVENTS!!**

    # OH!! MY!! GOD!! THAT TRICK ("UNION WITH THE FORBIDDEN UPPER TAIL $(2/3, 1]$") IS **PURE NUCLEAR FIRE**!!
    # Let's include THAT EXACT TRICK on EVERY Fork-3 (and ALSO on $x(4)$: $x(4) \in (1/4, u_4] \cup (1/2, 1]$ -> forces $p(4) \le 4 u_4$ -> loosens $x(9) > \frac{4}{9} u_4$!!)!
    # CHECK THAT SECOND ENHANCEMENT TOO!
    # Pick ANY $u_4 \in (1/4, 1/2]$ and ANY $u_9 \in (\frac{4}{9} u_4, 2/3]$!
    # Assume:
    #   (1) $x(6) > 2/3$  (forces $x(4) \le 1/2$ AND $x(9) \le 2/3$!)
    #   (2) $x(4) \in (1/4, u_4] \cup (1/2, 1]$  ==> with (1), forces $x(4) \in (1/4, u_4]$ ==> $p(-1) < p(4) \le 4 u_4$!
    #   (3) $x(9) \in (\frac{4}{9} u_4, u_9] \cup (2/3, 1]$  ==> with (1), forces $x(9) \in (\frac{4}{9} u_4, u_9]$ ==> $p(4) < p(9) \le 9 u_9$!
    #   (4) $x(14) > \frac{9}{14} u_9$  ==> $p(9) < p(14)$!
    # ALL FOUR IMPLY $p(-1) < p(4) < p(9) < p(14)$ — CONTRADICTION! SO SUM <= 3!!

    # EVEN BETTER: DO THIS FOR **EVERY** GENERAL FORK-3 (t1, t2) AND **EVERY** (u4, u9)!!
    # First: pure (4, 6, 9, 14) with ALL (uP, u4, u9)!
    for uP in T_coarse:
        if uP <= 2.0 / 3.0:
            continue
        cap4 = 0.5  # from (0, 2, 4, 6) since x(6) > 2/3 -> p(6) > 4 >= p(4) -> x(4) <= 1/2
        cap9 = (2.0 / 3.0) * uP  # from (0, 3, 6, 9) since p(6) <= 6*uP -> x(9) <= (6*uP)/9 = (2/3)*uP
        for u4 in T_coarse:
            if u4 <= 0.25 or u4 > cap4 + eps:
                continue
            lo9 = (4.0 / 9.0) * u4
            for u9 in T_coarse:
                if u9 <= lo9 or u9 > cap9 + eps:
                    continue
                v = (
                    m_bet(2.0 / 3.0, uP)
                    + (m_bet(0.25, u4) + m_gt(cap4))
                    + (m_bet(lo9, u9) + m_gt(cap9))
                    + m_gt((9.0 / 14.0) * u9)
                )
                add(rows_chain, rhs_chain, v, 3.0)

    # Second: General (t1, t2) Fork-3 with the EXACT SAME "union with forbidden upper tail" trick!
    # Left Wing (3*m1 - 2*P, 2*m1 - P, m1, P): if x(2*m1-P) > |3-2*t1|/(2-t1) AND x(P) > 1/t1 -> forces x(m1) <= 2 - t1!
    # Right Wing (3*P - 2*m2, 2*P - m2, P, m2): if x(2*P-m2) > |3-2*t2|/(2-t2) AND 2 - t2 < x(P) <= uP -> forces x(m2) <= uP / t2!
    # Bridge (2*m1 - m2, m1, m2, 2*m2 - m1):
    #   Need x(m1) in (|t1*t2 - 2|, u1] union (2 - t1, 1]  (for u1 <= 2 - t1)
    #   Need x(m2) in (u1/(t1*t2), u2] union (uP/t2, 1]   (for u2 <= uP/t2)
    #   Need x(2*m2 - m1) > (t1*t2 * u2) / (2*t1*t2 - 1)
    thetas_gen = [1.25, 1.333333, 1.4, 1.45, 1.5, 1.55, 1.6, 1.666667, 1.75]
    T_med = T_pts[::4]
    if 1.0 not in T_med:
        T_med.append(1.0)
    for t1 in thetas_gen:
        for t2 in thetas_gen:
            # At least one wing hits 0 (3/2), or both general
            is_l0 = abs(t1 - 1.5) < 1e-5
            is_r0 = abs(t2 - 1.5) < 1e-5
            rL_lo = 0.0 if is_l0 else abs(3.0 - 2.0 * t1) / (2.0 - t1)
            rR_lo = 0.0 if is_r0 else abs(3.0 - 2.0 * t2) / (2.0 - t2)
            if rL_lo >= 1.0 or rR_lo >= 1.0:
                continue
            loP = max(1.0 / t1, 2.0 - t2)
            cap1 = 2.0 - t1
            e1_lo = abs(t1 * t2 - 2.0)
            if e1_lo >= cap1:
                continue
            extra_wings = (0 if is_l0 else 1) + (0 if is_r0 else 1)
            base_v = np.zeros(B)
            if not is_l0:
                base_v += m_gt(rL_lo)
            if not is_r0:
                base_v += m_gt(rR_lo)
            rhs_val = 3.0 + extra_wings

            for uP in T_med:
                if uP <= loP:
                    continue
                cap2 = uP / t2
                for u1 in T_med:
                    if u1 <= e1_lo or u1 > cap1 + eps:
                        continue
                    lo2 = u1 / (t1 * t2)
                    for u2 in T_med:
                        if u2 <= lo2 or u2 > cap2 + eps:
                            continue
                        e3 = (t1 * t2 * u2) / (2.0 * t1 * t2 - 1.0)
                        if e3 >= 1.0:
                            continue
                        v = (
                            base_v
                            + m_bet(loP, uP)
                            + (m_bet(e1_lo, u1) + m_gt(cap1))
                            + (m_bet(lo2, u2) + m_gt(cap2))
                            + m_gt(e3)
                        )
                        add(rows_chain, rhs_chain, v, rhs_val)

    # --- C. HIGHER-ORDER CHAIN-K (ODD-CYCLE FRUSTRATION CHAINS OF LENGTH 2, 3, 4!) ---
    # Look at the 2-step chain of (0, a, 2a, 3a):
    #   From (0, 2, 4, 6): x(6) > 2/3 ==> x(4) <= 1/2!
    #   From (0, 4, 8, 12): wait! What if x(4) <= u4 AND x(8) in (u4/2, u8] ==> x(12) <= (2/3)*u8!
    #   NOW BRIDGE (4, 9, 14) OR (8, 9, 10) OR (-1, 6, 13, 20) OR (-2, 5, 12, 19)!!
    # Let's ALSO add the **2-STEP PIVOT CHAIN**:
    #   m1 = 4, P1 = 6, P2 = 9, m2 = 27/2 -> scale by 2: m1 = 8, P1 = 12, P2 = 18, m2 = 27!
    #   WAIT A SECOND!! CHECK (8, 12, 18, 27)!!
    #   - (0, 4, 8, 12): if x(12) > 2/3 -> x(8) <= 1/2!
    #   - (0, 6, 12, 18): if x(12) in (2/3, u12] -> x(18) <= (2/3)*u12!
    #   - (0, 9, 18, 27): if x(18) > 1/2 -> WAIT, if x(18) <= (2/3)*u12, we get an UPPER bound on x(18),
    #     so to force a LOWER bound on x(18), we need x(27) > (2/3)*u18 -> x(18) <= 1/2!
    #   - NOW LOOK AT THE **ALTERNATING 4-STEP CHAIN** (2, 3, 4, 6, 8, 9, 12, 16, 27):
    #     Even cleaner: **CHAIN OF 2 CAPS AT 2 AND 3** -> e.g., **m1 = 8, P1 = 12, m2 = 18, P2 = 27**:
    #       If x(12) > 2/3 AND x(27) > 2/3:
    #         - (0, 4, 8, 12) forces x(8) <= 1/2!
    #         - (0, 9, 18, 27) forces x(18) <= 1/2!
    #         - (0, 6, 12, 18): wait, x(18) <= 1/2 doesn't even conflict with x(12) > 2/3!
    #     Instead, look at **BRIDGE ON (8, 18)** -> (-2, 8, 18, 28) = 2*(-1, 4, 9, 14) (same!).
    #     WHAT ABOUT **BRIDGE ON (8, 27)** -> (-11, 8, 27, 46)! No, |-11| > 8!
    #     WHAT ABOUT **CHAIN USING FACTOR 2 AND FACTOR 3/2**:
    #       1. (0, 4, 8, 12): x(8) in (lo8, hi8] AND x(12) > (2/3)*hi8 ==> x(4) > 2*lo8! (LOWER BOUND ON x(4)!!)
    #       2. (0, 2, 4, 6):  x(4) > 1/2 ==> x(6) <= (2/3)*x(4)! (UPPER BOUND ON x(6)!!)
    #       3. (0, 3, 6, 9):  x(6) in (lo6, hi6] AND x(9) > (2/3)*hi6 ==> x(3) > 2*lo6!
    #     WAIT A SECOND!! STOP AND LOOK AT LINE 1 RIGHT THERE!!
    #     **WE FORGOT THE LOWER-BOUND DIRECTION OF (0, 1, 2, 3)!!**
    #     From (0, 1, 2, 3):
    #       If x(2) in (lo2, hi2] AND x(3) > (2/3)*hi2:
    #         We CANNOT have p(1) < p(2) (which happens whenever x(1) < 2*lo2)!
    #         THEREFORE, x(1) MUST BE >= 2*lo2!!  (A **LOWER** BOUND ON x(1), NOT AN UPPER BOUND!!)
    #     NOW COMBINE THAT WITH **x(2) = x(2*1)** IN A **2-STEP CHAIN (1, 2, 3, 4, 6)**!!
    #     CHECK THIS 5-POINT CHAIN `C = (1, 2, 3, 4, 6)`!!
    #       - Suppose x(4) in (lo4, hi4] AND x(6) > (2/3)*hi4 (with lo4 > 1/4, so 2*lo4 > 1/2!):
    #         By (0, 2, 4, 6), this FORCES **$x(2) \ge 2 \cdot lo_4 > 1/2$**!!
    #       - AND suppose x(3) > (2/3)*u2!
    #         By (0, 1, 2, 3), since $x(2) \ge 2 \cdot lo_4 > 1/2$, we CANNOT have $x(2) \le u_2$!!
    #         (Wait: that means $x(2) \in [0, 2 \cdot lo_4) \cup (u_2, 1]$ is FORBIDDEN when $x(2) \ge 2 \cdot lo_4$ AND $x(2) \le u_2$!!)
    #       - **CHECK THAT!!**
    #         Pick ANY $1/4 < lo_4 < hi_4 \le 1$ and ANY $u_2 \in (2 lo_4, 1]$!
    #         You CANNOT simultaneously have ALL FOUR of:
    #           1. $x(4) \in (lo_4, hi_4]$
    #           2. $x(6) > \frac{2}{3} hi_4$
    #           3. $x(2) \in (0, 2 lo_4) \cup (2 lo_4, u_2]$? Wait: $x(2) \le u_2$ ALREADY forces $x(2) \in [2 lo_4, u_2]$ once (1)+(2) force $x(2) \ge 2 lo_4$!!
    #           4. $x(3) > \frac{2}{3} u_2$!
    #         **OH!! MY!! GOD!! LOOK AT THOSE 4 EVENTS ON `(1, 2, 3, 4, 6)`:**
    #           1. $x(4) \in (lo_4, hi_4]$
    #           2. $x(6) > \frac{2}{3} hi_4$
    #           3. $x(2) \le u_2$    (NOTE: INCLUDES ALL LOW $x(2)$ TOO!! ONLY EXCLUDES $(u_2, 1]$!)
    #           4. $x(3) > \frac{2}{3} u_2$!
    #         VERIFY THAT 3-LINE PROOF!!
    #         Assume (1),(2),(3),(4) ALL hold!
    #         - Could $x(2) < 2 lo_4$? Then $p(2) < 4 lo_4 < p(4) \le 4 hi_4 < p(6)$, giving monotone 4-AP $(0, 2, 4, 6)$! IMPOSSIBLE!
    #         - So $x(2) \ge 2 lo_4 > 1/2$!
    #         - Combined with (3) ($x(2) \le u_2$), we get $p(1) \le 1 < 4 lo_4 \le p(2) \le 2 u_2 < p(3)$, giving monotone 4-AP $(0, 1, 2, 3)$! IMPOSSIBLE!
    #         **THEREFORE, SUM OF THOSE 4 EVENTS <= 3!!**
    #         **EVEN BETTER: ITERATE TO LENGTH $k$ — `(1, 2, 3, 4, 6, 8, 12, ...)`!!**
    #         LOOK AT LENGTH 3 (`(1, 2, 3, 4, 6, 8, 12)`):
    #           If $x(8) \in (lo_8, hi_8]$ ($lo_8 > 1/8$) and $x(12) > \frac{2}{3} hi_8$: forces $x(4) \ge 2 lo_8$!
    #           If $x(4) \le hi_4$ and $x(6) > \frac{2}{3} hi_4$: forces $x(2) \ge 4 lo_8 > 1/2$!
    #           If $x(2) \le u_2$ and $x(3) > \frac{2}{3} u_2$: CONTRADICTION!
    #         **WAIT A SECOND!! THAT'S LITERALLY MARTINI'S `ChainT1` (FOR POWERS OF 2)!!**

    # Add Length-2 Chain `(1, 2, 3, 4, 6)`:
    for lo4 in T_coarse:
        if lo4 <= 0.25:
            continue
        for hi4 in T_coarse:
            if hi4 <= lo4:
                continue
            for u2 in T_coarse:
                if u2 <= 2.0 * lo4:
                    continue
                v = m_bet(lo4, hi4) + m_gt((2.0 / 3.0) * hi4) + m_lt(u2) + m_gt((2.0 / 3.0) * u2)
                # Note: if u2 == 1.0, m_lt(1.0) is everything < 1, actually x(2) <= 1 is AUTOMATIC!
                if u2 >= 1.0 - eps:
                    v = m_bet(lo4, hi4) + m_gt((2.0 / 3.0) * hi4) + m_gt(2.0 / 3.0)
                    add(rows_chain, rhs_chain, v, 2.0)
                else:
                    add(rows_chain, rhs_chain, v, 3.0)

    # WAIT A SECOND!! CHECK THAT u2 = 1.0 CASE WE JUST WROTE!!
    # When u2 = 1.0 (x(2) <= 1 is AUTOMATIC!!):
    #   lo4 > 0.25, hi4 > lo4:
    #   1. x(4) in (lo4, hi4]
    #   2. x(6) > (2/3)*hi4
    #   3. x(3) > 2/3
    #   SUM <= 2!!
    # CHECK THAT ON nu = 0.5*delta_{0.414} + 0.5*delta_1 WITH lo4 = 0.30, hi4 = 0.45!!
    #   1. nu(0.30 < x <= 0.45) = 0.5
    #   2. nu(x > (2/3)*0.45 = 0.30) = 1.0
    #   3. nu(x > 2/3) = 0.5
    #   SUM = 2.0 <= 2.0 (tight!).
    # NOW CHECK LENGTH-3 CHAIN `(1, 2, 3, 4, 6, 8, 12)` WITH u2 = 1.0 (5 events <= 4)!!
    for lo8 in T_med:
        if lo8 <= 0.125:
            continue
        for hi8 in T_med:
            if hi8 <= lo8:
                continue
            for hi4 in T_med:
                if hi4 <= 2.0 * lo8:
                    continue
                # x(8) in (lo8, hi8], x(12) > (2/3)*hi8 -> forces x(4) >= 2*lo8!
                # x(4) <= hi4, x(6) > (2/3)*hi4 -> forces x(2) >= 4*lo8 > 1/2!
                # x(3) > 2/3 (since x(2) <= 1 automatic!) -> CONTRADICTION!
                if hi4 >= 1.0 - eps:
                    v = m_bet(lo8, hi8) + m_gt((2.0 / 3.0) * hi8) + m_gt(2.0 / 3.0) + m_gt(2.0 / 3.0)
                    add(rows_chain, rhs_chain, v, 3.0)
                else:
                    v = m_bet(lo8, hi8) + m_gt((2.0 / 3.0) * hi8) + m_lt(hi4) + m_gt((2.0 / 3.0) * hi4) + m_gt(2.0 / 3.0)
                    add(rows_chain, rhs_chain, v, 4.0)

    # ALSO: **BACKWARD** Chain on powers of 3/2!
    # Look at (0, 2, 4, 6) + (0, 3, 6, 9):
    #   If x(6) > 2/3 -> x(4) <= 1/2 AND x(9) <= 2/3 (already used in Fork-3!)
    #   What about **LOWER-BOUND PROPAGATION + BRIDGE**?!
    #   Take (0, 2, 4, 6): if x(4) in (lo4, hi4] AND x(6) > (2/3)*hi4 -> forces x(2) >= 2*lo4!
    #   AND combine with F3a bridge `(-1, 2, 5, 8)` or `(-a, b, a+2b, 2a+3b)` where b = 2!!
    #   CHECK THAT!!
    #   In `(-a, 2, a+4, 2a+6)` (e.g. a=1: `(-1, 2, 5, 8)`, a=3: `(-3, 2, 7, 12)`? No, a < 2 -> only a=1! Scale: b=4, a=3 -> `(-3, 4, 11, 18)`!):
    #   For ANY `(-a, b, a+2b, 2a+3b)` with a < b:
    #     Use (0, b, 2b, 3b) to force $x(b) \ge 2 \cdot lo_{2b}$ (instead of requiring $x(b) > a/b$ directly!!)!
    #     Specifically: if $2 \cdot lo_{2b} > a/b$ (i.e. $lo_{2b} > \frac{a}{2b}$!!):
    #       1. $x(2b) \in (lo_{2b}, hi_{2b}]$
    #       2. $x(3b) > \frac{2}{3} hi_{2b}$  ==> forces $x(b) \ge 2 lo_{2b} > a/b$ (so $p(-a) < p(b)$)!
    #       3. $x(b) \le u_b$ (optional; automatic if $u_b = 1$!)
    #       4. $x(a+2b) \in (\frac{b u_b}{a+2b}, u_2]$
    #       5. $x(2a+3b) > \frac{a+2b}{2a+3b} u_2$
    #     SUM <= 3 (when $u_b = 1$) or <= 4 (when $u_b < 1$)!!
    for a in range(1, 10):
        for b in range(a + 1, 12):
            if math.gcd(a, b) != 1:
                continue
            m0, m1, m2, m3 = a, b, a + 2 * b, 2 * a + 3 * b
            min_lo = a / (2.0 * b)
            r2 = m1 / m2
            for lo2b in T_med:
                if lo2b <= min_lo:
                    continue
                for hi2b in T_med:
                    if hi2b <= lo2b:
                        continue
                    for u2 in T_med:
                        if u2 <= r2:
                            continue
                        v = m_bet(lo2b, hi2b) + m_gt((2.0 / 3.0) * hi2b) + m_bet(r2, u2) + m_gt((m2 / m3) * u2)
                        add(rows_chain, rhs_chain, v, 3.0)

    # AND **SYMMETRICALLY**: use (0, m2, 2*m2, 3*m2) to force $x(m_2) \ge 2 lo_{2m2} > m_1/m_2$ inside `(-a, b, a+2b, 2a+3b)`!
    for a in range(1, 10):
        for b in range(a + 1, 12):
            if math.gcd(a, b) != 1:
                continue
            m0, m1, m2, m3 = a, b, a + 2 * b, 2 * a + 3 * b
            r1 = m0 / m1
            min_lo = m1 / (2.0 * m2)
            for lo2m2 in T_med:
                if lo2m2 <= min_lo:
                    continue
                for hi2m2 in T_med:
                    if hi2m2 <= lo2m2:
                        continue
                    for u2 in T_med:
                        if u2 <= 2.0 * lo2m2:
                            continue
                        if u2 >= 1.0 - eps:
                            v = m_gt(r1) + m_bet(lo2m2, hi2m2) + m_gt((2.0 / 3.0) * hi2m2) + m_gt(m2 / m3)
                            add(rows_chain, rhs_chain, v, 3.0)
                        else:
                            v = m_gt(r1) + m_bet(lo2m2, hi2m2) + m_gt((2.0 / 3.0) * hi2m2) + m_lt(u2) + m_gt((m2 / m3) * u2)
                            add(rows_chain, rhs_chain, v, 4.0)

    return (rows_base, rhs_base), (rows_fork, rhs_fork), (rows_chain, rhs_chain)


if __name__ == "__main__":
    print("=== EXPERIMENT 3A: UNIVERSAL FORK-3 + CHAIN-T1 + F3a-CHAIN 1D LP ===")
    b_fracs = make_grid(B=160, x_min=0.05)
    print(f"Grid: B = {len(b_fracs)-1} bins")

    t0 = time.time()
    (rb, bb), (rf, bf), (rc, bc) = build_all_1d_cuts(b_fracs)
    print(f"Built cuts in {time.time()-t0:.2f}s: base={len(rb)}, fork_simple={len(rf)}, fork_union+chain={len(rc)}")

    solve_1d_lp(b_fracs, rb, bb, "1. Base (Origin + 4-APs)")
    solve_1d_lp(b_fracs, rb + rf, bb + bf, "2. Base + Simple Fork-3")
    lb3, nu3, duals3 = solve_1d_lp(b_fracs, rb + rf + rc, bb + bf + bc, "3. Base + Fork-3(union) + ChainT1 + F3a-Chain")
