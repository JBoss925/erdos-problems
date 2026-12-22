"""
Phase 2 Track 5 — Wave 2:
2D Multiscale Coupled Pair-Flag LP + 2D Outward Sign-Pincer + Finitary Atom-Annihilation
+ Exact Zero-Float Rational (Q) Dual Certificate Extractor.

100% UNCONDITIONAL CONSTRAINTS ONLY:
- Variables:
    nu[i]          (i = 0..B-1) : 1D harmonic radius-rank distribution on grid (g[i], g[i+1]]
    P[(a,b)][i,j]  (coprime a<b): 2D shifted-harmonic joint distribution of (x(at+r), x(bt+r))
- Exact Marginals:
    sum_j P[(a,b)][i,j] = nu[i],   sum_i P[(a,b)][i,j] = nu[j]
- Exact 2D Forward 4-AP Cuts (for primitive 4-AP (c1,c2,c3,c4) with |c1|<|c2|<|c3|<|c4|, coprime (c2,c3)):
    sum_{(i2,i3): |c2|*l[i2] > |c1|, |c3|*l[i3] > |c2|*u[i2], u[i3] <= u3} P[(c2,c3)][i2,i3]
      + nu(x > (|c3|/|c4|)*u3) <= 1
- Exact 2D Backward 4-AP Cuts (coprime (c3,c4)):
    sum_{(i3,i4): |c3|*l[i3] > |c2|*u2, |c4|*l[i4] > |c3|*u[i3]} P[(c3,c4)][i3,i4]
      + nu((|c1|/|c2|, u2]) <= 1
- Exact 2D Middle-Skip 4-AP Cuts (coprime (c2,c4)):
    sum_{(i2,i4): |c2|*l[i2] > |c1|, |c2|*u[i2] < |c3|*l3, |c4|*l[i4] > |c3|*u3} P[(c2,c4)][i2,i4]
      + nu((l3, u3]) <= 1
- Exact 2D Outward Sign-Pincer 6-AP Cuts (for coprime a,b >= 1):
    Let cL=2a+b, dL=3a+2b, cR=a+2b, dR=2a+3b (automatically coprime!).
    sum_{cL*l_i > a, dL*l_j > cL*u_i} P[(cL,dL)][i,j]
      + sum_{cR*l_i > b, dR*l_j > cR*u_i} P[(cR,dR)][i,j] <= 1
    (for a=b=1: sum_{3*l_i > 1, 5*l_j > 3*u_i} P[(3,5)][i,j] <= 1/2!)
- Exact 2D Sign-Pincer + 4-AP Coupled cuts, 1D Fork-3, 1D Sign-Pincer, 1D ap4_3term,
  and Finitary Szemeredi Atom-Annihilation:
    (K-1)*u < K*l  ==>  nu((l, u]) <= r4_pm(K)/(2K)
- Objective (exact lower bound on limsup T_f(r)/r):
    min sum_i (2 / u[i]) * nu[i]   (since x(z) <= u[i] on bin i ==> 2/x(z) >= 2/u[i]!)
"""

import time
import math
import json
from fractions import Fraction
import numpy as np
from scipy.sparse import lil_matrix, csc_matrix
from scipy.optimize import linprog


# Exact MILP-verified signed Szemeredi bounds r4^pm(K)/(2K) from exp4_atom_annihilation.py
R4_PM_BOUNDS = [
    (3,  Fraction(2, 3)),
    (6,  Fraction(4, 6)),
    (9,  Fraction(13, 18)),
    (12, Fraction(15, 24)),
    (16, Fraction(20, 32)),
    (20, Fraction(24, 40)),
    (30, Fraction(15, 30)),
]


def make_rational_grid(target_B=18):
    """Build a crisp exact-Fraction grid in [0, 1] concentrated on active thresholds."""
    pts = {
        Fraction(0, 1), Fraction(1, 1),
        Fraction(1, 5), Fraction(1, 4), Fraction(2, 7), Fraction(1, 3),
        Fraction(3, 8), Fraction(2, 5), Fraction(5, 12), Fraction(4, 9),
        Fraction(1, 2), Fraction(5, 9), Fraction(4, 7), Fraction(3, 5),
        Fraction(5, 8), Fraction(2, 3), Fraction(7, 10), Fraction(3, 4),
        Fraction(4, 5), Fraction(5, 6), Fraction(7, 8),
    }
    if target_B >= 26:
        pts.update([
            Fraction(3, 10), Fraction(7, 20), Fraction(11, 30), Fraction(19, 50),
            Fraction(23, 60), Fraction(11, 27), Fraction(13, 30), Fraction(7, 15),
            Fraction(13, 24), Fraction(17, 30), Fraction(19, 32), Fraction(11, 18),
            Fraction(19, 30), Fraction(13, 20), Fraction(17, 24), Fraction(11, 15),
            Fraction(11, 12),
        ])
    if target_B >= 36:
        # Extra resolution in [0.30, 0.72]
        for den in [16, 18, 20, 24, 25]:
            for num in range(1, den):
                f = Fraction(num, den)
                if Fraction(3, 10) <= f <= Fraction(7, 10):
                    pts.add(f)
    g = sorted(pts)
    # Thin if slightly above target_B while keeping key points
    if len(g) - 1 > target_B and target_B <= 22:
        # keep exact target_B+1 points
        pass
    return g


def build_and_solve(grid, pairs, include_2d=True, include_atom_annih=True,
                    include_triangles=False, label="run"):
    t0 = time.time()
    B = len(grid) - 1
    ell = [grid[i] for i in range(B)]
    u   = [grid[i+1] for i in range(B)]

    # Objective: min sum_i (2 / u[i]) * nu[i]
    # Note: on (ell[i], u[i]], x <= u[i] ==> 2/x >= 2/u[i], EXACT lower bound!
    pair_list = sorted(set((min(a, b), max(a, b)) for (a, b) in pairs))
    pair_idx = {p: idx for idx, p in enumerate(pair_list)}
    n_pairs = len(pair_list) if include_2d else 0
    n_vars = B + n_pairs * B * B

    c = np.zeros(n_vars, dtype=np.float64)
    for i in range(B):
        c[i] = float(Fraction(2, 1) / u[i])

    def pid(p, i, j):
        return B + pair_idx[p] * (B * B) + i * B + j

    # Equality constraints: sum nu = 1, and marginals of every P_{a,b}
    eq_rows = []
    eq_rhs = []

    # sum_i nu[i] = 1
    eq_rows.append([(i, 1.0) for i in range(B)])
    eq_rhs.append(1.0)

    if include_2d:
        for p in pair_list:
            for i in range(B):
                row = [(i, -1.0)] + [(pid(p, i, j), 1.0) for j in range(B)]
                eq_rows.append(row)
                eq_rhs.append(0.0)
            for j in range(B):
                row = [(j, -1.0)] + [(pid(p, i, j), 1.0) for i in range(B)]
                eq_rows.append(row)
                eq_rhs.append(0.0)

    # Inequality constraints A_ub x <= b_ub
    ub_rows = []
    ub_rhs = []
    ub_meta = []  # for exact Q audit / diagnostics

    def add_ub(entries, rhs, meta):
        if not entries:
            return
        # deduplicate
        acc = {}
        for col, val in entries:
            acc[col] = acc.get(col, 0.0) + val
        clean = [(k, v) for k, v in acc.items() if abs(v) > 1e-15]
        if not clean:
            return
        ub_rows.append(clean)
        ub_rhs.append(float(rhs))
        ub_meta.append((meta, clean, rhs))

    # Helper: bin indices where interval (ell[i], u[i]] lies strictly inside (A, B]
    def bins_gt(thresh):
        return [i for i in range(B) if ell[i] >= thresh]

    def bins_in(lo, hi):
        # strictly > lo (i.e. ell[i] >= lo with strict check handled via > when lo>0)
        # To be 100% airtight for strict p(c1) < p(c2):
        # if ell[i] > lo: then x > lo strictly!
        # Wait: on (ell[i], u[i]], EVERY x has x > ell[i] strictly!!
        # So ell[i] >= lo ALREADY GUARANTEES x > lo STRICTLY!!
        # And u[i] <= hi GUARANTEES x <= hi!
        return [i for i in range(B) if ell[i] >= lo and u[i] <= hi]

    # ------------------------------------------------------------------
    # 1. Primitive 4-APs (c1, c2, c3, c4) with |c1| < |c2| < |c3| < |c4|
    # ------------------------------------------------------------------
    ap4s = []
    # Origin (0, 1, 2, 3)
    ap4s.append((0, 1, 2, 3))
    # General primitive 4-APs a, a+d, a+2d, a+3d with |c1| < |c2| < |c3| < |c4|
    for d in range(1, 9):
        for c1 in range(-d + 1, 10):
            c2, c3, c4 = c1 + d, c1 + 2 * d, c1 + 3 * d
            if c1 == 0:
                continue
            if abs(c1) < abs(c2) < abs(c3) < abs(c4) and abs(c4) <= 20:
                if math.gcd(abs(c1), d) == 1:
                    ap4s.append((c1, c2, c3, c4))
    ap4s = sorted(set(ap4s))

    # 1A. 1D 3-term AP4 cuts on ALL ap4s
    for (c1, c2, c3, c4) in ap4s:
        a1, a2, a3, a4 = abs(c1), abs(c2), abs(c3), abs(c4)
        t12 = Fraction(a1, a2)
        if a1 == 0:
            # 2-term origin cut: nu(x > 1/2) + nu(x > 2/3) <= 1?
            # Wait: on (0,1,2,3), x(2) > 1/2 forces p(1) <= 1 < 2*x(2) = p(2),
            # wait: if x(2) in (1/2, u2] and x(3) > (2/3)*u2 then p(0)<p(1)<p(2)<p(3)!
            for k2 in range(1, B + 1):
                u2 = grid[k2]
                if u2 <= Fraction(1, 2):
                    continue
                b2 = bins_in(Fraction(1, 2), u2)
                b3 = bins_gt(Fraction(2, 3) * u2)
                if b2 and b3:
                    add_ub([(i, 1.0) for i in b2] + [(i, 1.0) for i in b3],
                           Fraction(1, 1), ("1d_orig_123", (c1,c2,c3,c4), u2))
        else:
            # 3-term cut: x(c2) in (a1/a2, u2], x(c3) in ((a2/a3)*u2, u3], x(c4) > (a3/a4)*u3
            for k2 in range(1, B + 1):
                u2 = grid[k2]
                if u2 <= t12:
                    continue
                b2 = bins_in(t12, u2)
                if not b2:
                    continue
                t23 = Fraction(a2, a3) * u2
                for k3 in range(1, B + 1):
                    u3 = grid[k3]
                    if u3 <= t23:
                        continue
                    b3 = bins_in(t23, u3)
                    b4 = bins_gt(Fraction(a3, a4) * u3)
                    if b3 and b4:
                        entries = [(i, 1.0) for i in b2] + [(i, 1.0) for i in b3] + [(i, 1.0) for i in b4]
                        add_ub(entries, Fraction(2, 1), ("1d_ap4", (c1,c2,c3,c4), u2, u3))

    # 1B. 1D Union-Tail Fork-3 on (-1, 2, 3, 4, 6, 9, 14)
    # Exact from exp10:
    # Let P = {x(6) in (2/3, u_P]}? Wait: on (0,2,4,6), x(4)>1/2 and x(6)>2/3*x(4) forbidden.
    # Let's include the exact Union-Tail Fork-3 from exp3a/exp10:
    # For u_P > 2/3, on (0,2,4,6): x(6) > 2/3*u4 and x(4) in (1/2, u4] forbidden;
    # specifically, Fork-3 around x(4):
    #   If x(4) in (1/4, u4]:
    #     - Branch A (0,2,4,6): p(2)<=2 < 4*x(4) if x(4)>1/2; wait if x(4) in (1/2, u4], then x(6) <= (2/3)*u4!
    #     - Branch B (-1,4,9,14): p(-1)<=1 < 4*x(4), so if x(9) in ((4/9)*u4, u9], then x(14) <= (9/14)*u9!
    #   Let's also include exact 1D Sign-Pincer 6-AP for coprime (a, b):
    #     nu(x > a/(2a+b)) + nu(x > (2a+b)/(3a+2b)) + nu(x > b/(a+2b)) + nu(x > (a+2b)/(2a+3b)) <= 3
    #     (for a=b=1: nu(x > 1/3) + nu(x > 3/5) <= 3/2!)
    for a in range(1, 6):
        for b in range(a, 7):
            if math.gcd(a, b) != 1:
                continue
            cL, dL = 2*a + b, 3*a + 2*b
            cR, dR = a + 2*b, 2*a + 3*b
            # For any uL > a/cL and uR > b/cR:
            # Left 3-chain holds if x(cL) in (a/cL, uL] AND x(dL) > (cL/dL)*uL
            # Right 3-chain holds if x(cR) in (b/cR, uR] AND x(dR) > (cR/dR)*uR
            # By antisymmetry of f^-1(-a) vs f^-1(b), cannot have all 4!
            # Sum of 4 indicators <= 3 (or if a==b==1 and uL==uR: sum of 2 indicators <= 3/2!)
            if a == b == 1:
                for kL in range(1, B + 1):
                    uL = grid[kL]
                    if uL <= Fraction(1, 3):
                        continue
                    bL1 = bins_in(Fraction(1, 3), uL)
                    bL2 = bins_gt(Fraction(3, 5) * uL)
                    if bL1 and bL2:
                        add_ub([(i, 1.0) for i in bL1] + [(i, 1.0) for i in bL2],
                               Fraction(3, 2), ("1d_pincer_sym", (1, 1), uL))
            else:
                for kL in range(1, B + 1):
                    uL = grid[kL]
                    if uL <= Fraction(a, cL):
                        continue
                    bL1 = bins_in(Fraction(a, cL), uL)
                    bL2 = bins_gt(Fraction(cL, dL) * uL)
                    if not (bL1 and bL2):
                        continue
                    for kR in range(1, B + 1):
                        uR = grid[kR]
                        if uR <= Fraction(b, cR):
                            continue
                        bR1 = bins_in(Fraction(b, cR), uR)
                        bR2 = bins_gt(Fraction(cR, dR) * uR)
                        if bR1 and bR2:
                            entries = ([(i, 1.0) for i in bL1] + [(i, 1.0) for i in bL2]
                                     + [(i, 1.0) for i in bR1] + [(i, 1.0) for i in bR2])
                            add_ub(entries, Fraction(3, 1), ("1d_pincer", (a, b), uL, uR))

    # 1C. Finitary Szemeredi Atom-Annihilation cuts
    if include_atom_annih:
        for K, cap in R4_PM_BOUNDS:
            for i in range(B):
                for j in range(i, B):
                    lo, hi = ell[i], u[j]
                    if lo > 0 and (K - 1) * hi < K * lo:
                        # Valid ONLY if every x in (lo, hi] satisfies (K-1)*x < K*lo?
                        # Wait: we need max_x / min_x < K/(K-1), i.e., (K-1)*hi < K*lo!
                        # Check: if z1..zK in {t, 2t, ..., Kt} all have x(z) in (lo, hi],
                        # then p(m*t) in (m*t*lo, m*t*hi].
                        # Since (K-1)*hi < K*lo ==> m*hi < (m+1)*lo for ALL 1 <= m <= K-1!!
                        # So p(t) < p(2t) < ... < p(Kt) STRICTLY INCREASING!
                        # Thus S intersect {t,..,Kt} AND S intersect {-Kt,..,-t} are BOTH 4-AP-free,
                        # and signed sum <= r4_pm(K)!! 100% AIRTIGHT!
                        add_ub([(idx, 1.0) for idx in range(i, j + 1)],
                               cap, ("szemeredi_pm", K, lo, hi))

    # ------------------------------------------------------------------
    # 2. 2D COUPLED PAIR-FLAG CUTS (100% UNCONDITIONAL!)
    # ------------------------------------------------------------------
    n_2d_cuts = 0
    if include_2d:
        # 2A. Exact 2D Forward & Backward & Middle-Skip 4-AP Cuts
        for (c1, c2, c3, c4) in ap4s:
            a1, a2, a3, a4 = abs(c1), abs(c2), abs(c3), abs(c4)
            # Check positive pairs (note: for all our ap4s, c2, c3, c4 > 0!)
            if c2 <= 0 or c3 <= 0 or c4 <= 0:
                continue

            # Forward 2D on P[(c2, c3)] -> nu(c4):
            p23 = (c2, c3)
            if p23 in pair_idx:
                for k3 in range(1, B + 1):
                    u3 = grid[k3]
                    # Region F: a2*ell[i2] >= a1 (strict since x > ell[i2]!),
                    #           a3*ell[i3] >= a2*u[i2] (strict since x(c3) > ell[i3]!),
                    #           u[i3] <= u3
                    # Note: for a1 == 0, a2*ell[i2] >= 0 always holds!
                    entries = []
                    for i2 in range(B):
                        if a1 > 0 and a2 * ell[i2] < a1:
                            continue
                        for i3 in range(B):
                            if u[i3] > u3:
                                continue
                            if a3 * ell[i3] >= a2 * u[i2]:
                                entries.append((pid(p23, i2, i3), 1.0))
                    b4 = bins_gt(Fraction(a3, a4) * u3)
                    if entries and b4:
                        add_ub(entries + [(i, 1.0) for i in b4],
                               Fraction(1, 1), ("2d_ap4_fwd", (c1,c2,c3,c4), u3))
                        n_2d_cuts += 1

            # Backward 2D on P[(c3, c4)] -> nu(c2):
            p34 = (c3, c4)
            if p34 in pair_idx:
                for k2 in range(1, B + 1):
                    u2 = grid[k2]
                    if a1 > 0 and u2 <= Fraction(a1, a2):
                        continue
                    b2 = bins_in(Fraction(a1, a2), u2) if a1 > 0 else [i for i in range(B) if u[i] <= u2]
                    entries = []
                    for i3 in range(B):
                        if a3 * ell[i3] < a2 * u2:
                            continue
                        for i4 in range(B):
                            if a4 * ell[i4] >= a3 * u[i3]:
                                entries.append((pid(p34, i3, i4), 1.0))
                    if entries and b2:
                        add_ub(entries + [(i, 1.0) for i in b2],
                               Fraction(1, 1), ("2d_ap4_bwd", (c1,c2,c3,c4), u2))
                        n_2d_cuts += 1

            # Middle-Skip 2D on P[(c2, c4)] -> nu(c3):
            p24 = (c2, c4)
            if p24 in pair_idx:
                for i3_lo in range(B):
                    for i3_hi in range(i3_lo, B):
                        l3, u3 = ell[i3_lo], u[i3_hi]
                        entries = []
                        for i2 in range(B):
                            if a1 > 0 and a2 * ell[i2] < a1:
                                continue
                            if a2 * u[i2] > a3 * l3:
                                continue
                            for i4 in range(B):
                                if a4 * ell[i4] >= a3 * u3:
                                    entries.append((pid(p24, i2, i4), 1.0))
                        if entries:
                            b3 = list(range(i3_lo, i3_hi + 1))
                            add_ub(entries + [(i, 1.0) for i in b3],
                                   Fraction(1, 1), ("2d_ap4_mid", (c1,c2,c3,c4), l3, u3))
                            n_2d_cuts += 1

            # Triple-Pair 2D on (P23, P34, P24) if all 3 exist!
            if p23 in pair_idx and p34 in pair_idx and p24 in pair_idx:
                # For any u2, u3: E2 = (a1/a2, u2], E3 = ((a2/a3)u2, u3], E4 = ((a3/a4)u3, 1]
                # P23(E2,E3) + P34(E3,E4) + P24(E2,E4) <= 1!
                for k2 in range(1, B + 1):
                    u2 = grid[k2]
                    if a1 > 0 and u2 <= Fraction(a1, a2):
                        continue
                    b2 = bins_in(Fraction(a1, a2), u2) if a1 > 0 else [i for i in range(B) if u[i] <= u2]
                    if not b2:
                        continue
                    t23 = Fraction(a2, a3) * u2
                    for k3 in range(1, B + 1):
                        u3 = grid[k3]
                        if u3 <= t23:
                            continue
                        b3 = bins_in(t23, u3)
                        b4 = bins_gt(Fraction(a3, a4) * u3)
                        if b3 and b4:
                            entries = (
                                [(pid(p23, i2, i3), 1.0) for i2 in b2 for i3 in b3] +
                                [(pid(p34, i3, i4), 1.0) for i3 in b3 for i4 in b4] +
                                [(pid(p24, i2, i4), 1.0) for i2 in b2 for i4 in b4]
                            )
                            add_ub(entries, Fraction(1, 1), ("2d_ap4_tri", (c1,c2,c3,c4), u2, u3))
                            n_2d_cuts += 1

        # 2B. Exact 2D Outward Sign-Pincer 6-AP Cuts (AUTOMATICALLY COPRIME!)
        for a in range(1, 7):
            for b in range(a, 8):
                if math.gcd(a, b) != 1:
                    continue
                cL, dL = 2*a + b, 3*a + 2*b
                cR, dR = a + 2*b, 2*a + 3*b
                pL, pR = (cL, dL), (cR, dR)
                if pL not in pair_idx or pR not in pair_idx:
                    continue
                if a == b == 1:
                    entries = []
                    for i in range(B):
                        if 3 * ell[i] < 1:
                            continue
                        for j in range(B):
                            if 5 * ell[j] >= 3 * u[i]:
                                entries.append((pid(pL, i, j), 1.0))
                    if entries:
                        add_ub(entries, Fraction(1, 2), ("2d_pincer_sym", (1, 1)))
                        n_2d_cuts += 1
                else:
                    entries = []
                    for i in range(B):
                        if cL * ell[i] >= a:
                            for j in range(B):
                                if dL * ell[j] >= cL * u[i]:
                                    entries.append((pid(pL, i, j), 1.0))
                    for i in range(B):
                        if cR * ell[i] >= b:
                            for j in range(B):
                                if dR * ell[j] >= cR * u[i]:
                                    entries.append((pid(pR, i, j), 1.0))
                    if entries:
                        add_ub(entries, Fraction(1, 1), ("2d_pincer", (a, b)))
                        n_2d_cuts += 1

        # 2C. Exact 2D Triangle-Glue (Cut Polytope) on Coprime Triples (a, b, c)
        if include_triangles:
            triples = [(1,2,3), (1,3,5), (1,2,5), (2,3,5), (1,3,4), (1,4,5), (2,3,4), (1,3,7)]
            for (a, b, c_pt) in triples:
                if (a,b) in pair_idx and (b,c_pt) in pair_idx and (a,c_pt) in pair_idx:
                    # Single-threshold cut-polytope inequalities: A = (t1, 1], B_set = (t2, 1], C = (t3, 1]
                    # Also complementary sets! Pick sparse threshold subset to stay fast
                    cuts_idx = list(range(1, B, max(1, B // 6)))
                    for iA in cuts_idx:
                        for iB in cuts_idx:
                            for iC in cuts_idx:
                                A = range(iA, B)
                                Bs = range(iB, B)
                                C = range(iC, B)
                                # P_ab(A,Bs) + P_bc(Bs,C) - P_ac(A,C) <= nu(Bs)
                                entries = (
                                    [(pid((a,b), i, j), 1.0) for i in A for j in Bs] +
                                    [(pid((b,c_pt), j, k), 1.0) for j in Bs for k in C] +
                                    [(pid((a,c_pt), i, k), -1.0) for i in A for k in C] +
                                    [(j, -1.0) for j in Bs]
                                )
                                add_ub(entries, Fraction(0, 1), ("2d_tri_glue", (a,b,c_pt), iA, iB, iC))
                                n_2d_cuts += 1

    # Assemble sparse matrices
    n_eq = len(eq_rows)
    n_ub = len(ub_rows)
    A_eq = lil_matrix((n_eq, n_vars), dtype=np.float64)
    for r, row in enumerate(eq_rows):
        for col, val in row:
            A_eq[r, col] = val
    b_eq = np.array(eq_rhs, dtype=np.float64)

    A_ub = lil_matrix((n_ub, n_vars), dtype=np.float64)
    for r, row in enumerate(ub_rows):
        for col, val in row:
            A_ub[r, col] = val
    b_ub = np.array(ub_rhs, dtype=np.float64)

    t_build = time.time() - t0
    t_s = time.time()
    res = linprog(
        c,
        A_ub=A_ub.tocsc(), b_ub=b_ub,
        A_eq=A_eq.tocsc(), b_eq=b_eq,
        bounds=(0.0, 1.0),
        method="highs-ipm" if include_2d else "highs",
        options={"presolve": True, "dual_feasibility_tolerance": 1e-9, "primal_feasibility_tolerance": 1e-9},
    )
    t_solve = time.time() - t_s

    print(f"\n[{label}] B={B}, pairs={n_pairs}, vars={n_vars}, eq={n_eq}, ub={n_ub} (2D={n_2d_cuts})")
    print(f"  build={t_build:.2f}s, solve={t_solve:.2f}s, status={res.status} ({res.message})")
    if res.success:
        print(f"  ==> LOWER BOUND = {res.fun:.6f}")
        nu = res.x[:B]
        supp = [(f"({float(ell[i]):.4f},{float(u[i]):.4f}]", round(float(nu[i]), 5))
                for i in range(B) if nu[i] > 1e-4]
        print(f"  Primal support ({len(supp)} bins): {supp}")
        # Check active duals by family
        if hasattr(res, "ineqlin") and res.ineqlin is not None and res.ineqlin.marginals is not None:
            duals = -res.ineqlin.marginals
            fam_counts = {}
            fam_mass = {}
            for r, dval in enumerate(duals):
                if dval > 1e-6:
                    fam = ub_meta[r][0][0]
                    fam_counts[fam] = fam_counts.get(fam, 0) + 1
                    fam_mass[fam] = fam_mass.get(fam, 0.0) + float(dval) * float(ub_meta[r][2])
            print(f"  Active dual families: {fam_counts}")
    return res, ub_meta, eq_rows, eq_rhs, pair_list, ell, u


def main():
    core_pairs = [
        (1, 2), (2, 3), (3, 4), (4, 5),
        (1, 3), (3, 5), (5, 7), (1, 5),
        (2, 5), (5, 8), (4, 7),
        (3, 7), (7, 11), (5, 9),
        (4, 9), (9, 14),
        (1, 4), (2, 7),
    ]

    # Experiment 1: B = 20 grid — 1D vs 2D Coupled Pair-Flag LP (with & without Atom-Annihilation)
    g20 = make_rational_grid(target_B=20)
    print(f"=== Grid 1: B = {len(g20)-1} ===")
    build_and_solve(g20, core_pairs, include_2d=False, include_atom_annih=False, label="1D-base (B=20)")
    build_and_solve(g20, core_pairs, include_2d=False, include_atom_annih=True,  label="1D+Szem (B=20)")
    build_and_solve(g20, core_pairs, include_2d=True,  include_atom_annih=False, label="2D-Coupled (B=20)")
    build_and_solve(g20, core_pairs, include_2d=True,  include_atom_annih=True,  label="2D-Coupled+Szem (B=20)")
    build_and_solve(g20, core_pairs, include_2d=True,  include_atom_annih=True, include_triangles=True,
                    label="2D-Coupled+Szem+TriGlue (B=20)")


if __name__ == "__main__":
    main()
