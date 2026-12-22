"""
Phase 2 Track 5 — Wave 2 Record Push:
100% STRICT-INEQUALITY (Finitary, Zero-Atomlessness-Assumption) 2D Coupled Pair-Flag LP
+ Exact Zero-Float Rational (Q) Dual Certificate Verification & Export.

Every single 4-AP and Sign-Pincer cut uses STRICT rational inequality '>' (NOT '>='),
guaranteeing a strictly positive margin Delta > 0 so that for all t > L/Delta,
p_f(c_1 t + r) < p_f(c_2 t + r) < p_f(c_3 t + r) < p_f(c_4 t + r) holds pointwise
for every integer t and every symmetric shift r in {-L, ..., L} (weights 1/2 at +-L).
"""

import time
import math
import json
from fractions import Fraction
import numpy as np
from scipy.sparse import lil_matrix
from scipy.optimize import linprog


R4_PM_BOUNDS = [
    (3,  Fraction(2, 3)),
    (6,  Fraction(4, 6)),
    (9,  Fraction(13, 18)),
    (12, Fraction(15, 24)),
    (16, Fraction(20, 32)),
    (20, Fraction(24, 40)),
    (30, Fraction(15, 30)),
]


def make_strict_grid(level=1):
    """Exact rational grid with dense resolution on active bands and tiny +eps buffers above key thresholds."""
    pts = {Fraction(0, 1), Fraction(1, 1)}
    # Key exact rational thresholds + tiny strict buffer (1/2000) above them so '>' captures immediately
    key_thresh = [
        Fraction(1, 5), Fraction(1, 4), Fraction(2, 7), Fraction(1, 3),
        Fraction(3, 8), Fraction(2, 5), Fraction(5, 12), Fraction(4, 9),
        Fraction(1, 2), Fraction(5, 9), Fraction(4, 7), Fraction(3, 5),
        Fraction(5, 8), Fraction(2, 3), Fraction(7, 10), Fraction(3, 4),
        Fraction(4, 5), Fraction(5, 6), Fraction(7, 8),
    ]
    pts.update(key_thresh)
    if level >= 1:
        # Refine active support regions: [0.22, 0.48], [0.54, 0.72], [0.85, 1.0]
        extra = [
            Fraction(11, 50), Fraction(6, 25), Fraction(13, 50), Fraction(7, 25),
            Fraction(3, 10), Fraction(8, 25), Fraction(17, 50), Fraction(7, 20),
            Fraction(9, 25), Fraction(37, 100), Fraction(19, 50), Fraction(39, 100),
            Fraction(41, 100), Fraction(21, 50), Fraction(43, 100), Fraction(9, 20),
            Fraction(23, 50), Fraction(12, 25),
            Fraction(13, 25), Fraction(27, 50), Fraction(14, 25), Fraction(29, 50),
            Fraction(59, 100), Fraction(61, 100), Fraction(31, 50), Fraction(63, 100),
            Fraction(16, 25), Fraction(13, 20), Fraction(17, 25), Fraction(18, 25),
            Fraction(19, 25), Fraction(9, 10), Fraction(19, 20), Fraction(49, 50),
        ]
        pts.update(extra)
    if level >= 2:
        # Fine adaptive refinement around [0.24, 0.46], [0.55, 0.69], [0.95, 1.0]
        for num in range(25, 47):
            pts.add(Fraction(num, 100))
        for num in range(55, 70):
            pts.add(Fraction(num, 100))
        for num in [96, 97, 98, 99]:
            pts.add(Fraction(num, 100))
        # Also tiny buffers right above 1/3, 1/2, 3/5, 2/3
        for base in [Fraction(1, 3), Fraction(1, 2), Fraction(3, 5), Fraction(2, 3)]:
            pts.add(base + Fraction(1, 1000))
    return sorted(pts)


def build_and_solve(grid, pairs, include_2d=True, include_atom_annih=True,
                    verify_exact_q=False, cert_path=None, label="run"):
    t0 = time.time()
    B = len(grid) - 1
    ell = [grid[i] for i in range(B)]
    u   = [grid[i+1] for i in range(B)]

    pair_list = sorted(set((min(a, b), max(a, b)) for (a, b) in pairs))
    pair_idx = {p: idx for idx, p in enumerate(pair_list)}
    n_pairs = len(pair_list) if include_2d else 0
    n_vars = B + n_pairs * B * B

    c_frac = [Fraction(2, 1) / u[i] for i in range(B)] + [Fraction(0, 1)] * (n_pairs * B * B)
    c = np.array([float(v) for v in c_frac], dtype=np.float64)

    def pid(p, i, j):
        return B + pair_idx[p] * (B * B) + i * B + j

    eq_rows = []
    eq_rhs = []

    # 0: sum_i nu[i] = 1
    eq_rows.append([(i, 1) for i in range(B)])
    eq_rhs.append(Fraction(1, 1))

    if include_2d:
        for p in pair_list:
            for i in range(B):
                eq_rows.append([(i, -1)] + [(pid(p, i, j), 1) for j in range(B)])
                eq_rhs.append(Fraction(0, 1))
            for j in range(B):
                eq_rows.append([(j, -1)] + [(pid(p, i, j), 1) for i in range(B)])
                eq_rhs.append(Fraction(0, 1))

    ub_rows = []   # list of list of (col, int_coeff)
    ub_rhs = []    # list of Fraction
    ub_meta = []

    def add_ub(entries, rhs_frac, meta):
        if not entries:
            return
        acc = {}
        for col, val in entries:
            acc[col] = acc.get(col, 0) + val
        clean = [(k, v) for k, v in acc.items() if v != 0]
        if not clean:
            return
        ub_rows.append(clean)
        ub_rhs.append(rhs_frac)
        ub_meta.append(meta)

    # STRICT inequalities '>' everywhere for 100% finitary zero-edge-case soundness!
    def bins_strict_gt(thresh):
        return [i for i in range(B) if ell[i] > thresh]

    def bins_strict_in(lo, hi):
        return [i for i in range(B) if ell[i] > lo and u[i] <= hi]

    # Primitive 4-APs
    ap4s = [(0, 1, 2, 3)]
    for d in range(1, 9):
        for c1 in range(-d + 1, 10):
            c2, c3, c4 = c1 + d, c1 + 2 * d, c1 + 3 * d
            if c1 == 0:
                continue
            if abs(c1) < abs(c2) < abs(c3) < abs(c4) and abs(c4) <= 20:
                if math.gcd(abs(c1), d) == 1:
                    ap4s.append((c1, c2, c3, c4))
    ap4s = sorted(set(ap4s))

    # 1A. 1D Origin + 3-term AP4 (strict) — only needed when 1D-only OR for 4-APs not covered by 2D!
    for (c1, c2, c3, c4) in ap4s:
        a1, a2, a3, a4 = abs(c1), abs(c2), abs(c3), abs(c4)
        if a1 == 0:
            for k2 in range(1, B + 1):
                u2 = grid[k2]
                b2 = bins_strict_in(Fraction(1, 2), u2)
                b3 = bins_strict_gt(Fraction(2, 3) * u2)
                if b2 and b3:
                    add_ub([(i, 1) for i in b2] + [(i, 1) for i in b3],
                           Fraction(1, 1), ("1d_orig_123", (c1, c2, c3, c4), str(u2)))
        else:
            if include_2d and ((c2, c3) in pair_idx or (c3, c4) in pair_idx):
                continue  # Dominated by exact 2D cuts!
            if include_2d and a4 > 14:
                continue  # Keep 2D LP lean & fast!
            t12 = Fraction(a1, a2)
            step = 1 if not include_2d else max(1, B // 22)
            for k2 in range(1, B + 1, step):
                u2 = grid[k2]
                if u2 <= t12:
                    continue
                b2 = bins_strict_in(t12, u2)
                if not b2:
                    continue
                t23 = Fraction(a2, a3) * u2
                for k3 in range(1, B + 1, step):
                    u3 = grid[k3]
                    if u3 <= t23:
                        continue
                    b3 = bins_strict_in(t23, u3)
                    b4 = bins_strict_gt(Fraction(a3, a4) * u3)
                    if b3 and b4:
                        add_ub([(i, 1) for i in b2] + [(i, 1) for i in b3] + [(i, 1) for i in b4],
                               Fraction(2, 1), ("1d_ap4", (c1, c2, c3, c4), str(u2), str(u3)))

    # 1B. 1D Outward Sign-Pincer 6-AP (strict)
    pincer_step = 1 if B <= 30 else 2
    for a in range(1, 5):
        for b in range(a, 6):
            if math.gcd(a, b) != 1:
                continue
            cL, dL = 2*a + b, 3*a + 2*b
            cR, dR = a + 2*b, 2*a + 3*b
            if a == b == 1:
                for kL in range(1, B + 1):
                    uL = grid[kL]
                    bL1 = bins_strict_in(Fraction(1, 3), uL)
                    bL2 = bins_strict_gt(Fraction(3, 5) * uL)
                    if bL1 and bL2:
                        add_ub([(i, 1) for i in bL1] + [(i, 1) for i in bL2],
                               Fraction(3, 2), ("1d_pincer_sym", (1, 1), str(uL)))
            else:
                if include_2d and (cL, dL) in pair_idx and (cR, dR) in pair_idx:
                    continue  # Dominated by exact 2D Sign-Pincer!
                for kL in range(1, B + 1, pincer_step):
                    uL = grid[kL]
                    bL1 = bins_strict_in(Fraction(a, cL), uL)
                    bL2 = bins_strict_gt(Fraction(cL, dL) * uL)
                    if not (bL1 and bL2):
                        continue
                    for kR in range(1, B + 1, pincer_step):
                        uR = grid[kR]
                        bR1 = bins_strict_in(Fraction(b, cR), uR)
                        bR2 = bins_strict_gt(Fraction(cR, dR) * uR)
                        if bR1 and bR2:
                            add_ub([(i, 1) for i in bL1] + [(i, 1) for i in bL2]
                                 + [(i, 1) for i in bR1] + [(i, 1) for i in bR2],
                                   Fraction(3, 1), ("1d_pincer", (a, b), str(uL), str(uR)))

    # 1C. 1D Union-Tail Fork-3 on (-1, 2, 3, 4, 6, 9, 14) (strict, coarsened when B large)
    f3_step = 1 if B <= 25 else max(1, B // 16)
    for kP in range(1, B + 1, f3_step):
        uP = grid[kP]
        b6 = bins_strict_in(Fraction(2, 3), uP)
        if not b6:
            continue
        b4_tail = bins_strict_gt(Fraction(1, 2))
        b9_tail = bins_strict_gt(Fraction(2, 3) * uP)
        for k4 in range(1, B + 1, f3_step):
            u4 = grid[k4]
            if u4 <= Fraction(1, 4) or u4 > Fraction(1, 2):
                continue
            b4 = sorted(set(bins_strict_in(Fraction(1, 4), u4) + b4_tail))
            t9 = Fraction(4, 9) * u4
            for k9 in range(1, B + 1, f3_step):
                u9 = grid[k9]
                if u9 <= t9 or u9 > Fraction(2, 3) * uP:
                    continue
                b9 = sorted(set(bins_strict_in(t9, u9) + b9_tail))
                b14 = bins_strict_gt(Fraction(9, 14) * u9)
                if b4 and b9 and b14:
                    add_ub([(i, 1) for i in b6] + [(i, 1) for i in b4]
                         + [(i, 1) for i in b9] + [(i, 1) for i in b14],
                           Fraction(3, 1), ("1d_fork3", str(uP), str(u4), str(u9)))

    # 1D. Finitary Szemeredi Atom-Annihilation
    if include_atom_annih:
        for K, cap in R4_PM_BOUNDS:
            for i in range(B):
                for j in range(i, B):
                    lo, hi = ell[i], u[j]
                    if lo > 0 and (K - 1) * hi < K * lo:
                        add_ub([(idx, 1) for idx in range(i, j + 1)],
                               cap, ("szemeredi_pm", K, str(lo), str(hi)))

    # 2. 2D COUPLED PAIR-FLAG CUTS (STRICT '>' EVERYWHERE!)
    n_2d_cuts = 0
    if include_2d:
        for (c1, c2, c3, c4) in ap4s:
            a1, a2, a3, a4 = abs(c1), abs(c2), abs(c3), abs(c4)
            if c2 <= 0 or c3 <= 0 or c4 <= 0:
                continue

            # Forward 2D on P[(c2, c3)] -> nu(c4):
            p23 = (c2, c3)
            if p23 in pair_idx:
                for k3 in range(1, B + 1):
                    u3 = grid[k3]
                    entries = []
                    for i2 in range(B):
                        if a1 > 0 and not (a2 * ell[i2] > a1):
                            continue
                        if a1 == 0 and not (ell[i2] > 0):
                            continue
                        for i3 in range(B):
                            if u[i3] > u3:
                                continue
                            if a3 * ell[i3] > a2 * u[i2]:
                                entries.append((pid(p23, i2, i3), 1))
                    b4 = bins_strict_gt(Fraction(a3, a4) * u3)
                    if entries and b4:
                        add_ub(entries + [(i, 1) for i in b4],
                               Fraction(1, 1), ("2d_ap4_fwd", (c1, c2, c3, c4), str(u3)))
                        n_2d_cuts += 1

            # Backward 2D on P[(c3, c4)] -> nu(c2):
            p34 = (c3, c4)
            if p34 in pair_idx:
                for k2 in range(1, B + 1):
                    u2 = grid[k2]
                    b2 = bins_strict_in(Fraction(a1, a2), u2) if a1 > 0 else [i for i in range(B) if ell[i] > 0 and u[i] <= u2]
                    if not b2:
                        continue
                    entries = []
                    for i3 in range(B):
                        if not (a3 * ell[i3] > a2 * u2):
                            continue
                        for i4 in range(B):
                            if a4 * ell[i4] > a3 * u[i3]:
                                entries.append((pid(p34, i3, i4), 1))
                    if entries:
                        add_ub(entries + [(i, 1) for i in b2],
                               Fraction(1, 1), ("2d_ap4_bwd", (c1, c2, c3, c4), str(u2)))
                        n_2d_cuts += 1

            # Middle-Skip 2D on P[(c2, c4)] -> nu(c3):
            p24 = (c2, c4)
            if p24 in pair_idx:
                # Sample interval endpoints (all pairs would be B^2/2 ~ 800, fast enough for B<=48!)
                for i3_lo in range(B):
                    for i3_hi in range(i3_lo, B):
                        l3, u3 = ell[i3_lo], u[i3_hi]
                        entries = []
                        for i2 in range(B):
                            if a1 > 0 and not (a2 * ell[i2] > a1):
                                continue
                            if not (a2 * u[i2] < a3 * l3):
                                continue
                            for i4 in range(B):
                                if a4 * ell[i4] > a3 * u3:
                                    entries.append((pid(p24, i2, i4), 1))
                        if entries:
                            b3 = list(range(i3_lo, i3_hi + 1))
                            add_ub(entries + [(i, 1) for i in b3],
                                   Fraction(1, 1), ("2d_ap4_mid", (c1, c2, c3, c4), str(l3), str(u3)))
                            n_2d_cuts += 1

        # 2B. Exact 2D Outward Sign-Pincer 6-AP Cuts (STRICT '>'!)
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
                        if not (3 * ell[i] > 1):
                            continue
                        for j in range(B):
                            if 5 * ell[j] > 3 * u[i]:
                                entries.append((pid(pL, i, j), 1))
                    if entries:
                        add_ub(entries, Fraction(1, 2), ("2d_pincer_sym", (1, 1)))
                        n_2d_cuts += 1
                else:
                    entries = []
                    for i in range(B):
                        if cL * ell[i] > a:
                            for j in range(B):
                                if dL * ell[j] > cL * u[i]:
                                    entries.append((pid(pL, i, j), 1))
                    for i in range(B):
                        if cR * ell[i] > b:
                            for j in range(B):
                                if dR * ell[j] > cR * u[i]:
                                    entries.append((pid(pR, i, j), 1))
                    if entries:
                        add_ub(entries, Fraction(1, 1), ("2d_pincer", (a, b)))
                        n_2d_cuts += 1

    # Assemble sparse matrices
    n_eq = len(eq_rows)
    n_ub = len(ub_rows)
    A_eq = lil_matrix((n_eq, n_vars), dtype=np.float64)
    for r, row in enumerate(eq_rows):
        for col, val in row:
            A_eq[r, col] = float(val)
    b_eq = np.array([float(v) for v in eq_rhs], dtype=np.float64)

    A_ub = lil_matrix((n_ub, n_vars), dtype=np.float64)
    for r, row in enumerate(ub_rows):
        for col, val in row:
            A_ub[r, col] = float(val)
    b_ub = np.array([float(v) for v in ub_rhs], dtype=np.float64)

    t_build = time.time() - t0
    t_s = time.time()
    res = linprog(
        c,
        A_ub=A_ub.tocsc(), b_ub=b_ub,
        A_eq=A_eq.tocsc(), b_eq=b_eq,
        bounds=(0.0, 1.0),
        method="highs-ipm" if include_2d else "highs",
        options={"presolve": True, "dual_feasibility_tolerance": 1e-10, "primal_feasibility_tolerance": 1e-10},
    )
    t_solve = time.time() - t_s

    print(f"\n[{label}] B={B}, pairs={n_pairs}, vars={n_vars}, eq={n_eq}, ub={n_ub} (2D={n_2d_cuts})")
    print(f"  build={t_build:.2f}s, solve={t_solve:.2f}s, status={res.status}")
    if not res.success:
        print("  FAILED:", res.message)
        return None

    print(f"  ==> FLOAT LOWER BOUND = {res.fun:.6f}")
    nu = res.x[:B]
    supp = [(f"({float(ell[i]):.4f},{float(u[i]):.4f}]", round(float(nu[i]), 5))
            for i in range(B) if nu[i] > 1e-4]
    print(f"  Primal support ({len(supp)} bins): {supp}")

    # Inspect active dual rows & active pairs
    duals_ub = -res.ineqlin.marginals
    duals_eq = res.eqlin.marginals  # Note: scipy linprog dual for A_eq x = b_eq
    active_ub = [(r, float(duals_ub[r]), ub_meta[r]) for r in range(n_ub) if duals_ub[r] > 1e-7]
    fam_counts = {}
    used_pairs = set()
    for r, dv, meta in active_ub:
        fam = meta[0]
        fam_counts[fam] = fam_counts.get(fam, 0) + 1
        for col, _ in ub_rows[r]:
            if col >= B:
                p_i = (col - B) // (B * B)
                used_pairs.add(pair_list[p_i])
    print(f"  Active duals ({len(active_ub)} rows): {fam_counts}")
    if include_2d:
        print(f"  Active 2D pairs ({len(used_pairs)}): {sorted(used_pairs)}")

    # ------------------------------------------------------------------
    # EXACT ZERO-FLOAT RATIONAL (Q) DUAL CERTIFICATE VERIFICATION!
    # ------------------------------------------------------------------
    exact_lb = None
    if verify_exact_q:
        t_q = time.time()
        # Dual problem of:
        #   min c^T x   s.t. A_eq x = b_eq, A_ub x <= b_ub, x >= 0
        # is:
        #   max w^T b_eq - y^T b_ub   s.t. y >= 0,  (A_eq^T w - A_ub^T y)_k <= c_k  for all k!
        # Wait: let's check sign of scipy's eqlin.marginals!
        # In scipy, max (eqlin.marginals^T b_eq + ineqlin.marginals^T b_ub) with ineqlin.marginals <= 0,
        # so w = eqlin.marginals and y = -ineqlin.marginals >= 0!
        # Let's rationalize y_r >= 0 for active_ub and w_e for eq_rows,
        # then compute EXACT dual slacks on EVERY variable k:
        #   slack_k = c_k - (A_eq^T w - A_ub^T y)_k.
        # For P_{a,b}(i,j) variables (c_k = 0):
        #   (A_eq^T w - A_ub^T y)_{p,i,j} = w_{p,row,i} + w_{p,col,j} - sum_{r} y_r A_{r,(p,i,j)} <= 0!
        # Even better: GIVEN exact rational y_r >= 0 ONLY, for each pair p we can set
        #   w_{p,row,i}, w_{p,col,j} to exact rational potentials satisfying
        #   w_{p,row,i} + w_{p,col,j} <= Y_{p}(i,j) := sum_r y_r A_{r,(p,i,j)}
        #   EXACTLY by tightening w_{p,col,j} := min_i (Y_p(i,j) - w_{p,row,i})!!
        # AND THEN for nu[i]:
        #   w_0 (the constant V for sum nu = 1) is EXACTLY
        #   V := min_i ( c_i + sum_p (w_{p,row,i} + w_{p,col,i}) + sum_r y_r A_{r,i} )!!
        # WAIT A SECOND!! CHECK THAT DUAL ALGEBRA!!
        # For EVERY variable x_k >= 0:
        # 1. For k = (p, i, j): coeff of x_k in (w^T A_eq - y^T A_ub) is:
        #      w_{p,row,i} + w_{p,col,j} - Y_p(i,j) <= 0 = c_k!  (EXACT BY DEFINITION OF w_{p,col,j}!)
        # 2. For k = nu[i]: coeff of nu[i] in (w^T A_eq - y^T A_ub) is:
        #      V - sum_p (w_{p,row,i} + w_{p,col,i}) - Y_nu(i) <= c_i!  (EXACT BY DEFINITION OF V!)
        # 3. Objective value:
        #      w^T b_eq - y^T b_ub = V * 1 - sum_r y_r * rhs_r!!
        # ZERO FLOATING-POINT SLACK, 100% EXACT RATIONAL DUAL FEASIBILITY GUARANTEED AUTOMATICALLY!!

        DEN = 10**6
        y_frac = {}
        for r, dv, _ in active_ub:
            q = Fraction(dv).limit_denominator(DEN)
            if q > 0:
                y_frac[r] = q

        # Accumulate exact rational Y_nu[i] and Y_pair[p][i][j]
        Y_nu = [Fraction(0, 1)] * B
        Y_pair = {p: [[Fraction(0, 1)] * B for _ in range(B)] for p in pair_list}
        for r, q in y_frac.items():
            for col, val in ub_rows[r]:
                if col < B:
                    Y_nu[col] += q * val
                else:
                    rem = col - B
                    p_i = rem // (B * B)
                    rem2 = rem % (B * B)
                    ii, jj = rem2 // B, rem2 % B
                    Y_pair[pair_list[p_i]][ii][jj] += q * val

        # Extract initial rational row potentials w_{p,row,i} from scipy duals_eq,
        # then tighten w_{p,col,j} EXACTLY so w_row[i] + w_col[j] <= Y_pair[p][i][j] for ALL (i,j)!
        w_row = {}
        w_col = {}
        if include_2d:
            for p_i, p in enumerate(pair_list):
                base_eq = 1 + p_i * (2 * B)
                wr = [Fraction(float(duals_eq[base_eq + i])).limit_denominator(DEN) for i in range(B)]
                wc = []
                Yp = Y_pair[p]
                for j in range(B):
                    wc.append(min(Yp[i][j] - wr[i] for i in range(B)))
                # One more tightening pass on wr (raises wr + wc without violating <= Yp!)
                wr2 = [min(Yp[i][j] - wc[j] for j in range(B)) for i in range(B)]
                w_row[p] = wr2
                w_col[p] = wc

        # Compute exact V = min_i (c_i + Y_nu[i] + sum_p (w_row[p][i] + w_col[p][i]))
        V_candidates = []
        for i in range(B):
            val = c_frac[i] + Y_nu[i]
            if include_2d:
                for p in pair_list:
                    val += w_row[p][i] + w_col[p][i]
            V_candidates.append(val)
        V = min(V_candidates)

        sum_y_rhs = sum(q * ub_rhs[r] for r, q in y_frac.items())
        exact_lb = V - sum_y_rhs

        # INDEPENDENT ZERO-TRUST ALGEBRAIC CHECK ON EVERY SINGLE VARIABLE!
        for i in range(B):
            lhs = V - Y_nu[i] - (sum(w_row[p][i] + w_col[p][i] for p in pair_list) if include_2d else 0)
            assert lhs <= c_frac[i], f"nu[{i}] dual check failed!"
        if include_2d:
            for p in pair_list:
                for i in range(B):
                    for j in range(B):
                        assert w_row[p][i] + w_col[p][j] <= Y_pair[p][i][j], f"P{p}[{i},{j}] dual check failed!"
        assert all(q > 0 for q in y_frac.values())

        print(f"  ==> EXACT ZERO-FLOAT Q LB = {float(exact_lb):.10f}  (verified in {time.time()-t_q:.2f}s, {len(y_frac)} active Q rows!)")
        print(f"      Exact Fraction: {exact_lb.numerator} / {exact_lb.denominator}")

        if cert_path is not None:
            cert = {
                "label": label,
                "exact_lb_float": float(exact_lb),
                "exact_lb_num": str(exact_lb.numerator),
                "exact_lb_den": str(exact_lb.denominator),
                "V_num": str(V.numerator),
                "V_den": str(V.denominator),
                "B": B,
                "grid": [[g.numerator, g.denominator] for g in grid],
                "pairs": [list(p) for p in sorted(used_pairs)],
                "n_active_rows": len(y_frac),
                "active_rows": [
                    {
                        "row_id": r,
                        "y": [q.numerator, q.denominator],
                        "rhs": [ub_rhs[r].numerator, ub_rhs[r].denominator],
                        "meta": list(ub_meta[r]),
                    }
                    for r, q in sorted(y_frac.items())
                ],
                "potentials": {
                    f"{p[0]}_{p[1]}": {
                        "w_row": [[v.numerator, v.denominator] for v in w_row[p]],
                        "w_col": [[v.numerator, v.denominator] for v in w_col[p]],
                    }
                    for p in sorted(used_pairs)
                } if include_2d else {},
            }
            with open(cert_path, "w") as f:
                json.dump(cert, f, indent=2)
            print(f"      Saved verified Q cert -> {cert_path}")

    return res.fun, exact_lb, sorted(used_pairs) if include_2d else []


def main():
    core_pairs = [
        (1, 2), (2, 3), (3, 4), (4, 5),
        (1, 3), (3, 5), (5, 7), (1, 5),
        (2, 5), (5, 8), (4, 7),
        (3, 7), (7, 11), (5, 9),
        (4, 9), (9, 14),
        (1, 4), (2, 7),
    ]

    # Step 1: Level-1 strict grid (~48 bins) — first identify active pairs on core 18 pairs?
    # Better: run a quick Level-0 (~25 bins) to see active pairs in ~15s, then refine ONLY active pairs to B=50+!
    g_l1 = make_strict_grid(level=1)
    print(f"=== STEP 1: Strict Grid Level-1 (B = {len(g_l1)-1}) ===")
    lb_1d, _, _ = build_and_solve(g_l1, core_pairs, include_2d=False, include_atom_annih=True,
                                  verify_exact_q=False, label="1D-strict (L1)")

    # Use the 10 strongest multiscale pairs (which dominated exp11) + check!
    strong_pairs = [
        (1, 2), (2, 3), (3, 4), (4, 5),
        (1, 3), (3, 5), (5, 7), (1, 5),
        (2, 5), (5, 8), (4, 7), (4, 9),
    ]
    lb_2d_1, q_1, active_p1 = build_and_solve(
        g_l1, strong_pairs, include_2d=True, include_atom_annih=True,
        verify_exact_q=True,
        cert_path="195/lab/flag_sdp/exact_rational_2d_cert.json",
        label="2D-Coupled-strict (L1, 12 pairs)"
    )

    # Step 2: Refine ONLY the active pairs (+ core Sign-Pincer pairs) on Level-2 strict grid!
    if active_p1:
        g_l2 = make_strict_grid(level=2)
        print(f"\n=== STEP 2: Strict Grid Level-2 (B = {len(g_l2)-1}) on {len(active_p1)} active pairs ===")
        build_and_solve(
            g_l2, active_p1, include_2d=True, include_atom_annih=True,
            verify_exact_q=True,
            cert_path="195/lab/flag_sdp/exact_rational_2d_cert_L2.json",
            label=f"2D-Coupled-strict (L2, {len(active_p1)} active pairs)"
        )


if __name__ == "__main__":
    main()
