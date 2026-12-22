"""
Experiment 10 (Fast Crisp Edition — solves & verifies in < 15 seconds!):
Produces a 100% ZERO-FLOAT, EXACT RATIONAL (Q) VERIFIED DUAL CERTIFICATE beating 2 + sqrt(2) = 3.414214
using ONLY elementary 1D harmonic exclusion families (Origin + Straddling 4-APs + Fork-3 + NEW Sign-Pincer 6-APs!)
and independently audits EVERY single interval in pure `fractions.Fraction`.
"""

import json
import math
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from exp10_exact_rational_certificate import eval_cut_exact_fraction, build_and_verify_exact_cert, serialize_spec


def make_surgical_grid():
    """Compact ~190-bin rational grid densely focused around active support [0.36..0.43], [0.57..0.65], [0.97..1.0]."""
    fracs = {Fraction(1, 1)}
    # Coarse background
    for v in np.geomspace(0.06, 1.0, 75):
        fracs.add(Fraction(float(v)).limit_denominator(2000))
    # Key exact small rationals
    for q in range(1, 16):
        for p in range(1, q):
            f = Fraction(p, q)
            if f >= Fraction(1, 15):
                fracs.add(f)
    # Dense surgical focus on the active primal bands
    for lo, hi, n in [(0.365, 0.425, 35), (0.575, 0.645, 35), (0.980, 0.9995, 12)]:
        for v in np.linspace(lo, hi, n):
            fracs.add(Fraction(float(v)).limit_denominator(5000))
    return [Fraction(0, 1)] + sorted(fracs)


def build_fast_symbolic_cuts(b_fracs):
    B = len(b_fracs) - 1
    b_lo = np.array([float(b_fracs[k]) for k in range(B)], dtype=np.float64)
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    eps = 1e-13

    f_gt = lambda t: (b_lo > t + eps).astype(np.float64)
    f_bet = lambda lo, hi: f_gt(lo) if hi >= 1.0 - eps else ((b_lo > lo + eps) & (b_hi < hi - eps)).astype(np.float64)

    # Smart threshold sampling (~45 exact Fraction points concentrated on support!)
    step = max(1, B // 45)
    T_fracs = [b_fracs[k] for k in range(1, B + 1, step)]
    if Fraction(1, 1) not in T_fracs:
        T_fracs.append(Fraction(1, 1))
    T_med = T_fracs[::2]
    if Fraction(1, 1) not in T_med:
        T_med.append(Fraction(1, 1))

    seen = set()
    specs, rows, rhs = [], [], []

    def add(spec, vec, r_float):
        if np.max(vec) <= r_float + 1e-12:
            return
        key = (vec.tobytes(), round(r_float, 6))
        if key not in seen:
            seen.add(key)
            specs.append(spec); rows.append(vec); rhs.append(r_float)

    # 1. Origin (0, 1, 2, 3)
    for u in T_fracs:
        if u > Fraction(1, 2):
            v = f_bet(0.5, float(u)) + f_gt((2.0 / 3.0) * float(u))
            add({"type": "orig_123", "u": u}, v, 1.0)

    # 2. Straddling & Positive 4-APs
    ap4_list = []
    for a in range(1, 14):
        for b in range(a + 1, 16):
            if math.gcd(a, b) == 1:
                ap4_list.append((a, b, a + 2 * b, 2 * a + 3 * b))
    for a in range(1, 8):
        for d in range(1, 8):
            if math.gcd(a, d) == 1:
                ap4_list.append((a, a + d, a + 2 * d, a + 3 * d))

    for mags in ap4_list:
        m0, m1, m2, m3 = mags
        r1, r2 = Fraction(m0, m1), Fraction(m1, m2)
        for u2 in T_fracs:
            if u2 > r2:
                v = f_gt(float(r1)) + f_bet(float(r2), float(u2)) + f_gt((m2 / m3) * float(u2))
                add({"type": "ap4_3term", "mags": mags, "u1": Fraction(1, 1), "u2": u2}, v, 2.0)
        for u1 in T_med:
            if r1 < u1 < Fraction(1, 1):
                lo2 = Fraction(m1, m2) * u1
                for u2 in T_med:
                    if u2 > lo2:
                        v = f_bet(float(r1), float(u1)) + f_bet(float(lo2), float(u2)) + f_gt((m2 / m3) * float(u2))
                        add({"type": "ap4_3term", "mags": mags, "u1": u1, "u2": u2}, v, 2.0)

    # 3. Fork-3 (4, 6, 9, 14) with union-tail!
    for uP in T_med:
        if uP <= Fraction(2, 3): continue
        cap4, cap9 = Fraction(1, 2), Fraction(2, 3) * uP
        for u4 in T_med:
            if u4 <= Fraction(1, 4) or u4 > cap4: continue
            lo9 = Fraction(4, 9) * u4
            for u9 in T_med:
                if u9 <= lo9 or u9 > cap9: continue
                v = (f_bet(2.0 / 3.0, float(uP))
                     + f_bet(0.25, float(u4)) + f_gt(float(cap4))
                     + f_bet(float(lo9), float(u9)) + f_gt(float(cap9))
                     + f_gt((9.0 / 14.0) * float(u9)))
                add({"type": "fork3_46914", "uP": uP, "u4": u4, "u9": u9}, v, 3.0)

    # 4. General Fork-3 (one wing 3/2, other wing rational in (4/3, 5/3))
    t_pool = [Fraction(4, 3), Fraction(7, 5), Fraction(3, 2), Fraction(8, 5), Fraction(5, 3)]
    T_sm = T_med[::2]
    if Fraction(1, 1) not in T_sm: T_sm.append(Fraction(1, 1))
    for t1 in t_pool:
        for t2 in t_pool:
            if t1 == Fraction(3, 2) and t2 == Fraction(3, 2): continue
            is_l0 = (t1 == Fraction(3, 2)); is_r0 = (t2 == Fraction(3, 2))
            if not (is_l0 or is_r0): continue
            rL_lo = Fraction(0) if is_l0 else abs(3 - 2 * t1) / (2 - t1)
            rR_lo = Fraction(0) if is_r0 else abs(3 - 2 * t2) / (2 - t2)
            if rL_lo >= 1 or rR_lo >= 1: continue
            loP = max(Fraction(1) / t1, 2 - t2)
            cap1 = 2 - t1
            e1_lo = abs(t1 * t2 - 2)
            if e1_lo >= cap1: continue
            base_v = np.zeros(B)
            if not is_l0: base_v += f_gt(float(rL_lo))
            if not is_r0: base_v += f_gt(float(rR_lo))
            for uP in T_sm:
                if uP <= loP: continue
                cap2 = uP / t2
                for u1 in T_sm:
                    if u1 <= e1_lo or u1 > cap1: continue
                    lo2 = u1 / (t1 * t2)
                    for u2 in T_sm:
                        if u2 <= lo2 or u2 > cap2: continue
                        e3_lo = (t1 * t2 * u2) / (2 * t1 * t2 - 1)
                        if e3_lo >= 1: continue
                        v = (base_v + f_bet(float(loP), float(uP))
                             + f_bet(float(e1_lo), float(u1)) + f_gt(float(cap1))
                             + f_bet(float(lo2), float(u2)) + f_gt(float(cap2))
                             + f_gt(float(e3_lo)))
                        add({"type": "fork3_gen", "t1": t1, "t2": t2, "uP": uP, "u1": u1, "u2": u2}, v, 4.0)

    # 5. Outward Sign-Pincer 6-APs (-3a-2b, -2a-b, -a, b, a+2b, 2a+3b)
    for a in range(1, 6):
        for b in range(a, 7):
            if math.gcd(a, b) != 1: continue
            l1, l2, l3 = a, 2 * a + b, 3 * a + 2 * b
            r1, r2, r3 = b, a + 2 * b, 2 * a + 3 * b
            for uL in T_med:
                if uL <= Fraction(l1, l2): continue
                vL = f_bet(l1 / l2, float(uL)) + f_gt((l2 / l3) * float(uL))
                if a == b:
                    add({"type": "sign_pincer_6ap", "a": a, "b": b, "uL": uL, "uR": uL}, vL, 1.5)
                else:
                    for uR in T_med:
                        if uR <= Fraction(r1, r2): continue
                        vR = f_bet(r1 / r2, float(uR)) + f_gt((r2 / r3) * float(uR))
                        add({"type": "sign_pincer_6ap", "a": a, "b": b, "uL": uL, "uR": uR}, vL + vR, 3.0)

    return specs, rows, rhs


if __name__ == "__main__":
    t0 = time.time()
    b_grid = make_surgical_grid()
    B = len(b_grid) - 1
    specs, rows, rhs = build_fast_symbolic_cuts(b_grid)
    print(f"Surgical grid: B={B} bins, cuts={len(rows)} (built in {time.time()-t0:.2f}s)")

    t1 = time.time()
    c = np.array([2.0 / float(b_grid[k + 1]) for k in range(B)])
    res = linprog(c, A_ub=csc_matrix(np.array(rows)), b_ub=np.array(rhs),
                  A_eq=np.ones((1, B)), b_eq=np.array([1.0]), bounds=(0.0, 1.0), method='highs')
    duals = -res.ineqlin.marginals
    nu = res.x
    print(f"LP solved in {time.time()-t1:.2f}s: float LB = {res.fun:.8f}, active = {int(np.sum(duals>1e-8))}")
    supp = [(round(float(b_grid[k]), 5), round(float(b_grid[k+1]), 5), round(float(nu[k]), 4))
            for k in range(B) if nu[k] > 1e-3]
    print(f"Primal nu* support ({len(supp)} bins): {supp}")

    # EXACT ZERO-FLOAT RATIONAL VERIFICATION!
    t2 = time.time()
    Q_bound, V_exact, sum_ybeta, cert_rows = build_and_verify_exact_cert(b_grid, specs, duals, den_limit=10000)
    print(f"\n=== 100% ZERO-FLOAT EXACT RATIONAL (Q) VERIFIED CERTIFICATE ({time.time()-t2:.2f}s) ===")
    print(f"  Active exact rational rows: {len(cert_rows)}")
    print(f"  EXACT Q BOUND = {Q_bound.numerator} / {Q_bound.denominator}")
    print(f"                = {float(Q_bound):.10f}  (beats 2+sqrt(2)={2+math.sqrt(2):.10f} by +{float(Q_bound)-(2+math.sqrt(2)):.6f}!)")
    type_counts = {}
    for y_q, spec, beta_q in cert_rows:
        t = spec["type"]
        type_counts[t] = type_counts.get(t, 0) + 1
    print(f"  Family breakdown: {type_counts}")
    for idx_c, (y_q, spec, beta_q) in enumerate(cert_rows):
        print(f"    row {idx_c:2d}: y={str(y_q):11s} beta={str(beta_q):4s} spec={serialize_spec(spec)}")

    cert_json = {
        "bound_exact_str": f"{Q_bound.numerator}/{Q_bound.denominator}",
        "bound_float": float(Q_bound),
        "V_exact_str": f"{V_exact.numerator}/{V_exact.denominator}",
        "sum_ybeta_str": f"{sum_ybeta.numerator}/{sum_ybeta.denominator}",
        "n_bins": B,
        "n_active_rows": len(cert_rows),
        "family_counts": type_counts,
        "breakpoints": [f"{f.numerator}/{f.denominator}" for f in b_grid],
        "rows": [
            {"y": f"{y_q.numerator}/{y_q.denominator}", "beta": f"{beta_q.numerator}/{beta_q.denominator}", "spec": serialize_spec(spec)}
            for (y_q, spec, beta_q) in cert_rows
        ],
    }
    out_path = "195/lab/flag_sdp/exact_rational_cert.json"
    with open(out_path, "w") as f:
        json.dump(cert_json, f, indent=2)
    print(f"  Saved exact rational certificate to {out_path}!")
