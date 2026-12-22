"""
Wave 2 Deep Crack:
  1. Target 1 (Joint (2,3)-scale on Z):
     - Test M = 40, 46, 50 to check whether N*(M) stays < 2M or jumps when 45=9*5 enters [-M,M]!
     - Test if restricting (2,-2) < y to ONLY 3|y (multiples of 3 > M) ALREADY kills Joint(2,3) at M=15, 22, 28, 35!
     - Test exact minimal N*(M) for M = 4, 6, 8, 10, 12, 15, 18, 22, 25, 28, 35, 42!
  2. Target 2 (Bounded-Ratio):
     - Extract minimal core of 1-Ray C=2 (N=15) and C=5/2 (N=28)!
     - Test exact N* of 1-Ray C=7/2 (N=135, 145) and C=4 (N=125..150)!
     - Test Z Bounded-Ratio C = 9/2 (N=120, 126, 132) using our fast {0,1,3,4} + sym_break!
"""
import time
from fractions import Fraction
from pysat.solvers import Solver
from crack_theorems import solve_scale_with_edges
from wave2_breakthrough import solve_1ray_with_neg_anchor
from wave2_target2_bounded_ratio import solve_br_variant


def test_joint23_sharp():
    print("=== TARGET 1: Sharp Joint(2,3) N*(M) Curve & 3|y-Only Test ===", flush=True)
    for M, N_guess in [(4, 6), (6, 20), (8, 28), (10, 30), (12, 32), (15, 38), (22, 42), (28, 53), (35, 60), (42, 72), (46, 80)]:
        elts = list(range(-N_guess, N_guess + 1))
        extra_all = [(a, y) for a in (2, -2) for y in elts if abs(y) > M and y != a]
        extra_3 = [(a, y) for a in (2, -2) for y in elts if abs(y) > M and y % 3 == 0]
        t0 = time.time()
        sat_all = solve_scale_with_edges(elts, [2, 3], extra_all)
        dt1 = time.time() - t0
        sat_3 = solve_scale_with_edges(elts, [2, 3], extra_3)
        dt2 = time.time() - t0 - dt1
        print(f"  M={M:2d}, N={N_guess:2d}: all(|y|>M)={'SAT' if sat_all else 'UNSAT':5s}({dt1:.2f}s) | "
              f"ONLY 3|y={'SAT' if sat_3 else 'UNSAT':5s}({dt2:.2f}s)", flush=True)


def test_1ray_cores():
    print("\n=== TARGET 2A: Minimal Cores of 1-Ray Positive Reduction (C=2, N=15) ===", flush=True)
    # Custom subset version of 1-ray
    def sat_1ray_sub(elts, C_frac):
        elts = sorted(set(elts))
        n = len(elts)
        idx = {x: i for i, x in enumerate(elts)}
        p, q = C_frac.numerator, C_frac.denominator
        var_id = {}
        forced = {}
        vid = 1
        for i in range(n):
            for j in range(i + 1, n):
                if q * elts[j] > p * elts[i]: forced[(i, j)] = 1
                else: var_id[(i, j)] = vid; vid += 1
        def st(i, j):
            if i < j:
                f = forced.get((i, j))
                return ('T', 0) if f == 1 else ('V', var_id[(i, j)])
            f = forced.get((j, i))
            return ('F', 0) if f == 1 else ('V', -var_id[(j, i)])
        clauses = []
        unsat = False
        def add(lits):
            nonlocal unsat
            out = []
            for t, v in lits:
                if t == 'T': return
                if t == 'V': out.append(v)
            if not out: unsat = True
            else: clauses.append(out)
        def neg(s): return ('F', 0) if s[0] == 'T' else (('T', 0) if s[0] == 'F' else ('V', -s[1]))
        for i in range(n):
            for j in range(i + 1, n):
                sij = st(i, j)
                for k in range(j + 1, n):
                    sjk, sik = st(j, k), st(i, k)
                    add([neg(sij), neg(sjk), sik])
                    add([sij, sjk, neg(sik)])
        es = set(elts)
        for i in range(n):
            a = elts[i]
            for j in range(i + 1, n):
                b = elts[j]
                d = b - a
                c, e = b + d, b + 2 * d
                if c in es and e in es:
                    sab, sbc, sce = st(i, j), st(j, idx[c]), st(idx[c], idx[e])
                    add([neg(sab), neg(sbc), neg(sce)])
                    add([sab, sbc, sce])
        # Negative anchor 3-APs: (b, c, 2c-b) with b >= 1, c > 2b, q*b > p*(c - 2b)
        for i in range(n):
            b = elts[i]
            if b <= 0: continue
            for j in range(i + 1, n):
                c = elts[j]
                if c > 2 * b and q * b > p * (c - 2 * b):
                    e = 2 * c - b
                    if e in es:
                        sbc, sce = st(i, j), st(j, idx[e])
                        add([neg(sbc), neg(sce)])
        if unsat: return False
        with Solver(name='cadical195', bootstrap_with=clauses) as s:
            return s.solve()

    for C, N in [(Fraction(2, 1), 15), (Fraction(5, 2), 28)]:
        cur = list(range(0, N + 1))
        assert not sat_1ray_sub(cur, C)
        for x in sorted(cur, reverse=True):
            trial = [y for y in cur if y != x]
            if not sat_1ray_sub(trial, C):
                cur = trial
        print(f"  1-Ray C={C}, N={N} minimal core (|S|={len(cur)}): {cur}", flush=True)


def test_br_C45_Z():
    print("\n=== TARGET 2B: Exact Threshold for C = 9/2 on Z (using fast {0,1,3,4} + sym_break) ===", flush=True)
    for N in [115, 122, 128]:
        sat, _, dt = solve_br_variant(list(range(-N, N + 1)), Fraction(9, 2), allow_shapes={0, 1, 3, 4}, sym_break=True)
        print(f"  Z C=9/2 ({0,1,3,4}), N={N:3d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.2f}s)", flush=True)
        if not sat:
            break
        if dt > 40.0:
            break


if __name__ == '__main__':
    test_joint23_sharp()
    test_1ray_cores()
    test_br_C45_Z()
