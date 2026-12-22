"""
Wave 2 Breakthrough Probe:
  PART 1 (Target 2 — Bounded-Ratio Quadratic Law N*(C) ~ 10(C-1)^2):
    Test the 1-RAY POSITIVE REDUCTION:
      Variables ONLY on [0, N] (half the size -> 8x fewer transitivity clauses!!):
      - y > C * x  ==>  x < y
      - No monotone 4-AP in [0, N]
      - Negative-anchor 3-AP killer: for EVERY 3-AP (b, c, 2c-b) in [1, N] with c > 2b
        and |2b - c| < b / C  (i.e. 2b < c < (2 + 1/C)*b), forbid b < c < 2c-b
        (because a = 2b - c < 0 satisfies |a| < b/C, so a < b, c, 2c-b in Z!!).
    Check if this 1-ray reduction ALREADY reproduces the quadratic N*(C) ~ 10(C-1)^2!!
    If YES: test C = 2, 2.5, 3, 3.5, 4, 4.5, 5, 6 in SECONDS!!

  PART 2 (Target 1 — Universal No Joint (2,3)-Scale on Z):
    Check Joint (2,3)-scale at M = 28 (exact minimal N* and exact minimal M-edges!),
    and test M = 35, 40!
    Also check: if we ONLY assert (2 < y and -2 < y) for |y| in (M, M+W] (narrow band W!),
    how narrow can W be?! And test pure 2-scale at M = 9, N = 95, 110?
"""
import time
import bisect
from fractions import Fraction
from pysat.solvers import Solver


def solve_1ray_with_neg_anchor(N, C_frac, include_neg_3ap=True, include_0_3ap=True):
    """
    Pure 1-ray positive problem on [0, N] (or [1, N] if not include_0_3ap):
    Every pair (i, j) with q*j > p*i is forced i < j.
    Forbids all monotone 4-APs in [0, N], PLUS (if include_neg_3ap) forbids
    b < c < 2c-b whenever 1 <= b < c < 2c-b <= N and q*b > p*(c - 2b) with c > 2b.
    Wait: ALSO what about REVERSED 3-APs? If e = 2c-b > c > b > 0, could e < c < b?
    Its 4th term is 2b - c < 0 (at the END, so e < c < b < a impossible since |a| < b/C => a < b!).
    WAIT: what about e < c < b with predecessor 2e - c = 3c - 2b > e? That's already in [0, N] if <= N!
    """
    elts = list(range(0, N + 1))
    n = len(elts)
    p, q = C_frac.numerator, C_frac.denominator

    var_id = {}
    forced = {}
    vid = 1
    for i in range(n):
        for j in range(i + 1, n):
            if q * j > p * i:
                forced[(i, j)] = 1
            else:
                var_id[(i, j)] = vid
                vid += 1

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

    # Banded transitivity on 0..N (already sorted by |x|!)
    for a in range(n):
        max_b = min(N, (p * a) // q)
        for b in range(a + 1, max_b + 1):
            max_c = min(N, (p * b) // q)
            sab = st(a, b)
            for c in range(b + 1, max_c + 1):
                sbc, sac = st(b, c), st(a, c)
                add([neg(sab), neg(sbc), sac])
                add([sab, sbc, neg(sac)])

    # 4-APs in [0, N]
    for a in range(0, N + 1):
        max_d = (N - a) // 3
        for d in range(1, max_d + 1):
            b, c, e = a + d, a + 2 * d, a + 3 * d
            sab, sbc, sce = st(a, b), st(b, c), st(c, e)
            add([neg(sab), neg(sbc), neg(sce)])
            add([sab, sbc, sce])

    # Negative-anchor 3-AP killer: (b, c, 2c-b) with c > 2b and q*b > p*(c - 2b)
    neg3_cnt = 0
    if include_neg_3ap:
        for b in range(1, N + 1):
            # c - 2b >= 1 and p*(c - 2b) < q*b  =>  c - 2b <= (q*b - 1)//p
            max_a = (q * b - 1) // p
            for a_abs in range(1, max_a + 1):
                c = 2 * b + a_abs
                e = 2 * c - b  # = 3b + 2*a_abs
                if e <= N:
                    sbc, sce = st(b, c), st(c, e)
                    add([neg(sbc), neg(sce)])
                    neg3_cnt += 1

    if unsat:
        return False, 0.0, len(clauses), neg3_cnt
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=clauses) as s:
        sat = s.solve()
        return sat, time.time() - t0, len(clauses), neg3_cnt


def test_part1():
    print("=== PART 1: 1-Ray Positive Reduction + Negative-Anchor 3-AP Killer ===", flush=True)
    for C, ns in [
        (Fraction(2, 1), [10, 14, 18, 22]),
        (Fraction(5, 2), [20, 28, 35, 45]),
        (Fraction(3, 1), [35, 45, 55, 70, 90, 110]),
        (Fraction(7, 2), [60, 80, 105, 130]),
        (Fraction(4, 1), [90, 120, 150]),
    ]:
        print(f"\n  --- 1-Ray C = {C} ({float(C):.2f}) ---", flush=True)
        lo_sat = 0
        hi_unsat = None
        for N in ns:
            sat, dt, cls, n3 = solve_1ray_with_neg_anchor(N, C, include_neg_3ap=True)
            print(f"    N={N:3d} (cls={cls:7d}, neg3={n3:4d}): {'SAT' if sat else 'UNSAT':5s} ({dt:.2f}s)", flush=True)
            if not sat:
                hi_unsat = N
                break
            lo_sat = N
            if dt > 20.0:
                break
        if hi_unsat is not None and hi_unsat <= 130:
            lo, hi = lo_sat, hi_unsat
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                sat, dt, _, _ = solve_1ray_with_neg_anchor(mid, C, include_neg_3ap=True)
                if sat: lo = mid
                else: hi = mid
                if dt > 15.0: break
            print(f"    >>> 1-Ray EXACT THRESHOLD C={C}: SAT@{lo}, UNSAT@{hi}", flush=True)


def test_part2():
    print("\n=== PART 2: Joint (2,3)-Scale on Z — Exact N*(M) & Minimal M-Edge Core at M=28, 35 ===", flush=True)
    from crack_theorems import solve_scale_with_edges
    from probe_a_b_deep import analyze_scale_assumptions
    for M, N_list in [(15, [32, 35, 38, 40]), (22, [38, 41, 44, 45]), (28, [45, 50, 53, 55]), (35, [60, 68, 72])]:
        out = []
        hit_n = None
        for N in N_list:
            elts = list(range(-N, N + 1))
            extra = [(a, y) for a in (2, -2) for y in elts if abs(y) > M and y != a]
            t0 = time.time()
            sat = solve_scale_with_edges(elts, [2, 3], extra)
            out.append(f"N={N}:{'SAT' if sat else 'UNSAT'}({time.time()-t0:.2f}s)")
            if not sat:
                hit_n = N
                break
        print(f"  Joint(2,3) M={M:2d}: " + "  ".join(out), flush=True)
        if hit_n is not None and M in (28, 35):
            edges = analyze_scale_assumptions(list(range(-hit_n, hit_n + 1)), [2, 3], M, (2, -2))
            print(f"    -> M={M}, N={hit_n} minimal (2,-2) edges ({len(edges)}): {edges}", flush=True)


if __name__ == '__main__':
    test_part1()
    test_part2()
