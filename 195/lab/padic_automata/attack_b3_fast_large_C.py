"""
Attack B3: Fast Large-C Bounded-Ratio Probe + Exact Proof-Mechanism Isolation!
  1. Tests exact N*(C) for C=4 with sign-symmetry breaking (1 < -1)
  2. Tests C=4.5 and C=5.0 on Z (testing the 1.5*C^3 law!)
  3. ISOLATION TEST: Does Bounded-Ratio die SOLELY from:
     (a) forced 3-AP bans (x < y < z forbidden when |2x-y| < min(|x|,|y|,|z|)/C), OR
     (b) does it REQUIRE cross-shell forced edges x < y (|y| > C|x|) + transitivity?!
  4. Tests WHETHER Bounded-Ratio on Z dies when we ONLY keep forced edges |y| > C|x|
     for |x| <= R_max (how big must R_max be relative to C?!)
"""
import time
import bisect
from fractions import Fraction
from pysat.solvers import Solver


def solve_br_fast(elts, C_frac, sym_break=True, only_3ap_killer=False, max_left_abs=None):
    elts = sorted(set(elts))
    n = len(elts)
    idx = {x: i for i, x in enumerate(elts)}
    absv = [abs(x) for x in elts]
    p, q = C_frac.numerator, C_frac.denominator

    var_id = {}
    forced = {}
    vid = 1
    for i in range(n):
        ai = absv[i]
        for j in range(i + 1, n):
            aj = absv[j]
            use_ij = False
            use_ji = False
            if not only_3ap_killer:
                if q * aj > p * ai and (max_left_abs is None or ai <= max_left_abs):
                    use_ij = True
                elif q * ai > p * aj and (max_left_abs is None or aj <= max_left_abs):
                    use_ji = True
            if use_ij:
                forced[(i, j)] = 1
            elif use_ji:
                forced[(i, j)] = -1
            else:
                var_id[(i, j)] = vid
                vid += 1

    def status(i, j):
        if i < j:
            f = forced.get((i, j))
            if f == 1:
                return ('T', None)
            if f == -1:
                return ('F', None)
            return ('V', var_id[(i, j)])
        else:
            f = forced.get((j, i))
            if f == 1:
                return ('F', None)
            if f == -1:
                return ('T', None)
            return ('V', -var_id[(j, i)])

    clauses = []
    unsat_trivial = False

    def add_clause(lits):
        nonlocal unsat_trivial
        out = []
        for tag, v in lits:
            if tag == 'T':
                return
            if tag == 'V':
                out.append(v)
        if not out:
            unsat_trivial = True
        else:
            clauses.append(out)

    def neg(st):
        tag, v = st
        if tag == 'T':
            return ('F', None)
        if tag == 'F':
            return ('T', None)
        return ('V', -v)

    if sym_break and (1 in idx) and (-1 in idx):
        add_clause([status(idx[1], idx[-1])])

    # Transitivity
    if not only_3ap_killer and max_left_abs is None:
        order_by_abs = sorted(range(n), key=lambda i: (absv[i], elts[i]))
        abs_sorted = [absv[i] for i in order_by_abs]
        for pos_a in range(n):
            ia = order_by_abs[pos_a]
            aa = abs_sorted[pos_a]
            max_b = (p * aa) // q
            pos_b_end = bisect.bisect_right(abs_sorted, max_b, pos_a + 1, n)
            for pos_b in range(pos_a + 1, pos_b_end):
                ib = order_by_abs[pos_b]
                ab = abs_sorted[pos_b]
                max_c = (p * ab) // q
                pos_c_end = bisect.bisect_right(abs_sorted, max_c, pos_b + 1, n)
                sab = status(ia, ib)
                for pos_c in range(pos_b + 1, pos_c_end):
                    ic = order_by_abs[pos_c]
                    sbc = status(ib, ic)
                    sac = status(ia, ic)
                    add_clause([neg(sab), neg(sbc), sac])
                    add_clause([sab, sbc, neg(sac)])
    else:
        for i in range(n):
            for j in range(i + 1, n):
                sij = status(i, j)
                for k in range(j + 1, n):
                    sjk = status(j, k)
                    sik = status(i, k)
                    add_clause([neg(sij), neg(sjk), sik])
                    add_clause([sij, sjk, neg(sik)])

    # 4-APs (and if only_3ap_killer: also forbid x<y<z when |2x-y| < min(|x|,|y|,|z|)/C)
    elt_set = set(elts)
    for i in range(n):
        a = elts[i]
        for j in range(i + 1, n):
            b = elts[j]
            d = b - a
            c = b + d
            e = c + d
            if c in elt_set and e in elt_set:
                sab = status(i, j)
                sbc = status(j, idx[c])
                sce = status(idx[c], idx[e])
                add_clause([neg(sab), neg(sbc), neg(sce)])
                add_clause([sab, sbc, sce])
                if only_3ap_killer:
                    # If |a| < min(|b|,|c|,|e|)/C, forbid b < c < e
                    m_bce = min(abs(b), abs(c), abs(e))
                    if q * m_bce > p * abs(a):
                        add_clause([neg(sbc), neg(sce)])
                    # If |e| < min(|a|,|b|,|c|)/C, forbid c < b < a
                    m_abc = min(abs(a), abs(b), abs(c))
                    if q * m_abc > p * abs(e):
                        add_clause([sab, sbc])

    if unsat_trivial:
        return False, 0.0, len(clauses)

    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=clauses) as s:
        sat = s.solve()
        return sat, time.time() - t0, len(clauses)


if __name__ == '__main__':
    print("=== 1. Mechanism Isolation Test (C=3 on [-40, 40]) ===", flush=True)
    elts40 = list(range(-40, 41))
    sat_3ap, dt, cls = solve_br_fast(elts40, Fraction(3, 1), only_3ap_killer=True)
    print(f"  C=3, N=40 ONLY 3-AP-killer (no cross-shell transitivity): {'SAT' if sat_3ap else 'UNSAT'} ({dt:.2f}s)", flush=True)
    for rmax in [1, 2, 4, 6, 8, 10, 12, 13]:
        sat_r, dt, _ = solve_br_fast(elts40, Fraction(3, 1), max_left_abs=rmax)
        print(f"  C=3, N=40 with forced |y|>3|x| ONLY for |x|<={rmax:2d}: {'SAT' if sat_r else 'UNSAT'} ({dt:.2f}s)", flush=True)
        if not sat_r:
            break

    print("\n=== 2. Mechanism Isolation Test (C=3.5 on [-63, 63]) ===", flush=True)
    elts63 = list(range(-63, 64))
    sat_3ap, dt, _ = solve_br_fast(elts63, Fraction(7, 2), only_3ap_killer=True)
    print(f"  C=3.5, N=63 ONLY 3-AP-killer: {'SAT' if sat_3ap else 'UNSAT'} ({dt:.2f}s)", flush=True)

    print("\n=== 3. Exact Threshold for C=4 on Z (with symmetry breaking 1 < -1) ===", flush=True)
    for N in [80, 88, 90, 92]:
        sat, dt, cls = solve_br_fast(list(range(-N, N + 1)), Fraction(4, 1), sym_break=True)
        print(f"  C=4, N={N:3d} (cls={cls:7d}): {'SAT' if sat else 'UNSAT'} in {dt:.2f}s", flush=True)
        if not sat:
            break
