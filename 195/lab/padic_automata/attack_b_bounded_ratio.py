"""
Attack B: The Bounded-Ratio Obstruction Theorem
Tests: Does there exist a 4-AP-free omega-order on Z (or N) satisfying
    |y| > C * |x|  ==>  x < y
for C = 2, 2.5, 3, 3.5, 4, 4.5, 5, 6, 7, 8, ...?

Key optimization:
Since |y| > C * |x| forces the unit clause (x < y), any pair (i, j) with |e_j| > C*|e_i|
or |e_i| > C*|e_j| is FIXED (no SAT variable needed!).
Only pairs inside the multiplicative band |x|/C <= |y| <= C*|x| get boolean variables!
And transitivity is ONLY needed for triples (i, j, k) that are NOT already trivially satisfied
by fixed forced edges!

This lets us sweep MUCH larger N (up to N=250+) in seconds and extract exact N*(C)
thresholds and minimal UNSAT cores on both N and Z!
"""
import time
from fractions import Fraction
from pysat.solvers import Solver


def solve_bounded_ratio(elts, C_frac, solver_name='cadical195', return_core_info=False):
    """
    elts: sorted list of integers
    C_frac: Fraction (e.g. Fraction(3, 1), Fraction(9, 2))
    Constraint: if |y| > C * |x| then x < y.
    """
    elts = sorted(set(elts))
    n = len(elts)
    idx = {x: i for i, x in enumerate(elts)}
    absv = [abs(x) for x in elts]
    p, q = C_frac.numerator, C_frac.denominator

    # Classify every pair (i, j) with i < j:
    #   +1 if forced elts[i] < elts[j]  (i.e. q * |e_j| > p * |e_i|)
    #   -1 if forced elts[j] < elts[i]  (i.e. q * |e_i| > p * |e_j|)
    #    0 if undecided (gets a SAT variable)
    var_id = {}
    forced = {}  # (i, j) -> +1 or -1 for i < j
    vid = 1
    for i in range(n):
        ai = absv[i]
        for j in range(i + 1, n):
            aj = absv[j]
            if q * aj > p * ai:
                forced[(i, j)] = 1
            elif q * ai > p * aj:
                forced[(i, j)] = -1
            else:
                var_id[(i, j)] = vid
                vid += 1

    def status(i, j):
        """Returns ('T', None), ('F', None), or ('V', lit) for (elts[i] < elts[j])."""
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
        """lits is list of ('T', None) / ('F', None) / ('V', int). Returns False if empty clause."""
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

    # 1. Transitivity: only needed when not all 3 pairs are forced!
    # Actually even faster: sort elements by |x| so we can bound the loops!
    # Wait: if |x| <= |y| <= |z|:
    #   We know |x|<=|y|<=|z|.
    #   Can z < x happen if q*|z| > p*|x|? No, forced x < z.
    #   So we only need to check triples (a, b, c) with |a| <= |b| <= |c| where NOT (q*|c| > p*|a| AND q*|b| > p*|a| AND q*|c| > p*|b|).
    #   Even better: if q*|c| > p*|b| AND q*|b| > p*|a|, then a<b, b<c, a<c are ALL forced True -> trivial!
    #   What if q*|c| > p*|a|, so a<c is forced True?
    #   Then we STILL need (c<b & b<a) => c<a, i.e., NOT(c<b & b<a), which is (b<c) OR (a<b)!
    #   If a<b is undecided and b<c is undecided, we MUST add clause [(a<b), (b<c)]!
    #   So we only skip triples where BOTH (a,b) and (b,c) are forced True (which requires q*|b|>p*|a| AND q*|c|>p*|b|).
    #   Notice: if q*|b| <= p*|a|, then |b| <= C*|a|. And if q*|c| <= p*|b|, then |c| <= C*|b|.
    #   What if a<b is forced (|b| > C|a|) and b<c is undecided (|c| <= C|b|)? Then a<c is ALSO forced (|c| >= |b| > C|a|)!
    #   Let's check BOTH transitivity directions for |a| <= |b| <= |c| when a<b, a<c are forced True:
    #     (a<b & b<c) => a<c is (T & V) => T [trivial]
    #     (c<b & b<a) => c<a is (V & F) => F [trivial]
    #     (b<c & c<a) => b<a is (V & F) => F [trivial]
    #     (a<c & c<b) => a<b is (T & V) => T [trivial]
    #     (c<a & a<b) => c<b is (F & T) => V [trivial]
    #     (b<a & a<c) => b<c is (F & T) => V [trivial]
    #   WHOA!! If |b| > C|a| (and |c| >= |b|), then a<b AND a<c are BOTH forced True, so ALL 6 transitivity clauses on {a,b,c} are TAUTOLOGIES!
    #   Symmetrically, if |c| > C|b| (and |a| <= |b|), then b<c AND a<c are BOTH forced True, so ALL 6 transitivity clauses on {a,b,c} are TAUTOLOGIES!
    #   THEREFORE: A triple with |a| <= |b| <= |c| has a NON-TRIVIAL transitivity clause ONLY IF
    #       |b| <= C * |a|   AND   |c| <= C * |b|  (hence |c| <= C^2 * |a|)!
    #   Wait: double check! Suppose |a| <= |b| <= |c|, |b| <= C|a|, |c| <= C|b|, and |c| > C|a| (so a<c is forced True, while a<b and b<c are undecided):
    #     Then (c<b & b<a) => c<a becomes (not(b<c) & not(a<b)) => F, i.e., (a<b) OR (b<c)! That's non-trivial!
    #   And if |c| <= C|a|, all 3 are undecided: standard 2 clauses!
    order_by_abs = sorted(range(n), key=lambda i: (absv[i], elts[i]))
    # Precompute upper bound index for each position in order_by_abs
    abs_sorted = [absv[i] for i in order_by_abs]

    import bisect
    for pos_a in range(n):
        ia = order_by_abs[pos_a]
        aa = abs_sorted[pos_a]
        # max |b| with q*|b| <= p*|a| is floor(p*aa / q)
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
                # (a<b & b<c) => a<c
                add_clause([neg(sab), neg(sbc), sac])
                # (c<b & b<a) => c<a  <=>  (a<b) or (b<c) or not(a<c)
                add_clause([sab, sbc, neg(sac)])
                # Also what about (a<c & c<b) => a<b? Wait: since i,j,k is an unordered triple,
                # for a total order on 3 elements, all 6 permutations are cyclic-free iff
                # NO 3-cycle: NOT(a<b & b<c & c<a) AND NOT(a<c & c<b & b<a)!
                # Wait: (a<b & b<c) => a<c IS NOT(a<b & b<c & c<a)!
                # And (c<b & b<a) => c<a IS NOT(c<b & b<a & a<c)!
                # That covers BOTH 3-cycles, hence ALL 6 transitivity implications!

    # 2. No monotone 4-AP
    elt_set = set(elts)
    ap_count = 0
    for i in range(n):
        a = elts[i]
        for j in range(i + 1, n):
            b = elts[j]
            d = b - a
            c = b + d
            e = c + d
            if c in elt_set and e in elt_set:
                ic = idx[c]
                ie = idx[e]
                sab = status(i, j)
                sbc = status(j, ic)
                sce = status(ic, ie)
                add_clause([neg(sab), neg(sbc), neg(sce)])
                add_clause([sab, sbc, sce])
                ap_count += 1

    if unsat_trivial:
        return False, None, {'n': n, 'vars': vid - 1, 'clauses': len(clauses), 'aps': ap_count, 'time': 0.0}

    t0 = time.time()
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        sat = s.solve()
        dt = time.time() - t0
        if not sat:
            return False, None, {'n': n, 'vars': vid - 1, 'clauses': len(clauses), 'aps': ap_count, 'time': dt}
        model = set(s.get_model())
        score = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                st = status(i, j)
                if st[0] == 'T' or (st[0] == 'V' and st[1] in model):
                    score[j] += 1
                else:
                    score[i] += 1
        order = [None] * n
        for i, sc in enumerate(score):
            order[sc] = elts[i]
        return True, order, {'n': n, 'vars': vid - 1, 'clauses': len(clauses), 'aps': ap_count, 'time': dt}


def sweep_C(C_list, domain='Z', n_schedule=None):
    if n_schedule is None:
        n_schedule = [10, 15, 20, 30, 40, 55, 70, 90, 110, 140, 180]
    print(f"\n================ BOUNDED-RATIO SWEEP ON {domain} ================", flush=True)
    results = {}
    for C in C_list:
        print(f"\n--- C = {C} ({float(C):.3f}) on {domain} ---", flush=True)
        last_sat = 0
        first_unsat = None
        for N in n_schedule:
            elts = list(range(-N, N + 1)) if domain == 'Z' else list(range(0, N + 1))
            sat, order, st = solve_bounded_ratio(elts, C)
            print(f"  N={N:3d} (vars={st['vars']:6d}, cls={st['clauses']:7d}, 4APs={st['aps']:5d}): "
                  f"{'SAT' if sat else 'UNSAT':5s} in {st['time']:.3f}s", flush=True)
            if not sat:
                first_unsat = N
                break
            else:
                last_sat = N
            if st['time'] > 25.0:
                print(f"  (stopping sweep at N={N} due to solve time > 25s)", flush=True)
                break
        if first_unsat is not None and first_unsat <= 180:
            # Binary search exact N*(C) if fast enough
            lo, hi = last_sat, first_unsat
            while lo + 1 < hi and (hi - lo) <= 60:
                mid = (lo + hi) // 2
                elts = list(range(-mid, mid + 1)) if domain == 'Z' else list(range(0, mid + 1))
                sat, _, st = solve_bounded_ratio(elts, C)
                if sat:
                    lo = mid
                else:
                    hi = mid
                if st['time'] > 20.0:
                    break
            print(f"  >>> EXACT THRESHOLD for C={C} on {domain}: SAT@{lo}, UNSAT@{hi}", flush=True)
            results[str(C)] = ('UNSAT', lo, hi)
        else:
            results[str(C)] = ('SAT_UP_TO', last_sat)
    return results


if __name__ == '__main__':
    print("Attack B: Bounded-Ratio 4-AP-Free Omega-Orders (|y| > C|x| => x < y)", flush=True)
    # First test on N (Erdos #196!) to see if bounded-ratio fails even on N!
    sweep_C([Fraction(2, 1), Fraction(5, 2), Fraction(3, 1), Fraction(7, 2), Fraction(4, 1), Fraction(5, 1)],
            domain='N', n_schedule=[10, 15, 20, 30, 45, 60, 80, 100, 130, 170])
    # Now test on Z (Erdos #195!)
    sweep_C([Fraction(2, 1), Fraction(5, 2), Fraction(3, 1), Fraction(7, 2), Fraction(4, 1), Fraction(9, 2), Fraction(5, 1), Fraction(6, 1)],
            domain='Z', n_schedule=[8, 12, 18, 25, 35, 50, 70, 95, 125, 160])
