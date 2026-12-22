"""
Wave 2 — Target 2: Dissecting N*(C) ~ 10(C-1)^2 on Z Toward Universal Bounded-Ratio Obstruction!
  1. Test SAME-SIGN Bounded-Ratio ONLY (no cross-sign forced edges |y|>C|x| when sign(x)!=sign(y)!)
     for C = 2, 2.5, 3, 3.5!
  2. Test WHICH 4-AP sign shapes are needed to cause UNSAT for C = 2, 2.5, 3:
     - Same-sign 4-APs only (`++++`, `----`)?
     - Same-sign + `(1+3)`/`(3+1)` (no balanced `--++`)?
     - Same-sign + balanced `--++` (no `1+3`/`3+1`)?
  3. Dissect the exact structure of the C=2 (19 elts), C=2.5 (26 elts), C=3 (52 elts) UNSAT cores:
     - Shell distribution, parity, forced-edge DAG depth, and what SAT models at N*-1 look like!
  4. Test Bounded-Ratio C = 4.5 (verify exact N* around 122-140) and C = 5.0!
"""
import time
import bisect
from fractions import Fraction
from pysat.solvers import Solver


def solve_br_variant(elts, C_frac, same_sign_edges_only=False, allow_shapes=None, sym_break=True):
    """
    allow_shapes: None (all 4-APs) or set of allowed negative-counts in {0, 1, 2, 3, 4}
    (e.g., {0, 4} = same-sign only; {0, 1, 3, 4} = no balanced 2+2; {0, 2, 4} = same-sign + balanced 2+2).
    """
    elts = sorted(set(elts))
    n = len(elts)
    idx = {x: i for i, x in enumerate(elts)}
    absv = [abs(x) for x in elts]
    p, q = C_frac.numerator, C_frac.denominator

    var_id = {}
    forced = {}
    vid = 1
    for i in range(n):
        xi, ai = elts[i], absv[i]
        for j in range(i + 1, n):
            xj, aj = elts[j], absv[j]
            ok_sign = True
            if same_sign_edges_only:
                # Allow 0 < x, and same-sign pairs only
                ok_sign = (xi == 0) or (xj == 0) or ((xi > 0) == (xj > 0))
            if ok_sign and q * aj > p * ai:
                forced[(i, j)] = 1
            elif ok_sign and q * ai > p * aj:
                forced[(i, j)] = -1
            else:
                var_id[(i, j)] = vid
                vid += 1

    def st(i, j):
        if i < j:
            f = forced.get((i, j))
            return ('T', 0) if f == 1 else (('F', 0) if f == -1 else ('V', var_id[(i, j)]))
        f = forced.get((j, i))
        return ('F', 0) if f == 1 else (('T', 0) if f == -1 else ('V', -var_id[(j, i)]))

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

    if sym_break and (1 in idx) and (-1 in idx):
        add([st(idx[1], idx[-1])])

    if not same_sign_edges_only:
        order_a = sorted(range(n), key=lambda i: (absv[i], elts[i]))
        a_sorted = [absv[i] for i in order_a]
        for pa in range(n):
            ia, aa = order_a[pa], a_sorted[pa]
            pb_end = bisect.bisect_right(a_sorted, (p * aa) // q, pa + 1, n)
            for pb in range(pa + 1, pb_end):
                ib, ab = order_a[pb], a_sorted[pb]
                pc_end = bisect.bisect_right(a_sorted, (p * ab) // q, pb + 1, n)
                sab = st(ia, ib)
                for pc in range(pb + 1, pc_end):
                    ic = order_a[pc]
                    sbc, sac = st(ib, ic), st(ia, ic)
                    add([neg(sab), neg(sbc), sac])
                    add([sab, sbc, neg(sac)])
    else:
        for i in range(n):
            for j in range(i + 1, n):
                sij = st(i, j)
                for k in range(j + 1, n):
                    sjk, sik = st(j, k), st(i, k)
                    add([neg(sij), neg(sjk), sik])
                    add([sij, sjk, neg(sik)])

    elt_set = set(elts)
    for i in range(n):
        a = elts[i]
        for j in range(i + 1, n):
            b = elts[j]
            d = b - a
            c, e = b + d, b + 2 * d
            if c in elt_set and e in elt_set:
                if allow_shapes is not None:
                    neg_cnt = sum(1 for v in (a, b, c, e) if v < 0)
                    if neg_cnt not in allow_shapes:
                        continue
                sab, sbc, sce = st(i, j), st(j, idx[c]), st(idx[c], idx[e])
                add([neg(sab), neg(sbc), neg(sce)])
                add([sab, sbc, sce])

    if unsat:
        return False, None, 0.0
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=clauses) as s:
        sat = s.solve()
        dt = time.time() - t0
        if not sat:
            return False, None, dt
        model = set(s.get_model())
        score = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                sij = st(i, j)
                if sij[0] == 'T' or (sij[0] == 'V' and sij[1] in model):
                    score[j] += 1
                else:
                    score[i] += 1
        order = [None] * n
        for i, sc in enumerate(score):
            order[sc] = elts[i]
        return True, order, dt


def inspect_near_extinction_model(C_frac, N):
    sat, order, dt = solve_br_variant(list(range(-N, N + 1)), C_frac)
    if not sat:
        print(f"  C={C_frac}, N={N}: UNSAT")
        return
    pos = {x: i for i, x in enumerate(order)}
    # Check max reversal ratio |x|/|y| for x < y
    max_rev = 0.0
    max_rev_pair = None
    for i in range(len(order)):
        for j in range(i + 1, len(order)):
            x, y = order[i], order[j]
            if y != 0:
                r = abs(x) / abs(y)
                if r > max_rev:
                    max_rev = r
                    max_rev_pair = (x, y)
    # Check sign & mod-2 / mod-3 distribution of prefix of length len/2
    half = order[:len(order) // 2]
    m2 = [sum(1 for x in half if x % 2 == r) for r in range(2)]
    m3 = [sum(1 for x in half if x % 3 == r) for r in range(3)]
    signs = [sum(1 for x in half if x > 0), sum(1 for x in half if x < 0)]
    print(f"  Model C={C_frac}, N={N} (|S|={len(order)}, {dt:.2f}s): max_rev={max_rev:.3f} at {max_rev_pair}")
    print(f"    first half: signs(+,-)={signs}, mod2={m2}, mod3={m3}")
    print(f"    order[:25] = {order[:25]}")
    # Print where +/-k land for k=1..10
    pairs_pos = [(k, pos[k], pos[-k]) for k in range(1, min(11, N + 1))]
    print(f"    (k, pos(k), pos(-k)) = {pairs_pos}")


if __name__ == '__main__':
    print("=== 1. Sign-Shape Ablation on Z (WHICH 4-APs drive the N*(C) ~ 10(C-1)^2 collapse?!) ===", flush=True)
    for C, N in [(Fraction(2, 1), 10), (Fraction(5, 2), 21), (Fraction(3, 1), 40), (Fraction(7, 2), 63)]:
        elts = list(range(-N, N + 1))
        print(f"\n  --- C = {C}, N = {N} (full is UNSAT) ---", flush=True)
        for label, ss_only, shapes in [
            ("Same-sign edges ONLY (all 4-APs)", True, None),
            ("All edges, NO balanced 2+2 ({0,1,3,4})", False, {0, 1, 3, 4}),
            ("All edges, ONLY same-sign + balanced 2+2 ({0,2,4})", False, {0, 2, 4}),
            ("All edges, ONLY 1+3 & 3+1 + same-sign? -> ONLY cross-sign ({1,2,3})", False, {1, 2, 3}),
            ("All edges, ONLY same-sign 4-APs ({0,4})", False, {0, 4}),
            ("All edges, ONLY balanced 2+2 ({2})", False, {2}),
        ]:
            if N >= 63 and ss_only:
                continue  # skip dense O(N^3) for N=63
            sat, _, dt = solve_br_variant(elts, C, same_sign_edges_only=ss_only, allow_shapes=shapes)
            print(f"    {label:56s}: {'SAT' if sat else 'UNSAT':5s} ({dt:.2f}s)", flush=True)

    print("\n=== 2. Inspect Near-Extinction SAT Models right before UNSAT ===", flush=True)
    inspect_near_extinction_model(Fraction(2, 1), 9)
    inspect_near_extinction_model(Fraction(5, 2), 20)
    inspect_near_extinction_model(Fraction(3, 1), 39)
    inspect_near_extinction_model(Fraction(7, 2), 62)
