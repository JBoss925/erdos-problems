"""
Surgical Analysis of:
  1. Minimal UNSAT cores of m-scale-invariant omega-orders (m=2, -2, 3, -3, (2,3))
  2. Exact structure of Bounded-Ratio UNSAT cores (which forced pairs |y| > C|x| are actually used!
     And what happens when we restrict to a 1D symmetric AP or sparse geometric grid?)
  3. Test if Bounded-Ratio on a SPARSE geometric-AP subset of [-N, N] ALREADY gives UNSAT
     for arbitrary C (which would directly yield an ALL-C analytical proof!!)!
"""
import time
from fractions import Fraction
from pysat.solvers import Solver
from attack_a3_true_omega import solve_true_scale_omega


# ============================================================
# Part 1: Minimal UNSAT cores for Attack A3 (2-scale, -2-scale, 3-scale)
# ============================================================

def shrink_scale_omega_core(N, m_list, M_bound, anchor_set, domain='Z'):
    elts = list(range(-N, N + 1)) if domain == 'Z' else list(range(0, N + 1))

    def is_sat(subset):
        elts_s = sorted(set(subset))
        n = len(elts_s)
        idx = {x: i for i, x in enumerate(elts_s)}
        var_id = {}
        vid = 1
        for i in range(n):
            for j in range(i + 1, n):
                var_id[(i, j)] = vid
                vid += 1
        def lt(i, j):
            return var_id[(i, j)] if i < j else -var_id[(j, i)]
        clauses = []
        for i in range(n):
            for j in range(i + 1, n):
                vij = var_id[(i, j)]
                for k in range(j + 1, n):
                    vjk = var_id[(j, k)]
                    vik = var_id[(i, k)]
                    clauses.append([-vij, -vjk, vik])
                    clauses.append([vij, vjk, -vik])
        if 0 in idx:
            i0 = idx[0]
            for x in elts_s:
                if x != 0:
                    clauses.append([lt(i0, idx[x])])
        for x in elts_s:
            if x != 0:
                for m in m_list:
                    if (m * x) in idx:
                        clauses.append([lt(idx[x], idx[m * x])])
        for m in m_list:
            for i in range(n):
                mxi = m * elts_s[i]
                if mxi not in idx:
                    continue
                imxi = idx[mxi]
                for j in range(i + 1, n):
                    mxj = m * elts_s[j]
                    if mxj not in idx:
                        continue
                    imxj = idx[mxj]
                    l1 = lt(i, j)
                    l2 = lt(imxi, imxj)
                    clauses.append([-l1, l2])
                    clauses.append([l1, -l2])
        for a in anchor_set:
            if a in idx:
                ia = idx[a]
                for y in elts_s:
                    if abs(y) > M_bound and y != a:
                        clauses.append([lt(ia, idx[y])])
        elt_set = set(elts_s)
        for i in range(n):
            a = elts_s[i]
            for j in range(i + 1, n):
                b = elts_s[j]
                d = b - a
                c = b + d
                e = c + d
                if c in elt_set and e in elt_set:
                    lab = lt(i, j)
                    lbc = lt(j, idx[c])
                    lce = lt(idx[c], idx[e])
                    clauses.append([-lab, -lbc, -lce])
                    clauses.append([lab, lbc, lce])
        with Solver(name='cadical195', bootstrap_with=clauses) as s:
            return s.solve()

    assert not is_sat(elts), "Not UNSAT!"
    cur = list(elts)
    changed = True
    while changed:
        changed = False
        for x in sorted(cur, key=lambda v: (-abs(v), -v)):
            trial = [y for y in cur if y != x]
            if not is_sat(trial):
                cur = trial
                changed = True
                break
    return sorted(cur)


# ============================================================
# Part 2: Inspect WHICH forced ratio edges are used in Bounded-Ratio UNSAT cores!
# ============================================================

def analyze_bounded_ratio_assumptions(elts, C_frac):
    """
    Instead of hardcoding forced pairs, make each forced pair (|y| > C|x| => x < y)
    an ASSUMPTION literal so CaDiCaL returns the exact UNSAT core of forced ratio pairs!
    """
    elts = sorted(set(elts))
    n = len(elts)
    idx = {x: i for i, x in enumerate(elts)}
    p, q = C_frac.numerator, C_frac.denominator

    var_id = {}
    vid = 1
    for i in range(n):
        for j in range(i + 1, n):
            var_id[(i, j)] = vid
            vid += 1
    def lt(i, j):
        return var_id[(i, j)] if i < j else -var_id[(j, i)]

    clauses = []
    # Transitivity
    for i in range(n):
        for j in range(i + 1, n):
            vij = var_id[(i, j)]
            for k in range(j + 1, n):
                vjk = var_id[(j, k)]
                vik = var_id[(i, k)]
                clauses.append([-vij, -vjk, vik])
                clauses.append([vij, vjk, -vik])
    # 4-APs
    elt_set = set(elts)
    for i in range(n):
        a = elts[i]
        for j in range(i + 1, n):
            b = elts[j]
            d = b - a
            c = b + d
            e = c + d
            if c in elt_set and e in elt_set:
                lab = lt(i, j)
                lbc = lt(j, idx[c])
                lce = lt(idx[c], idx[e])
                clauses.append([-lab, -lbc, -lce])
                clauses.append([lab, lbc, lce])

    # Forced ratio edges as assumptions
    assumps = []
    lit_to_pair = {}
    for i in range(n):
        for j in range(i + 1, n):
            xi, xj = elts[i], elts[j]
            if q * abs(xj) > p * abs(xi):
                lit = lt(i, j)
                assumps.append(lit)
                lit_to_pair[lit] = (xi, xj)
            elif q * abs(xi) > p * abs(xj):
                lit = lt(j, i)
                assumps.append(lit)
                lit_to_pair[lit] = (xj, xi)

    with Solver(name='cadical195', bootstrap_with=clauses) as s:
        sat = s.solve(assumptions=assumps)
        assert not sat
        core = s.get_core()
        # Shrink core to minimal assumption subset!
        cur = list(core)
        for lit in list(cur):
            trial = [l for l in cur if l != lit]
            if not s.solve(assumptions=trial):
                cur = trial
        pairs = [lit_to_pair[l] for l in cur]
        return pairs


if __name__ == '__main__':
    print("=== PART 1: Minimal UNSAT Cores for Scale-Invariant Omega-Orders ===", flush=True)
    for name, m_list, M, N, anc in [
        ("2-scale on Z (M=3, N=15)", [2], 3, 15, (1, -1, 2, -2)),
        ("(-2)-scale on Z (M=3, N=15)", [-2], 3, 15, (1, -1, 2, -2)),
        ("3-scale on Z (M=4, N=15)", [3], 4, 15, (1, -1, 3, -3)),
        ("(-3)-scale on Z (M=4, N=15)", [-3], 4, 15, (1, -1, 3, -3)),
        ("Joint (2,3)-scale on Z (M=4, N=15)", [2, 3], 4, 15, (1, -1, 2, -2, 3, -3)),
        ("Joint (2,3)-scale on Z (M=7, N=35)", [2, 3], 7, 35, (1, -1, 2, -2, 3, -3)),
        ("Joint (2,3)-scale on Z (M=10, N=35)", [2, 3], 10, 35, (1, -1, 2, -2, 3, -3)),
    ]:
        core = shrink_scale_omega_core(N, m_list, M, anc, domain='Z')
        print(f"  {name}: |core|={len(core)} -> {core}", flush=True)

    print("\n=== PART 2: Minimal Forced-Edge Cores for Bounded-Ratio on Z ===", flush=True)
    cores_z = [
        (Fraction(2, 1), [-10, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10]),
        (Fraction(5, 2), [-21, -16, -13, -10, -9, -8, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 21]),
    ]
    for C, elts in cores_z:
        pairs = analyze_bounded_ratio_assumptions(elts, C)
        print(f"\n  C = {C} on Z (|elts|={len(elts)}): ONLY {len(pairs)} forced edges needed!", flush=True)
        # Group by |x| of smaller element
        from collections import defaultdict
        by_small = defaultdict(list)
        max_small = 0
        min_ratio = 999.0
        for x, y in pairs:
            by_small[abs(x)].append((x, y))
            max_small = max(max_small, abs(x))
            if abs(x) > 0:
                min_ratio = min(min_ratio, abs(y) / abs(x))
        print(f"    max |x| on left of forced edges = {max_small}, min ratio |y|/|x| (x!=0) = {min_ratio:.3f}")
        for k in sorted(by_small):
            print(f"    |x|={k:2d} ({len(by_small[k]):2d} edges): {by_small[k][:10]}")
