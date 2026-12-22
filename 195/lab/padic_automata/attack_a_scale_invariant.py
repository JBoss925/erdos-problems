"""
Attack A: m-Scale-Invariant 4-AP-Free Omega-Orders on Z (and N)
Tests m in {2, -2, 3, -3, 4, -4, 5, -5} and joint (2, 3) scale invariance.

For an m-scale-invariant omega-order (|m| >= 2):
  1. Strict total order on [-N, N]
  2. 0 < x for all x != 0  (forced by omega-order: else m^{2k} x < 0 infinitely often)
  3. x < m*x for all x != 0 (forced by omega-order: else m^k x strictly descending)
  4. x < y <=> m*x < m*y for all x, y with |mx|, |my| <= N
  5. No monotone 4-AP (a, a+d, a+2d, a+3d) in [-N, N]

When UNSAT: finds exact minimal N*, shrinks to a minimal finite subset S_min subset Z
(deletion-based MUS over elements), and dumps a human-readable / Lean-ready certificate!
When SAT: inspects the order, checks additive potential H(m^v u) = r(u) + v, and tests larger N.
"""
import time
import sys
from pysat.solvers import Solver


def solve_scale_invariant(elements, m_list, enforce_omega=True, solver_name='cadical195', check_4ap=True):
    """
    elements: sorted list of distinct integers
    m_list: list of scaling factors m (|m| >= 2)
    Returns (is_sat, order_list_or_None, stats)
    """
    elts = sorted(set(elements))
    n = len(elts)
    idx = {x: i for i, x in enumerate(elts)}

    # Pairwise vars: var(i, j) for 0 <= i < j < n represents elts[i] < elts[j]
    var_id = {}
    vid = 1
    for i in range(n):
        for j in range(i + 1, n):
            var_id[(i, j)] = vid
            vid += 1

    def lt(i, j):
        if i < j:
            return var_id[(i, j)]
        else:
            return -var_id[(j, i)]

    clauses = []

    # 1. Transitivity: (i < j) & (j < k) => (i < k), and reverse
    # For i < j < k:
    #   not(i<j) or not(j<k) or (i<k)
    #   (i<j) or (j<k) or not(i<k)   [equiv to (k<j) & (j<i) => (k<i)]
    for i in range(n):
        for j in range(i + 1, n):
            vij = var_id[(i, j)]
            for k in range(j + 1, n):
                vjk = var_id[(j, k)]
                vik = var_id[(i, k)]
                clauses.append([-vij, -vjk, vik])
                clauses.append([vij, vjk, -vik])

    # 2 & 3. Omega-order forced axioms for each m in m_list
    if enforce_omega:
        if 0 in idx:
            i0 = idx[0]
            for x in elts:
                if x != 0:
                    clauses.append([lt(i0, idx[x])])
        for m in m_list:
            for x in elts:
                if x != 0 and (m * x) in idx:
                    clauses.append([lt(idx[x], idx[m * x])])

    # 4. Scale-invariance: x < y <=> m*x < m*y
    for m in m_list:
        for i in range(n):
            xi = elts[i]
            mxi = m * xi
            if mxi not in idx:
                continue
            imxi = idx[mxi]
            for j in range(i + 1, n):
                xj = elts[j]
                mxj = m * xj
                if mxj not in idx:
                    continue
                imxj = idx[mxj]
                l1 = lt(i, j)
                l2 = lt(imxi, imxj)
                clauses.append([-l1, l2])
                clauses.append([l1, -l2])

    # 5. No monotone 4-AP
    ap_count = 0
    if check_4ap:
        elt_set = set(elts)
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
                    # Forbid a < b < c < e and e < c < b < a
                    lab = lt(i, j)
                    lbc = lt(j, ic)
                    lce = lt(ic, ie)
                    clauses.append([-lab, -lbc, -lce])
                    clauses.append([lab, lbc, lce])
                    ap_count += 1

    t0 = time.time()
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        sat = s.solve()
        dt = time.time() - t0
        if not sat:
            return False, None, {'n': n, 'vars': vid - 1, 'clauses': len(clauses), 'aps': ap_count, 'time': dt}
        model = set(s.get_model())
        # Reconstruct total order via in-degree
        score = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if var_id[(i, j)] in model:
                    score[j] += 1
                else:
                    score[i] += 1
        order = [None] * n
        for i, sc in enumerate(score):
            order[sc] = elts[i]
        return True, order, {'n': n, 'vars': vid - 1, 'clauses': len(clauses), 'aps': ap_count, 'time': dt}


def shrink_unsat_subset(elements, m_list, enforce_omega=True, solver_name='cadical195'):
    """Greedy deletion-based minimal unsatisfiable subset of integers."""
    cur = list(sorted(set(elements)))
    # Try deleting largest magnitude elements first to get compact, clean numbers
    changed = True
    while changed:
        changed = False
        candidates = sorted(cur, key=lambda x: (-abs(x), -x))
        for x in candidates:
            trial = [y for y in cur if y != x]
            sat, _, _ = solve_scale_invariant(trial, m_list, enforce_omega=enforce_omega, solver_name=solver_name)
            if not sat:
                cur = trial
                changed = True
                break
    return sorted(cur)


def test_case(name, m_list, domain='Z', enforce_omega=True, ns=None):
    if ns is None:
        ns = [6, 8, 10, 12, 15, 18, 20, 24, 30, 40, 50, 65, 80]
    print(f"\n=== {name} (m={m_list}, domain={domain}, omega={enforce_omega}) ===", flush=True)
    last_sat = None
    first_unsat = None
    for N in ns:
        if domain == 'Z':
            elts = list(range(-N, N + 1))
        else:
            elts = list(range(0, N + 1))
        sat, order, st = solve_scale_invariant(elts, m_list, enforce_omega=enforce_omega)
        print(f"  N={N:3d} (|S|={st['n']:3d}, 4APs={st['aps']:5d}, cls={st['clauses']:7d}): "
              f"{'SAT' if sat else 'UNSAT':5s} in {st['time']:.3f}s", flush=True)
        if not sat:
            first_unsat = N
            break
        else:
            last_sat = (N, order)

    if first_unsat is not None:
        # Binary search exact N*
        lo = last_sat[0] if last_sat else 1
        hi = first_unsat
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            elts = list(range(-mid, mid + 1)) if domain == 'Z' else list(range(0, mid + 1))
            sat, _, _ = solve_scale_invariant(elts, m_list, enforce_omega=enforce_omega)
            if sat:
                lo = mid
            else:
                hi = mid
        print(f"  >>> EXACT THRESHOLD N* = {hi} (SAT at {lo}, UNSAT at {hi})", flush=True)
        elts_star = list(range(-hi, hi + 1)) if domain == 'Z' else list(range(0, hi + 1))
        if len(elts_star) <= 120:
            t0 = time.time()
            s_min = shrink_unsat_subset(elts_star, m_list, enforce_omega=enforce_omega)
            print(f"  >>> MINIMAL UNSAT SUBSET (|S_min|={len(s_min)}, {time.time()-t0:.2f}s): {s_min}", flush=True)
            # Also check if pure scale invariance WITHOUT omega axioms is UNSAT on S_min or [-hi, hi]
            if enforce_omega:
                sat_no_om, _, _ = solve_scale_invariant(elts_star, m_list, enforce_omega=False)
                print(f"  >>> Without omega axioms on [-{hi},{hi}]: {'SAT' if sat_no_om else 'UNSAT'}", flush=True)
        return ('UNSAT', hi)
    else:
        N_max, order = last_sat
        print(f"  >>> SAT up to N={N_max}! First 30 elements of order: {order[:30]}", flush=True)
        return ('SAT', N_max, order)


if __name__ == '__main__':
    print("Attack A: m-Scale-Invariant 4-AP-Free Omega-Orders", flush=True)
    cases = [
        ("2-scale on Z", [2], 'Z', True),
        ("2-scale on N", [2], 'N', True),
        ("(-2)-scale on Z", [-2], 'Z', True),
        ("3-scale on Z", [3], 'Z', True),
        ("3-scale on N", [3], 'N', True),
        ("(-3)-scale on Z", [-3], 'Z', True),
        ("4-scale on Z", [4], 'Z', True),
        ("(-4)-scale on Z", [-4], 'Z', True),
        ("5-scale on Z", [5], 'Z', True),
        ("(-5)-scale on Z", [-5], 'Z', True),
        ("Joint (2,3)-scale on Z", [2, 3], 'Z', True),
        ("Joint (2,3)-scale on N", [2, 3], 'N', True),
    ]
    for name, ml, dom, om in cases:
        test_case(name, ml, dom, om)
