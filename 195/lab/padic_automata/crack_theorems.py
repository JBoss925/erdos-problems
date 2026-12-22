"""
Surgical Theorem-Cracking Script for Attacks A & B:
  1. Shrink 2-scale M=5 on Z (with ONLY the 5 edges [(2,7),(2,9),(-2,-9),(-2,-7),(-2,11)])
     to a tiny minimal UNSAT core!
  2. Find the exact forced M-bound edges for Joint (2,3)-scale on Z at M=15, 22, 28
     to spot the EXACT parametric family in M!
  3. Test if 2-scale on Z with ONLY 2 < 27, -2 < -27 (or M=10 on sparse 2,3-multiples)
     is UNSAT — testing the 3^k > M amplification hypothesis!
  4. Test Bounded-Ratio on Z with C=4 exact N*, and test sparse/parametric subsets for all-C proof!
"""
import time
from fractions import Fraction
from pysat.solvers import Solver


def solve_scale_with_edges(elts, m_list, extra_edges):
    """Pure scale-invariant order on elts with 0<x, x<mx, x<y <=> mx<my, 4-AP-free, plus extra_edges (u < v)."""
    elts = sorted(set(elts))
    n = len(elts)
    idx = {x: i for i, x in enumerate(elts)}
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
        for x in elts:
            if x != 0:
                clauses.append([lt(i0, idx[x])])
    for x in elts:
        if x != 0:
            for m in m_list:
                if (m * x) in idx:
                    clauses.append([lt(idx[x], idx[m * x])])
    for m in m_list:
        for i in range(n):
            mxi = m * elts[i]
            if mxi not in idx:
                continue
            imxi = idx[mxi]
            for j in range(i + 1, n):
                mxj = m * elts[j]
                if mxj not in idx:
                    continue
                imxj = idx[mxj]
                l1 = lt(i, j)
                l2 = lt(imxi, imxj)
                clauses.append([-l1, l2])
                clauses.append([l1, -l2])
    for u, v in extra_edges:
        if u in idx and v in idx:
            clauses.append([lt(idx[u], idx[v])])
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
    with Solver(name='cadical195', bootstrap_with=clauses) as s:
        return s.solve()


def shrink_with_edges(elts, m_list, extra_edges):
    cur = sorted(set(elts))
    assert not solve_scale_with_edges(cur, m_list, extra_edges), "Must be UNSAT!"
    # Keep endpoints of extra_edges mandatory or allow deleting them too
    changed = True
    while changed:
        changed = False
        for x in sorted(cur, key=lambda v: (-abs(v), -v)):
            trial = [y for y in cur if y != x]
            if not solve_scale_with_edges(trial, m_list, extra_edges):
                cur = trial
                changed = True
                break
    return sorted(cur)


def check_joint23_simple_pattern():
    """
    WAIT A SECOND! Check WHY Joint (2,3)-scale on Z died at M=28, N=55!
    Let's extract the minimal M-bound edges for M=15 (N=40) and M=22 (N=45)!
    """
    from probe_a_b_deep import analyze_scale_assumptions
    for M, N in [(15, 40), (22, 45)]:
        t0 = time.time()
        edges = analyze_scale_assumptions(list(range(-N, N + 1)), [2, 3], M, (1, -1, 2, -2, 3, -3))
        print(f"  Joint(2,3) M={M}, N={N} ({time.time()-t0:.1f}s): needed edges ({len(edges)}): {edges}", flush=True)


def test_parametric_2scale_contradiction():
    """
    TEST A WILD HYPOTHESIS FOR ALL-M 2-SCALE-INVARIANT OBSTRUCTION ON Z!!
    In 2-scale M=5, the 5 needed edges were [(2,7), (2,9), (-2,-9), (-2,-7), (-2,11)].
    Wait: what if we scale (7, 9, 11) by k, OR replace by (2k-1, 2k+1, 2k+3)?!
    WAIT A SECOND!! Look at (2, 7), (2, 9), (-2, -7), (-2, -9), (-2, 11):
    Notice ALL FIVE are of the form (+/-2 < u) for consecutive odd integers u in {7, 9, 11}!!
    TEST: for ANY odd k (e.g., k = 5, 7, 9, 11, 13, 15, 25, 101!!),
    is 2-scale-invariant 4-AP-free order UNSAT with JUST the edges
        (2 < u) and (-2 < u) for u in {±k, ±(k+2), ±(k+4)}
    on a small set of multiples & sums of {0, ±1, ±2, ..., ±k, ...}?!
    LET'S TEST THIS RIGHT NOW!!
    """
    print("\n=== TEST 1: Shrink 2-scale M=5 core (5 edges) ===", flush=True)
    edges5 = [(2, 7), (2, 9), (-2, -9), (-2, -7), (-2, 11)]
    t0 = time.time()
    core = shrink_with_edges(list(range(-50, 51)), [2], edges5)
    print(f"  2-scale M=5 minimal core (|S|={len(core)}, {time.time()-t0:.1f}s): {core}", flush=True)

    # Now test if scaling / shifting that EXACT core pattern works for arbitrary odd k!
    print("\n=== TEST 2: Does a SINGLE odd k > M kill 2-scale on Z? ===", flush=True)
    # Test if {0, ±1, ±2, ..., ±6, ±k, ±2k, ±3k, ±(k+2), ±(k-2), ...} with 2 < y and -2 < y for |y| >= k is UNSAT!
    for k in [5, 7, 9, 11, 13, 15, 21, 27, 51]:
        # Build a compact set around powers of 2 times small numbers and around k!
        S = set()
        for a in range(-6, 7):
            for p2 in [1, 2, 4]:
                S.add(a * p2)
        for delta in range(-8, 9):
            v = k + delta
            for sgn in [1, -1]:
                for p2 in [1, 2]:
                    S.add(sgn * v * p2)
                    S.add(sgn * (2 * v + 1))
                    S.add(sgn * (2 * v - 1))
        # Actually keep |S| <= 90 so it solves in < 0.5s!
        # Let's build S intelligently from the M=5 core structure once we see it,
        # first test a clean parametric set of size ~60:
        S2 = {0}
        for x in [1, 2, 3, 4, 6, 8, 9, 12]:
            S2.add(x); S2.add(-x)
        for u in [k, k + 2, k + 4, k - 2]:
            for mult in [1, 2, 4]:
                S2.add(u * mult); S2.add(-u * mult)
            # Also AP completions with ±1, ±2, ±3, ±4
            for b in [-4, -3, -2, -1, 1, 2, 3, 4]:
                S2.add(2 * u - b); S2.add(-(2 * u - b))
        # Restrict to <= 85 elements
        S2 = sorted(S2)
        extra = []
        for a in [2, -2]:
            for y in S2:
                if abs(y) >= k:
                    extra.append((a, y))
        sat = solve_scale_with_edges(S2, [2], extra)
        print(f"  k={k:2d} (|S|={len(S2):3d}): {'SAT' if sat else 'UNSAT'}", flush=True)


if __name__ == '__main__':
    test_parametric_2scale_contradiction()
    print("\n=== TEST 3: Joint (2,3)-scale forced edges at M=15, 22 ===", flush=True)
    check_joint23_simple_pattern()
