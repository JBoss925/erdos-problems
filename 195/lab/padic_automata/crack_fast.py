"""
Fast Theorem-Cracker for Attacks A & B:
  1. Fast chunk-deletion MUS shrink for 2-scale M=5 core (5 edges) on [-50, 50]
  2. Parametric test of 2-scale & Joint (2,3)-scale UNSAT cores for arbitrary k/M
  3. Exact negabinary & balanced-ternary Q-lag UNSAT tests (via Automatic Pumping Bound!)
  4. Fast 3-adic / doubly-infinite (omega* + omega) SAT probe: does 3-adic selective kill
     allow a 4-AP-free omega*+omega bijection, or what's the exact 3-adic safe-completion obstruction?
"""
import time
from fractions import Fraction
from pysat.solvers import Solver
from crack_theorems import solve_scale_with_edges
from probe_a_b_deep import analyze_scale_assumptions


def fast_shrink(elts, m_list, extra_edges):
    """Divide-and-conquer (QuickXplain-style) fast deletion MUS."""
    cur = sorted(set(elts))
    assert not solve_scale_with_edges(cur, m_list, extra_edges), "Must be UNSAT"
    # Phase 1: Coarse chunk deletion (drop chunks of size step)
    for step in [20, 10, 5, 2, 1]:
        i = 0
        # Sort candidates by descending |x|
        cands = sorted(cur, key=lambda v: (-abs(v), -v))
        while i < len(cands):
            chunk = set(cands[i:i + step])
            trial = [x for x in cur if x not in chunk]
            if not solve_scale_with_edges(trial, m_list, extra_edges):
                cur = trial
            i += step
    return sorted(cur)


def test_attack_a_cores():
    print("=== 1. Fast MUS Shrink of 2-scale M=5 Core (5 edges) ===", flush=True)
    edges5 = [(2, 7), (2, 9), (-2, -9), (-2, -7), (-2, 11)]
    t0 = time.time()
    core = fast_shrink(list(range(-50, 51)), [2], edges5)
    print(f"  2-scale M=5 core (|S|={len(core)}, {time.time()-t0:.1f}s): {core}", flush=True)

    print("\n=== 2. Joint (2,3)-scale Forced-Edge Cores at M=15 (N=40) and M=22 (N=45) ===", flush=True)
    for M, N in [(15, 40), (22, 45)]:
        t0 = time.time()
        edges = analyze_scale_assumptions(list(range(-N, N + 1)), [2, 3], M, (1, -1, 2, -2, 3, -3))
        print(f"  Joint(2,3) M={M}, N={N} ({time.time()-t0:.1f}s): {len(edges)} edges -> {edges}", flush=True)

    print("\n=== 3. Test Joint (2,3)-scale with ONLY anchor=(2, -2) (NO 1,-1,3,-3!) ===", flush=True)
    for M, N in [(4, 15), (7, 30), (10, 35), (15, 40), (22, 45), (28, 55)]:
        elts = list(range(-N, N + 1))
        extra = [(a, y) for a in (2, -2) for y in elts if abs(y) > M and y != a]
        sat = solve_scale_with_edges(elts, [2, 3], extra)
        print(f"  Joint(2,3) ONLY (2,-2)<y for |y|>{M:2d}, N={N:2d}: {'SAT' if sat else 'UNSAT'}", flush=True)

    print("\n=== 4. Test if 2-scale on Z is UNSAT for M=10 at N=95, 110 (sparse or dense) ===", flush=True)
    # Build dense [-45, 45] + multiples of 2 up to 120? Wait: let's test dense N=95 with 2-scale M=10?
    # Better: check M=9 at N=65, 75, 85 first!
    for M, N in [(9, 65), (9, 75), (10, 95)]:
        elts = list(range(-N, N + 1))
        extra = [(a, y) for a in (1, -1, 2, -2) for y in elts if abs(y) > M and y != a]
        t0 = time.time()
        sat = solve_scale_with_edges(elts, [2], extra)
        print(f"  2-scale M={M:2d}, N={N:2d}: {'SAT' if sat else 'UNSAT'} ({time.time()-t0:.2f}s)", flush=True)


def test_length_lag_automatic():
    """
    Direct test of Automatic Pumping Bound length-lag:
      len_b(y) >= len_b(x) + Q  ==>  x < y
    for negabinary (base -2) and balanced ternary (base 3)!
    """
    def len_negabinary(n):
        if n == 0:
            return 0
        c = 0
        while n != 0:
            r = n % -2
            n = n // -2
            if r < 0:
                r += 2
                n += 1
            c += 1
        return c

    def len_bt(n):
        if n == 0:
            return 0
        c = 0
        while n != 0:
            r = n % 3
            if r == 2:
                n = (n + 1) // 3
            else:
                n = (n - r) // 3
            c += 1
        return c

    def solve_len_lag(N, len_fn, Q):
        elts = list(range(-N, N + 1))
        n = len(elts)
        idx = {x: i for i, x in enumerate(elts)}
        lens = [len_fn(x) for x in elts]
        var_id = {}
        forced = {}
        vid = 1
        for i in range(n):
            li = lens[i]
            for j in range(i + 1, n):
                lj = lens[j]
                if lj >= li + Q:
                    forced[(i, j)] = 1
                elif li >= lj + Q:
                    forced[(i, j)] = -1
                else:
                    var_id[(i, j)] = vid
                    vid += 1

        def status(i, j):
            if i < j:
                f = forced.get((i, j))
                return ('T', None) if f == 1 else (('F', None) if f == -1 else ('V', var_id[(i, j)]))
            else:
                f = forced.get((j, i))
                return ('F', None) if f == 1 else (('T', None) if f == -1 else ('V', -var_id[(j, i)]))

        clauses = []
        unsat = False
        def add_cl(lits):
            nonlocal unsat
            out = []
            for t, v in lits:
                if t == 'T':
                    return
                if t == 'V':
                    out.append(v)
            if not out:
                unsat = True
            else:
                clauses.append(out)
        def neg(st):
            return ('F', None) if st[0] == 'T' else (('T', None) if st[0] == 'F' else ('V', -st[1]))

        # Banded transitivity by length
        order_l = sorted(range(n), key=lambda i: (lens[i], elts[i]))
        l_sorted = [lens[i] for i in order_l]
        import bisect
        for pa in range(n):
            ia, la = order_l[pa], l_sorted[pa]
            pb_end = bisect.bisect_left(l_sorted, la + Q, pa + 1, n)
            for pb in range(pa + 1, pb_end):
                ib, lb = order_l[pb], l_sorted[pb]
                pc_end = bisect.bisect_left(l_sorted, lb + Q, pb + 1, n)
                sab = status(ia, ib)
                for pc in range(pb + 1, pc_end):
                    ic = order_l[pc]
                    sbc = status(ib, ic)
                    sac = status(ia, ic)
                    add_cl([neg(sab), neg(sbc), sac])
                    add_cl([sab, sbc, neg(sac)])

        elt_set = set(elts)
        for i in range(n):
            a = elts[i]
            for j in range(i + 1, n):
                b = elts[j]
                d = b - a
                c, e = b + d, b + 2 * d
                if c in elt_set and e in elt_set:
                    sab = status(i, j)
                    sbc = status(j, idx[c])
                    sce = status(idx[c], idx[e])
                    add_cl([neg(sab), neg(sbc), neg(sce)])
                    add_cl([sab, sbc, sce])

        if unsat:
            return False, 0.0
        t0 = time.time()
        with Solver(name='cadical195', bootstrap_with=clauses) as s:
            return s.solve(), time.time() - t0

    print("\n=== 5. Direct Automatic Pumping Bound Length-Lag Tests ===", flush=True)
    for bname, fn, Qs in [
        ("Negabinary (base -2)", len_negabinary, [1, 2, 3, 4]),
        ("Balanced Ternary (base 3)", len_bt, [1, 2, 3]),
    ]:
        for Q in Qs:
            for N in [8, 15, 25, 40, 65, 95]:
                sat, dt = solve_len_lag(N, fn, Q)
                print(f"  {bname} Q={Q}, N={N:3d}: {'SAT' if sat else 'UNSAT'} ({dt:.2f}s)", flush=True)
                if not sat:
                    break
                if dt > 15.0:
                    break


if __name__ == '__main__':
    test_attack_a_cores()
    test_length_lag_automatic()
