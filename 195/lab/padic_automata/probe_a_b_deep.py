"""
Deep Probe of Attack A:
  1. Minimal UNSAT core & forced-edge analysis for:
     - 2-scale on Z at M=5 (N=50)
     - Joint (2,3)-scale on Z at M=7, 10 (N=35) -> WHICH M-bound edges are used?
  2. Test 2-scale on Z at M=10 for N=80, 95 (does 2-scale on Z die for M=10 too?!)
  3. Test Joint (2,3)-scale on Z with ONLY omega-bound on anchor=(1,-1,2,-2) vs (1,-1,2,-2,3,-3)
     at M=25, 30, 35!
  4. Test Z3 real-potential ansatz H(2^v u) = r(u) + v with r(u) >= 0 and r(u) > 1 for |u| > M!
"""
import time
import z3
from pysat.solvers import Solver
from attack_a3_true_omega import solve_true_scale_omega


def analyze_scale_assumptions(elts, m_list, M_bound, anchor_set):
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
    # Transitivity
    for i in range(n):
        for j in range(i + 1, n):
            vij = var_id[(i, j)]
            for k in range(j + 1, n):
                vjk = var_id[(j, k)]
                vik = var_id[(i, k)]
                clauses.append([-vij, -vjk, vik])
                clauses.append([vij, vjk, -vik])
    # 0 < x, x < m*x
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
    # Scale invariance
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

    # M-bound edges as assumptions
    assumps = []
    lit_to_pair = {}
    seen_lits = set()
    for a in anchor_set:
        if a in idx:
            ia = idx[a]
            for y in elts:
                if abs(y) > M_bound and y != a:
                    lit = lt(ia, idx[y])
                    if lit not in seen_lits:
                        seen_lits.add(lit)
                        assumps.append(lit)
                        lit_to_pair[lit] = (a, y)

    with Solver(name='cadical195', bootstrap_with=clauses) as s:
        sat = s.solve(assumptions=assumps)
        if sat:
            return None
        core = list(s.get_core())
        for lit in list(core):
            trial = [l for l in core if l != lit]
            if not s.solve(assumptions=trial):
                core = trial
        return [lit_to_pair[l] for l in core]


def test_z3_2scale_potential(N, M_bound, domain='Z'):
    """
    Tests exact valuation-cylinder potential H(2^v * u) = r(u) + v (for odd u)
    with H(0) = -1000, r(u) >= 0, and omega-order finiteness r(u) > 1 for |u| > M_bound
    (meaning 2 < u for all odd |u| > M_bound, and H(2) = r(1)+1 < r(u) if we fix r(1)=0!).
    Wait: more generally, just enforce H(2) < H(u) and H(-2) < H(u) for all odd |u| > M_bound!
    """
    elts = list(range(-N, N + 1)) if domain == 'Z' else list(range(0, N + 1))
    odds = sorted(set(x >> ((x & -x).bit_length() - 1) for x in elts if x != 0))
    s = z3.Solver()
    r = {u: z3.Real(f"r_{u}") for u in odds}

    def H(x):
        if x == 0:
            return z3.RealVal(-1000000)
        v = (x & -x).bit_length() - 1
        u = x >> v
        return r[u] + v

    # Distinct values (strict total order): actually just require strict inequalities in 4-APs
    # and require r[u] >= 0 and H(1), H(-1), H(2), H(-2) < H(u) for |u| > M_bound
    for u in odds:
        s.add(r[u] >= 0)
    # Distinctness on elts? To avoid ties, require H(x) != H(y) for x != y
    for i in range(len(elts)):
        for j in range(i + 1, len(elts)):
            # Only need H(x) != H(y) when x, y have different odd parts (same odd part already differs by v)
            xi, xj = elts[i], elts[j]
            if xi == 0 or xj == 0:
                continue
            vi = (xi & -xi).bit_length() - 1
            vj = (xj & -xj).bit_length() - 1
            if (xi >> vi) != (xj >> vj):
                s.add(H(xi) != H(xj))

    anchors = [1, -1, 2, -2] if domain == 'Z' else [1, 2]
    for a in anchors:
        if a in elts:
            for y in elts:
                if abs(y) > M_bound and y != a:
                    s.add(H(a) < H(y))

    # No monotone 4-AP
    elt_set = set(elts)
    for i in range(len(elts)):
        a = elts[i]
        for j in range(i + 1, len(elts)):
            b = elts[j]
            d = b - a
            c = b + d
            e = c + d
            if c in elt_set and e in elt_set:
                Ha, Hb, Hc, He = H(a), H(b), H(c), H(e)
                s.add(z3.Not(z3.And(Ha < Hb, Hb < Hc, Hc < He)))
                s.add(z3.Not(z3.And(Ha > Hb, Hb > Hc, Hc > He)))

    t0 = time.time()
    res = s.check()
    dt = time.time() - t0
    if res == z3.sat:
        m = s.model()
        vals = {u: float(m.eval(r[u]).as_fraction()) for u in odds[:12]}
        return 'SAT', dt, vals
    return str(res).upper(), dt, None


if __name__ == '__main__':
    print("=== 1. Forced M-Bound Edge Core for Joint (2,3)-scale on Z (M=10, [-27,27]) ===", flush=True)
    core27 = [-27, -24, -22, -21, -20, -17, -16, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -3, -2, -1, 0,
              1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 21, 22, 24, 27]
    edges = analyze_scale_assumptions(core27, [2, 3], 10, (1, -1, 2, -2, 3, -3))
    print(f"  Needed M-bound edges ({len(edges)}): {edges}", flush=True)

    print("\n=== 2. Check Joint (2,3)-scale on Z with ONLY M-bound on (1, -1, 2, -2, 3, -3) at M=25, 30 ===", flush=True)
    for M, N_list in [(10, [30, 35]), (15, [40, 45, 50]), (22, [45, 50]), (28, [55, 65])]:
        out = []
        for N in N_list:
            sat, _, dt = solve_true_scale_omega(N, [2, 3], M, (1, -1, 2, -2, 3, -3), domain='Z')
            out.append(f"N={N}:{'SAT' if sat else 'UNSAT'}({dt:.2f}s)")
            if not sat:
                break
        print(f"  Joint(2,3) M={M:2d}: " + "  ".join(out), flush=True)

    print("\n=== 3. Check 2-scale on Z at M=5 (forced edge core) and M=8, 9, 10 ===", flush=True)
    edges2_5 = analyze_scale_assumptions(list(range(-50, 51)), [2], 5, (1, -1, 2, -2))
    print(f"  2-scale M=5 on [-50,50]: needed M-bound edges ({len(edges2_5)}): {edges2_5}", flush=True)
    for M, N_list in [(8, [55, 65, 75]), (10, [75, 85])]:
        out = []
        for N in N_list:
            sat, _, dt = solve_true_scale_omega(N, [2], M, (1, -1, 2, -2), domain='Z')
            out.append(f"N={N}:{'SAT' if sat else 'UNSAT'}({dt:.2f}s)")
            if not sat:
                break
        print(f"  2-scale M={M:2d}: " + "  ".join(out), flush=True)

    print("\n=== 4. Z3 Real-Potential Ansatz H(2^v u) = r(u) + v on Z and N ===", flush=True)
    for dom in ['Z', 'N']:
        for M in [3, 5, 7, 10]:
            for N in [15, 25, 35]:
                if N <= M:
                    continue
                res, dt, vals = test_z3_2scale_potential(N, M, domain=dom)
                print(f"  Z3 H(2^v u)=r(u)+v dom={dom} M={M:2d} N={N:2d}: {res:5s} ({dt:.2f}s)", flush=True)
                if res == 'UNSAT':
                    break
