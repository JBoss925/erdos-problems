"""
Attack A2: TRUE m-Scale-Invariant OMEGA-Orders (Enforcing Finite Predecessors!)
In Attack A1, we discovered that WITHOUT enforcing finite predecessors of {1, m},
the SAT solver cheats by using the non-omega dense/eta*omega order (v_m(x), m-adic LSB),
which puts infinitely many coprime integers before m!

Here we test GENUINE omega-orders by enforcing TWO exact omega-order conditions:
  Mode 1 (Radius-M Omega Shell Reachability):
    There exists finite M such that for every y with |y| > M,  1 < y  (and/or m < y).
    Note: by m-scale-invariance, m < y for all |y| > M ALSO forces m^{k+1} < m^k * y!
    Wait: in ANY true omega-order, for EVERY fixed a (like a=1, a=-1, a=m),
    there MUST exist a finite M_a such that a < y for ALL |y| > M_a!
    Let's test M = 1, 2, 3, 5, 8, 12, 18, 25 on [-N, N] for m in {2, -2, 3, -3, (2,3)}!

  Mode 2 (Valuation-Cylinder Potential H(m^v u) = r(u) + v via Z3 / SAT):
    For 2-scale-invariant omega-orders, test whether H(2^v u) = r(u) + v with r(u) >= 0
    and bounded-below / growing r(u) -> +infty can avoid 4-APs on [-N, N]!
    Wait: what if r(u) is unrestricted real-valued EXCEPT r(u) >= r(1) for |u| > M?
"""
import time
from pysat.solvers import Solver


def solve_scale_omega(N, m_list, M_bound, anchor_set=(1,), domain='Z', solver_name='cadical195'):
    """
    Tests m-scale-invariant 4-AP-free order on [-N, N] (or [0, N]) WITH
    omega-order finiteness: for each a in anchor_set, a < y for all y with |y| > M_bound.
    Also propagates m-scale-invariance of this constraint: m^k * a < m^k * y whenever in [-N, N]!
    """
    elts = list(range(-N, N + 1)) if domain == 'Z' else list(range(0, N + 1))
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

    # 1. Transitivity
    for i in range(n):
        for j in range(i + 1, n):
            vij = var_id[(i, j)]
            for k in range(j + 1, n):
                vjk = var_id[(j, k)]
                vik = var_id[(i, k)]
                clauses.append([-vij, -vjk, vik])
                clauses.append([vij, vjk, -vik])

    # 2. 0 < x for all x != 0; x < m*x for all x != 0
    i0 = idx[0]
    for x in elts:
        if x != 0:
            clauses.append([lt(i0, idx[x])])
            for m in m_list:
                if (m * x) in idx:
                    clauses.append([lt(idx[x], idx[m * x])])

    # 3. Scale invariance x < y <=> m*x < m*y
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

    # 4. Omega-order finite predecessor bound: for each a in anchor_set, a < y for all |y| > M_bound
    for a in anchor_set:
        if a in idx:
            ia = idx[a]
            for y in elts:
                if abs(y) > M_bound and y != a:
                    clauses.append([lt(ia, idx[y])])

    # 5. No monotone 4-AP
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

    t0 = time.time()
    with Solver(name=solver_name, bootstrap_with=clauses) as s:
        sat = s.solve()
        dt = time.time() - t0
        if not sat:
            return False, None, dt
        model = set(s.get_model())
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
        return True, order, dt


def sweep_scale_omega(name, m_list, domain='Z', anchor_set=(1,), M_list=(1, 2, 3, 5, 8, 12, 16, 20), N_max=60):
    print(f"\n=== {name} (m={m_list}, domain={domain}, anchors={anchor_set}) ===", flush=True)
    for M in M_list:
        ns = [n for n in [12, 18, 25, 35, 45, 60] if n > M and n <= N_max]
        res = []
        hit_unsat = False
        for N in ns:
            sat, order, dt = solve_scale_omega(N, m_list, M, anchor_set=anchor_set, domain=domain)
            res.append(f"N={N}:{'SAT' if sat else 'UNSAT'}({dt:.2f}s)")
            if not sat:
                hit_unsat = True
                break
        print(f"  M={M:2d}: " + "  ".join(res), flush=True)
        if not hit_unsat and order is not None:
            pos_1 = order.index(1) if 1 in order else -1
            pos_2 = order.index(2) if 2 in order else -1
            pos_m1 = order.index(-1) if -1 in order else -1
            print(f"       -> pos(1)={pos_1}, pos(-1)={pos_m1}, pos(2)={pos_2}; prefix[:20]={order[:20]}", flush=True)


if __name__ == '__main__':
    print("Attack A2: True m-Scale-Invariant Omega-Orders (with Finite Predecessor Bound M)", flush=True)
    sweep_scale_omega("2-scale on Z (anchor=1)", [2], 'Z', anchor_set=(1,), M_list=(1, 2, 3, 5, 8, 12, 18), N_max=55)
    sweep_scale_omega("2-scale on Z (anchors=1,-1)", [2], 'Z', anchor_set=(1, -1), M_list=(2, 4, 6, 10, 15), N_max=55)
    sweep_scale_omega("2-scale on N (anchor=1)", [2], 'N', anchor_set=(1,), M_list=(1, 2, 3, 5, 8, 12), N_max=65)
    sweep_scale_omega("(-2)-scale on Z (anchors=1,-1)", [-2], 'Z', anchor_set=(1, -1), M_list=(2, 4, 6, 10, 15), N_max=55)
    sweep_scale_omega("3-scale on Z (anchors=1,-1)", [3], 'Z', anchor_set=(1, -1), M_list=(2, 4, 6, 10, 15), N_max=55)
    sweep_scale_omega("(-3)-scale on Z (anchors=1,-1)", [-3], 'Z', anchor_set=(1, -1), M_list=(2, 4, 6, 10, 15), N_max=55)
    sweep_scale_omega("Joint (2,3)-scale on Z (anchors=1,-1)", [2, 3], 'Z', anchor_set=(1, -1), M_list=(2, 4, 6, 10, 15, 22), N_max=55)
    sweep_scale_omega("Joint (2,3)-scale on N (anchor=1)", [2, 3], 'N', anchor_set=(1,), M_list=(1, 2, 3, 5, 8, 12, 18), N_max=65)
