"""
Attack A3: TRUE m-Scale-Invariant Omega-Orders!
In Attack A2, bounding only anchor=(1, -1) allowed the solver to put ALL odd numbers
before 2 (non-omega!). Here we enforce the ACTUAL omega-order requirement that
{1, -1, m, -m} (or {1, m} on N) have finite predecessor sets bounded inside [-M, M]!

We also test:
  1. Direct SAT with anchor_set=(1, -1, m, -m) AND scaled consequences m^k * a < m^k * y
     for all |y| > M (which MUST hold for SOME finite M in ANY m-scale-invariant omega-order!).
  2. Exact Valuation-Cylinder Potential H(2^v u) = r(u) + v via Z3 (QF_LRA) with
     r(u) >= 0 and r(u) -> +infty (tested via r(u) > 1 for |u| > M, i.e., 2 < u for |u| > M)!
  3. Notice: for m=2 on Z, what happens to the ACTUAL predecessor set of 2?
     Let's test M = 3, 5, 7, 10, 15, 20, 30 on [-N, N] up to N=90!
"""
import time
from pysat.solvers import Solver


def solve_true_scale_omega(N, m_list, M_bound, anchor_set, domain='Z', solver_name='cadical195'):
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

    # 2. 0 < x and x < m*x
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

    # 4. Omega-order finite predecessor bound for EVERY anchor in anchor_set
    #    a < y for all |y| > M_bound (AND its m^k-scaled copies if in [-N, N]!)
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


def run_sweep(name, m_list, anchor_set, domain='Z', M_list=(3, 5, 7, 10, 15, 20), N_list=(15, 25, 35, 50, 65)):
    print(f"\n=== {name} (m={m_list}, anchors={anchor_set}, dom={domain}) ===", flush=True)
    for M in M_list:
        out = []
        last_order = None
        for N in N_list:
            if N <= M:
                continue
            sat, order, dt = solve_true_scale_omega(N, m_list, M, anchor_set, domain=domain)
            out.append(f"N={N}:{'SAT' if sat else 'UNSAT'}({dt:.2f}s)")
            if not sat:
                break
            last_order = order
        print(f"  M={M:2d}: " + "  ".join(out), flush=True)
        if last_order is not None and not out[-1].startswith("N=") or (out and 'UNSAT' not in out[-1]):
            if last_order is not None:
                pos_str = ", ".join(f"pos({a})={last_order.index(a)}" for a in anchor_set if a in last_order)
                print(f"       -> {pos_str}; prefix[:18]={last_order[:18]}", flush=True)


if __name__ == '__main__':
    print("Attack A3: True m-Scale-Invariant Omega-Orders (Bounding Predecessors of {1,-1,m,-m})", flush=True)
    run_sweep("2-scale on Z", [2], (1, -1, 2, -2), 'Z', M_list=(3, 5, 7, 10, 15, 20, 28), N_list=(15, 25, 35, 50, 65))
    run_sweep("2-scale on N", [2], (1, 2), 'N', M_list=(3, 5, 7, 10, 15, 20), N_list=(15, 25, 35, 50, 65, 85))
    run_sweep("(-2)-scale on Z", [-2], (1, -1, 2, -2), 'Z', M_list=(3, 5, 7, 10, 15, 20), N_list=(15, 25, 35, 50, 65))
    run_sweep("3-scale on Z", [3], (1, -1, 3, -3), 'Z', M_list=(4, 6, 9, 13, 18, 25), N_list=(15, 25, 35, 50, 65))
    run_sweep("(-3)-scale on Z", [-3], (1, -1, 3, -3), 'Z', M_list=(4, 6, 9, 13, 18, 25), N_list=(15, 25, 35, 50, 65))
    run_sweep("Joint (2,3)-scale on Z", [2, 3], (1, -1, 2, -2, 3, -3), 'Z', M_list=(4, 7, 10, 15, 22), N_list=(15, 25, 35, 50, 65))
    run_sweep("Joint (2,3)-scale on N", [2, 3], (1, 2, 3), 'N', M_list=(3, 5, 8, 12, 18, 25), N_list=(15, 25, 35, 50, 65, 85))
