"""
Attack C: Inverse-Coordinate Pi^0_1 Multi-Scale Cut SAT & Phase Transition R*(c).

Implements the exact Pairwise-Precedence + Multi-Scale Cut CNF encoding from
195/kg/nodes/bridges_logic_comp/sat-smt-transducer-and-window-synthesis.md:
  - Variables P_{u,v} (u < v in [-R, R]): O(R^2), completely independent of g(R)!
  - Strict total order on [-R, R] (full transitivity for R <= 65, lazy CEGAR for larger R).
  - Monotone 4-AP avoidance on [-R, R].
  - Multi-scale cut predicates C^{(r)}_y = (f^{-1}(y) <= g(r)) for selected radii r:
      * C^{(r)}_x = True for all |x| <= r
      * Downward closure: (C^{(r)}_v /\ P_{u,v}) -> C^{(r)}_u
      * Scale monotonicity: C^{(r_i)}_y -> C^{(r_{i+1})}_y
      * Exact outer-ring cardinality: sum_{|y| > r} C^{(r)}_y <= g(r) - 2*r
  Soundness: ANY 4-AP-free bijection f : N <-> Z with T_f(r) <= g(r) for all r in scales
             satisfies this CNF! So UNSAT is a 100% rigorous global refutation!
"""

import math
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def build_multiscale_cut_cnf(R, g_func, scales=None, break_sign_symmetry=True, lazy_transitivity=False):
    """
    Build CNF for [-R, R] with multi-scale cuts at radii in `scales`.
    If scales is None, use all r >= 1 such that 2*r <= g(r) < 2*R.
    """
    elems = list(range(-R, R + 1))
    n = len(elems)
    if scales is None:
        scales = [r for r in range(1, R) if g_func(r) < 2 * R]
    else:
        scales = [r for r in scales if 1 <= r < R and g_func(r) < 2 * R]

    # Check immediate pigeonhole violation
    for r in scales:
        if g_func(r) < 2 * r:
            return [[1], [-1]], {}, {}, scales, 1

    var = {}
    nxt = 1
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            v = elems[j]
            var[(u, v)] = nxt
            nxt += 1

    def lt(u, v):
        return var[(u, v)] if u < v else -var[(v, u)]

    clauses = []

    # Sound symmetry breaking: x -> -x preserves [-r, r] for all r!
    # So we may assume 1 precedes -1 (i.e., f^{-1}(1) < f^{-1}(-1)).
    if break_sign_symmetry and R >= 1:
        clauses.append([lt(1, -1)])

    # Transitivity (full if not lazy)
    if not lazy_transitivity:
        for i in range(n):
            u = elems[i]
            for j in range(i + 1, n):
                v = elems[j]
                vuv = var[(u, v)]
                for k in range(j + 1, n):
                    w = elems[k]
                    clauses.append([-vuv, -var[(v, w)], var[(u, w)]])
                    clauses.append([vuv, var[(v, w)], -var[(u, w)]])

    # Monotone 4-AP avoidance on [-R, R]
    for a in range(-R, R + 1):
        for d in range(1, (R - a) // 3 + 1):
            l1 = lt(a, a + d)
            l2 = lt(a + d, a + 2 * d)
            l3 = lt(a + 2 * d, a + 3 * d)
            clauses.append([-l1, -l2, -l3])
            clauses.append([l1, l2, l3])

    # Multi-scale cut variables C[(r, y)] ONLY for outer ring |y| > r (inner ring is fixed True!)
    cut_var = {}
    for r in scales:
        for y in elems:
            if abs(y) > r:
                cut_var[(r, y)] = nxt
                nxt += 1

    # Downward closure for each scale r
    for r in scales:
        inner = [x for x in elems if abs(x) <= r]
        outer = [y for y in elems if abs(y) > r]
        # 1) u in outer, v in inner: (u < v) -> C^{(r)}_u
        for u in outer:
            cu = cut_var[(r, u)]
            for v in inner:
                clauses.append([-lt(u, v), cu])
        # 2) u in outer, v in outer: (C^{(r)}_v /\ u < v) -> C^{(r)}_u
        for idx_u, u in enumerate(outer):
            cu = cut_var[(r, u)]
            for v in outer[idx_u + 1:]:
                cv = cut_var[(r, v)]
                puv = lt(u, v)
                clauses.append([-cv, -puv, cu])
                clauses.append([-cu, puv, cv])

    # Scale monotonicity: r1 < r2 => C^{(r1)}_y -> C^{(r2)}_y for |y| > r2
    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for y in elems:
            if abs(y) > r2:
                clauses.append([-cut_var[(r1, y)], cut_var[(r2, y)]])

    # Outer-ring cardinality constraints: sum_{|y|>r} C^{(r)}_y <= g(r) - 2*r
    top_id = nxt - 1
    for r in scales:
        bound = g_func(r) - 2 * r
        outer_lits = [cut_var[(r, y)] for y in elems if abs(y) > r]
        if bound < 0:
            return [[1], [-1]], var, cut_var, scales, top_id
        if bound == 0:
            for l in outer_lits:
                clauses.append([-l])
        elif bound < len(outer_lits):
            enc = CardEnc.atmost(lits=outer_lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
            clauses.extend(enc.clauses)
            top_id = enc.nv

    return clauses, var, cut_var, scales, top_id


def solve_multiscale_cut(R, g_func, scales=None, lazy_transitivity=False, time_limit=None):
    t0 = time.time()
    clauses, var, cut_var, used_scales, top_id = build_multiscale_cut_cnf(
        R, g_func, scales=scales, lazy_transitivity=lazy_transitivity
    )
    t_build = time.time() - t0
    t1 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        if not lazy_transitivity:
            sat = s.solve()
            model = s.get_model() if sat else None
            iters = 1
        else:
            # Lazy transitivity CEGAR loop
            elems = list(range(-R, R + 1))
            iters = 0
            while True:
                iters += 1
                sat = s.solve()
                if not sat:
                    model = None
                    break
                mset = set(s.get_model())
                # Detect 3-cycles in tournament
                added = 0
                for i in range(len(elems)):
                    u = elems[i]
                    for j in range(i + 1, len(elems)):
                        v = elems[j]
                        uv = (var[(u, v)] in mset)
                        for k in range(j + 1, len(elems)):
                            w = elems[k]
                            vw = (var[(v, w)] in mset)
                            uw = (var[(u, w)] in mset)
                            if uv and vw and not uw:
                                s.add_clause([-var[(u, v)], -var[(v, w)], var[(u, w)]])
                                added += 1
                            elif (not uv) and (not vw) and uw:
                                s.add_clause([var[(u, v)], var[(v, w)], -var[(u, w)]])
                                added += 1
                if added == 0:
                    model = s.get_model()
                    break
    t_solve = time.time() - t1
    return sat, model, var, used_scales, top_id, len(clauses), t_build, t_solve, iters


def inspect_model_ranks(R, model, var, g_func):
    mset = set(model)
    elems = list(range(-R, R + 1))
    order = []
    for x in elems:
        rk = sum(1 for y in elems if y != x and ((var[(y, x)] in mset) if y < x else (-var[(x, y)] in mset)))
        order.append((rk, x))
    order.sort()
    seq = [x for _, x in order]
    pos = {x: i for i, x in enumerate(seq)}
    # Check 4-AP freeness
    for a in range(-R, R + 1):
        for d in range(1, (R - a) // 3 + 1):
            p = [pos[a], pos[a + d], pos[a + 2 * d], pos[a + 3 * d]]
            assert not (p[0] < p[1] < p[2] < p[3] or p[0] > p[1] > p[2] > p[3])
    # Compute empirical T_R(r) / r
    ratios = []
    for r in range(1, R + 1):
        tr = max(pos[x] for x in range(-r, r + 1))
        ratios.append((r, tr, g_func(r), tr / r))
    max_ratio = max(x[3] for x in ratios)
    return seq, max_ratio, ratios


if __name__ == "__main__":
    print("=== Attack C: Multi-Scale Cut SAT Sweep for g_c(r) = floor(c * r) ===")
    for c in [3.0, 3.25, 3.5, 3.75, 4.0, 4.25]:
        print(f"\n--- Slope c = {c:.2f} (g(r) = floor({c}*r)) ---")
        g = lambda r, c=c: int(math.floor(c * r))
        R_unsat = None
        for R in [10, 12, 15, 18, 22, 26, 30, 35, 40]:
            sat, model, var, scales, nvars, ncl, tb, ts, it = solve_multiscale_cut(R, g)
            status = "SAT  " if sat else "UNSAT"
            print(f"  R={R:2d} (scales={len(scales):2d}, vars={nvars:6d}, cl={ncl:7d}): {status} (build={tb:.2f}s, solve={ts:.2f}s)")
            if not sat:
                R_unsat = R
                break
            if ts > 20.0:
                print("  (stopping sweep for this c due to solve time > 20s)")
                break
        if R_unsat is not None:
            # Binary search exact R*(c)!
            lo = max(2, R_unsat - 5)
            hi = R_unsat
            for r_test in range(lo, hi):
                sat, _, _, _, _, _, _, ts, _ = solve_multiscale_cut(r_test, g)
                print(f"    exact check R={r_test:2d}: {'SAT' if sat else 'UNSAT'} ({ts:.2f}s)")
                if not sat:
                    R_unsat = r_test
                    break
            print(f"  >>> EXACT EXTINCTION RADIUS R*({c:.2f}) = {R_unsat} <<<")
