"""
Refine Twin-Ray exact extinction radius N*(3.25), offset C tests, DRAT certs for Twin-Ray,
and structural inspection of surviving Twin-Ray models (N=60 for c=3.50 and r^2).
"""

import math
import time
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def solve_twin_full(N, g_func, scales=None, with_proof=False):
    var = {}
    nxt = 1
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            var[(i, j)] = nxt
            nxt += 1

    def lt(i, j):
        return var[(i, j)] if i < j else -var[(j, i)]

    clauses = []
    # Transitivity
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            vij = var[(i, j)]
            for k in range(j + 1, N + 1):
                clauses.append([-vij, -var[(j, k)], var[(i, k)]])
                clauses.append([vij, var[(j, k)], -var[(i, k)]])
    # Clean
    for a in range(N + 1):
        for d in range(1, (N - a) // 3 + 1):
            l1, l2, l3 = lt(a, a + d), lt(a + d, a + 2 * d), lt(a + 2 * d, a + 3 * d)
            clauses.append([-l1, -l2, -l3])
            clauses.append([l1, l2, l3])
    # Leads(A, A) <-> NoCross(A, A)
    for x in range(N + 1):
        for y in range(N + 1):
            h = x + y + 1
            if x + 2 * h <= N:
                clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h)] if x == y else [-lt(x, x + h), -lt(x + h, x + 2 * h), lt(x, y)])
            if x + h <= N and y + h <= N and x != y:
                clauses.append([-lt(y + h, y), -lt(x, x + h), lt(x, y)])
            if y + 2 * h <= N:
                clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y)] if x == y else [-lt(y + 2 * h, y + h), -lt(y + h, y), lt(x, y)])

    if scales is None:
        scales = [r for r in range(1, N) if g_func(r) < N]
    top_id = nxt - 1
    cut_var = {}
    for r in scales:
        for y in range(r + 1, N + 1):
            top_id += 1
            cut_var[(r, y)] = top_id
    for r in scales:
        for u in range(r + 1, N + 1):
            cu = cut_var[(r, u)]
            for v in range(0, r + 1):
                clauses.append([-lt(u, v), cu])
        for u in range(r + 1, N + 1):
            cu = cut_var[(r, u)]
            for v in range(u + 1, N + 1):
                cv = cut_var[(r, v)]
                puv = lt(u, v)
                clauses.append([-cv, -puv, cu])
                clauses.append([-cu, puv, cv])
    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for y in range(r2 + 1, N + 1):
            clauses.append([-cut_var[(r1, y)], cut_var[(r2, y)]])
    for r in scales:
        bound = g_func(r) - r
        outer_lits = [cut_var[(r, y)] for y in range(r + 1, N + 1)]
        if bound < 0:
            return False, None, None, top_id, len(clauses), 0.0
        if bound == 0:
            for l in outer_lits:
                clauses.append([-l])
        elif bound < len(outer_lits):
            enc = CardEnc.atmost(lits=outer_lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
            clauses.extend(enc.clauses)
            top_id = enc.nv

    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses, with_proof=with_proof) as s:
        sat = s.solve()
        model = s.get_model() if sat else None
        proof = s.get_proof() if (with_proof and not sat) else None
    dt = time.time() - t0
    return sat, model, proof, top_id, len(clauses), dt


if __name__ == "__main__":
    print("=== 1. Exact Twin-Ray N*(3.25) ===")
    g325 = lambda r: int(math.floor(3.25 * r))
    for N in [63, 64, 65, 66]:
        sat, _, _, nv, nc, dt = solve_twin_full(N, g325)
        print(f"  Twin c=3.25, N={N}: {'SAT' if sat else 'UNSAT'} (v={nv}, cl={nc}, {dt:.2f}s)", flush=True)
        if not sat:
            print(f"  >>> EXACT Twin-Ray N*(3.25) = {N} <<<")
            break

    print("\n=== 2. Twin-Ray Offset Tests: T_A(r) <= floor(c*r + C) ===")
    for c in [2.0, 2.5]:
        for C in [1, 2]:
            g = lambda r, c=c, C=C: int(math.floor(c * r + C))
            hit = None
            for N in [15, 20, 25, 30, 35, 40, 45, 50]:
                sat, _, _, _, _, dt = solve_twin_full(N, g)
                if not sat:
                    exact = N
                    for n_t in range(max(5, N - 4), N):
                        s2, _, _, _, _, _ = solve_twin_full(n_t, g)
                        if not s2:
                            exact = n_t
                            break
                    print(f"  Twin c={c:.2f}, C={C}: UNSAT! exact N*={exact} ({dt:.2f}s)", flush=True)
                    hit = exact
                    break
            if hit is None:
                print(f"  Twin c={c:.2f}, C={C}: SAT through N=50", flush=True)

    print("\n=== 3. Twin-Ray DRAT Certificates (minimal scales) ===")
    for c, N_star, min_scales in [
        (1.50, 7, [1, 3]),
        (2.00, 14, [1, 2, 4, 5, 6]),
        (2.50, 22, [1, 2, 3, 5, 6]),
        (3.00, 48, [1, 3, 4, 6, 9, 11, 15]),
    ]:
        g = lambda r, c=c: int(math.floor(c * r))
        sat, _, proof, nv, nc, dt = solve_twin_full(N_star, g, scales=min_scales, with_proof=True)
        assert not sat
        print(f"  Twin c={c:.2f}, N*={N_star} (scales={min_scales}): vars={nv}, cl={nc}, DRAT lines={len(proof)} ({dt:.2f}s)")

    print("\n=== 4. Twin-Ray Surviving Model Structure at N=60 (c=3.50 & r^2) ===")
    for name, g in [("c=3.50", lambda r: int(math.floor(3.50 * r))), ("r^2", lambda r: r * r)]:
        sat, model, _, _, _, dt = solve_twin_full(60, g)
        if sat:
            var = {}
            nxt = 1
            for i in range(61):
                for j in range(i + 1, 61):
                    var[(i, j)] = nxt
                    nxt += 1
            mset = set(model)
            ranks = sorted((sum(1 for j in range(61) if j != i and ((var[(j, i)] in mset) if j < i else (-var[(i, j)] in mset))), i) for i in range(61))
            seq = [x for _, x in ranks]
            print(f"  {name} full N=60 order ({dt:.2f}s):\n    {seq}")
            for K in [15, 30, 45]:
                pref = seq[:K]
                print(f"    prefix[:{K:2d}]: max={max(pref):2d}, mod2={dict(sorted(Counter(x%2 for x in pref).items()))}, mod3={dict(sorted(Counter(x%3 for x in pref).items()))}")
