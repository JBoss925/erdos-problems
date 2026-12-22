"""
Ghost-Halo Closed-3-AP Pointwise Multi-Scale Cut Push on Z:
  Tests c = 4.25 (checking how much Ghost-Halo shrinks R*(4.25) from 40!)
  and pushes c = 4.50 (shattering our Wave 1 record of 4.25!) + 1.75*r*log2(r+2)!
"""

import math
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def solve_z_ghost_halo(R, g_func, halo_mult=3, scales=None):
    elems = list(range(-R, R + 1))
    n = len(elems)
    if scales is None:
        scales = [r for r in range(1, R) if g_func(r) < 2 * R]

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
    # Sound sign-flip symmetry breaking: 1 < -1
    if R >= 1:
        clauses.append([lt(1, -1)])

    # Transitivity
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            v = elems[j]
            vuv = var[(u, v)]
            for k in range(j + 1, n):
                w = elems[k]
                clauses.append([-vuv, -var[(v, w)], var[(u, w)]])
                clauses.append([vuv, var[(v, w)], -var[(u, w)]])

    # 4-AP avoidance on [-R, R]
    for a in range(-R, R + 1):
        for d in range(1, (R - a) // 3 + 1):
            l1, l2, l3 = lt(a, a + d), lt(a + d, a + 2 * d), lt(a + 2 * d, a + 3 * d)
            clauses.append([-l1, -l2, -l3])
            clauses.append([l1, l2, l3])

    # Cut variables C[(r, y)] for |y| > r
    cut_var = {}
    for r in scales:
        for y in elems:
            if abs(y) > r:
                cut_var[(r, y)] = nxt
                nxt += 1

    for r in scales:
        inner = [x for x in elems if abs(x) <= r]
        outer = [y for y in elems if abs(y) > r]
        for u in outer:
            cu = cut_var[(r, u)]
            for v in inner:
                clauses.append([-lt(u, v), cu])
        for idx_u, u in enumerate(outer):
            cu = cut_var[(r, u)]
            for v in outer[idx_u + 1:]:
                cv = cut_var[(r, v)]
                puv = lt(u, v)
                clauses.append([-cv, -puv, cu])
                clauses.append([-cu, puv, cv])

    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for y in elems:
            if abs(y) > r2:
                clauses.append([-cut_var[(r1, y)], cut_var[(r2, y)]])

    # Ghost-Halo Closed-3-AP variables H[(r, z)] for R < |z| <= halo_mult * R
    halo_vars = {r: {} for r in scales}
    if halo_mult > 1:
        max_z = halo_mult * R
        for a in range(-R, R + 1):
            for d in range(1, (R - a) // 2 + 1):
                b, c = a + d, a + 2 * d
                e_fwd = c + d
                if R < e_fwd <= max_z:
                    l1, l2 = lt(a, b), lt(b, c)
                    for r in scales:
                        if e_fwd not in halo_vars[r]:
                            halo_vars[r][e_fwd] = nxt
                            nxt += 1
                        he = halo_vars[r][e_fwd]
                        if abs(c) <= r:
                            clauses.append([-l1, -l2, he])
                        else:
                            clauses.append([-cut_var[(r, c)], -l1, -l2, he])
                e_bwd = a - d
                if -max_z <= e_bwd < -R:
                    l1, l2 = lt(c, b), lt(b, a)
                    for r in scales:
                        if e_bwd not in halo_vars[r]:
                            halo_vars[r][e_bwd] = nxt
                            nxt += 1
                        he = halo_vars[r][e_bwd]
                        if abs(a) <= r:
                            clauses.append([-l1, -l2, he])
                        else:
                            clauses.append([-cut_var[(r, a)], -l1, -l2, he])
        for idx in range(len(scales) - 1):
            r1, r2 = scales[idx], scales[idx + 1]
            for z, v1 in halo_vars[r1].items():
                if z in halo_vars[r2]:
                    clauses.append([-v1, halo_vars[r2][z]])

    top_id = nxt - 1
    for r in scales:
        bound = g_func(r) - 2 * r
        outer_lits = [cut_var[(r, y)] for y in elems if abs(y) > r] + list(halo_vars[r].values())
        if bound < 0:
            return False, top_id, len(clauses), 0.0
        if bound == 0:
            for l in outer_lits:
                clauses.append([-l])
        elif bound < len(outer_lits):
            enc = CardEnc.atmost(lits=outer_lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
            clauses.extend(enc.clauses)
            top_id = enc.nv

    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        sat = s.solve()
    return sat, top_id, len(clauses), time.time() - t0


if __name__ == "__main__":
    print("=== Ghost-Halo-3x Pointwise Multi-Scale Push on Z ===")
    # 1. Test c=4.25 (was R*=40 without halo)
    g425 = lambda r: int(math.floor(4.25 * r))
    print("\n--- c = 4.25 (Halo-3x) ---")
    for R in [32, 34, 36]:
        sat, nv, nc, dt = solve_z_ghost_halo(R, g425)
        print(f"  R={R:2d}: {'SAT  ' if sat else 'UNSAT'} (vars={nv:6d}, cl={nc:7d}, {dt:.2f}s)", flush=True)
        if not sat:
            for rt in range(R - 1, R - 3, -1):
                s2, _, _, dt2 = solve_z_ghost_halo(rt, g425)
                print(f"    exact R={rt:2d}: {'SAT' if s2 else 'UNSAT'} ({dt2:.2f}s)", flush=True)
                if s2:
                    print(f"  >>> EXACT Halo-3x R*(4.25) = {rt + 1} <<<", flush=True)
                    break
            break

    # 2. Test superlinear 1.75 * r * log2(r+2)!
    g175 = lambda r: int(math.floor(1.75 * r * math.log2(r + 2)))
    print("\n--- Superlinear 1.75 * r * log2(r+2) (Halo-3x) ---")
    for R in [24, 28, 32, 36]:
        sat, nv, nc, dt = solve_z_ghost_halo(R, g175)
        print(f"  R={R:2d}: {'SAT  ' if sat else 'UNSAT'} (vars={nv:6d}, cl={nc:7d}, {dt:.2f}s)", flush=True)
        if not sat or dt > 30.0:
            break

    # 3. Test c = 4.50!
    g450 = lambda r: int(math.floor(4.50 * r))
    print("\n--- c = 4.50 (Halo-3x) ---")
    for R in [36, 40, 44]:
        sat, nv, nc, dt = solve_z_ghost_halo(R, g450)
        print(f"  R={R:2d}: {'SAT  ' if sat else 'UNSAT'} (vars={nv:6d}, cl={nc:7d}, {dt:.2f}s)", flush=True)
        if not sat or dt > 60.0:
            break
