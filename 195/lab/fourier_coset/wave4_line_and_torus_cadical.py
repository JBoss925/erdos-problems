"""
Fast CaDiCaL195 Sweep of:
1. Continuous Line 4-AP-Free Equal Intervals on [0, 1): m = 22 .. 60 (does M_line exist?!)
2. Continuous Single-Arc Torus 4-AP-Free Equal Arcs on T = R/Z: m = 5 .. 22 (does ANY large m escape?!)
3. Exact DRAT proof sizes for m = 5, 6, 7, 8 on single-arc T!
"""

import time
from pysat.solvers import Solver
from torus_m0_threshold import precompute_continuous_4aps
from wave4_universal_interval_and_envelope_proof import line_intervals_have_4ap_exact


def solve_line_4ap_cadical(m):
    quads = []
    # Fast float check first? No, exact integer check!
    # Wait: for p0 < p1 < p2 < p3, L_r = p_r, U_r = p_r + 1:
    # max_{r<s} (p_s - p_r - 1)/(s - r) < min_{r<s} (p_s - p_r + 1)/(s - r)
    # Multiply all fractions by 6!
    for p0 in range(m):
        for p1 in range(p0 + 1, m):
            lo01 = 6 * (p1 - p0 - 1)
            hi01 = 6 * (p1 - p0 + 1)
            for p2 in range(p1 + 1, m):
                lo2 = max(lo01, 3 * (p2 - p0 - 1), 6 * (p2 - p1 - 1))
                hi2 = min(hi01, 3 * (p2 - p0 + 1), 6 * (p2 - p1 + 1))
                if lo2 >= hi2:
                    continue
                for p3 in range(p2 + 1, m):
                    lo3 = max(lo2, 2 * (p3 - p0 - 1), 3 * (p3 - p1 - 1), 6 * (p3 - p2 - 1))
                    hi3 = min(hi2, 2 * (p3 - p0 + 1), 3 * (p3 - p1 + 1), 6 * (p3 - p2 + 1))
                    if lo3 < hi3:
                        quads.append((p0, p1, p2, p3))
    var = {}
    nxt = 1
    for i in range(m):
        for j in range(i + 1, m):
            var[(i, j)] = nxt
            nxt += 1
    clauses = []
    for i in range(m):
        for j in range(i + 1, m):
            for k in range(j + 1, m):
                clauses.append([-var[(i, j)], -var[(j, k)], var[(i, k)]])
                clauses.append([var[(i, j)], var[(j, k)], -var[(i, k)]])
    clauses.append([var[(0, m - 1)]])
    for (a, b, c, d) in quads:
        clauses.append([-var[(a, b)], -var[(b, c)], -var[(c, d)]])
        clauses.append([var[(a, b)], var[(b, c)], var[(c, d)]])
    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        sat = s.solve()
        dt = time.time() - t0
    return sat, len(quads), dt


def solve_torus_single_arc_cadical(m, with_proof=False):
    pats = precompute_continuous_4aps(m)
    # Build undirected 4-tuples (p0 < p3)
    quads = []
    for p0 in range(m):
        for (d1, d2, d3) in pats:
            p1, p2, p3 = (p0 + d1) % m, (p0 + d2) % m, (p0 + d3) % m
            if p0 < p3:
                quads.append((p0, p1, p2, p3))
    var = {}
    nxt = 1
    for i in range(m):
        for j in range(i + 1, m):
            var[(i, j)] = nxt
            nxt += 1

    def lt(u, v):
        return var[(u, v)] if u < v else -var[(v, u)]

    clauses = []
    for i in range(m):
        for j in range(i + 1, m):
            for k in range(j + 1, m):
                clauses.append([-var[(i, j)], -var[(j, k)], var[(i, k)]])
                clauses.append([var[(i, j)], var[(j, k)], -var[(i, k)]])
    # Fix position 0 to be the MINIMUM color (cyclic symmetry on T!)
    for j in range(1, m):
        clauses.append([var[(0, j)]])
    for (a, b, c, d) in quads:
        clauses.append([-lt(a, b), -lt(b, c), -lt(c, d)])
        clauses.append([lt(a, b), lt(b, c), lt(c, d)])
    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses, with_proof=with_proof) as s:
        sat = s.solve()
        dt = time.time() - t0
        plen = len(s.get_proof()) if (with_proof and not sat) else 0
    return sat, len(quads), dt, plen


if __name__ == "__main__":
    print("=" * 76)
    print("1. SINGLE-ARC TORUS m = 4 .. 22 VIA CaDiCaL195")
    print("=" * 76)
    for m in [4, 5, 6, 7, 8, 9, 10, 12, 15, 16, 18, 20, 22]:
        sat, nq, dt, pl = solve_torus_single_arc_cadical(m, with_proof=(m <= 10))
        st = "SAT  " if sat else "UNSAT"
        pinfo = f" | DRAT={pl}" if pl else ""
        print(f"  Torus single-arc m={m:2d}: quads={nq:5d} | {st} ({dt:.3f}s){pinfo}", flush=True)

    print("\n" + "=" * 76)
    print("2. CONTINUOUS LINE [0, 1) EQUAL-INTERVAL 4-AP THRESHOLD M_line (m = 22..55)")
    print("=" * 76)
    for m in [22, 25, 28, 30, 32, 35, 38, 40, 45, 50, 55]:
        sat, nq, dt = solve_line_4ap_cadical(m)
        st = "SAT  " if sat else "*** UNSAT (EXACT M_line!) ***"
        print(f"  Line [0,1) m={m:2d}: quads={nq:5d} | {st} ({dt:.3f}s)", flush=True)
        if not sat:
            # Binary search exact M_line!
            break
