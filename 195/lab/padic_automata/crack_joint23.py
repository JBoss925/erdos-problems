"""
Extract the EXACT minimal UNSAT core for Joint (2,3)-scale on Z at M=15, 22, 28
using ONLY the 7-8 needed edges so it shrinks in ~2 seconds!
"""
import time
from crack_theorems import solve_scale_with_edges
from crack_fast import fast_shrink

if __name__ == '__main__':
    print("=== Shrinking Joint(2,3) M=15 (N=40) with its 7 needed edges ===", flush=True)
    e15 = [(2, 33), (-2, -39), (-2, -19), (-2, -17), (-2, 17), (-2, 19), (-2, 21)]
    t0 = time.time()
    c15 = fast_shrink(list(range(-40, 41)), [2, 3], e15)
    print(f"  M=15 core (|S|={len(c15)}, {time.time()-t0:.1f}s): {c15}", flush=True)

    print("\n=== Shrinking Joint(2,3) M=22 (N=45) with its 8 needed edges ===", flush=True)
    e22 = [(2, 23), (2, 39), (-2, -25), (-2, 25), (-2, 27), (-2, 31), (-2, 33), (-2, 34)]
    t0 = time.time()
    c22 = fast_shrink(list(range(-45, 46)), [2, 3], e22)
    print(f"  M=22 core (|S|={len(c22)}, {time.time()-t0:.1f}s): {c22}", flush=True)

    # Also test: does Joint(2,3) with ONLY (-2, y) for |y| > M (NO +2 anchor!) go UNSAT?!
    print("\n=== Test Joint(2,3) with ONLY ONE anchor (-2 < y for |y|>M) vs (+2 < y) ===", flush=True)
    for M, N in [(10, 35), (15, 40), (22, 45)]:
        elts = list(range(-N, N + 1))
        e_neg = [(-2, y) for y in elts if abs(y) > M and y != -2]
        sat_neg = solve_scale_with_edges(elts, [2, 3], e_neg)
        e_both = [(a, y) for a in (1, -1) for y in elts if abs(y) > M and y != a]
        sat_1 = solve_scale_with_edges(elts, [2, 3], e_both)
        print(f"  M={M:2d}, N={N:2d}: ONLY(-2<y)={'SAT' if sat_neg else 'UNSAT'}, ONLY(±1<y)={'SAT' if sat_1 else 'UNSAT'}", flush=True)
