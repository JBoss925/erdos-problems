"""
Cracking BOTH Wave-2 Landmark Theorems:
  1. Target 1 (Joint (2,3)-scale on Z):
     Test exact N*(K) when we ONLY impose:
       - Joint (2,3)-scale-invariance, 0 < x < 3x < 2x, 4-AP-free
       - 1 < z and -1 < z for all |z| > K  (note: proved from (2,-2) < y for |y| > M with K = floor(M/3)!)
     Test K = 1, 2, 3, 4, 5, 8, 10, 15, 20!
     Extract TINY minimal UNSAT cores for K = 1, 2, 3, 4, 5 to see the EXACT symbolic formula in K!!
     Also check pure 3-scale and pure 2-scale with ONLY (1, -1) < z for |z| > K!
  2. Target 2 (Bounded-Ratio on Z):
     Extract exact minimal core of 1-Ray C=2 (N=15) and C=5/2 (N=28) — tiny cores!
     And test C = 4.5 (N=125, 130) on Z with {0,1,3,4} + sym_break!
"""
import time
from fractions import Fraction
from pysat.solvers import Solver
from crack_theorems import solve_scale_with_edges
from crack_fast import fast_shrink


def test_target1_K_cores():
    print("=== TARGET 1: Joint (2,3)-scale with ONLY (±1 < z for |z| > K) ===", flush=True)
    for m_list, mname in [([2, 3], "Joint(2,3)"), ([3], "3-scale"), ([2], "2-scale")]:
        print(f"\n  --- {mname} on Z ---", flush=True)
        for K in [1, 2, 3, 4, 5, 7, 10, 14, 20]:
            if mname != "Joint(2,3)" and K > 5:
                continue
            hit = None
            for N in [max(K + 3, int(1.5 * K)), max(K + 6, 2 * K), max(K + 10, 3 * K), max(K + 15, 4 * K), 50]:
                if N > 65:
                    continue
                elts = list(range(-N, N + 1))
                edges = [(a, y) for a in (1, -1) for y in elts if abs(y) > K and y != a]
                t0 = time.time()
                sat = solve_scale_with_edges(elts, m_list, edges)
                if not sat:
                    # Binary search exact N*(K)
                    lo, hi = K, N
                    while lo + 1 < hi:
                        mid = (lo + hi) // 2
                        e_m = list(range(-mid, mid + 1))
                        ed_m = [(a, y) for a in (1, -1) for y in e_m if abs(y) > K and y != a]
                        if solve_scale_with_edges(e_m, m_list, ed_m):
                            lo = mid
                        else:
                            hi = mid
                    print(f"    K={K:2d}: EXACT N*(K) = {hi:2d} (ratio N*/K = {hi/K:.2f})", flush=True)
                    hit = hi
                    if mname == "Joint(2,3)" and K <= 5 and hi <= 25:
                        e_star = list(range(-hi, hi + 1))
                        ed_star = [(a, y) for a in (1, -1) for y in e_star if abs(y) > K and y != a]
                        core = fast_shrink(e_star, m_list, ed_star)
                        print(f"       -> minimal core (|S|={len(core)}): {core}", flush=True)
                    break
            if hit is None:
                print(f"    K={K:2d}: SAT up to N={min(65, max(K+15, 4*K, 50))}", flush=True)


def test_target1_2scale_largeN():
    """Check if pure 2-scale at M=9 goes UNSAT when N reaches 3^3 = 27 multiples (e.g. N=100, 120)?"""
    print("\n=== TARGET 1B: Pure 2-scale at M=9, 10 with compact 2,3-multiples up to 160 ===", flush=True)
    # Build a compact set of size ~110: [-35, 35] union {±27*k, ±9*k, ...}
    for M in [9, 10]:
        S = set(range(-35, 36))
        for base in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 27]:
            for mult in [1, 2, 4, 8]:
                if base * mult <= 120:
                    S.add(base * mult); S.add(-base * mult)
        S = sorted(S)
        edges = [(a, y) for a in (1, -1, 2, -2) for y in S if abs(y) > M and y != a]
        t0 = time.time()
        sat = solve_scale_with_edges(S, [2], edges)
        print(f"  Pure 2-scale M={M}, |S|={len(S)} (max={max(S)}): {'SAT' if sat else 'UNSAT'} ({time.time()-t0:.2f}s)", flush=True)


if __name__ == '__main__':
    test_target1_K_cores()
    test_target1_2scale_largeN()
