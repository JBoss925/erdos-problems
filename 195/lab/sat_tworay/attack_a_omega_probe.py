"""
Attack A Omega-Order Probe:
  Tests whether Clean(A) /\ NoCross(A, A) can survive:
    1. SINGLE cut T_A(r0) <= K (just bounding where {0..r0} appear — NO constraint on larger r!)
    2. Superlinear growth: T_A(r) <= floor(r * log2(r+2)), T_A(r) <= r^2, T_A(r) <= 3.5*r, 4.0*r!
    3. Exact structural inspection of SAT models at N=40, 50 for T_A(r) <= 3.5*r and r*log2(r+2)!
    4. Exact minimal UNSAT core for Twin-Ray T_A(r) <= 2*r (N*=14)!
"""

import math
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from attack_a_deep import solve_twin_lazy


def extract_order(N, model):
    var = {}
    nxt = 1
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            var[(i, j)] = nxt
            nxt += 1
    mset = set(model)
    ranks = []
    for i in range(N + 1):
        rk = sum(1 for j in range(N + 1) if j != i and ((var[(j, i)] in mset) if j < i else (-var[(i, j)] in mset)))
        ranks.append((rk, i))
    ranks.sort()
    return [x for _, x in ranks]


def test_single_cut(r0, K, N_list):
    """Only enforce ONE cut: |C^{(r0)}| <= K + 1 (i.e. T_A(r0) <= K)."""
    g = lambda r: K
    for N in N_list:
        if K >= N:
            continue
        sat, model, it, dt = solve_twin_lazy(N, g_func=g, scales=[r0])
        if not sat:
            print(f"  SINGLE CUT T_A({r0}) <= {K}: UNSAT at N={N}! ({dt:.2f}s)", flush=True)
            return N
        if N == N_list[-1]:
            seq = extract_order(N, model)
            print(f"  SINGLE CUT T_A({r0}) <= {K}: SAT at N={N} ({dt:.2f}s) prefix={seq[:K+3]}", flush=True)
    return None


def test_twin_growth(name, g_func, N_list):
    print(f"\n--- Twin-Ray Growth Test: {name} ---")
    for N in N_list:
        scales = [r for r in range(1, N) if g_func(r) < N]
        sat, model, it, dt = solve_twin_lazy(N, g_func=g_func, scales=scales)
        if not sat:
            print(f"  N={N:2d} (scales={len(scales):2d}): UNSAT! ({dt:.2f}s)", flush=True)
            return N
        else:
            seq = extract_order(N, model)
            pos = {x: i for i, x in enumerate(seq)}
            # Compute empirical T_A(r)/r
            max_rat = max(max(pos[x] for x in range(r + 1)) / r for r in range(1, N + 1))
            print(f"  N={N:2d} (scales={len(scales):2d}): SAT   ({dt:.2f}s) max_T/r={max_rat:.2f} prefix={seq[:16]}", flush=True)
            if dt > 20.0:
                break
    return None


def test_coset_averaged_twin(N, scales, weights, c_lo=1.5, c_hi=3.5):
    """
    Wait: does Twin-Ray ALSO admit an exact weighted-sum coset-averaging bound?!
    Check: if A : N -> N is a Twin Ray (so f(-1-x) and f(x) have identical relative order),
    note that restricting to an ODD coset m*Z + s with s = (m-1)/2 PRESERVES reflection around -1/2!!
    CHECK THAT!!
    If m is ODD and s = (m-1)/2:
      m*(-1 - x) + (m-1)/2 = -m - m*x + (m-1)/2 = -(m+1)/2 - m*x = -1 - (m*x + (m-1)/2)!!
    Wait: ONLY ONE coset (the middle one s=(m-1)/2) preserves the reflection axis -1/2!
    The other cosets pair up as s <-> (m - 1 - s)! So coset averaging does NOT stay in Twin-Ray;
    rather, Twin-Ray is a strict subset of general Z!
    """
    pass


if __name__ == "__main__":
    print("=== 1. Single-Cut Omega-Order Probe on Twin Rays ===")
    for r0, K in [(1, 1), (1, 2), (1, 3), (1, 5), (2, 3), (2, 5), (2, 8), (3, 6), (3, 10), (4, 8), (4, 12)]:
        test_single_cut(r0, K, [10, 15, 20, 30, 40, 50])

    print("\n=== 2. Linear & Superlinear Multi-Scale Growth on Twin Rays ===")
    test_twin_growth("T_A(r) <= floor(3.25 * r)", lambda r: int(math.floor(3.25 * r)), [25, 35, 45, 55, 60])
    test_twin_growth("T_A(r) <= floor(3.50 * r)", lambda r: int(math.floor(3.50 * r)), [25, 35, 45, 55, 60])
    test_twin_growth("T_A(r) <= floor(r * log2(r+2))", lambda r: int(math.floor(r * math.log2(r + 2))), [15, 25, 35, 45, 55, 60])
    test_twin_growth("T_A(r) <= r^2", lambda r: r * r, [15, 25, 35, 45, 55, 60])
