"""
Wave 2 — Target 1: Cracking the Universal "No Joint (2,3)-Scale-Invariant Omega-Order on Z" Theorem!

We ALREADY proved analytically the 2/3-Contraction Lemma:
  In ANY joint (2,3)-scale-invariant 4-AP-free omega-order on Z with finite predecessor radius M of {2,-2}:
    For EVERY j >= 0 and EVERY w in Z with |w| > M / 3^j:
        2 < 2^j * w   AND   -2 < 2^j * w,
    and hence (dividing by 2) for k with 3^k > M:
        1 < 2^{k-1} * w   AND   -1 < 2^{k-1} * w   FOR ALL w != 0!!

NOW TEST:
  1. Does (1 < 2^r * w and -1 < 2^r * w for all w != 0) ALREADY kill Joint (2,3)-scale for r = 0, 1, 2, 3?!
  2. Even weaker: does JUST (1 < -2^r and -1 < 2^r) (ONE single cross-sign pair!) ALREADY kill Joint (2,3)-scale?!
  3. Does JUST (1 < -1 and -1 < 2^r) kill it? Wait: if -1 < 1 (WLOG), then ONLY (1 < -2^r) is needed!!
     HOLD EVERYTHING!! TEST IF (-1 < 1 AND 1 < -2^r) IS UNSAT UNDER JOINT (2,3)-SCALE FOR r = 0, 1, 2, 3, 4!!
  4. Also check pure 2-scale at M=9, N=100..120 (sparse/dense) to see if pure 2-scale also dies!
"""
import time
from pysat.solvers import Solver
from crack_theorems import solve_scale_with_edges


def test_contraction_kill():
    print("=== TEST A: Does (-1 < 1 AND 1 < -2^r) ALONE kill Joint (2,3)-scale on Z?! ===", flush=True)
    for r in [0, 1, 2, 3, 4]:
        p2 = 1 << r
        for N in [10, 20, 35, 50, 70]:
            if N < p2:
                continue
            elts = list(range(-N, N + 1))
            # WLOG -1 < 1, plus single edge 1 < -2^r (which we PROVED holds for ALL M when 3^{r+1} > M!!)
            edges = [(-1, 1), (1, -p2)]
            t0 = time.time()
            sat = solve_scale_with_edges(elts, [2, 3], edges)
            print(f"  r={r} (1 < -{p2:2d}), N={N:2d}: {'SAT' if sat else 'UNSAT'} ({time.time()-t0:.2f}s)", flush=True)
            if not sat:
                break

    print("\n=== TEST B: Does (1 < 2^r * w AND -1 < 2^r * w for ALL w != 0) kill Joint (2,3)-scale?! ===", flush=True)
    for r in [0, 1, 2, 3]:
        p2 = 1 << r
        for N in [10, 20, 35, 50, 70]:
            elts = list(range(-N, N + 1))
            edges = []
            for x in elts:
                if x != 0 and x % p2 == 0:
                    if x != 1:
                        edges.append((1, x))
                    if x != -1:
                        edges.append((-1, x))
            t0 = time.time()
            sat = solve_scale_with_edges(elts, [2, 3], edges)
            print(f"  r={r} (±1 < {p2}*w), N={N:2d}: {'SAT' if sat else 'UNSAT'} ({time.time()-t0:.2f}s)", flush=True)
            if not sat:
                break

    print("\n=== TEST C: What about ONLY 2-scale (no 3-scale) with (±1 < 2^r * w)? ===", flush=True)
    for r in [0, 1, 2]:
        p2 = 1 << r
        for N in [15, 30, 50, 70]:
            elts = list(range(-N, N + 1))
            edges = []
            for x in elts:
                if x != 0 and x % p2 == 0:
                    if x != 1:
                        edges.append((1, x))
                    if x != -1:
                        edges.append((-1, x))
            t0 = time.time()
            sat = solve_scale_with_edges(elts, [2], edges)
            print(f"  2-scale ONLY, r={r} (±1 < {p2}*w), N={N:2d}: {'SAT' if sat else 'UNSAT'} ({time.time()-t0:.2f}s)", flush=True)
            if not sat:
                break


def test_finite_orbit_subset():
    """
    If TEST B is UNSAT for r=1,2,3, check if it's UNSAT on a TINY 2^a 3^b multiplicative-additive
    gadget that scales SYMBOLICALLY with r (giving a 1-page Lean-ready proof for ALL r >= 0!!)!
    """
    print("\n=== TEST D: Symbolic Scaling Check for Joint (2,3) with (±1 < 2^r * w) ===", flush=True)
    # Wait: by 2-scale-invariance, multiplying EVERYTHING by 2^r transforms:
    #   (±1 < 2^r * w)  vs  (±2^r < 2^{2r} * w)...
    # WAIT A SECOND!! Check if r=0 UNSAT core is tiny!
    elts10 = list(range(-10, 11))
    edges0 = [(a, x) for a in (1, -1) for x in elts10 if x != 0 and x != a]
    print(f"  r=0 (±1 < x for all x != 0,±1) on [-10,10]: {'SAT' if solve_scale_with_edges(elts10, [2, 3], edges0) else 'UNSAT'}", flush=True)

    # Check if r=0 works with ONLY 2-scale or ONLY 3-scale!
    for m_list in [[2], [3], [2, 3]]:
        sat = solve_scale_with_edges(elts10, m_list, edges0)
        print(f"  r=0 on [-10,10], m={m_list}: {'SAT' if sat else 'UNSAT'}", flush=True)


if __name__ == '__main__':
    test_contraction_kill()
    test_finite_orbit_subset()
