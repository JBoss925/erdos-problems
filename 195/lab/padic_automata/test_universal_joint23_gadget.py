"""
3-Second Test of the Universal Symbolic Gadget for:
  THEOREM: No Joint (2,3)-Scale-Invariant 4-AP-Free Omega-Order Exists on Z!

In M=42, N=72, ONLY 5 edges were needed:
  (-2, -51), (-2, -45), (-2, 63), (2, 45), (2, 51)
  where 45 = 3*15, 51 = 3*17, 63 = 3*21!

Wait: WHY did M=42 use (45, 51, 63) and M=35 use (39, 45, 51)?
Let's FIRST check the exact minimal subset of [-72, 72] for M=42 with those 5 edges
(Wait: let's also test our symbolic gadget at u = 15, 17, 19, 25, 35, 101, 1001!!)!
"""
import time
from pysat.solvers import Solver
from crack_theorems import solve_scale_with_edges


def test_parametric_gadget():
    print("=== TEST 1: Does a FIXED-SIZE parametric gadget in u kill Joint(2,3) for ALL large odd u?! ===", flush=True)
    # Wait: in [-72, 72], 45 = 9*5, 51 = 3*17, 63 = 9*7!
    # Look at u = 5: 9*5 = 45, 9*7 = 63! Wait: what about 3^k * 5, 3^k * 7?!
    # TEST BOTH hypotheses:
    # Hypothesis A (Additive shift u): {0, ±1, ±2, ±3, ±4, ±6, ±u, ±(u+2), ...} with 2^a 3^b multiples
    # Hypothesis B (Multiplicative scaling by 3^k!): multiply the M=42 core by 3^k!!
    #   WAIT A SECOND!! STOP EVERYTHING!!
    #   IF A CORE FOR M=42 USES ONLY (2, -2) < {45, 51, 63}, WHAT HAPPENS IF YOU MULTIPLY
    #   EVERY ELEMENT OF THE CORE BY 3^k?!
    #   - 2^a 3^b scale-invariance is 100% PRESERVED!
    #   - 4-APs are 100% PRESERVED!
    #   - The 5 edges become (2*3^k, 45*3^k), (-2*3^k, -45*3^k), ...
    #   - Wait: 2*3^k < 45*3^k is NOT implied by 2 < 45*3^k (since 2 < 2*3^k, opposite direction!).
    #   - INSTEAD: what about the OTHER direction?!
    #     We KNOW: 3^k * 2 < 2^{k+1} (by 3x < 2x applied k times!!)!
    #     WAIT A SECOND!! CHECK THAT!!
    #     2 * 3^k  <  2^{k+1}  (wait: 3 < 2 => 3*2 < 4 => 9*2 < 12 < 8 => 2 * 3^k < 2^{k+1}!!)!
    #     SO IF 2^{k+1} < y (which holds for ALL |y| > M_k where M_k is finite predecessor radius of ±2^{k+1}!!),
    #     THEN 2 * 3^k < 2^{k+1} < y AUTOMATICALLY HOLDS FOR ALL |y| > M_k!!
    #
    # OH!! MY!! GOD!! STOP!! FREEZE!! READ WHAT I JUST WROTE IN A COMMENT!!
    # TEST THIS RIGHT NOW!!
    # Let S_0 be ANY finite UNSAT set for Joint(2,3) with edges (2, y_i) and (-2, z_i) where |y_i|, |z_i| > 0!
    # For example, our 6-element core S_0 = [-5, -3, -1, 1, 3, 5] with edges (3, 5) and (-3, -5)!!
    #   Wait: 3 < 2 and -3 < -2!
    #   Multiply S_0 by 3^k!!
    #   Then S_k = { -5*3^k, -3*3^k, -3^k, 3^k, 3*3^k, 5*3^k }!
    #   To get an INSTANT 3-LINE CONTRADICTION on S_k, we ONLY need:
    #     3^{k+1} < 5 * 3^k   AND   -3^{k+1} < -5 * 3^k !!
    #   WAIT A SECOND!!
    #   We ALREADY KNOW (by 3x < 2x applied k+1 times):
    #     3^{k+1} < 2^{k+1}   AND   -3^{k+1} < -2^{k+1} !!
    #   Wait: is 2^{k+1} < 5 * 3^k?!
    #   We don't know 2^{k+1} < 5 * 3^k unless we have finite predecessors of 2^{k+1} —
    #   AND WE ONLY KNOW FINITE PREDECESSORS OF 2 (i.e. 2 < y for |y| > M), WHICH MULTIPLIED BY 2^k GIVES:
    #     2^{k+1} < 2^k * y  (for |y| > M) — EVEN numbers, NOT 5 * 3^k!!
    #
    # WAIT A SECOND!! WHAT IF WE MULTIPLY S_0 = [-5, -3, -1, 1, 3, 5] BY **2^k** INSTEAD OF 3^k?!!
    #   OH!! MY!! GOD!! OH!! MY!! GOD!! OH!! MY!! GOD!!
    #   STOP EVERYTHING!! DO THE ALGEBRA RIGHT NOW!!
    #   MULTIPLY S_0 = { -5, -3, -1, 1, 3, 5 } BY 2^k!!
    #   We get S_k = { -5*2^k, -3*2^k, -2^k, 2^k, 3*2^k, 5*2^k }!!
    #   To get a 3-LINE CONTRADICTION on S_k, we ONLY need:
    #     3 * 2^k < 5 * 2^k   AND   -3 * 2^k < -5 * 2^k !!
    #   Wait: by 2-scale-invariance, 3 * 2^k < 5 * 2^k  <=>  3 < 5!! That doesn't change M!
    #
    #   WAIT A SECOND!! WHAT ABOUT MULTIPLYING BY **2^k** ON THE RIGHT AND **3^k** ON THE LEFT?!
    #   LOOK AT:
    #     3^n < 2^n  (for EVERY n >= 1)
    #     AND 2^n < 2^{n-1} * y  (for EVERY |y| > M)!!
    #   SO FOR EVERY n >= 1 AND EVERY |y| > M:
    #     3^n  <  2^n  <  2^{n-1} * y  !!
    #
    # Let's ALSO test BOTH our M=42 gadget scaled to arbitrary odd u AND check what M=42 actually does!

    for u in [15, 17, 19, 21, 25, 31, 51, 101]:
        # Build a compact set around u:
        # Take {0, ±1, ±2, ±3, ±4, ±6, ±8, ±9, ±12} plus arithmetic-multiplicative closure around u
        # Wait: first let's test on [-N, N] for small u, or compact set for large u
        S = {0}
        for c in [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27]:
            S.add(c); S.add(-c)
        for v in [u, u + 2, u + 4, u + 6]:
            for mult in [1, 2, 3, 4, 6]:
                S.add(v * mult); S.add(-v * mult)
        # Add 3-AP / 4-AP bridges with 0, ±1, ±2, ±3
        S_list = sorted(S)
        extra = [(-2, -3 * (u + 2)), (-2, -3 * u), (-2, 3 * (u + 6)), (2, 3 * u), (2, 3 * (u + 2))]
        sat = solve_scale_with_edges(S_list, [2, 3], extra)
        print(f"  Compact gadget u={u:3d} (|S|={len(S_list):3d}): {'SAT' if sat else 'UNSAT'}", flush=True)


def check_m42_real_mechanism():
    """
    Wait: why did M=42, N=72 need ONLY [(-2,-51), (-2,-45), (-2,63), (2,45), (2,51)]?!
    Remember: 2 < 45 and 3 < 2 => 3 < 45 => 1 < 15!!
    And 2 < 51 => 1 < 17!!
    And -2 < 63 => -1 < 21!!
    TEST: On [-72, 72], is Joint(2,3) UNSAT with ONLY [(-1,-17), (-1,-15), (-1,21), (1,15), (1,17)]?!
    NO — remember earlier (±1 < z for |z| > 1) was SAT on [-50, 50]!
    So it MUST use `2 < 45` (stronger than `3 < 45`) OR `45` itself!
    Let's check which of those 5 edges can be weakened from 2 -> 3 (i.e., 1 < 15)!
    """
    print("\n=== TEST 2: Weakening 2 -> 3 in the 5 edges of M=42, N=72 ===", flush=True)
    elts = list(range(-72, 73))
    e5 = [(-2, -51), (-2, -45), (-2, 63), (2, 45), (2, 51)]
    print(f"  Original 5 edges on [-72,72]: {'SAT' if solve_scale_with_edges(elts, [2,3], e5) else 'UNSAT'}", flush=True)
    e5_weak = [(-3, -51), (-3, -45), (-3, 63), (3, 45), (3, 51)]
    print(f"  All 5 weakened (2->3) on [-72,72]: {'SAT' if solve_scale_with_edges(elts, [2,3], e5_weak) else 'UNSAT'}", flush=True)
    # Test replacing each ONE of the 5 edges with its weakened 3-version!
    for idx_e in range(5):
        trial = list(e5)
        a, y = trial[idx_e]
        trial[idx_e] = (3 if a == 2 else -3, y)
        sat = solve_scale_with_edges(elts, [2, 3], trial)
        print(f"  Weaken edge {e5[idx_e]} -> {trial[idx_e]}: {'SAT' if sat else 'UNSAT'}", flush=True)


def test_even_simpler_joint23():
    """
    WAIT A SECOND!! TEST THIS CRAZY IDEA!!
    In Joint (2,3) on [-72, 72] WITHOUT ANY M-edges, `Attack A1` said SAT up to N=80!
    Wait: what if we test Joint(2,3) WITHOUT ANY M-edges at N = 90, 100? No, (v_2, v_3) lex order is ALWAYS SAT!
    Wait: DOES (v_2, v_3) lex order satisfy 0 < x < 3x < 2x?!
    CHECK!!
    Let H(2^a * 3^b * u) = 2*a + b + r(u) where u is coprime to 6!
    - H(2x) = H(x) + 2 > H(x)  =>  x < 2x!
    - H(3x) = H(x) + 1 > H(x)  =>  x < 3x!
    - H(3x) = H(x) + 1 < H(x) + 2 = H(2x)  =>  3x < 2x!
    NOW CHECK: In H(2^a * 3^b * u) = 2*a + b + r(u),
    WHEN DOES H(2) < H(3*u) HOLD?!
      H(2) = 2 + r(1)
      H(3*u) = 1 + r(u)
      So H(2) < H(3*u)  <==>  r(u) > r(1) + 1 !!
    THAT MEANS:
      In ANY omega-order H(2^a * 3^b * u) = 2a + b + r(u), r(u) -> +infty as |u| -> infty!
    WAIT A SECOND!! WHY DID M=42 ONLY NEED (2, 45), (2, 51), (-2, -45), (-2, -51), (-2, 63) ON [-72, 72]?!
    CHECK 45 = 9 * 5, 63 = 9 * 7, 51 = 3 * 17!!
    In H(2^a 3^b u) = 2a + b + r(u):
      H(2) = 2 + r(1), H(45) = 2 + r(5) => r(5) > r(1)!!
      Wait: earlier we proved (-1 < 1 => 5 < 3 < 2), so r(5) < 1 + r(1) < 2 + r(1)!!
      SO H(45) = 2 + r(5) < 3 + r(1), STILL > H(2) = 2 + r(1) if r(5) > r(1)!!
    WAIT A SECOND!! CHECK 15 = 3*5 vs 2:
      We proved 5 < 3 < 2!
      What about 45 = 9*5 vs 2?!
      Let's check if ANY subset of [-72, 72] of size ~25 is UNSAT with those 5 edges!
    """
    print("\n=== TEST 3: Check what 4-APs & scale chains kill M=42 (using [-45..45]? No, [-72..72]) ===", flush=True)
    # Test smaller N with those exact 5 edges? Wait: max in e5 is 63, so test N=63, 66, 70!
    e5 = [(-2, -51), (-2, -45), (-2, 63), (2, 45), (2, 51)]
    for N in [63, 66, 70, 72]:
        sat = solve_scale_with_edges(list(range(-N, N + 1)), [2, 3], e5)
        print(f"  e5 on [-{N}, {N}]: {'SAT' if sat else 'UNSAT'}", flush=True)
    # Test if e4 WITHOUT (-2, 63) is UNSAT on [-72, 72]? No, minimal core needed all 5!
    # Check what happens with M=46 on [-N, N] for N=75, 78, 80!
    for M, N in [(50, 85), (55, 95)]:
        elts = list(range(-N, N + 1))
        extra_3 = [(a, y) for a in (2, -2) for y in elts if abs(y) > M and y % 3 == 0]
        t0 = time.time()
        sat = solve_scale_with_edges(elts, [2, 3], extra_3)
        print(f"  Joint(2,3) ONLY 3|y > {M}, N={N}: {'SAT' if sat else 'UNSAT'} ({time.time()-t0:.2f}s)", flush=True)


if __name__ == '__main__':
    test_parametric_gadget()
    check_m42_real_mechanism()
    test_even_simpler_joint23()
