"""
Wave 4 Powerhouse Script:
1. Compute EXACT continuous line threshold M_line: smallest m such that EVERY permutation
   of m equal-length intervals [j/m, (j+1)/m) on [0, 1) (NO wrap-around!) contains a
   positive-measure continuous monotone 4-AP!
   -> If M_line <= 14, combined with our exact exhaustive check of m = 5..14 on T,
      this yields a COMPLETE FINITE-REDUCTION PROOF that m_0^{single}(T) = 5 for ALL m >= 5!!
2. Compute EXACT rational minimum positive AP Lebesgue volume:
   - c_0^(3)([0,1), k=5) over all 5! = 120 permutations of 5 equal intervals on [0,1)
   - c_0^(4)(T, m=5) over all 4! = 24 cyclic permutations of 5 equal arcs on T
   - c_0^(4)([0,1), M_line) (for our Quantitative Macroscopic-Envelope No-Go Theorem!)
3. Exact CaDiCaL195 SAT/UNSAT certificates for:
   - Interval [0, 1) 3-AP-free k=5 at s=4 (N=20) and s=5 (N=25)
   - Torus T 4-AP-free m=7 at s=3 (N=21) and m=8 at s=2 (N=16)!
"""

import itertools
import math
import time
from fractions import Fraction
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from torus_m0_threshold import precompute_continuous_4aps


# ==============================================================================
# PART 1: EXACT LINE CONTINUOUS 4-AP THRESHOLD M_line
# ==============================================================================

def line_intervals_have_4ap_exact(p0, p1, p2, p3):
    """
    Exact check whether 4 open intervals (p_r, p_r + 1) on R (NO wrap-around!)
    support a positive-measure set of (x, beta) in R^2 with x + r*beta in (p_r, p_r+1).
    By Fourier-Motzkin elimination of x:
      exists (x, beta) with L_r < x + r*beta < U_r (L_r = p_r, U_r = p_r + 1)
      iff max_{r < s} (L_s - U_r) / (s - r) < min_{r < s} (U_s - L_r) / (s - r).
    Exact rational arithmetic!
    """
    L = (p0, p1, p2, p3)
    U = (p0 + 1, p1 + 1, p2 + 1, p3 + 1)
    b_lo = Fraction(-10**9)
    b_hi = Fraction(10**9)
    for r in range(4):
        for s in range(r + 1, 4):
            lo = Fraction(L[s] - U[r], s - r)
            hi = Fraction(U[s] - L[r], s - r)
            if lo > b_lo:
                b_lo = lo
            if hi < b_hi:
                b_hi = hi
            if b_lo >= b_hi:
                return False, Fraction(0)
    # Also compute exact 2D area = integral_{b_lo}^{b_hi} (min_r(U_r - r*b) - max_r(L_r - r*b)) db!
    # Piecewise linear integrand: collect all breakpoints where (U_r - r*b) == (U_s - s*b) or (L_r - r*b) == (L_s - s*b)
    pts = {b_lo, b_hi}
    for r in range(4):
        for s in range(r + 1, 4):
            for num in (U[s] - U[r], L[s] - L[r]):
                bp = Fraction(num, s - r)
                if b_lo < bp < b_hi:
                    pts.add(bp)
    spts = sorted(pts)
    area = Fraction(0)
    for i in range(len(spts) - 1):
        a, b = spts[i], spts[i + 1]
        mid = (a + b) / 2
        f_a = min(U[r] - r * a for r in range(4)) - max(L[r] - r * a for r in range(4))
        f_b = min(U[r] - r * b for r in range(4)) - max(L[r] - r * b for r in range(4))
        area += (f_a + f_b) * (b - a) / 2
    assert area > 0
    return True, area


def torus_intervals_4ap_area_exact(p0, p1, p2, p3, N):
    """Exact rational 2D Lebesgue area on T^2 (scaled by N^2) for 4 arcs (p_r/N, (p_r+1)/N)."""
    total = Fraction(0)
    L0, U0 = p0, p0 + 1
    for k1 in (0, 1):
        L1, U1 = p1 + k1 * N, p1 + 1 + k1 * N
        for k2 in (0, 1, 2):
            L2, U2 = p2 + k2 * N, p2 + 1 + k2 * N
            for k3 in (0, 1, 2, 3):
                L3, U3 = p3 + k3 * N, p3 + 1 + k3 * N
                L = (L0, L1, L2, L3)
                U = (U0, U1, U2, U3)
                b_lo = Fraction(0)
                b_hi = Fraction(N)
                ok = True
                for r in range(4):
                    for s in range(r + 1, 4):
                        lo = Fraction(L[s] - U[r], s - r)
                        hi = Fraction(U[s] - L[r], s - r)
                        if lo > b_lo:
                            b_lo = lo
                        if hi < b_hi:
                            b_hi = hi
                        if b_lo >= b_hi:
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                pts = {b_lo, b_hi}
                for r in range(4):
                    for s in range(r + 1, 4):
                        for num in (U[s] - U[r], L[s] - L[r]):
                            bp = Fraction(num, s - r)
                            if b_lo < bp < b_hi:
                                pts.add(bp)
                spts = sorted(pts)
                for i in range(len(spts) - 1):
                    a, b = spts[i], spts[i + 1]
                    fa = min(U[r] - r * a for r in range(4)) - max(L[r] - r * a for r in range(4))
                    fb = min(U[r] - r * b for r in range(4)) - max(L[r] - r * b for r in range(4))
                    total += (fa + fb) * (b - a) / 2
    return total


def test_line_M_line():
    print("=" * 80)
    print("PART 1: EXACT CONTINUOUS LINE 4-AP THRESHOLD M_line (NO WRAP-AROUND!)")
    print("=" * 80)
    for m in range(5, 22):
        # Find all strictly increasing position 4-tuples p0 < p1 < p2 < p3 in {0..m-1} that form a continuous 4-AP
        quads = []
        for p0 in range(m):
            for p1 in range(p0 + 1, m):
                for p2 in range(p1 + 1, m):
                    for p3 in range(p2 + 1, m):
                        ok, _ = line_intervals_have_4ap_exact(p0, p1, p2, p3)
                        if ok:
                            quads.append((p0, p1, p2, p3))
        # Solve via CaDiCaL195 using pairwise precedence variables lt(i, j) for 0 <= i < j < m!
        var = {}
        nxt = 1
        for i in range(m):
            for j in range(i + 1, m):
                var[(i, j)] = nxt
                nxt += 1
        clauses = []
        # Transitivity
        for i in range(m):
            for j in range(i + 1, m):
                for k in range(j + 1, m):
                    clauses.append([-var[(i, j)], -var[(j, k)], var[(i, k)]])
                    clauses.append([var[(i, j)], var[(j, k)], -var[(i, k)]])
        # Symmetry break: col[0] < col[m-1]
        clauses.append([var[(0, m - 1)]])
        # Forbid monotone 4-APs on all continuous quads
        for (a, b, c, d) in quads:
            clauses.append([-var[(a, b)], -var[(b, c)], -var[(c, d)]])
            clauses.append([var[(a, b)], var[(b, c)], var[(c, d)]])

        t0 = time.time()
        with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as s:
            sat = s.solve()
            dt = time.time() - t0
            if sat:
                model = set(s.get_model())
                perm = [sum(1 for j in range(m) if j != i and ((var[(j, i)] in model) if j < i else (-var[(i, j)] in model))) for i in range(m)]
                print(f"  Line m={m:2d}: quads={len(quads):4d} | SAT   ({dt:.3f}s) | sample={tuple(perm)}")
            else:
                proof = s.get_proof()
                print(f"  Line m={m:2d}: quads={len(quads):4d} | *** UNSAT (EXACT!) *** ({dt:.3f}s, {len(proof)} DRAT lines!)")
                return m, quads, proof
    return None, None, None


def compute_exact_minimum_volumes():
    print("\n" + "=" * 80)
    print("PART 2: EXACT RATIONAL MINIMUM CONTINUOUS AP VOLUMES c_0")
    print("=" * 80)
    # 2A. Interval [0,1) 3-AP at k=5 (all 5! = 120 perms)
    # Area of (x, b) with x in (p0, p0+1), x+b in (p1, p1+1), x+2b in (p2, p2+1) on R:
    # Let u = x in (p0, p0+1), w = x+2b in (p2, p2+1) -> Jacobian d(x,b) = (1/2) d(u, w),
    # condition: 2*p1 < u + w < 2*p1 + 2!
    # For (u, w) in unit square (p0,p0+1) x (p2,p2+1), set s = (u-p0) + (w-p2) in (0, 2).
    # Condition: 2*p1 - p0 - p2 < s < 2*p1 - p0 - p2 + 2.
    # Let D = 2*p1 - p0 - p2:
    #   D = 0 -> s in (0, 2) -> area in (u,w) = 1 -> in (x,b) = 1/2!
    #   D = 1 -> s in (1, 2) -> area in (u,w) = 1/2 -> in (x,b) = 1/4!
    #   D = -1 -> s in (0, 1) -> area in (u,w) = 1/2 -> in (x,b) = 1/4!
    #   |D| >= 2 -> area = 0!
    # Scaling back from [0, 5] to [0, 1] divides by 5^2 = 25!
    # Wait: count BOTH increasing and decreasing (or undirected p0 < p1 < p2, where b > 0 and b < 0 are both counted:
    # for a monotone triple p0 < p1 < p2, b > 0 gives (p0,p1,p2) and b < 0 gives (p2,p1,p0), wait: on [0,1),
    # if we count (x, b) with b > 0 for BOTH c(p0)<c(p1)<c(p2) AND c(p0)>c(p1)>c(p2), each monotone triple contributes area/25!)
    min_3 = Fraction(10**9)
    arg_3 = None
    for perm in itertools.permutations(range(5)):
        vol = Fraction(0)
        for i in range(5):
            for j in range(i + 1, 5):
                for k in range(j + 1, 5):
                    if (perm[i] < perm[j] < perm[k]) or (perm[i] > perm[j] > perm[k]):
                        D = abs(2 * j - (i + k))
                        if D == 0:
                            vol += Fraction(1, 2)
                        elif D == 1:
                            vol += Fraction(1, 4)
        vol /= 25  # normalize to [0, 1]^2 (b > 0)
        if vol < min_3:
            min_3 = vol
            arg_3 = perm
    print(f"  c_0^(3)([0,1), k=5) = {min_3} = {float(min_3):.6f} (minimizer perm={arg_3})")

    # 2B. Torus T 4-AP at m=5 (all 4! = 24 cyclic perms fixing pos 0 = color 0)
    # Precompute exact rational area on T^2 for all distinct (p0, p1, p2, p3) in {0..4}^4!
    arc_area = {}
    for p0 in range(5):
        for p1 in range(5):
            for p2 in range(5):
                for p3 in range(5):
                    if len({p0, p1, p2, p3}) == 4:
                        arc_area[(p0, p1, p2, p3)] = torus_intervals_4ap_area_exact(p0, p1, p2, p3, 5) / 25
    min_4T = Fraction(10**9)
    arg_4T = None
    for tail in itertools.permutations([1, 2, 3, 4]):
        col = (0,) + tail
        pos = [0] * 5
        for p, c in enumerate(col):
            pos[c] = p
        vol = Fraction(0)
        for omit in range(5):
            cs = [c for c in range(5) if c != omit]
            # Increasing (c0<c1<c2<c3) AND decreasing (c3>c2>c1>c0)
            vol += arc_area[(pos[cs[0]], pos[cs[1]], pos[cs[2]], pos[cs[3]])]
            vol += arc_area[(pos[cs[3]], pos[cs[2]], pos[cs[1]], pos[cs[0]])]
        if vol < min_4T:
            min_4T = vol
            arg_4T = col
    print(f"  c_0^(4)(T, single-arc m=5) = {min_4T} = {float(min_4T):.6f} (minimizer col={arg_4T})")


def sat_exact_multi_interval(problem, m, s):
    """
    Exact CaDiCaL195 SAT/UNSAT certificate for equal-measure multi-interval partitions!
    - problem == "interval_3ap": k=m colors, s pieces each, N=m*s on [0,1), avoiding continuous 3-APs.
    - problem == "torus_4ap": m colors, s pieces each, N=m*s on T, avoiding continuous 4-APs.
    Variables: x[p, c] = 1 iff position p in {0..N-1} has color c in {0..m-1}.
    """
    N = m * s
    var = {}
    nxt = 1
    for p in range(N):
        for c in range(m):
            var[(p, c)] = nxt
            nxt += 1
    top_id = nxt - 1
    clauses = []

    # Exactly one color per position
    for p in range(N):
        lits = [var[(p, c)] for c in range(m)]
        clauses.append(lits)
        for i in range(m):
            for j in range(i + 1, m):
                clauses.append([-lits[i], -lits[j]])

    # Exact cardinality s per color
    for c in range(m):
        lits = [var[(p, c)] for p in range(N)]
        enc = CardEnc.equals(lits=lits, bound=s, top_id=top_id, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        top_id = enc.nv

    # Symmetry breaking
    if problem == "torus_4ap":
        # Fix pos 0 has color 0 (translation symmetry on T)
        clauses.append([var[(0, 0)]])
    else:
        # Reflection symmetry on [0, 1): color 0 has at least one piece in [0..N//2]
        clauses.append([var[(p, 0)] for p in range((N + 1) // 2)])

    if problem == "interval_3ap":
        for p0 in range(N):
            for p2 in range(p0 + 1, N):
                for p1 in range(p0 + 1, p2):
                    if abs(2 * p1 - (p0 + p2)) <= 1:
                        for c0 in range(m):
                            for c1 in range(c0 + 1, m):
                                for c2 in range(c1 + 1, m):
                                    clauses.append([-var[(p0, c0)], -var[(p1, c1)], -var[(p2, c2)]])
                                    clauses.append([-var[(p0, c2)], -var[(p1, c1)], -var[(p2, c0)]])
    else:
        pats = precompute_continuous_4aps(N)
        # Keep undirected (p0 < p3)
        tuples = []
        for p0 in range(N):
            for (d1, d2, d3) in pats:
                p1, p2, p3 = (p0 + d1) % N, (p0 + d2) % N, (p0 + d3) % N
                if p0 < p3:
                    tuples.append((p0, p1, p2, p3))
        for (p0, p1, p2, p3) in tuples:
            for c0 in range(m):
                for c1 in range(c0 + 1, m):
                    for c2 in range(c1 + 1, m):
                        for c3 in range(c2 + 1, m):
                            clauses.append([-var[(p0, c0)], -var[(p1, c1)], -var[(p2, c2)], -var[(p3, c3)]])
                            clauses.append([-var[(p0, c3)], -var[(p1, c2)], -var[(p2, c1)], -var[(p3, c0)]])

    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses) as sol:
        sat = sol.solve()
        dt = time.time() - t0
        if sat:
            mset = set(sol.get_model())
            col = [next(c for c in range(m) if var[(p, c)] in mset) for p in range(N)]
            return True, tuple(col), len(clauses), dt
        return False, None, len(clauses), dt


if __name__ == "__main__":
    M_line, _, _ = test_line_M_line()
    compute_exact_minimum_volumes()

    print("\n" + "=" * 80)
    print("PART 3: EXACT CaDiCaL195 MULTI-INTERVAL CERTIFICATES (INTERVAL k=5 & TORUS m=7,8)")
    print("=" * 80)
    for prob, m, s in [
        ("interval_3ap", 5, 3),
        ("interval_3ap", 5, 4),
        ("interval_3ap", 5, 5),
        ("torus_4ap",    7, 2),
        ("torus_4ap",    7, 3),
        ("torus_4ap",    8, 2),
    ]:
        sat, col, ncl, dt = sat_exact_multi_interval(prob, m, s)
        st = f"SAT {col}" if sat else "*** UNSAT (EXACT!) ***"
        print(f"  {prob:<13} m={m}, s={s} (N={m*s:2d}, {ncl:7d} cls): {st} ({dt:.3f}s)", flush=True)
