"""
Experiment Suite 1: Exact Torus & Cyclic Group Ordered-4-AP Threshold m_0(T) and m_0(Z/NZ)

Investigates the open question from `furstenberg-ergodic-ordered-recurrence-bridge`:
- For m >= 4, does there exist an equal-measure m-partition E_1, ..., E_m of T = R/Z
  (or Z/NZ) with ZERO ordered monotone 4-APs (i_0 < i_1 < i_2 < i_3 or i_0 > i_1 > i_2 > i_3)?
- We test:
  (A) Exact continuous interval partitions on T = R/Z for m = 4, 5, 6, 7, 8, 9 (and higher via SA/backtracking)
      using exact 2D linear feasibility (exists x, beta in R such that x + r*beta in (a_r + k_r, a_r + 1 + k_r)).
  (B) Arbitrary (non-interval!) equal-size m-partitions of Z/NZ (which lift directly to
      measurable multi-interval partitions of T = R/Z by replacing each residue j mod N with [j/N, (j+1)/N)!)
      WAIT: Careful! Replacing j mod N with [j/N, (j+1)/N) gives an ordered 4-AP on T whenever
      Z/NZ has a *quasi-AP* (floor(x + r*beta) mod N), NOT just exact Z/NZ 4-APs!
      We test BOTH:
        (B1) Exact discrete Z/NZ 4-AP avoidance (necessary for T, and exact for finite cyclic factor Z/NZ)
        (B2) Continuous lift of Z/NZ partition to T (checking ALL continuous (x, beta) in T^2!).
"""

import itertools
import math
import random
import time
import numpy as np


def intervals_have_4ap_exact(pos0, pos1, pos2, pos3, N):
    """
    Exact check whether 4 open intervals I_r = (pos_r / N, (pos_r + 1) / N) on T = R/Z
    support a positive-measure set of (x, beta) in T^2 with x + r*beta in I_r (mod 1) for r=0,1,2,3.

    Scaling by N, we need x in (pos0, pos0 + 1) and beta in R, plus integers k1, k2, k3
    such that:
      pos0 < x < pos0 + 1
      pos1 + k1*N < x + beta < pos1 + 1 + k1*N
      pos2 + k2*N < x + 2*beta < pos2 + 1 + k2*N
      pos3 + k3*N < x + 3*beta < pos3 + 1 + k3*N

    By periodicity of beta mod N, we may restrict beta in [0, N).
    Then:
      x in (pos0, pos0+1) subset [0, N)
      x + beta in (0, 2N) -> k1 in {0, 1}
      x + 2*beta in (0, 3N) -> k2 in {0, 1, 2}
      x + 3*beta in (0, 4N) -> k3 in {0, 1, 2, 3}
    For fixed (k1, k2, k3), the system is:
      L_r < x + r*beta < U_r  (r = 0,1,2,3)
    where L_r = pos_r + k_r*N, U_r = L_r + 1.
    Eliminating x via Fourier-Motzkin:
      exists x iff max_r (L_r - r*beta) < min_r (U_r - r*beta)
      iff for all 0 <= r, s <= 3: L_r - r*beta < U_s - s*beta
      iff for all r < s: (L_s - U_r) / (s - r) < beta < (U_s - L_r) / (s - r).
    Also beta in (0, N) (note beta = 0 is measure-zero and requires pos0=pos1=pos2=pos3).
    """
    L0, U0 = pos0, pos0 + 1
    for k1 in (0, 1):
        L1 = pos1 + k1 * N
        U1 = L1 + 1
        # beta bounds from (0,1)
        b_lo = max(0.0, L1 - U0)
        b_hi = min(float(N), U1 - L0)
        if b_lo >= b_hi:
            continue
        for k2 in (0, 1, 2):
            L2 = pos2 + k2 * N
            U2 = L2 + 1
            b_lo2 = max(b_lo, (L2 - U0) * 0.5, L2 - U1)
            b_hi2 = min(b_hi, (U2 - L0) * 0.5, U2 - L1)
            if b_lo2 >= b_hi2:
                continue
            for k3 in (0, 1, 2, 3):
                L3 = pos3 + k3 * N
                U3 = L3 + 1
                b_lo3 = max(b_lo2, (L3 - U0) / 3.0, (L3 - U1) * 0.5, L3 - U2)
                b_hi3 = min(b_hi2, (U3 - L0) / 3.0, (U3 - L1) * 0.5, U3 - L2)
                if b_lo3 < b_hi3:
                    return True
    return False


def precompute_continuous_4aps(N):
    """
    Precompute all ordered 4-tuples of distinct positions (p0, p1, p2, p3) in {0..N-1}^4
    that can be hit with positive measure by (x, x+beta, x+2*beta, x+3*beta) on T = R/Z.
    Because of cyclic symmetry (p0, p1, p2, p3) -> (0, p1-p0, p2-p0, p3-p0) mod N,
    we only compute with p0 = 0!
    """
    patterns = []
    for p1 in range(N):
        for p2 in range(N):
            for p3 in range(N):
                if len({0, p1, p2, p3}) < 4:
                    continue
                if intervals_have_4ap_exact(0, p1, p2, p3, N):
                    patterns.append((p1, p2, p3))
    return patterns


def search_single_interval_torus(m):
    """
    Exhaustive search over ALL cyclic permutations of m equal intervals [j/m, (j+1)/m)
    on T = R/Z (fixing interval 0 to have color 0, and by reflection symmetry fixing
    color 1's position? Wait: reversing T sends x -> -x, beta -> -beta, which preserves
    the set of monotone 4-APs (reverses increasing <-> decreasing), so we can fix
    color 0 at pos 0 and assume pos(1) < pos(m-1) or just fix pos(0)=0 and check all (m-1)!).
    Actually, even better: color 0..m-1 with cyclic shift symmetry -> fix interval 0 has color 0?
    Wait: color 0 is the FIRST color, so we can cyclically shift T so color 0 is at position 0.
    Also reflection of T (pos -> -pos mod m) preserves 4-APs, and color reversal (c -> m-1-c)
    preserves monotone 4-APs.
    Let's do fast backtracking placing colors 0, 1, ..., m-1 into positions {0, ..., m-1}!
    """
    patterns = precompute_continuous_4aps(m)
    # Build lookup: for each (p0, p1, p2, p3) hit? No, store sets by (d1, d2, d3)
    # Wait: if we place colors in order c = 0, 1, ..., m-1 at positions pos[c],
    # a monotone increasing 4-AP is c0 < c1 < c2 < c3 with (pos[c1]-pos[c0], pos[c2]-pos[c0], pos[c3]-pos[c0]) mod m in pat_set!
    # A monotone decreasing 4-AP is c0 < c1 < c2 < c3 with (pos[c3], pos[c2], pos[c1], pos[c0]) hitting a continuous 4-AP!
    # Note: (x, x+b, x+2b, x+3b) hits (a,b,c,d) iff (x+3b, x+2b, x+b, x) hits (d,c,b,a) with step -b!
    # So the continuous 4-AP relation is ALREADY symmetric under reversal (p0,p1,p2,p3) <-> (p3,p2,p1,p0)!
    pat_set = set(patterns)
    # Verify symmetry
    for (p1, p2, p3) in pat_set:
        rev = ((p2 - p3) % m, (p1 - p3) % m, (-p3) % m)
        assert rev in pat_set, f"Asymmetry found for {(0, p1, p2, p3)}"

    # For fast pruning when placing pos[c3]: precompute forbidden p3 given (p0, p1, p2)
    # Using relative coords (d1, d2) -> bitmask of forbidden d3
    forbid_mask = {}
    for (p1, p2, p3) in pat_set:
        forbid_mask[(p1, p2)] = forbid_mask.get((p1, p2), 0) | (1 << p3)

    solutions = []
    pos = [0] * m
    used = 1  # pos[0] = 0

    def backtrack(c, used_mask):
        if c == m:
            # Convert pos[color] -> color[position]
            col_at_pos = [0] * m
            for col, p in enumerate(pos):
                col_at_pos[p] = col
            solutions.append(tuple(col_at_pos))
            return
        # Compute forbidden positions for pos[c] from all c0 < c1 < c2 < c
        bad = used_mask
        if c >= 3:
            for c0 in range(c - 2):
                p0 = pos[c0]
                for c1 in range(c0 + 1, c - 1):
                    d1 = (pos[c1] - p0) % m
                    for c2 in range(c1 + 1, c):
                        d2 = (pos[c2] - p0) % m
                        fm = forbid_mask.get((d1, d2), 0)
                        if fm:
                            # Shift bitmask fm left by p0 cyclically mod m
                            shifted = ((fm << p0) | (fm >> (m - p0))) & ((1 << m) - 1)
                            bad |= shifted
                            if bad == (1 << m) - 1:
                                return
        avail = ((1 << m) - 1) ^ bad
        while avail:
            lsb = avail & -avail
            p = lsb.bit_length() - 1
            avail ^= lsb
            # Symmetry breaking: reflection x -> -x mod m fixes 0 and maps p -> m-p.
            # So for c=1, restrict p <= m // 2.
            if c == 1 and p > m // 2:
                continue
            pos[c] = p
            backtrack(c + 1, used_mask | lsb)

    t0 = time.time()
    backtrack(1, used)
    dt = time.time() - t0
    return len(patterns), solutions, dt


def search_discrete_cyclic_Z_N(m, N, mode="exact_ap", max_nodes=2_000_000):
    """
    Search for an equal-size m-coloring of Z/NZ (each color used s = N // m times)
    avoiding all strictly monotone 4-APs (c(x) < c(x+d) < c(x+2d) < c(x+3d) for d != 0 mod N,
    or continuous-lift quasi-4-APs on T when mode == 'continuous_lift').
    """
    assert N % m == 0
    s = N // m
    # Build adjacency of 4-tuples
    if mode == "exact_ap":
        # Distinct positions (x, x+d, x+2d, x+3d) mod N with d != 0
        # Note: if 2d == 0 or 3d == 0 mod N, not all 4 positions are distinct (wait: could 4-AP wrap with repeated pos?
        # If c0 < c1 < c2 < c3 are strictly increasing colors, the 4 positions MUST be distinct!)
        patterns = []
        for d in range(1, N):
            p1, p2, p3 = d % N, (2 * d) % N, (3 * d) % N
            if len({0, p1, p2, p3}) == 4:
                patterns.append((p1, p2, p3))
    else:
        patterns = precompute_continuous_4aps(N)

    # Precompute for each tuple (p0, p1, p2, p3) - actually we assign colors 0..m-1 to positions 0..N-1.
    # Better: place colors in order 0, 1, ..., m-1, each choosing a subset of size s from remaining positions!
    # For each (p0, p1, p2) with c(p0) < c(p1) < c(p2), forbidden positions for all future colors > c(p2).
    forbid_mask = {}
    for (p1, p2, p3) in patterns:
        forbid_mask[(p1, p2)] = forbid_mask.get((p1, p2), 0) | (1 << p3)

    full_mask = (1 << N) - 1
    nodes = 0
    found = None

    # Precompute shifted forbid_mask for all p0? No, N <= 30 so bit shift is instant.
    # For c = 0, fix position 0 in color 0 by translation symmetry.
    color_pos = [[] for _ in range(m)]

    # Maintain incremental forbidden mask for next color c:
    # Actually, forbidden(c) is monotonic in c: any triple (p0 in C_a, p1 in C_b, p2 in C_d) with a < b < d < c
    # forbids p3 for ALL colors >= d+1!
    # Wait: THAT'S HUGE!
    # Whenever we finish placing color c2 (c2 >= 2), we update `forbid_future` with all triples
    # (p0 in color < c1, p1 in color c1 < c2, p2 in color c2)!
    # Even better: track `pairs_mask`: all ordered pairs (p0, p1) with col(p0) < col(p1) placed so far!
    # Wait: pairs is a list of (p0, p1). When we add p2 to color c2, we add all forbid_mask[(p1-p0, p2-p0)] << p0
    # to `forbid_after_c2`!

    def place_color(c, idx_in_color, start_pos, used_mask, cur_forbid, next_forbid, pairs_before, prev_pos):
        nonlocal nodes, found
        if found is not None or nodes >= max_nodes:
            return
        nodes += 1
        if c == m:
            # Build coloring array
            col = [-1] * N
            for ci in range(m):
                for p in color_pos[ci]:
                    col[p] = ci
            found = tuple(col)
            return

        if idx_in_color == s:
            # Finished color c! Update pairs_before with (p_old, p_new) for p_old in prev_pos, p_new in color_pos[c]
            # Wait: check if enough unforbidden positions remain for remaining (m - 1 - c) * s elements!
            rem_needed = (m - 1 - c) * s
            avail_next = full_mask ^ (used_mask | next_forbid)
            if avail_next.bit_count() < rem_needed:
                return
            new_pairs = pairs_before + [(po, pn) for po in prev_pos for pn in color_pos[c]]
            new_prev = prev_pos + color_pos[c]
            place_color(c + 1, 0, 0, used_mask, next_forbid, next_forbid, new_pairs, new_prev)
            return

        # Need (s - idx_in_color) more positions for color c from [start_pos .. N-1]
        avail = full_mask ^ (used_mask | cur_forbid)
        # Mask to >= start_pos
        avail_from = avail & (~((1 << start_pos) - 1))
        if avail_from.bit_count() < (s - idx_in_color):
            return

        # Symmetry break for c=0, idx=0: fix pos 0
        if c == 0 and idx_in_color == 0:
            if not (avail & 1):
                return
            color_pos[0].append(0)
            place_color(0, 1, 1, used_mask | 1, cur_forbid, next_forbid, pairs_before, prev_pos)
            color_pos[0].pop()
            return

        tmp = avail_from
        while tmp:
            lsb = tmp & -tmp
            p = lsb.bit_length() - 1
            tmp ^= lsb

            # Compute newly forbidden positions for future colors (> c) caused by p
            add_f = 0
            if c >= 2:
                for (p0, p1) in pairs_before:
                    d1 = (p1 - p0) % N
                    d2 = (p - p0) % N
                    fm = forbid_mask.get((d1, d2), 0)
                    if fm:
                        shifted = ((fm << p0) | (fm >> (N - p0))) & full_mask
                        add_f |= shifted
            nf = next_forbid | add_f
            # Quick pruning: check remaining needed for colors > c
            rem_future = (m - 1 - c) * s
            if rem_future > 0:
                if (full_mask ^ (used_mask | lsb | nf)).bit_count() < rem_future:
                    continue

            color_pos[c].append(p)
            place_color(c, idx_in_color + 1, p + 1, used_mask | lsb, cur_forbid, nf, pairs_before, prev_pos)
            color_pos[c].pop()
            if found is not None or nodes >= max_nodes:
                return

    t0 = time.time()
    place_color(0, 0, 0, 0, 0, 0, [], [])
    dt = time.time() - t0
    return found, nodes, dt, len(patterns)


def verify_torus_partition(col, mode="continuous_lift"):
    """Independent brute-force verifier of a coloring of Z/NZ."""
    N = len(col)
    if mode == "exact_ap":
        for x in range(N):
            for d in range(1, N):
                c0, c1, c2, c3 = col[x], col[(x+d)%N], col[(x+2*d)%N], col[(x+3*d)%N]
                if (c0 < c1 < c2 < c3) or (c0 > c1 > c2 > c3):
                    return False, (x, d, (c0, c1, c2, c3))
        return True, None
    else:
        pats = precompute_continuous_4aps(N)
        for p0 in range(N):
            c0 = col[p0]
            for (d1, d2, d3) in pats:
                c1 = col[(p0 + d1) % N]
                if c1 <= c0:
                    continue
                c2 = col[(p0 + d2) % N]
                if c2 <= c1:
                    continue
                c3 = col[(p0 + d3) % N]
                if c3 > c2:
                    return False, (p0, (p0+d1)%N, (p0+d2)%N, (p0+d3)%N, (c0, c1, c2, c3))
        return True, None


if __name__ == "__main__":
    print("=" * 72)
    print("PART A: EXACT CONTINUOUS SINGLE-INTERVAL m-PARTITIONS OF T = R/Z")
    print("=" * 72)
    for m in range(4, 11):
        npats, sols, dt = search_single_interval_torus(m)
        print(f"m={m:2d}: continuous_4AP_patterns(p0=0)={npats:4d} | solutions={len(sols):5d} | time={dt:.3f}s")
        if sols:
            sample = sols[:3]
            for s in sample:
                ok, err = verify_torus_partition(s, "continuous_lift")
                assert ok, f"Verification failed: {err}"
            print(f"       sample(s): {sample}")

    print("\n" + "=" * 72)
    print("PART B: MULTI-INTERVAL MEASURABLE PARTITIONS OF T (LIFTED FROM Z/NZ)")
    print("=" * 72)
    for (m, s) in [(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3), (6, 1), (6, 2), (6, 3)]:
        N = m * s
        sol, nodes, dt, npats = search_discrete_cyclic_Z_N(m, N, mode="continuous_lift", max_nodes=1_500_000)
        status = f"FOUND {sol}" if sol else ("UNSAT (EXACT!)" if nodes < 1_500_000 else f"TIMEOUT ({nodes} nodes)")
        if sol:
            ok, err = verify_torus_partition(sol, "continuous_lift")
            assert ok, f"Verification failed: {err}"
        print(f"T-lift m={m}, s={s} (N={N:2d}, pats={npats:4d}): {status} | nodes={nodes} | {dt:.3f}s")

    print("\n" + "=" * 72)
    print("PART C: EXACT DISCRETE CYCLIC GROUP Z/NZ (FINITE ODOMETER / Z/NZ FACTOR)")
    print("=" * 72)
    for (m, s) in [(4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3), (6, 1), (6, 2), (6, 3), (7, 1), (7, 2), (8, 1), (8, 2), (9, 1), (10, 1), (11, 1), (12, 1)]:
        N = m * s
        sol, nodes, dt, npats = search_discrete_cyclic_Z_N(m, N, mode="exact_ap", max_nodes=1_000_000)
        status = f"FOUND {sol}" if sol else ("UNSAT (EXACT!)" if nodes < 1_000_000 else f"TIMEOUT ({nodes} nodes)")
        if sol:
            ok, err = verify_torus_partition(sol, "exact_ap")
            assert ok, f"Verification failed: {err}"
        print(f"Z/{N:2d}Z m={m:2d}, s={s} (pats={npats:2d}): {status} | nodes={nodes} | {dt:.3f}s")
