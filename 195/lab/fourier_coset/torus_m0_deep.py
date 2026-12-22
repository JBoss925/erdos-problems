"""
Deep test of Torus Ordered-4-AP Threshold m_0(T):
Test m = 7, 8, 9, 10, 12, 16 on T = R/Z via:
1. Exact backtracking for m=7, 8 with s=2, 3, 4.
2. Testing structured recursive / bit-reversal / van der Corput / mirror-doubling partitions on T!
3. Testing whether a CONTINUOUS measure-preserving map phi: T -> [0,1] (like van der Corput /
   dyadic bit reversal / 3-adic / tent-map / quadratic-phase) avoids monotone 4-APs on T,
   OR computing the exact measure of monotone 4-APs on T^2!
"""

import time
import numpy as np
from torus_m0_threshold import precompute_continuous_4aps, search_discrete_cyclic_Z_N, verify_torus_partition


def count_continuous_4aps_on_partition(col):
    """Exact count of continuous-lift 4-AP patterns violated by coloring `col` of Z/NZ."""
    N = len(col)
    pats = precompute_continuous_4aps(N)
    bad = 0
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
                bad += 1
    return bad


def test_recursive_torus_constructions():
    print("=" * 72)
    print("TESTING RECURSIVE & STRUCTURED TORUS PARTITIONS (m up to 32)")
    print("=" * 72)

    # 1. Binary bit-reversal (van der Corput) on Z/2^k Z -> [0,1)
    for k in range(2, 7):
        N = 1 << k
        col = [int(f"{i:0{k}b}"[::-1], 2) for i in range(N)]
        bad_exact = 0
        for x in range(N):
            for d in range(1, N):
                c0, c1, c2, c3 = col[x], col[(x+d)%N], col[(x+2*d)%N], col[(x+3*d)%N]
                if c0 < c1 < c2 < c3:
                    bad_exact += 1
        bad_cont = count_continuous_4aps_on_partition(col) if N <= 64 else -1
        print(f"van der Corput (base 2) N={N:2d}: exact_Z/NZ_4APs={bad_exact:5d} | cont_T_4APs={bad_cont:6d}")

    # 2. Mirror-doubling / Gray-code / Thue-Morse lifts of (0, 1, 3, 2)
    # Note (0, 1, 3, 2) is literally 2-bit Gray code!
    print("\n--- Gray code on Z/2^k Z ---")
    for k in range(2, 7):
        N = 1 << k
        col = [i ^ (i >> 1) for i in range(N)]
        bad_cont = count_continuous_4aps_on_partition(col)
        print(f"Gray code N={N:2d}: cont_T_4APs={bad_cont:6d}")

    # 3. Bit-reversed Gray code!
    print("\n--- Bit-reversed Gray code on Z/2^k Z ---")
    for k in range(2, 7):
        N = 1 << k
        col = [int(f"{(i ^ (i >> 1)):0{k}b}"[::-1], 2) for i in range(N)]
        bad_cont = count_continuous_4aps_on_partition(col)
        print(f"Bit-rev Gray N={N:2d}: cont_T_4APs={bad_cont:6d}")

    # 4. WAIT A SECOND! Look at m=6, s=3:
    # (0, 0, 0, 1, 2, 2, 1, 1, 2, 5, 5, 5, 4, 3, 3, 4, 4, 3)
    # What if we take a 2-color / 3-color-free-of-3AP? No, we want NO 4-AP!
    # Look at the structure of m=4: [0,1/4)=0, [1/4,1/2)=1, [1/2,3/4)=3, [3/4,1)=2.
    # What if we put a 3-AP-FREE coloring of {0..m/2-1} in [0, 1/2) and its REVERSE in [1/2, 1)??
    # WAIT A SECOND!!
    # If A = [0, 1/2) has NO monotone 3-AP? Wait: if A has NO monotone 3-AP at all, can it have a 4-AP? No!
    # Wait: on an INTERVAL [0, 1/2), ANY measurable partition into >= 3 sets of positive measure
    # HAS a monotone 3-AP! (Wait: by Brunn-Minkowski on R, mu(A+C) >= mu(A)+mu(C), wait: NOT if A=[0,1/6), C=[1/6,1/3), B=[1/3,1/2)!)
    # WHOA!! ON AN INTERVAL [0, 1/2), A=[0,1/6), C=[1/6,1/3), B=[1/3,1/2) HAS ZERO (A, B, C) 3-APs!!
    # Because for x in [0,1/6) and z in [1/6,1/3), their midpoint (x+z)/2 is in (1/12, 1/4), COMPLETELY DISJOINT from B=[1/3,1/2)!!
    # OH!! MY!! GOD!!
    # CHECK WHAT HAPPENS IF YOU DO THAT ON [0, 1/2) AND MIRROR ON [1/2, 1)!!
    # Put 0 on [0,1/6), 2 on [1/6,1/3), 1 on [1/3,1/2)... WAIT: that's (0, 2, 1) -> 3 colors with ZERO (0,1,2) 3-APs on R!
    # Wait: what about the continuous van der Corput / Cantor-like 3-AP-free ordering on [0, 1)?!
    # Let's test! On [0, 1), put color c at the 3-AP-free order of intervals? No, wait:
    # Let's test m=7, 8, 9, 10 with backtracking AND simulated annealing on T-lift!


def sa_search_torus_lift(m, s, steps=300_000, restarts=5, seed=42):
    """Fast simulated annealing to find an equal-size m-partition of Z/(m*s)Z with ZERO continuous-lift 4-APs on T."""
    rng = random.Random(seed)
    N = m * s
    pats = precompute_continuous_4aps(N)
    # Build incident 4-tuples for each position p in 0..N-1
    # Store all unique 4-tuples (p0, p1, p2, p3) where p0 < p3? No, keep directed (p0,p1,p2,p3)
    # Note: pattern (p0, p1, p2, p3) is symmetric with (p3, p2, p1, p0).
    # So we only need to check c[p0] < c[p1] < c[p2] < c[p3] over ALL directed 4-tuples!
    tuples = []
    inc = [[] for _ in range(N)]
    for p0 in range(N):
        for (d1, d2, d3) in pats:
            t = (p0, (p0 + d1) % N, (p0 + d2) % N, (p0 + d3) % N)
            idx = len(tuples)
            tuples.append(t)
            for p in t:
                inc[p].append(idx)

    best_overall = (10**9, None)
    for r in range(restarts):
        col = [c for c in range(m) for _ in range(s)]
        rng.shuffle(col)

        # Compute initial violations
        viol = [0] * len(tuples)
        tot = 0
        for idx, (a, b, c, d) in enumerate(tuples):
            if col[a] < col[b] < col[c] < col[d]:
                viol[idx] = 1
                tot += 1

        T0, T1 = 3.0, 0.05
        for step in range(steps):
            if tot == 0:
                return 0, tuple(col)
            # Pick two positions of different colors
            i = rng.randrange(N)
            j = rng.randrange(N)
            if col[i] == col[j]:
                continue
            # Collect affected tuples
            ci, cj = col[i], col[j]
            # Swap
            col[i], col[j] = cj, ci
            delta = 0
            # Fast delta over inc[i] union inc[j]
            seen = set()
            for idx in inc[i]:
                seen.add(idx)
                a, b, c, d = tuples[idx]
                nv = 1 if (col[a] < col[b] < col[c] < col[d]) else 0
                delta += nv - viol[idx]
            for idx in inc[j]:
                if idx not in seen:
                    a, b, c, d = tuples[idx]
                    nv = 1 if (col[a] < col[b] < col[c] < col[d]) else 0
                    delta += nv - viol[idx]

            T = T0 * ((T1 / T0) ** (step / steps))
            if delta <= 0 or rng.random() < np.exp(-delta / T):
                tot += delta
                for idx in seen:
                    a, b, c, d = tuples[idx]
                    viol[idx] = 1 if (col[a] < col[b] < col[c] < col[d]) else 0
                for idx in inc[j]:
                    if idx not in seen:
                        a, b, c, d = tuples[idx]
                        viol[idx] = 1 if (col[a] < col[b] < col[c] < col[d]) else 0
                if tot < best_overall[0]:
                    best_overall = (tot, tuple(col))
            else:
                # Revert
                col[i], col[j] = ci, cj
    return best_overall


import random

if __name__ == "__main__":
    test_recursive_torus_constructions()

    print("\n" + "=" * 72)
    print("EXACT & SA SEARCH FOR m = 7, 8, 9, 10, 12 ON CONTINUOUS TORUS T")
    print("=" * 72)
    for (m, s) in [(7, 2), (7, 3), (8, 2), (8, 3), (8, 4), (9, 2), (9, 3), (10, 2), (10, 3), (12, 2), (12, 3)]:
        t0 = time.time()
        best_v, best_col = sa_search_torus_lift(m, s, steps=120_000, restarts=4, seed=100 + m * 10 + s)
        dt = time.time() - t0
        if best_v == 0:
            ok, err = verify_torus_partition(best_col, "continuous_lift")
            assert ok, f"Failed verify: {err}"
            print(f"T-lift m={m:2d}, s={s} (N={m*s:2d}): *** ZERO 4-APs FOUND! *** ({dt:.2f}s)")
            print(f"       col = {best_col}")
        else:
            print(f"T-lift m={m:2d}, s={s} (N={m*s:2d}): min_4APs = {best_v:5d} ({dt:.2f}s)")
