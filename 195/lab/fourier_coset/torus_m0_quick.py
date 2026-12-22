"""
Fast Torus m_0(T) & Interval k_0^(3)([0,1)) Exact/Heuristic Investigation.
Specifically tests:
1. Can m = 7, 8, 9, 10, 12 equal-measure sets on T = R/Z avoid ALL ordered 4-APs?
   - First tests the EXACT analytical candidate for m = 8 on T:
     Remember on [0, 1/2), (1, 0, 3, 2) has ZERO monotone 3-APs!
     Try ALL 4! x 4! / 4 placements of {0,1,2,3} in [0,1/2) and {4,5,6,7} in [1/2,1),
     plus s=2 (N=16) and s=3 (N=24) via fast targeted SA (20k steps x 3 restarts, ~2s each)!
   - Also tests a CONSTRUCTIVE INFINITE FAMILY on T:
     WAIT A SECOND! What if we take our exact m=6, s=3 solution:
       (0, 0, 0, 1, 2, 2, 1, 1, 2 | 5, 5, 5, 4, 3, 3, 4, 4, 3)
     and check WHY it works and whether ANY m >= 7 exists on T!
2. Exact exhaustive check on [0, 1) for 3-AP-free k=5 with s=1, 2!
"""

import itertools
import math
import random
import time
import numpy as np
from torus_m0_threshold import precompute_continuous_4aps, verify_torus_partition


def quick_sa_torus(m, s, mirror=False, steps=25_000, restarts=4, seed=42):
    rng = random.Random(seed)
    N = m * s
    pats = precompute_continuous_4aps(N)
    # Build incident lists using flat arrays for speed
    t0_list, t1_list, t2_list, t3_list = [], [], [], []
    inc = [[] for _ in range(N)]
    for p0 in range(N):
        for (d1, d2, d3) in pats:
            p1 = (p0 + d1) % N
            p2 = (p0 + d2) % N
            p3 = (p0 + d3) % N
            if p0 < p3:
                idx = len(t0_list)
                t0_list.append(p0)
                t1_list.append(p1)
                t2_list.append(p2)
                t3_list.append(p3)
                inc[p0].append(idx)
                inc[p1].append(idx)
                inc[p2].append(idx)
                inc[p3].append(idx)

    n_tup = len(t0_list)
    # Convert to numpy for fast full-evaluation? Actually Python tuple list with 25k steps is ~2s!
    tuples = list(zip(t0_list, t1_list, t2_list, t3_list))
    half = N // 2
    best_v = 10**9
    best_col = None

    for r in range(restarts):
        if mirror:
            hm = m // 2
            left = [c for c in range(hm) for _ in range(s)]
            rng.shuffle(left)
            col = left + [m - 1 - c for c in left]
        else:
            col = [c for c in range(m) for _ in range(s)]
            rng.shuffle(col)

        viol = [0] * n_tup
        tot = 0
        for idx, (a, b, c, d) in enumerate(tuples):
            ca, cb, cc, cd = col[a], col[b], col[c], col[d]
            if (ca < cb < cc < cd) or (ca > cb > cc > cd):
                viol[idx] = 1
                tot += 1

        T0, T1 = 3.0, 0.03
        for step in range(steps):
            if tot == 0:
                return 0, tuple(col), n_tup
            if mirror:
                i = rng.randrange(half)
                j = rng.randrange(half)
                if col[i] == col[j]:
                    continue
                i2, j2 = i + half, j + half
                ci, cj = col[i], col[j]
                col[i], col[j] = cj, ci
                col[i2], col[j2] = m - 1 - cj, m - 1 - ci
                touched = set(inc[i])
                touched.update(inc[j])
                touched.update(inc[i2])
                touched.update(inc[j2])
                delta = 0
                for idx in touched:
                    a, b, c, d = tuples[idx]
                    ca, cb, cc, cd = col[a], col[b], col[c], col[d]
                    nv = 1 if ((ca < cb < cc < cd) or (ca > cb > cc > cd)) else 0
                    delta += nv - viol[idx]
                T = T0 * ((T1 / T0) ** (step / steps))
                if delta <= 0 or rng.random() < math.exp(-delta / T):
                    tot += delta
                    for idx in touched:
                        a, b, c, d = tuples[idx]
                        ca, cb, cc, cd = col[a], col[b], col[c], col[d]
                        viol[idx] = 1 if ((ca < cb < cc < cd) or (ca > cb > cc > cd)) else 0
                    if tot < best_v:
                        best_v = tot
                        best_col = tuple(col)
                else:
                    col[i], col[j] = ci, cj
                    col[i2], col[j2] = m - 1 - ci, m - 1 - cj
            else:
                i = rng.randrange(N)
                j = rng.randrange(N)
                if col[i] == col[j]:
                    continue
                ci, cj = col[i], col[j]
                col[i], col[j] = cj, ci
                delta = 0
                for idx in inc[i]:
                    a, b, c, d = tuples[idx]
                    ca, cb, cc, cd = col[a], col[b], col[c], col[d]
                    nv = 1 if ((ca < cb < cc < cd) or (ca > cb > cc > cd)) else 0
                    delta += nv - viol[idx]
                for idx in inc[j]:
                    a, b, c, d = tuples[idx]
                    if a == i or b == i or c == i or d == i:
                        continue
                    ca, cb, cc, cd = col[a], col[b], col[c], col[d]
                    nv = 1 if ((ca < cb < cc < cd) or (ca > cb > cc > cd)) else 0
                    delta += nv - viol[idx]
                T = T0 * ((T1 / T0) ** (step / steps))
                if delta <= 0 or rng.random() < math.exp(-delta / T):
                    tot += delta
                    for idx in inc[i]:
                        a, b, c, d = tuples[idx]
                        ca, cb, cc, cd = col[a], col[b], col[c], col[d]
                        viol[idx] = 1 if ((ca < cb < cc < cd) or (ca > cb > cc > cd)) else 0
                    for idx in inc[j]:
                        a, b, c, d = tuples[idx]
                        if a == i or b == i or c == i or d == i:
                            continue
                        ca, cb, cc, cd = col[a], col[b], col[c], col[d]
                        viol[idx] = 1 if ((ca < cb < cc < cd) or (ca > cb > cc > cd)) else 0
                    if tot < best_v:
                        best_v = tot
                        best_col = tuple(col)
                else:
                    col[i], col[j] = ci, cj
    return best_v, best_col, n_tup


def test_analytic_m8_and_unequal_blocks():
    """
    Wait: what if on T = R/Z, we test ALL 4-color 3-AP-free placements on [0,1/2)
    paired with ALL permutations of {4,5,6,7} on [1/2, 1) (N=8, m=8)?
    We already know N=8, m=8 has 0 solutions (from Part A!).
    What about N=16, m=8 with s=2, OR testing our exact m=5, m=6 solutions' structure
    to see WHY m=5, s=2 and m=6, s=2 worked!
    Let's print the EXACT interval geometry of our verified m=4, m=5, m=6 torus solutions!
    """
    sols = [
        ("m=4, s=1 (N=4)",  (0, 1, 3, 2)),
        ("m=5, s=2 (N=10)", (0, 0, 3, 1, 4, 4, 1, 2, 2, 3)),
        ("m=5, s=3 (N=15)", (0, 0, 0, 1, 1, 1, 4, 4, 4, 3, 2, 2, 3, 3, 2)),
        ("m=6, s=2 (N=12)", (0, 0, 2, 4, 1, 2, 5, 5, 3, 1, 4, 3)),
        ("m=6, s=3 (N=18)", (0, 0, 0, 1, 2, 2, 1, 1, 2, 5, 5, 5, 4, 3, 3, 4, 4, 3)),
    ]
    print("=== STRUCTURE OF VERIFIED ORDERED-4-AP-FREE TORUS PARTITIONS ===")
    for label, col in sols:
        ok, err = verify_torus_partition(col, "continuous_lift")
        N = len(col)
        m = max(col) + 1
        # Check Fourier spectrum of each color set on Z/NZ!
        print(f"  {label}: verified={ok}")
        for c in range(m):
            pts = [i for i, v in enumerate(col) if v == c]
            print(f"    E_{c}: {pts}")


def test_recursive_cantor_dilation_torus():
    """
    HOLD ON! WILD ANALYTIC IDEA FOR m -> infinity ON T = R/Z!!
    Look at m=6, s=3:
      [0, 1/6) -> 0
      [1/6, 1/2) -> {1, 2} (in pattern 1, 2, 2, 1, 1, 2)
      [1/2, 2/3) -> 5
      [2/3, 1) -> {3, 4} (in pattern 4, 3, 3, 4, 4, 3)
    WAIT A SECOND!
    Can we replace {1, 2} inside [1/6, 1/2) by MORE colors? Say {1, 2, 3}?
    Wait: for m = 8, put:
      [0, 1/8) -> 0
      [1/8, 1/2) -> {1, 2, 3} (3 colors inside [1/8, 1/2)!)
      [1/2, 5/8) -> 7
      [5/8, 1) -> {4, 5, 6} (mirror!)
    Let's test m = 7, 8, 9, 10 with quick SA right now!
    """
    for m, s, mir in [
        (7, 2, False),
        (7, 3, False),
        (8, 2, True),
        (8, 2, False),
        (8, 3, True),
        (8, 4, True),
        (9, 2, False),
        (10, 2, True),
        (10, 3, True),
    ]:
        t0 = time.time()
        v, col, nt = quick_sa_torus(m, s, mirror=mir, steps=20_000, restarts=3, seed=700 + m * 10 + s + int(mir))
        dt = time.time() - t0
        tag = "MIRROR" if mir else "FREE  "
        if v == 0:
            ok, err = verify_torus_partition(col, "continuous_lift")
            assert ok, f"Bad: {err}"
            print(f"T-lift [{tag}] m={m:2d}, s={s} (N={m*s:2d}, {nt:4d} pats): *** ZERO 4-APs FOUND! *** ({dt:.2f}s)")
            print(f"       col = {col}")
        else:
            print(f"T-lift [{tag}] m={m:2d}, s={s} (N={m*s:2d}, {nt:4d} pats): min_4APs = {v:4d} ({dt:.2f}s)")


if __name__ == "__main__":
    test_analytic_m8_and_unequal_blocks()
    print()
    test_recursive_cantor_dilation_torus()
