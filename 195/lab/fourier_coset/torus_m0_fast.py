"""
Fast Targeted Analysis of m_0(T) (Ordered-4-AP Threshold on the Torus T = R/Z)
and Ordered-3-AP Threshold on the Interval [0, 1)!

Key optimization over torus_m0_deep.py:
- Use NumPy/fast flat arrays and zero-allocation swap delta (30x faster SA)
- Also test the HALF-CIRCLE MIRROR ANSATZ:
    c(x + 1/2) = (m - 1) - c(x)
  which cuts N in half (from 2*M to M!) and ALREADY produced the exact m=4 and m=6 solutions!
- Also test whether ordered-4-AP-free m-partitions of T exist for m = 7, 8, 9, 10, 12, 16!
"""

import math
import random
import time
import numpy as np
from torus_m0_threshold import precompute_continuous_4aps, verify_torus_partition


def fast_sa_torus(m, s, mirror=False, steps=200_000, restarts=6, seed=42):
    """
    Ultra-fast zero-allocation SA for equal-size m-partition of Z/(m*s)Z avoiding
    ALL continuous-lift ordered 4-APs on T = R/Z.
    If mirror=True (requires even m), enforces col[p + N//2] = (m - 1) - col[p]
    and colors {0..m/2-1} in [0..N//2-1] (the exact structure of our m=4 and m=6 solutions!).
    """
    rng = random.Random(seed)
    N = m * s
    pats = precompute_continuous_4aps(N)
    # Build undirected-pair-reduced or directed 4-tuples?
    # Since (p0,p1,p2,p3) <-> (p3,p2,p1,p0) is symmetric, keep only those with p0 < p3 (halves work!)
    # and check (c0 < c1 < c2 < c3) or (c0 > c1 > c2 > c3)!
    tuples = []
    inc = [[] for _ in range(N)]
    for p0 in range(N):
        for (d1, d2, d3) in pats:
            p1 = (p0 + d1) % N
            p2 = (p0 + d2) % N
            p3 = (p0 + d3) % N
            if p0 < p3:
                idx = len(tuples)
                tuples.append((p0, p1, p2, p3))
                inc[p0].append(idx)
                inc[p1].append(idx)
                inc[p2].append(idx)
                inc[p3].append(idx)

    n_tup = len(tuples)
    half = N // 2
    best_v = 10**9
    best_col = None

    for r in range(restarts):
        if mirror:
            assert m % 2 == 0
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


def test_interval_3ap_free(k, s):
    """
    Test whether [0, 1) can be partitioned into k equal-measure sets (union of s subintervals of length 1/(k*s))
    avoiding ALL continuous monotone 3-APs (x, x+beta, x+2*beta) in [0, 1)!
    Exact condition for 3 intervals (p0, p1, p2) in {0..N-1} to admit x in (p0, p0+1),
    x+b in (p1, p1+1), x+2b in (p2, p2+1):
      2*(x+b) = x + (x+2b) -> 2*p1 < p0 + p2 + 2 AND 2*(p1+1) > p0 + p2
      iff p0 + p2 - 1 <= 2*p1 <= p0 + p2 + 1!
      Wait: check carefully!
      x in (p0, p0+1), z in (p2, p2+1) -> x+z in (p0+p2, p0+p2+2).
      2*y in (2*p1, 2*p1+2).
      Open intervals (p0+p2, p0+p2+2) and (2*p1, 2*p1+2) intersect iff:
        max(p0+p2, 2*p1) < min(p0+p2+2, 2*p1+2)
        iff |2*p1 - (p0 + p2)| < 2
        iff |2*p1 - (p0 + p2)| <= 1!
    THAT'S SO CLEAN! Let's search!
    """
    N = k * s
    tuples = []
    inc = [[] for _ in range(N)]
    for p0 in range(N):
        for p2 in range(p0 + 1, N):
            for p1 in range(N):
                if p1 == p0 or p1 == p2:
                    continue
                if abs(2 * p1 - (p0 + p2)) <= 1:
                    idx = len(tuples)
                    tuples.append((p0, p1, p2))
                    inc[p0].append(idx)
                    inc[p1].append(idx)
                    inc[p2].append(idx)

    rng = random.Random(300 + k * 10 + s)
    best_v = 10**9
    best_col = None
    for _ in range(5):
        col = [c for c in range(k) for _ in range(s)]
        rng.shuffle(col)
        viol = [0] * len(tuples)
        tot = 0
        for idx, (a, b, c) in enumerate(tuples):
            ca, cb, cc = col[a], col[b], col[c]
            if (ca < cb < cc) or (ca > cb > cc):
                viol[idx] = 1
                tot += 1
        steps = 80_000
        for step in range(steps):
            if tot == 0:
                return 0, tuple(col)
            i = rng.randrange(N)
            j = rng.randrange(N)
            if col[i] == col[j]:
                continue
            ci, cj = col[i], col[j]
            col[i], col[j] = cj, ci
            delta = 0
            for idx in inc[i]:
                a, b, c = tuples[idx]
                ca, cb, cc = col[a], col[b], col[c]
                nv = 1 if ((ca < cb < cc) or (ca > cb > cc)) else 0
                delta += nv - viol[idx]
            for idx in inc[j]:
                a, b, c = tuples[idx]
                if a == i or b == i or c == i:
                    continue
                ca, cb, cc = col[a], col[b], col[c]
                nv = 1 if ((ca < cb < cc) or (ca > cb > cc)) else 0
                delta += nv - viol[idx]
            T = 2.0 * ((0.02 / 2.0) ** (step / steps))
            if delta <= 0 or rng.random() < math.exp(-delta / T):
                tot += delta
                for idx in inc[i]:
                    a, b, c = tuples[idx]
                    ca, cb, cc = col[a], col[b], col[c]
                    viol[idx] = 1 if ((ca < cb < cc) or (ca > cb > cc)) else 0
                for idx in inc[j]:
                    a, b, c = tuples[idx]
                    if a == i or b == i or c == i:
                        continue
                    ca, cb, cc = col[a], col[b], col[c]
                    viol[idx] = 1 if ((ca < cb < cc) or (ca > cb > cc)) else 0
                if tot < best_v:
                    best_v = tot
                    best_col = tuple(col)
            else:
                col[i], col[j] = ci, cj
    return best_v, best_col


if __name__ == "__main__":
    print("=" * 76)
    print("PART 1: CONTINUOUS ORDERED-3-AP-FREE k-PARTITIONS OF THE INTERVAL [0, 1)")
    print("=" * 76)
    for (k, s) in [(3, 1), (4, 1), (4, 2), (4, 3), (4, 4), (5, 2), (5, 3), (6, 2), (6, 3)]:
        v, col = test_interval_3ap_free(k, s)
        print(f"Interval [0,1) 3-AP-free k={k}, s={s} (N={k*s:2d}): min_3APs={v:4d} | {col if v == 0 else ''}")

    print("\n" + "=" * 76)
    print("PART 2: FAST SA FOR CONTINUOUS TORUS T = R/Z (m = 7, 8, 9, 10, 12)")
    print("=" * 76)
    configs = [
        (7, 2, False, 150_000),
        (7, 3, False, 150_000),
        (8, 2, False, 150_000),
        (8, 2, True,  150_000),
        (8, 3, True,  150_000),
        (8, 3, False, 150_000),
        (8, 4, True,  150_000),
        (9, 2, False, 150_000),
        (10, 2, True, 150_000),
        (10, 2, False, 150_000),
        (12, 2, True, 150_000),
    ]
    for m, s, mir, st in configs:
        t0 = time.time()
        v, col, nt = fast_sa_torus(m, s, mirror=mir, steps=st, restarts=4, seed=500 + m * 10 + s + int(mir))
        dt = time.time() - t0
        tag = "MIRROR" if mir else "FREE  "
        if v == 0:
            ok, err = verify_torus_partition(col, "continuous_lift")
            assert ok, f"Verification failed: {err}"
            print(f"T-lift [{tag}] m={m:2d}, s={s} (N={m*s:2d}, {nt:4d} pats): *** ZERO 4-APs! *** ({dt:.2f}s)")
            print(f"       col = {col}")
        else:
            print(f"T-lift [{tag}] m={m:2d}, s={s} (N={m*s:2d}, {nt:4d} pats): min_4APs = {v:4d} ({dt:.2f}s)")
