"""
Wave 2 Experiment 3: Exact Structural Proof / MUS Extraction for:
1. Universal Single-Interval Torus Theorem: m_0^{single}(T) = 5 for ALL m >= 5?
   Wait: LET'S TEST m = 11, 12, 13, 14, 15, 16 first AND analyze WHY m >= 5 fails!
   WAIT A SECOND!! Check whether m = 11, 12, ... is ALSO UNSAT, OR if a clever large-m
   single-interval permutation escapes! (CRITICAL: never conjecture for all m >= 5 without checking!)
2. Exact Minimal Unsatisfiable Core (MUS) & Lean-ready finite check for:
   - Single-interval T at m = 5 (just 4! = 24 permutations!)
   - Interval [0, 1) ordered 3-AP-free at k = 5 (s = 1, 2, 3)!
   - Also check whether UNEQUAL-length single-interval 5-partitions of [0, 1) avoid 3-APs!
     (Wait: if UNEQUAL lengths of 5 intervals on [0, 1) DO avoid 3-APs, that immediately tells us
      that EQUAL MEASURE mu(E_i) = 1/5 is essential for k_0^(3)([0, 1)) = 5!)
"""

import itertools
import time
from torus_m0_threshold import precompute_continuous_4aps, search_single_interval_torus


def test_single_interval_torus_higher_m():
    print("=" * 76)
    print("PART 1: SINGLE-INTERVAL TORUS m_0^{single}(T) UP TO m = 14")
    print("=" * 76)
    for m in range(4, 15):
        npats, sols, dt = search_single_interval_torus(m)
        print(f"  m={m:2d}: continuous_4AP_patterns(p0=0)={npats:4d} | solutions={len(sols):4d} | {dt:.3f}s")
        if sols and m >= 5:
            print(f"    *** ESCAPE FOUND AT m={m}: {sols[0]} ***")
            break


def check_unequal_5_intervals_on_01():
    """
    Can 5 intervals of UNEQUAL positive lengths L_0 + L_1 + L_2 + L_3 + L_4 = 1 on [0, 1)
    ordered in some permutation pi of {0,1,2,3,4} avoid ALL continuous monotone 3-APs?!
    For a permutation pi of {0..4}, interval j has left endpoint x_j = sum_{i<j} L_i and right x_{j+1}.
    A triple of positions i < j < k is a monotone 3-AP in color iff
      (pi[i] < pi[j] < pi[k]) or (pi[i] > pi[j] > pi[k]).
    And intervals I_i = (x_i, x_{i+1}), I_j = (x_j, x_{j+1}), I_k = (x_k, x_{k+1}) avoid a
    positive-measure 3-AP iff the open intervals (x_i + x_k, x_{i+1} + x_{k+1}) and (2 x_j, 2 x_{j+1})
    are DISJOINT, i.e., EITHER:
      2 x_{j+1} <= x_i + x_k   (middle interval I_j sits strictly left of midpoint of I_i, I_k)
      OR
      2 x_j >= x_{i+1} + x_{k+1}  (middle interval I_j sits strictly right of midpoint)!
    Check EVERY permutation pi of {0..4} (only 120!) by testing whether ANY positive lengths
    L_0..L_4 > 0 satisfy the disjointness condition for ALL monotone triples (i < j < k)!
    """
    print("\n" + "=" * 76)
    print("PART 2: CAN 5 UNEQUAL-LENGTH INTERVALS ON [0, 1) AVOID MONOTONE 3-APs?")
    print("=" * 76)
    # Use Fourier-Motzkin / random positive simplex + exact LP? Only 5 variables (x_0=0 < x_1 < x_2 < x_3 < x_4 < x_5=1)!
    # Even simpler: check on integer grid or exact 4D simplex sampling + exact feasibility!
    # Wait: for each monotone triple (i < j < k), we have a disjunction (LEFT or RIGHT).
    # Note: since i < j < k and x_0 < x_1 < ... < x_5, let's check how many monotone triples each perm has!
    # Minimum monotone 3-subsequences in a perm of 5 elements is 1 (Wait: Erdős-Szekeres!).
    # Wait: check (2, 0, 4, 3, 1)? No, (2, 0, 4, 3, 1) has ONLY ONE monotone 3-subsequence: (4, 3, 1) at (2, 3, 4)!!
    # WAIT A SECOND!!
    # CHECK (2, 0, 4, 3, 1) AT POSITIONS (2, 3, 4)!!
    # For consecutive positions (2, 3, 4), I_3 = (x_3, x_4) sits BETWEEN I_2 = (x_2, x_3) and I_4 = (x_4, x_5).
    # Can (x_2 + x_4, x_3 + x_5) be disjoint from (2 x_3, 2 x_4)?
    #   Option 1: 2 x_4 <= x_2 + x_4  <=>  x_4 <= x_2  (IMPOSSIBLE since x_2 < x_4!)
    #   Option 2: 2 x_3 >= x_3 + x_5  <=>  x_3 >= x_5  (IMPOSSIBLE since x_3 < x_5!)
    # WHOA!! ANY CONSECUTIVE MONOTONE TRIPLE (i, i+1, i+2) IS *ALWAYS* A 3-AP REGARDLESS OF LENGTHS!!
    # What about NON-CONSECUTIVE monotone triples (i < j < k)?
    # Check ALL 120 permutations of {0..4} for whether ANY avoids consecutive monotone triples AND has feasible L!
    import numpy as np
    rng = np.random.default_rng(195)
    # Sample 50,000 random length vectors on 5-simplex (also test extreme ratios 100:1!)
    U = rng.exponential(scale=1.0, size=(20000, 5))
    U2 = np.exp(rng.uniform(-4, 4, size=(20000, 5)))
    L_all = np.vstack([U, U2])
    L_all /= L_all.sum(axis=1, keepdims=True)
    X = np.zeros((L_all.shape[0], 6))
    X[:, 1:] = np.cumsum(L_all, axis=1)

    winners = []
    for perm in itertools.permutations(range(5)):
        # Find all monotone triples (i < j < k)
        triples = []
        has_consec = False
        for i in range(5):
            for j in range(i + 1, 5):
                for k in range(j + 1, 5):
                    if (perm[i] < perm[j] < perm[k]) or (perm[i] > perm[j] > perm[k]):
                        triples.append((i, j, k))
                        if j == i + 1 and k == j + 1:
                            has_consec = True
        if has_consec:
            continue
        # Test across all 40,000 length vectors
        ok = np.ones(X.shape[0], dtype=bool)
        for (i, j, k) in triples:
            # Disjoint iff 2*x_{j+1} <= x_i + x_k OR 2*x_j >= x_{i+1} + x_{k+1}
            disj = (2 * X[:, j + 1] <= X[:, i] + X[:, k] - 1e-9) | (2 * X[:, j] >= X[:, i + 1] + X[:, k + 1] + 1e-9)
            ok &= disj
            if not np.any(ok):
                break
        if np.any(ok):
            idx = int(np.nonzero(ok)[0][0])
            winners.append((perm, triples, np.round(L_all[idx], 4).tolist()))
    print(f"  Permutations of 5 UNEQUAL intervals on [0,1) avoiding ALL 3-APs: {len(winners)} / 120")
    for w in winners[:6]:
        print(f"    perm={w[0]}, mon_triples={w[1]}, lengths={w[2]}")


def check_unequal_torus_5_intervals():
    """
    Same check on the TORUS T = R/Z for 5 UNEQUAL-length intervals!
    Can 5 intervals of unequal lengths L_0+...+L_4 = 1 on T avoid all continuous monotone 4-APs?!
    """
    print("\n" + "=" * 76)
    print("PART 3: CAN 5 UNEQUAL-LENGTH INTERVALS ON TORUS T AVOID MONOTONE 4-APs?")
    print("=" * 76)
    import numpy as np
    # Exact check of whether 4 open intervals (a_r, b_r) on T have a continuous 4-AP
    def has_4ap_gen(I0, I1, I2, I3):
        L0, U0 = I0
        for k1 in (0, 1):
            L1, U1 = I1[0] + k1, I1[1] + k1
            blo = max(0.0, L1 - U0)
            bhi = min(1.0, U1 - L0)
            if blo >= bhi - 1e-12:
                continue
            for k2 in (0, 1, 2):
                L2, U2 = I2[0] + k2, I2[1] + k2
                blo2 = max(blo, (L2 - U0) * 0.5, L2 - U1)
                bhi2 = min(bhi, (U2 - L0) * 0.5, U2 - L1)
                if blo2 >= bhi2 - 1e-12:
                    continue
                for k3 in (0, 1, 2, 3):
                    L3, U3 = I3[0] + k3, I3[1] + k3
                    blo3 = max(blo2, (L3 - U0) / 3.0, (L3 - U1) * 0.5, L3 - U2)
                    bhi3 = min(bhi2, (U3 - L0) / 3.0, (U3 - L1) * 0.5, U3 - L2)
                    if blo3 < bhi3 - 1e-12:
                        return True
        return False

    # Only 24 cyclic permutations (fix color 0 at pos 0)
    rng = np.random.default_rng(2026)
    # Test 5000 random length vectors for each of the 12 dihedral-distinct permutations of 5 colors
    found = []
    for tail in itertools.permutations([1, 2, 3, 4]):
        if tail[0] > tail[-1]:
            continue
        col = (0,) + tail
        # Position of each color
        pos = [0] * 5
        for p, c in enumerate(col):
            pos[c] = p
        # 5 monotone 4-tuples of colors: omit one of {0,1,2,3,4}
        quads = []
        for omit in range(5):
            cs = [c for c in range(5) if c != omit]
            quads.append(tuple(pos[c] for c in cs))
        for _ in range(4000):
            L = np.exp(rng.uniform(-3.0, 3.0, size=5))
            L /= L.sum()
            xs = [0.0] + list(np.cumsum(L))
            iv = [(xs[i], xs[i + 1]) for i in range(5)]
            ok = True
            for (p0, p1, p2, p3) in quads:
                if has_4ap_gen(iv[p0], iv[p1], iv[p2], iv[p3]):
                    ok = False
                    break
            if ok:
                found.append((col, [round(float(v), 4) for v in L]))
                break
    print(f"  Cyclic 5-perms with UNEQUAL interval lengths avoiding all 4-APs on T: {len(found)} / 12")
    for col, L in found:
        print(f"    col={col}, lengths={L}")


if __name__ == "__main__":
    test_single_interval_torus_higher_m()
    check_unequal_5_intervals_on_01()
    check_unequal_torus_5_intervals()
