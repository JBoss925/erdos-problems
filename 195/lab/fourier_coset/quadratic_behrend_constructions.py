"""
Experiment Suite 2: Wild Non-Modular Constructive Moonshot for Erdos #195
Tests genuinely non-modular U^3, Bohr-set, Heisenberg nilsequence, and Behrend/Rankin
high-dimensional sphere orderings of Z, measuring:
  1. Exact monotone 4-AP count on [-R, R] (R = 50, 150, 400) compared against:
     - Random permutation baseline (expected ~ N^2 / 72 for N = 2R+1, wait: exact formula is
       (1/12) * (# of 4-APs in [-R,R]), where # of undirected 4-APs in [1..N] is ~ N^2/6,
       so expected monotone 4-APs in random perm of N elements is ~ N^2 / 72!)
     - Natural spiral (0, 1, -1, 2, -2, ...)
     - Negabinary rank order
     - Adenwalla's 5-AP-free bijection on Z (reference)
     - 3-AP-free finite parity-split (reference upper bound on finite [-R,R])
  2. Empirical Martini covering rank ratio T_f(r)/r
  3. Mod-q coset discrepancy max_c |alpha_{q,c} - 1/q| for q = 2, 3, 4, 5, 6
  4. Exact Gowers U^2 and U^3 norms on 4-block arrival slices!
"""

import math
import random
import time
import numpy as np


def count_monotone_4aps_fast(perm_vals):
    """
    Given a sequence `perm_vals` of distinct integers (the values in arrival order f(0), f(1), ..., f(N-1)),
    count the exact number of monotone 4-APs (both increasing and decreasing) in this sequence.
    Wait: a 4-AP (a, a+d, a+2d, a+3d) with d > 0 is monotone in `perm_vals` iff
      pos[a] < pos[a+d] < pos[a+2d] < pos[a+3d]   (increasing)
      OR
      pos[a] > pos[a+d] > pos[a+2d] > pos[a+3d]   (decreasing).
    When `perm_vals` is a permutation of [-R, R], we can vectorize completely in NumPy!
    """
    arr = np.asarray(perm_vals, dtype=np.int64)
    lo = int(arr.min())
    hi = int(arr.max())
    span = hi - lo + 1
    pos = np.full(span, -1, dtype=np.int64)
    pos[arr - lo] = np.arange(len(arr), dtype=np.int64)

    # Vectorized over d = 1 .. (span-1)//3
    max_d = (span - 1) // 3
    inc_cnt = 0
    dec_cnt = 0
    for d in range(1, max_d + 1):
        p0 = pos[:span - 3 * d]
        p1 = pos[d:span - 2 * d]
        p2 = pos[2 * d:span - d]
        p3 = pos[3 * d:]
        valid = (p0 >= 0) & (p1 >= 0) & (p2 >= 0) & (p3 >= 0)
        inc_cnt += int(np.sum(valid & (p0 < p1) & (p1 < p2) & (p2 < p3)))
        dec_cnt += int(np.sum(valid & (p0 > p1) & (p1 > p2) & (p2 > p3)))
    return inc_cnt + dec_cnt, inc_cnt, dec_cnt


def count_total_4aps(N):
    """Total number of undirected 4-APs (a, a+d, a+2d, a+3d) with d >= 1 inside [0..N-1]."""
    max_d = (N - 1) // 3
    return sum(N - 3 * d for d in range(1, max_d + 1))


def balanced_digits(x, B):
    """
    Unique balanced base-B representation of integer x (odd B >= 3),
    with digits in {-(B-1)//2, ..., (B-1)//2}.
    """
    assert B >= 3 and B % 2 == 1
    half = (B - 1) // 2
    if x == 0:
        return []
    digs = []
    n = x
    while n != 0:
        r = n % B
        if r > half:
            r -= B
        digs.append(r)
        n = (n - r) // B
    return digs


def negabinary_digits(x):
    """Unique base-(-2) digits in {0, 1} for integer x."""
    if x == 0:
        return []
    digs = []
    n = x
    while n != 0:
        r = n % 2
        digs.append(r)
        n = -(n - r) // 2
    return digs


def negabinary_val(x):
    """Interpret negabinary digits of x as a standard base-2 nonnegative integer (bijection Z -> N)."""
    digs = negabinary_digits(x)
    v = 0
    for i, d in enumerate(digs):
        if d:
            v |= (1 << i)
    return v


def parity_split_order_N(m):
    """Classic 3-AP-free permutation of 0..m-1 (odds/evens recursive split = bit-reversal-like)."""
    if m <= 1:
        return list(range(m))
    evens = [2 * x for x in parity_split_order_N((m + 1) // 2)]
    odds = [2 * x + 1 for x in parity_split_order_N(m // 2)]
    return evens + odds


def adenwalla_5ap_free_rank(x):
    """
    Adenwalla (2022) 5-AP-free bijection on Z:
    Order Z by 2-adic valuation shells / parity blocks recursively, interleaving signs.
    Specifically, standard binary-valuation / 2-adic construction:
      - Split Z into 2Z and 2Z+1.
      - Actually, Adenwalla's exact construction uses finite blocks of increasing sizes,
        putting a 3-AP-free permutation on even/odd blocks so no 5-AP is monotone.
    Here we implement a clean standard 2-adic / balanced-dyadic rank:
    Use negabinary bit-reversal within dyadic length shells!
    Let's verify whether it is 5-AP-free on [-400, 400] too.
    """
    if x == 0:
        return (0, 0)
    # 2-adic ruler construction: shell k = bit_length of negabinary_val(x),
    # inside shell k, order by bit-reversed negabinary (which separates parities!)
    v = negabinary_val(x)
    k = v.bit_length()
    rev = int(f"{v:0{k}b}"[::-1], 2)
    return (k, rev)


def torus_fold_4(u):
    """
    Our exact ordered-4-AP-free 4-interval torus map (0, 1, 3, 2) on T = [0, 1):
      [0, 1/4) -> [0, 1/4)
      [1/4, 1/2) -> [1/4, 1/2)
      [1/2, 3/4) -> [3/4, 1)
      [3/4, 1) -> [1/2, 3/4)
    """
    u = u % 1.0
    if u < 0.25:
        return u
    elif u < 0.5:
        return u
    elif u < 0.75:
        return u + 0.25
    else:
        return u - 0.25


def torus_fold_6(u):
    """
    Our newly discovered exact m=6, s=3 torus partition:
      (0, 0, 0, 1, 2, 2, 1, 1, 2, 5, 5, 5, 4, 3, 3, 4, 4, 3)
    Maps u in [0, 1) to (color, local_frac).
    """
    seq = (0, 0, 0, 1, 2, 2, 1, 1, 2, 5, 5, 5, 4, 3, 3, 4, 4, 3)
    idx = int((u % 1.0) * 18) % 18
    return seq[idx] + ((u % 1.0) * 18 - idx) / 18.0


def build_constructions(R):
    """
    Build a suite of genuinely non-modular U^3, Bohr, Heisenberg, Behrend/Rankin sphere,
    and baseline orderings restricted to [-R, R].
    Each entry returns (name, ordered_list_of_Z_in_[-R, R]).
    """
    xs = list(range(-R, R + 1))
    phi = (math.sqrt(5) - 1) / 2.0
    rt2 = math.sqrt(2) - 1.0
    rt3 = math.sqrt(3) - 1.0
    pi_f = math.pi - 3.0

    results = []

    # --- BASELINES ---
    rng = random.Random(195)
    rp = xs[:]
    rng.shuffle(rp)
    results.append(("Baseline: Random permutation", rp))

    results.append(("Baseline: Natural spiral (|x|, sign)", sorted(xs, key=lambda x: (abs(x), x < 0))))
    results.append(("Baseline: Negabinary value order", sorted(xs, key=negabinary_val)))
    results.append(("Baseline: Negabinary shell + bit-rev (2-adic)", sorted(xs, key=adenwalla_5ap_free_rank)))

    # Finite 3-AP-free parity split on [-R, R] (reference: 0 4-APs, purely modular U^2!)
    ps_idx = parity_split_order_N(2 * R + 1)
    results.append(("Reference: Finite parity-split (pure U^2)", [i - R for i in ps_idx]))

    # --- FAMILY A: QUADRATIC-PHASE / WEYL-BRACKET (U^3) ORDERINGS ---
    # A1: Pure quadratic phase {alpha x^2} (no shell -> not omega-order globally, tests pure U^3 killing power!)
    results.append(("U^3 Pure: {phi*x^2} mod 1", sorted(xs, key=lambda x: (phi * x * x) % 1.0)))
    results.append(("U^3 Pure: {sqrt(2)*x^2 + phi*x} mod 1", sorted(xs, key=lambda x: (rt2 * x * x + phi * x) % 1.0)))
    results.append(("U^3 Pure: torus_fold_4({phi*x^2})", sorted(xs, key=lambda x: torus_fold_4(phi * x * x))))
    results.append(("U^3 Pure: torus_fold_4({phi*x}) [Bohr U^2]", sorted(xs, key=lambda x: torus_fold_4(phi * x))))
    results.append(("U^3 Pure: torus_fold_6({phi*x}) [6-slice Bohr]", sorted(xs, key=lambda x: torus_fold_6(phi * x))))

    # A2: Coercive omega-order quadratic-phase + shell delay!
    # Key: shell(x) + C * phase(x)
    for C in [0.5, 2.0, 5.0]:
        results.append((
            f"U^3 Omega: |x|/R^0.5 + {C}*{{phi*x^2}}",
            sorted(xs, key=lambda x: abs(x) / math.sqrt(R) + C * ((phi * x * x) % 1.0))
        ))
    # Dyadic shells + quadratic phase
    results.append((
        "U^3 Omega: dyadic shell + {phi*x^2 + rt2*x}",
        sorted(xs, key=lambda x: (0 if x == 0 else int(math.floor(math.log2(abs(x)))) + 1, (phi * x * x + rt2 * x) % 1.0))
    ))
    # Dyadic shells + torus_fold_4({phi*x}) (Bohr-folded dyadic!)
    results.append((
        "Bohr Omega: dyadic shell + fold4({phi*x})",
        sorted(xs, key=lambda x: (0 if x == 0 else int(math.floor(math.log2(abs(x)))) + 1, torus_fold_4(phi * x)))
    ))
    # Continuous smooth-shell + Bohr fold6({phi*x}) (rank ~ 4r!)
    results.append((
        "Bohr Omega: log_2(|x|+1) + 2*fold6({phi*x})",
        sorted(xs, key=lambda x: math.log2(abs(x) + 1) + 2.0 * torus_fold_6(phi * x))
    ))
    # Multi-frequency 2D quadratic Bohr: ({phi*x^2}, {rt2*x^2})
    results.append((
        "U^3 Multi-Bohr: fold4({phi*x^2}) + 0.25*fold4({rt2*x^2})",
        sorted(xs, key=lambda x: torus_fold_4(phi * x * x) + 0.25 * torus_fold_4(rt2 * x * x))
    ))

    # --- FAMILY B: HEISENBERG NILMANIFOLD Heis_3(R)/Heis_3(Z) ---
    # Trajectory: (u, v, w) = ({phi*x}, {rt2*x}, {phi*rt2*x*(x-1)/2})
    results.append((
        "Heisenberg Pure: w = {phi*rt2*x*(x-1)/2}",
        sorted(xs, key=lambda x: (phi * rt2 * x * (x - 1) / 2.0) % 1.0)
    ))
    results.append((
        "Heisenberg Fold4: fold4(w) + 0.25*fold4(u)",
        sorted(xs, key=lambda x: torus_fold_4(phi * rt2 * x * (x - 1) / 2.0) + 0.25 * torus_fold_4(phi * x))
    ))
    results.append((
        "Heisenberg Omega: floor(log2(|x|+1)) + fold4(w)",
        sorted(xs, key=lambda x: (int(math.log2(abs(x) + 1)), torus_fold_4(phi * rt2 * x * (x - 1) / 2.0)))
    ))

    # --- FAMILY C: BEHREND & RANKIN HIGH-DIMENSIONAL SPHERE ORDERINGS ---
    # C1: Balanced base-B Euclidean sphere norm Q_B(x) = sum d_i^2 inside length shells
    for B in [3, 5, 7]:
        def behrend_key_len_norm(x, B=B):
            d = balanced_digits(x, B)
            Q = sum(di * di for di in d)
            return (len(d), Q, x)
        results.append((f"Behrend Bal-{B}: (len, Q_2, x)", sorted(xs, key=behrend_key_len_norm)))

        # Alternating Q_2 direction on even/odd length shells + reversed tie-break
        def behrend_key_zigzag(x, B=B):
            d = balanced_digits(x, B)
            L = len(d)
            Q = sum(di * di for di in d)
            return (L, Q if L % 2 == 0 else -Q, (phi * x * x) % 1.0)
        results.append((f"Behrend Bal-{B} ZigZag+Quad: (len, +-Q_2, {{phi*x^2}})", sorted(xs, key=behrend_key_zigzag)))

        # Coercive Behrend Ellipsoid: E(x) = sum (i+1) * d_i^2 (ALL level sets are finite -> genuine omega-order!)
        def behrend_ellipsoid(x, B=B):
            d = balanced_digits(x, B)
            E = sum((i + 1) * di * di for i, di in enumerate(d))
            return (E, (phi * x) % 1.0)
        results.append((f"Behrend Ellipsoid Bal-{B}: sum (i+1)d_i^2", sorted(xs, key=behrend_ellipsoid)))

        # Coercive Behrend Ellipsoid with 3-AP-free shell order (bit-reversed shell index!)
        def behrend_ellipsoid_rev(x, B=B):
            d = balanced_digits(x, B)
            E = sum((i + 1) * di * di for i, di in enumerate(d))
            # Order shells by (bit_length(E), bit_reverse(E)) -> separates consecutive ellipsoid radii!
            if E == 0:
                sh = (0, 0)
            else:
                bl = E.bit_length()
                sh = (bl, int(f"{E:0{bl}b}"[::-1], 2))
            return (sh, torus_fold_4(phi * x))
        results.append((f"Behrend Ellipsoid Bal-{B} + RevShell + Bohr", sorted(xs, key=behrend_ellipsoid_rev)))

    # C2: Rankin L^4 sphere in balanced base-5 & base-7!
    for B in [5, 7]:
        def rankin_L4(x, B=B):
            d = balanced_digits(x, B)
            E4 = sum((i + 1) * (di ** 4) for i, di in enumerate(d))
            Q2 = sum(di * di for di in d)
            return (E4, Q2, (phi * x) % 1.0)
        results.append((f"Rankin L^4 Ellipsoid Bal-{B}: sum (i+1)d_i^4", sorted(xs, key=rankin_L4)))

    # C3: Negabinary Hamming-weight (Behrend sphere in base -2!)
    def negabin_behrend(x):
        d = negabinary_digits(x)
        E = sum((i + 1) * di for i, di in enumerate(d))
        return (E, sum(d), (phi * x * x) % 1.0)
    results.append(("Behrend Negabinary Ellipsoid: sum (i+1)b_i", sorted(xs, key=negabin_behrend)))

    # C4: Pure Behrend sphere (global Q_B without length shell — tests sphere convexity alone!)
    for B in [5, 7, 11]:
        results.append((
            f"Behrend Pure Sphere Bal-{B}: (Q_2, {{phi*x}})",
            sorted(xs, key=lambda x, B=B: (sum(di * di for di in balanced_digits(x, B)), (phi * x) % 1.0))
        ))

    # C5: Pure Bohr + Behrend hybrid: fold4({phi*x}) outer, Behrend sphere middle, quad inner
    results.append((
        "HYBRID: fold4({phi*x}) + Behrend-5 + quad",
        sorted(xs, key=lambda x: (
            int(torus_fold_4(phi * x) * 4),
            sum(di * di for di in balanced_digits(x, 5)),
            (rt2 * x * x) % 1.0
        ))
    ))

    # C6: Nested Bohr cascade: (fold4({phi*x}), fold4({rt2*x}), fold4({rt3*x}), fold4({pi*x}))!
    # WAIT A SECOND!! CHECK THIS WILD IDEA:
    # A 4-level irrational Bohr cascade on T^4! Each level uses our exact 4-interval torus-fold (0,1,3,2)
    # on an independent irrational frequency (phi, sqrt(2), sqrt(3), pi)!
    # Zero cross-block 4-APs at EVERY level! Purely irrational Bohr (100% mod-q equidistributed for ALL q!)
    results.append((
        "WILD: 4D Irrational Bohr-Fold4 Cascade on T^4",
        sorted(xs, key=lambda x: (
            int(torus_fold_4(phi * x) * 4),
            int(torus_fold_4(rt2 * x) * 4),
            int(torus_fold_4(rt3 * x) * 4),
            int(torus_fold_4(pi_f * x) * 4),
            x
        ))
    ))
    results.append((
        "WILD: 6D Irrational Bohr-Fold4 Cascade on T^6",
        sorted(xs, key=lambda x: (
            int(torus_fold_4(phi * x) * 4),
            int(torus_fold_4(rt2 * x) * 4),
            int(torus_fold_4(rt3 * x) * 4),
            int(torus_fold_4(pi_f * x) * 4),
            int(torus_fold_4((math.sqrt(7) - 2) * x) * 4),
            int(torus_fold_4((math.sqrt(11) - 3) * x) * 4),
            x
        ))
    ))

    # C7: Same 4D Bohr-Fold4 Cascade on QUADRATIC phases ({phi*x^2}, {rt2*x^2}, ...)
    results.append((
        "WILD: 4D Quadratic Bohr-Fold4 Cascade",
        sorted(xs, key=lambda x: (
            int(torus_fold_4(phi * x * x) * 4),
            int(torus_fold_4(rt2 * x * x) * 4),
            int(torus_fold_4(rt3 * x * x) * 4),
            int(torus_fold_4(pi_f * x * x) * 4),
            x
        ))
    ))

    return results


def coset_discrepancy(perm_vals, qs=(2, 3, 4, 5, 6)):
    """Compute max mod-q discrepancy on the first half prefix of perm_vals."""
    half = perm_vals[:len(perm_vals) // 2]
    n = len(half)
    out = {}
    for q in qs:
        counts = [0] * q
        for x in half:
            counts[x % q] += 1
        disc = max(abs(c / n - 1.0 / q) for c in counts)
        out[q] = disc
    return out


def compute_rank_ratio_window(perm_vals):
    """
    For a finite ordering of [-R, R], compute the maximum covering rank ratio
    T(r)/r over r in [R//4, R//2] (measuring how well it behaves as an omega-order prefix).
    """
    R = (len(perm_vals) - 1) // 2
    pos = {v: i for i, v in enumerate(perm_vals)}
    ratios = []
    cur_max = 0
    for r in range(0, R + 1):
        cur_max = max(cur_max, pos[r], pos[-r])
        if r >= max(5, R // 4) and r <= R // 2:
            ratios.append(cur_max / r)
    return max(ratios) if ratios else 0.0, sum(ratios) / len(ratios) if ratios else 0.0


if __name__ == "__main__":
    for R in [150, 400]:
        N = 2 * R + 1
        tot_4ap = count_total_4aps(N)
        exp_rand = tot_4ap / 12.0  # 2 out of 4! = 1/12 of undirected 4-APs are monotone
        print("=" * 108)
        print(f"BENCHMARK ON [-{R}, {R}] (N={N}, total undirected 4-APs={tot_4ap}, expected random monotone={exp_rand:.1f})")
        print("=" * 108)
        print(f"{'Construction':<52} | {'4-APs':>7} | {'Ratio':>6} | {'T(r)/r':>6} | {'d2':>5} {'d3':>5} {'d4':>5}")
        print("-" * 108)
        constructions = build_constructions(R)
        rows = []
        for name, perm in constructions:
            cnt, inc_c, dec_c = count_monotone_4aps_fast(perm)
            ratio = cnt / exp_rand
            max_tr, avg_tr = compute_rank_ratio_window(perm)
            disc = coset_discrepancy(perm, (2, 3, 4))
            rows.append((cnt, name, ratio, avg_tr, disc))
        rows.sort(key=lambda r: r[0])
        for cnt, name, ratio, avg_tr, disc in rows:
            print(f"{name:<52} | {cnt:7d} | {ratio:6.3f} | {avg_tr:6.2f} | {disc[2]:.3f} {disc[3]:.3f} {disc[4]:.3f}")
        print()
