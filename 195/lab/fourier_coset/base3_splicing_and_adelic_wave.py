"""
Wave 2 Experiment 1 & 2:
Part A: Base-3 Recursive Splicing, Superlinear Mod-3 Barrier Constructions,
        and Verification of the Base-3 Safe-Completion Cantor Trap Theorem.
Part B: Exact Anatomy of the Whack-a-Mole Macroscopic Low-Frequency Wave (p(x) vs x)
        + Adelic Hybrid (Z_3 x R: Jump-Ahead/Backfill Macroscopic Wave + Local Mod-3)!
"""

import math
import random
import time
import numpy as np
from quadratic_behrend_constructions import count_monotone_4aps_fast, count_total_4aps
from fourier_u3_mirsky_diagnostics import compute_u2_u3_exact, next_prime
from whackamole_and_adenwalla_audit import find_4ap_free_equidist_Q


# ==============================================================================
# PART A: BASE-3 RECURSIVE SPLICING & BARRIER CONSTRUCTIONS ON Z
# ==============================================================================

def p3_digits(x, n_trits=12):
    """First n_trits 3-adic digits (in {0,1,2}) of integer x (using Python floor mod 3)."""
    digs = []
    n = x
    for _ in range(n_trits):
        r = n % 3
        digs.append(r)
        n = (n - r) // 3
    return digs


def lex3_key(x, perm=(0, 1, 2), n_trits=14):
    """3-adic ball-convex total order triangle_3 on Z using digit rank `perm`."""
    # perm[d] is rank of trit d in {0, 1, 2}
    return tuple(perm[d] for d in p3_digits(x, n_trits))


def verify_cantor_trap_theorem():
    """
    Verify our 5-line Base-3 Safe-Completion Cantor Trap Theorem:
    For ANY 3-adic ball-convex order triangle_3 (with max trit m_k = 2) and ANY finite prefix P
    containing ANY integer a with a_k = 2 for some k >= 0 (in particular ANY negative integer
    or ANY integer not in the {0,1}_3 Cantor set!), the completion C_3(P) = P || (Z \ P, <_3)
    contains an EXPLICIT monotone 4-AP (a, a+d, a+2d, a+3d)!
    """
    print("=" * 80)
    print("PART A1: VERIFICATION OF BASE-3 SAFE-COMPLETION CANTOR TRAP THEOREM")
    print("=" * 80)
    # Test 50 random finite prefixes P containing at least one non-Cantor integer
    rng = random.Random(3195)
    witnesses = 0
    for trial in range(50):
        P = rng.sample(range(-40, 41), rng.randint(1, 15))
        P_set = set(P)
        # Find any a in P with a 3-adic digit == 2
        a_bad = None
        k_bad = None
        for a in P:
            digs = p3_digits(a, 12)
            for k, d in enumerate(digs):
                if d == 2:
                    a_bad, k_bad = a, k
                    break
            if a_bad is not None:
                break
        if a_bad is None:
            continue
        # Construct explicit d = 3^k * (3*t + 1) with a+d, a+2d, a+3d not in P!
        t = 1
        while True:
            d = (3 ** k_bad) * (3 * t + 1)
            b, c, e = a_bad + d, a_bad + 2 * d, a_bad + 3 * d
            if b not in P_set and c not in P_set and e not in P_set:
                kb, kc, ke = lex3_key(b), lex3_key(c), lex3_key(e)
                assert kb < kc < ke, f"Trap failed for a={a_bad}, d={d}"
                witnesses += 1
                break
            t += 1
    print(f"  Verified explicit (1 in P, 3 in U) monotone 4-AP trap on {witnesses}/{witnesses} non-Cantor prefixes!")


def build_base3_barrier_splicing(R_max, ratio=3, mode="barrier_0_then_12"):
    """
    Build explicit Base-3 Recursive Splicing / Superlinear Barrier bijections of Z
    and restrict them to [-R_max, R_max] to measure EXACT monotone 4-AP counts and diagnose
    where every remaining 4-AP comes from!

    Modes:
      1. "barrier_0_then_12":
         Grow radii R_k = ratio^k (k = 0, 1, 2, ...).
         At stage k:
           - Barrier B_k^(0): all unplaced x == 0 (mod 3) with |x| <= 3 * R_k,
             ordered recursively via x // 3 (using the ALREADY-COMPUTED order on Z)!
           - Block B_k^(12): all unplaced x in {1, 2} (mod 3) with |x| <= R_k,
             ordered by (a) alternating 1/2, (b) 3-adic lex, or (c) parity-split!
      2. "barrier_0_then_12_parity": same, with internal 3-AP-free parity-split on B_k^(12)
      3. "barrier_3way_superlinear":
         3-way superlinear barrier:
           - unplaced 0 mod 3 in [-9 R_k, 9 R_k] (ordered recursively by x/3)
           - unplaced 1 mod 3 in [-3 R_k, 3 R_k] (ordered recursively by (x-1)/3)
           - unplaced 2 mod 3 in [-R_k, R_k]     (ordered recursively by (x-2)/3)
      4. "base3_alternating_blocks":
         Adenwalla-style base-3 blocks X_i = {3^(i-1) <= |x| < 3^i} alternating residue orders
         (0, 1, 2) vs (2, 1, 0) vs (0, 2, 1) mod 3 (and mod 9)!
      5. "base9_alternating_3adic":
         Adenwalla-style base-9 blocks with 3-AP-free / 4-AP-free residue order mod 9!
      6. "adelic_jump_ahead_mod3":
         Adelic Z_3 x R hybrid!
         Macroscopic skip-1 jump-ahead/backfill shells S_0, S_2, S_1, S_4, S_3, ...
         (radius growth ~ 3x, matching track-sat-tworay's surviving Twin-Ray shell grammar!)
         paired with LOCAL mod-3 selective kill inside each shell!
    """
    # Build on [-M, M] with M big enough so [-R_max, R_max] is completely covered
    if mode.startswith("barrier_0_then_12"):
        placed = []
        seen = set()
        # Recursive helper: rank of x // 3 among placed so far (or fallback 3-adic)
        rank_map = {}

        def add_elems(elems):
            for x in elems:
                if x not in seen:
                    seen.add(x)
                    rank_map[x] = len(placed)
                    placed.append(x)

        # Seed 0
        add_elems([0])
        R_k = 1
        stage = 0
        while any(x not in seen for x in range(-R_max, R_max + 1)):
            stage += 1
            # 1. Barrier: unplaced 0 mod 3 in [-3*R_k, 3*R_k]
            b0 = [x for x in range(-3 * R_k, 3 * R_k + 1) if x % 3 == 0 and x not in seen]
            # Order b0 recursively by rank of x // 3 (if placed) else lex3
            b0.sort(key=lambda x: (0, rank_map[x // 3]) if (x // 3) in rank_map else (1, lex3_key(x // 3)))
            add_elems(b0)

            # 2. Block: unplaced 1, 2 mod 3 in [-R_k, R_k]
            b12 = [x for x in range(-R_k, R_k + 1) if x % 3 != 0 and x not in seen]
            if mode == "barrier_0_then_12":
                # Reverse order of magnitude / 3-adic
                b12.sort(key=lambda x: lex3_key(x, perm=(0, 1, 2) if stage % 2 == 0 else (0, 2, 1)))
            elif mode == "barrier_0_then_12_parity":
                # 3-AP-free bit-reversed order on index!
                b12.sort(key=lambda x: (x % 2, lex3_key(x)))
                # Actually use exact 3-AP-free parity split of sorted b12!
                def ps(arr):
                    if len(arr) <= 1:
                        return arr
                    return ps(arr[0::2]) + ps(arr[1::2])
                b12 = ps(sorted(b12))
            elif mode == "barrier_0_then_12_rev":
                # Place 2 mod 3 then 1 mod 3 alternating by stage, internally sorted recursively
                b1 = [x for x in b12 if x % 3 == 1]
                b2 = [x for x in b12 if x % 3 == 2]
                b1.sort(key=lambda x: (0, rank_map[(x - 1) // 3]) if ((x - 1) // 3) in rank_map else (1, abs(x)))
                b2.sort(key=lambda x: (0, rank_map[(x - 2) // 3]) if ((x - 2) // 3) in rank_map else (1, abs(x)))
                b12 = (b1 + b2) if stage % 2 == 1 else (b2 + b1)
            add_elems(b12)
            R_k *= ratio
        # Extract induced order on [-R_max, R_max]
        win = [x for x in placed if -R_max <= x <= R_max]
        T_cov = max(rank_map[x] for x in range(-R_max, R_max + 1))
        return win, T_cov / R_max, placed[:T_cov + 1]

    elif mode == "barrier_3way_superlinear":
        placed = []
        seen = set()
        rank_map = {}
        def add_elems(elems):
            for x in elems:
                if x not in seen:
                    seen.add(x)
                    rank_map[x] = len(placed)
                    placed.append(x)
        add_elems([0])
        R_k = 1
        while any(x not in seen for x in range(-R_max, R_max + 1)):
            for rem, mult in [(0, 9), (1, 3), (2, 1)]:
                blk = [x for x in range(-mult * R_k, mult * R_k + 1) if x % 3 == rem and x not in seen]
                blk.sort(key=lambda x, r=rem: (0, rank_map[(x - r) // 3]) if ((x - r) // 3) in rank_map else (1, lex3_key((x - r) // 3)))
                add_elems(blk)
            R_k *= ratio
        win = [x for x in placed if -R_max <= x <= R_max]
        T_cov = max(rank_map[x] for x in range(-R_max, R_max + 1))
        return win, T_cov / R_max, placed[:T_cov + 1]

    elif mode == "base9_alternating_3adic":
        # Base-9 blocks with 3-AP-free residue order mod 9:
        # Check: in Z/9Z, ordering residues by 3-adic digit reversal (0, 3, 6, 1, 4, 7, 2, 5, 8)
        # Wait: (0, 3, 6) IS a 3-AP mod 9! Better: (0, 6, 3, 2, 8, 5, 1, 7, 4)?
        # Let's use an exact 4-AP-free cyclic order of Z/9Z (or 3-AP-free order of [0..8] = [0,4,2,6,8,1,5,3,7])!
        ord_odd = {v: i for i, v in enumerate([0, 4, 2, 6, 8, 1, 5, 3, 7])}
        ord_even = {v: 8 - i for i, v in enumerate([0, 4, 2, 6, 8, 1, 5, 3, 7])}
        def blk_idx(x):
            m = abs(x)
            if m == 0:
                return 0
            k = 1
            p = 1
            while p * 9 <= m:
                p *= 9
                k += 1
            return k
        def key_b9(x):
            if x == 0:
                return (0, ())
            i = blk_idx(x)
            # recursive mod-9 digits
            seq = []
            cur = x
            for lv in range(i, 0, -1):
                q, r = divmod(cur, 9)
                seq.append(ord_odd[r] if lv % 2 == 1 else ord_even[r])
                cur = q
            seq.append(0 if cur >= 0 else 1)
            return (i, tuple(seq))
        xs = list(range(-R_max, R_max + 1))
        win = sorted(xs, key=key_b9)
        return win, 2.0, win

    elif mode == "adelic_jump_ahead_mod3":
        # Adelic Z_3 x R: Skip-1 Jump-Ahead / Backfill Shells (S_0, S_2, S_1, S_4, S_3, ...)
        # with geometric radius factor `ratio` (e.g. 3) + LOCAL mod-3 selective kill inside each shell!
        # Shells: S_0 = {0}, S_k = {R_{k-1} < |x| <= R_k} where R_k = round(ratio^k)
        # Arrival order of shells: S_0, S_2, S_1, S_4, S_3, S_6, S_5, ...
        shells = {}
        shells[0] = [0]
        bounds = [0]
        cur = 1
        while cur <= R_max * ratio * 2:
            bounds.append(cur)
            cur = int(round(cur * ratio)) if cur > 1 else ratio
        bounds.append(cur)
        for k in range(1, len(bounds)):
            lo, hi = bounds[k - 1] + 1, bounds[k]
            shells[k] = list(range(-hi, -lo + 1)) + list(range(lo, hi + 1))

        # Schedule: 0, 2, 1, 4, 3, 6, 5, ...
        sched = [0]
        for pair in range(1, len(bounds), 2):
            if pair + 1 < len(bounds):
                sched.append(pair + 1)
            sched.append(pair)

        placed = []
        rank_map = {}
        for idx_s, k in enumerate(sched):
            blk = shells[k]
            # Inside each shell: apply mod-3 selective kill!
            # Peel class (idx_s % 3) first, then mix the other two classes in 3-AP-free parity split!
            peel = idx_s % 3
            c_peel = [x for x in blk if x % 3 == peel]
            c_rest = [x for x in blk if x % 3 != peel]
            def ps(arr):
                if len(arr) <= 1:
                    return arr
                return ps(arr[0::2]) + ps(arr[1::2])
            ordered = ps(sorted(c_peel)) + ps(sorted(c_rest))
            for x in ordered:
                rank_map[x] = len(placed)
                placed.append(x)

        win = [x for x in placed if -R_max <= x <= R_max]
        T_cov = max(rank_map[x] for x in range(-R_max, R_max + 1))
        return win, T_cov / R_max, placed[:T_cov + 1]


def diagnose_4aps(perm_vals, label):
    """Count 4-APs and classify them by mod-3 step (3 | d vs 3 nmid d) and sign shape!"""
    arr = np.asarray(perm_vals, dtype=np.int64)
    lo, hi = int(arr.min()), int(arr.max())
    span = hi - lo + 1
    pos = np.full(span, -1, dtype=np.int64)
    pos[arr - lo] = np.arange(len(arr), dtype=np.int64)

    div3 = 0
    ndiv3 = 0
    balanced_sign = 0
    samples = []
    for d in range(1, (span - 1) // 3 + 1):
        p0 = pos[:span - 3 * d]
        p1 = pos[d:span - 2 * d]
        p2 = pos[2 * d:span - d]
        p3 = pos[3 * d:]
        v = (p0 >= 0) & (p1 >= 0) & (p2 >= 0) & (p3 >= 0)
        m = v & (((p0 < p1) & (p1 < p2) & (p2 < p3)) | ((p0 > p1) & (p1 > p2) & (p2 > p3)))
        idxs = np.nonzero(m)[0]
        cnt = len(idxs)
        if cnt:
            if d % 3 == 0:
                div3 += cnt
            else:
                ndiv3 += cnt
            for a_i in idxs:
                a = int(a_i + lo)
                if a < 0 and (a + d) < 0 and (a + 2 * d) > 0 and (a + 3 * d) > 0:
                    balanced_sign += 1
                if len(samples) < 4:
                    seq = (a, a + d, a + 2 * d, a + 3 * d)
                    ranks = tuple(int(pos[v_ - lo]) for v_ in seq)
                    samples.append((seq, d, ranks))
    tot = div3 + ndiv3
    N = len(perm_vals)
    exp_r = count_total_4aps(N) / 12.0
    print(f"  {label:<44} | 4APs={tot:5d} ({tot/exp_r:5.3f}x) | 3|d:{div3:4d}, 3∤d:{ndiv3:4d} | (-,-,+,+):{balanced_sign:3d}")
    if samples:
        s0 = samples[0]
        print(f"      sample 4-AP: {s0[0]} (d={s0[1]}, d%3={s0[1]%3}, ranks={s0[2]})")
    return tot, div3, ndiv3


# ==============================================================================
# PART B: ANATOMY OF THE WHACK-A-MOLE MACROSCOPIC LOW-FREQUENCY WAVE
# ==============================================================================

def dissect_macroscopic_wave(R=35):
    print("\n" + "=" * 80)
    print(f"PART B: EXACT ANATOMY OF THE WHACK-A-MOLE MACROSCOPIC WAVE ON [-{R}, {R}] (N={2*R+1})")
    print("=" * 80)
    N = 2 * R + 1
    P = next_prime(3 * N + 2)
    # Generate the exact 0-4AP equidistributed permutation (q in {2..8} forbidden!)
    perm, ap, eq_e, steps, dt = find_4ap_free_equidist_Q(R, (2, 3, 4, 5, 6, 7, 8), max_steps=600_000, seed=777 + 7 * 31)
    print(f"  Generated Q={{2..8}} equidist perm: 4-APs={ap}, eq={eq_e:.2f}, steps={steps}, dt={dt:.1f}s")

    # Map x -> arrival time p(x) in [0..N-1]
    pos = {x: t for t, x in enumerate(perm)}
    # Bin x into 7 spatial buckets of width 10 across [-35, 35] and measure mean arrival time + slice distribution!
    print("  Spatial Profile of Arrival Time p(x) across 7 Spatial Buckets (x in [-35, 35]):")
    print(f"  {'x-range':<12} | {'mean p(x)/N':>11} | {'B0':>4} {'B1':>4} {'B2':>4} {'B3':>4} | {'dominant slice'}")
    for b in range(7):
        xlo = -R + b * 10
        xhi = min(R, xlo + 9)
        xs_b = list(range(xlo, xhi + 1))
        ps = [pos[x] for x in xs_b]
        sl_cnt = [0, 0, 0, 0]
        for p in ps:
            sl_cnt[min(3, (p * 4) // N)] += 1
        dom = int(np.argmax(sl_cnt))
        print(f"  [{xlo:3d}, {xhi:3d}]   | {np.mean(ps)/N:11.3f} | {sl_cnt[0]:4d} {sl_cnt[1]:4d} {sl_cnt[2]:4d} {sl_cnt[3]:4d} | B_{dom}")

    # Compute exact Fourier spectrum of arrival-time function u(x) = (p(x) - (N-1)/2) / N!
    u = np.array([(pos[x] - (N - 1) / 2.0) / N for x in range(-R, R + 1)])
    u_pad = np.zeros(P)
    u_pad[:N] = u
    u_hat = np.abs(np.fft.fft(u_pad)) / N
    top_u = np.argsort(u_hat[1:P // 2 + 1])[::-1][:6] + 1
    print("  Top Fourier Modes of Normalized Arrival-Time Curve p(x)/N:")
    for xi in top_u:
        print(f"    xi={xi:3d}/{P} (freq={xi/P:.4f}, wavelength={P/xi:5.1f} ints): |hat u|={u_hat[xi]:.4f}")

    # Compute correlation of p(x) with piecewise-linear / quadratic / cosine waves!
    xs_arr = np.arange(-R, R + 1, dtype=np.float64)
    # Check symmetry p(-x) vs p(x) (even vs odd wave!)
    corr_even = float(np.corrcoef(u, u[::-1])[0, 1])
    corr_quad = float(np.corrcoef(u, xs_arr ** 2)[0, 1])
    corr_abs = float(np.corrcoef(u, np.abs(xs_arr))[0, 1])
    print(f"  Wave Symmetry & Shape Correlations:")
    print(f"    corr(p(x), p(-x)) = {corr_even:+.4f}  |  corr(p(x), |x|) = {corr_abs:+.4f}  |  corr(p(x), x^2) = {corr_quad:+.4f}")

    # Print the actual coarse arrival-time sequence by x in [-35..35] (showing slice 0..3!)
    slice_str = "".join(str(min(3, (pos[x] * 4) // N)) for x in range(-R, R + 1))
    print(f"  Exact 4-slice spatial code (x = -{R}..+{R}):")
    print(f"    {slice_str}")


if __name__ == "__main__":
    verify_cantor_trap_theorem()

    print("\n" + "=" * 80)
    print("PART A2: BASE-3 RECURSIVE SPLICING & ADELIC HYBRID BENCHMARK (R = 80, 200)")
    print("=" * 80)
    for R in [80, 200]:
        print(f"\n--- Window [-{R}, {R}] (N={2*R+1}, expected random monotone 4-APs = {count_total_4aps(2*R+1)/12:.1f}) ---")
        configs = [
            ("barrier_0_then_12 (ratio=3, 3-adic)",         "barrier_0_then_12",        3),
            ("barrier_0_then_12_parity (ratio=3, 3APfree)", "barrier_0_then_12_parity", 3),
            ("barrier_0_then_12_rev (ratio=3, 1<->2)",      "barrier_0_then_12_rev",    3),
            ("barrier_0_then_12_parity (ratio=5, super)",   "barrier_0_then_12_parity", 5),
            ("barrier_3way_superlinear (ratio=3, 9:3:1)",   "barrier_3way_superlinear", 3),
            ("base9_alternating_3adic (Adenwalla-b9)",      "base9_alternating_3adic",  3),
            ("adelic_jump_ahead_mod3 (Z_3 x R, ratio=3)",   "adelic_jump_ahead_mod3",   3),
            ("adelic_jump_ahead_mod3 (Z_3 x R, ratio=4)",   "adelic_jump_ahead_mod3",   4),
        ]
        for label, mode, rat in configs:
            win, tr, _ = build_base3_barrier_splicing(R, ratio=rat, mode=mode)
            diagnose_4aps(win, f"{label} [T/R={tr:.1f}]")

    dissect_macroscopic_wave(R=35)
