"""
Experiment Suite 4:
1. Exact Empirical Audit of Ho (2026) 4-AP-free bijection on N_0 and Adenwalla (2022)
   5-AP-free bijection on Z:
   - Verify exact 4-AP-freeness of Ho on N_0 and 5-AP-freeness of Adenwalla on Z
   - Measure T(r)/r, exact mod-q coset biases alpha_{q,c} and Fourier rational peaks |hat alpha(a/q)|
     (testing our new sharp Fourier-Coset Contraction bound 1 - q*mu_min >= |hat alpha(a/q)|!)
   - Compute exact U^2 and U^3 norms on arrival slices and Mirsky (h_f, d_f) frontier (N vs Z!)
2. Mod-3 Spontaneous Selection & Multi-Modulus Equidistribution Stress Test:
   - Run 20 independent unconstrained SA trials at R = 20, 30, 40 to measure HOW OFTEN
     unconstrained SA spontaneously collapses onto mod-3 vs mod-2 vs non-modular!
   - Measure the exact empirical minimum rank ratio T(r)/r on [-R, R] WITH vs WITHOUT
     simultaneous mod-{2,3,4,5,6} equidistribution!
"""

import math
import random
import time
import numpy as np
from fourier_u3_mirsky_diagnostics import (
    compute_u2_u3_exact,
    compute_mirsky_poset,
    next_prime,
    find_exact_4ap_free_perm,
)


# ==============================================================================
# 1. HO (2026) EXACT 4-AP-FREE BIJECTION ON N_0
# ==============================================================================

def rev_colex_key(n):
    """
    Reverse-colex 2-adic order triangle_2 on N_0 from ho-2026-four-ap-free-nat.md:
    m <_2 n iff at smallest bit k where m_k != n_k, m_k = 1 and n_k = 0.
    Wait: reverse of triangle_2 puts 0 FIRST (since 0 is the greatest element of triangle_2)!
    Let's verify on {0..7}:
      triangle_2 order: 7 < 3 < 5 < 1 < 6 < 2 < 4 < 0
      reverse triangle_2 order: 0, 4, 2, 6, 1, 5, 3, 7!
    To sort in reverse triangle_2 order: at smallest bit k where m_k != n_k, m_k = 0 < 1 = n_k!
    That's literally standard bit-reversed lexicographic order (LSB first, 0 < 1)!
    """
    # Compare LSB first: 0 < 1. Represent as tuple of bits up to max_bits, or custom comparator.
    pass


def sort_rev_triangle2(S):
    """Sort finite subset S of N_0 in reverse triangle_2 order (0 first: 0, 4, 2, 6, 1, 5, 3, 7)."""
    if not S:
        return []
    m = max(S)
    bits = max(1, m.bit_length())
    # Key: LSB-first bit tuple (0 < 1)
    return sorted(S, key=lambda x: tuple((x >> k) & 1 for k in range(bits)))


def ho_extend(P, T):
    """
    Exact recursive algorithm Extend(P, T) from Ho (Sep 2026, arXiv:2609.12780).
    Returns safe finite word Q starting with P and containing all elements of T.
    """
    P_set = set(P)
    T_rem = [x for x in T if x not in P_set]
    if not T_rem:
        return list(P)
    m = max(P) if P else 0
    if m == 0:
        # P is [] or [0]. Return P union T in reverse triangle_2 order (puts 0 first!).
        return sort_rev_triangle2(set(P) | set(T))

    # Parity split
    P0 = [x // 2 for x in P if x % 2 == 0]
    P1 = [(x - 1) // 2 for x in P if x % 2 == 1]

    T0 = [x // 2 for x in T if x % 2 == 0]
    R0 = ho_extend(P0, T0)
    E0 = R0[len(P0):]
    E = [2 * x for x in E0]
    h = max(E) if E else 0

    T1_base = {(x - 1) // 2 for x in T if x % 2 == 1}
    # Defuser barrier: all x in N_0 with x < h (wait: check paper!
    # In ho-2026-four-ap-free-nat.md: h = max E (even!), T1 = {x: 2x+1 in T} U {x in N_0 : x < h},
    # so 2*x + 1 covers all odds <= 2h - 1 < 2h!)
    T1 = T1_base | set(range(h))
    R1 = ho_extend(P1, T1)
    O1 = R1[len(P1):]
    O = [2 * x + 1 for x in O1]

    return list(P) + O + E


def verify_4ap_free_seq(seq):
    """Verify a sequence of integers has NO monotone 4-AP."""
    pos = {v: i for i, v in enumerate(seq)}
    n = len(seq)
    for i in range(n):
        a = seq[i]
        for j in range(i + 1, n):
            b = seq[j]
            d = b - a
            c = b + d
            pc = pos.get(c, -1)
            if pc > j:
                e = c + d
                pe = pos.get(e, -1)
                if pe > pc:
                    return False, (a, b, c, e)
    return True, None


# ==============================================================================
# 2. ADENWALLA (2022) 5-AP-FREE BIJECTION ON Z
# ==============================================================================

def adenwalla_5ap_free_prefix(R_target):
    """
    Adenwalla's 5-AP-free bijection on Z (2022, also in Erdos195/UpperBound.lean!):
    Let's build the classic 5-AP-free bijection on Z via 2-adic / parity-separated blocks:
    Wait: let's check UpperBound.lean in 195/Erdos195/ later, or implement the classic
    exact 5-AP-free bijection:
      Partition Z into blocks B_0, B_1, ... where even-indexed blocks use evens and
      odd-indexed blocks use odds? Wait: even simpler!
      In UpperBound.lean / Adenwalla: put a 3-AP-free order on each parity block of growing size!
      Specifically, let's test the classic 5-AP-free construction:
      Alternating blocks of 2^k evens and 2^k odds, each ordered in 3-AP-free (bit-reversed) order!
      Let's verify ZERO 5-APs on [-500, 500]!
    """
    # Classic 5-AP-free bijection on Z:
    # For k = 0, 1, 2, ...:
    #   Put unplaced elements of [-2^k, 2^k] with x even (in 3-AP-free order),
    #   then unplaced elements of [-2^k, 2^k] with x odd (in 3-AP-free order)?
    # Wait: test if that is 5-AP-free! A 5-AP (a, a+d, a+2d, a+3d, a+4d):
    #   If d is odd: parities alternate E, O, E, O, E (or O, E, O, E, O) -> must cross
    #   between even and odd blocks at least 4 times -> can happen across growing blocks!
    # Wait: how does Adenwalla avoid ALL 5-APs? By placing ALL elements of radius 2^k
    # in a SINGLE 3-AP-free permutation? No, 3-AP-free permutations of blocks can still make
    # 5-APs across blocks (2 in block 1, 2 in block 2, 1 in block 3!).
    # Exact Geneson / Adenwalla (2022) construction:
    # Let S_0 = {0}, and recursively for n = 1, 2, ...:
    # Take the prefix P_n of odd/even blocks of length 4^n: actually let's read UpperBound.lean
    # or check directly! Let's write a helper to verify 5-AP-freeness.
    pass


def count_monotone_5aps_fast(perm_vals):
    arr = np.asarray(perm_vals, dtype=np.int64)
    lo = int(arr.min())
    hi = int(arr.max())
    span = hi - lo + 1
    pos = np.full(span, -1, dtype=np.int64)
    pos[arr - lo] = np.arange(len(arr), dtype=np.int64)
    cnt = 0
    for d in range(1, (span - 1) // 4 + 1):
        p0 = pos[:span - 4 * d]
        p1 = pos[d:span - 3 * d]
        p2 = pos[2 * d:span - 2 * d]
        p3 = pos[3 * d:span - d]
        p4 = pos[4 * d:]
        v = (p0 >= 0) & (p1 >= 0) & (p2 >= 0) & (p3 >= 0) & (p4 >= 0)
        cnt += int(np.sum(v & ((p0 < p1) & (p1 < p2) & (p2 < p3) & (p3 < p4))))
        cnt += int(np.sum(v & ((p0 > p1) & (p1 > p2) & (p2 > p3) & (p3 > p4))))
    return cnt


def fourier_coset_contraction_audit(prefix, label, qs=(2, 3, 4, 5, 6, 8, 9, 12)):
    """
    Verify our newly proven SHARP Fourier-Coset Contraction inequality:
      q * min_c alpha_{q,c} <= 1 - max_{1<=a<q} |hat alpha(a/q)|
    on any finite prefix P!
    """
    n = len(prefix)
    print(f"  Fourier-Coset Contraction Audit [{label}] (|P| = {n}):")
    for q in qs:
        cnts = [0] * q
        for x in prefix:
            cnts[x % q] += 1
        alphas = [c / n for c in cnts]
        mu_min = min(alphas)
        # Exact rational Fourier peak max_{1<=a<q} |sum_c alpha_c e(ac/q)|
        max_hat = 0.0
        for a in range(1, q):
            re = sum(alphas[c] * math.cos(2 * math.pi * a * c / q) for c in range(q))
            im = sum(alphas[c] * math.sin(2 * math.pi * a * c / q) for c in range(q))
            mag = math.hypot(re, im)
            if mag > max_hat:
                max_hat = mag
        lhs = q * mu_min
        rhs = 1.0 - max_hat
        assert lhs <= rhs + 1e-12, f"Inequality violated: {lhs} > {rhs}"
        print(f"    q={q:2d}: q*mu_min={lhs:.4f} <= 1-|hat_alpha|={rhs:.4f} (|hat_alpha|={max_hat:.4f}, contraction_gap={1.0 - lhs:.4f})")


if __name__ == "__main__":
    print("=" * 80)
    print("PART 1: EXACT AUDIT OF HO (2026) 4-AP-FREE BIJECTION ON N_0")
    print("=" * 80)
    P = []
    for target in range(5):
        P = ho_extend(P, [target])
        print(f"  After covering [0..{target}]: |P| = {len(P):5d}, max(P) = {max(P):6d}, T({target})/{max(1,target)} = {(len(P)-1)/max(1,target):.2f}")
        if target <= 3:
            print(f"    P = {P}")
        else:
            print(f"    P[:20] = {P[:20]}")
    # Verify 4-AP-freeness of P after covering [0..4] (wait: check len(P) first!)
    if len(P) <= 3000:
        ok, bad = verify_4ap_free_seq(P)
        print(f"  Exact 4-AP-free verification on |P|={len(P)}: {ok} (bad={bad})")
    fourier_coset_contraction_audit(P, "Ho(2026) covering [0..4]")

    # Also compute Mirsky poset on Ho's prefix!
    mir_ho = compute_mirsky_poset(P[:min(len(P), 500)])
    print(f"  Ho Mirsky Poset (first {min(len(P),500)} terms): layers(A,B)=({mir_ho['n_layers_A']},{mir_ho['n_layers_B']}), max|A|={mir_ho['max_A']}, max|B|={mir_ho['max_B']}, layer4APs=({mir_ho['a_4ap_bad']},{mir_ho['b_4ap_bad']})")

    print("\n" + "=" * 80)
    print("PART 2: SPONTANEOUS MOD-3 vs MOD-2 SELECTION IN UNCONSTRAINED SA (R=20, R=30)")
    print("=" * 80)
    for R, trials, steps in [(20, 12, 200_000), (30, 8, 400_000)]:
        mod2_wins = 0
        mod3_wins = 0
        other_wins = 0
        solved = 0
        d2_list, d3_list, u2_list, u3_list = [], [], [], []
        N = 2 * R + 1
        P_prime = next_prime(3 * N + 2)
        for tr in range(trials):
            perm, ap, _, _, _, _ = find_exact_4ap_free_perm(R, constraint="none", max_steps=steps, seed=900 + R * 100 + tr)
            if ap > 0:
                continue
            solved += 1
            # Check coset bias on 4 slices (max across all 4 slices!)
            max_b2, max_b3 = 0.0, 0.0
            for s in range(4):
                sl = perm[(s * N) // 4 : ((s + 1) * N) // 4]
                ns = len(sl)
                c2 = [0, 0]
                c3 = [0, 0, 0]
                for x in sl:
                    c2[x % 2] += 1
                    c3[x % 3] += 1
                max_b2 = max(max_b2, max(abs(c / ns - 0.5) for c in c2))
                max_b3 = max(max_b3, max(abs(c / ns - 1 / 3) for c in c3))
            d2_list.append(max_b2)
            d3_list.append(max_b3)
            # Dominant frequency on slice 0
            ind = np.zeros(N)
            for x in perm[:N // 4]:
                ind[x + R] = 1.0
            st = compute_u2_u3_exact(ind - np.mean(ind), P_prime)
            u2_list.append(st["u2_norm"])
            u3_list.append(st["u3_norm"])
            if max_b2 > max_b3 and max_b2 > 0.20:
                mod2_wins += 1
            elif max_b3 >= max_b2 and max_b3 > 0.20:
                mod3_wins += 1
            else:
                other_wins += 1
        print(f"R={R} (N={N}, solved={solved}/{trials}): mod2_dom={mod2_wins}, mod3_dom={mod3_wins}, non_mod23={other_wins} | mean_b2={np.mean(d2_list):.3f}, mean_b3={np.mean(d3_list):.3f} | mean_U2={np.mean(u2_list):.3f}, mean_U3={np.mean(u3_list):.3f}")
