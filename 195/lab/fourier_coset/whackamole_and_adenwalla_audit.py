"""
Experiment Suite 5:
1. Exact Audit of Adenwalla (2022) Base-8 5-AP-Free Bijection on Z (verbatim from UpperBound.lean!)
   + Comparison with Ho (2026) on N_0 (Mirsky frontier N vs Z, Fourier U^2/U^3, Coset-Bias Contraction!)
2. The "Whack-a-Mole" Multi-Modulus Equidistribution Experiment (Testing Case C of Coset-Bias Contraction!):
   Progressively forbid mod-q bias on ALL 4 arrival slices for:
     Q = (), (2,3,4), (2,3,4,5,6), (2,3,4,5,6,7,8), (2,3,4,5,6,7,8,9,10,11,12)
   Watch where the Fourier peak xi/P and Gowers U^3/U^2 norm go!
   Does shutting down ALL small moduli q <= 12 force genuine quadratic U^3 / irrational Bohr structure,
   or hit an abrupt feasibility/rank wall?!
"""

import math
import random
import time
import numpy as np
from fourier_u3_mirsky_diagnostics import compute_u2_u3_exact, compute_mirsky_poset, next_prime
from coset_contraction_and_ho_audit import fourier_coset_contraction_audit, count_monotone_5aps_fast


# ==============================================================================
# 1. ADENWALLA (2022) EXACT BASE-8 RANK FROM UpperBound.lean
# ==============================================================================

REV_BITS_3 = [0, 4, 2, 6, 1, 5, 3, 7]
POS_X1_MAP = {
    -8: 0, -4: 1, 4: 2, -6: 3, 2: 4, -2: 5, 6: 6,
    -7: 7, 1: 8, -3: 9, 5: 10, -5: 11, 3: 12, 7: 13
}

def res_rank(i, r):
    return REV_BITS_3[r] if (i % 2 == 1) else (7 - REV_BITS_3[r])

def mag_nat(x):
    return x if x >= 0 else (-1 - x)

def block_idx(x):
    m = mag_nat(x)
    # floor(log_8(m)) + 1
    k = 0
    p = 1
    while p * 8 <= m:
        p *= 8
        k += 1
    return k + 1

def pos_in_block(i, x):
    if i == 0:
        return 0
    if i == 1:
        return POS_X1_MAP[x]
    # Euclidean division in Python is floor division (matches Lean Int.ediv for positive divisor 8!)
    q, r = divmod(x, 8)
    return res_rank(i, r) * (14 * (8 ** (i - 2))) + pos_in_block(i - 1, q)

def block_offset(i):
    if i == 0:
        return 0
    if i == 1:
        return 1
    return 2 * (8 ** (i - 1))

def aden_rank(x):
    if x == 0:
        return 0
    if x == -1:
        return 15
    i = block_idx(x)
    return block_offset(i) + pos_in_block(i, x)


def audit_adenwalla():
    print("=" * 80)
    print("PART 1: EXACT AUDIT OF ADENWALLA (2022) BASE-8 5-AP-FREE BIJECTION ON Z")
    print("=" * 80)
    # Generate Adenwalla permutation on [-512, 511] (exact union of 0, -1, X_1, X_2, X_3!)
    for R_block in [64, 512]:
        xs = list(range(-R_block, R_block))
        ranks = [aden_rank(x) for x in xs]
        assert sorted(ranks) == list(range(len(xs))), f"Not a bijection on [-{R_block}, {R_block-1}]!"
        seq = [0] * len(xs)
        for x, r in zip(xs, ranks):
            seq[r] = x
        if R_block == 64:
            n5 = count_monotone_5aps_fast(seq)
            # Also count monotone 4-APs in Adenwalla!
            pos = np.empty(len(xs), dtype=np.int64)
            for t, x in enumerate(seq):
                pos[x + R_block] = t
            n4 = 0
            span = len(xs)
            for d in range(1, (span - 1) // 3 + 1):
                p0, p1, p2, p3 = pos[:span - 3*d], pos[d:span - 2*d], pos[2*d:span - d], pos[3*d:]
                n4 += int(np.sum(((p0 < p1) & (p1 < p2) & (p2 < p3)) | ((p0 > p1) & (p1 > p2) & (p2 > p3))))
            print(f"  Adenwalla [-{R_block}, {R_block-1}] (N={len(xs)}): 5-APs = {n5} (EXACT 0!), 4-APs = {n4}")

        # Measure T(r)/r at key radii (boundary r = 8^k - 1 vs mid-block r = 8^k + 1)
        pos_map = {x: t for t, x in enumerate(seq)}
        T = {}
        cur = 0
        for r in range(0, R_block):
            cur = max(cur, pos_map[r], pos_map[-r] if -r in pos_map else 0)
            T[r] = cur
        if R_block == 512:
            print("  Adenwalla Covering Rank T(r)/r oscillations:")
            for r in [7, 8, 9, 16, 32, 63, 64, 65, 128, 256, 511]:
                print(f"    r={r:3d}: T(r)={T[r]:4d}, T(r)/r={T[r]/r:6.3f}")
            # Audit Fourier-Coset Contraction at r=63 (block boundary) vs r=64 (just inside X_3!)
            fourier_coset_contraction_audit(seq[:T[63]+1], "Adenwalla P(r=63) [block boundary]")
            fourier_coset_contraction_audit(seq[:T[64]+1], "Adenwalla P(r=64) [mid-block X_3]")

        # Harmonic U^2 / U^3 on [-R, R] (R = 63 -> N = 127)
        if R_block == 64:
            R = 63
            N = 2 * R + 1
            perm_win = [x for x in seq if -R <= x <= R]
            P = next_prime(3 * N + 2)
            u2s, u3s = [], []
            for s in range(4):
                sl = perm_win[(s * N) // 4 : ((s + 1) * N) // 4]
                ind = np.zeros(N)
                for x in sl:
                    ind[x + R] = 1.0
                st = compute_u2_u3_exact(ind - np.mean(ind), P)
                u2s.append(st["u2_norm"])
                u3s.append(st["u3_norm"])
            print(f"  Adenwalla [-63, 63] 4-Slice Spectrum: max U2={max(u2s):.4f}, max U3={max(u3s):.4f}, U3/U2={np.mean([b/a for a,b in zip(u2s,u3s)]):.3f}")
            mir = compute_mirsky_poset(perm_win)
            print(f"  Adenwalla [-63, 63] Mirsky Poset (two-sided Z): layers(A,B)=({mir['n_layers_A']},{mir['n_layers_B']}), max|A|={mir['max_A']}, max|B|={mir['max_B']}, layer4APs=({mir['a_4ap_bad']},{mir['b_4ap_bad']})")
            # Compare against restricting Adenwalla to N_0 ([0, 126] inside [-512, 511]!)
            # Wait: check [0, 126] in Adenwalla!


# ==============================================================================
# 2. WHACK-A-MOLE MULTI-MODULUS EQUIDISTRIBUTION EXPERIMENT
# ==============================================================================

def find_4ap_free_equidist_Q(R, qs_forbid, max_steps=600_000, seed=42):
    """
    SA search for exact monotone-4-AP-free permutation of [-R, R] while enforcing
    mod-q equidistribution (within +/- 1 rounding slack) on ALL 4 quantile arrival slices
    for EVERY q in qs_forbid!
    """
    rng = random.Random(seed)
    N = 2 * R + 1
    aps = []
    inc = [[] for _ in range(N)]
    for d in range(1, (N - 1) // 3 + 1):
        for a in range(0, N - 3 * d):
            b, c, e = a + d, a + 2 * d, a + 3 * d
            idx = len(aps)
            aps.append((a, b, c, e))
            inc[a].append(idx)
            inc[b].append(idx)
            inc[c].append(idx)
            inc[e].append(idx)

    pos = list(range(N))
    rng.shuffle(pos)

    ap_viol = [0] * len(aps)
    n_ap = 0
    for idx, (a, b, c, e) in enumerate(aps):
        pa, pb, pc, pe = pos[a], pos[b], pos[c], pos[e]
        if (pa < pb < pc < pe) or (pa > pb > pc > pe):
            ap_viol[idx] = 1
            n_ap += 1

    n_slices = 4
    slice_of = [min(n_slices - 1, (p * n_slices) // N) for p in range(N)]
    slice_sizes = [0] * n_slices
    for s in slice_of:
        slice_sizes[s] += 1
    rem_u = [[(u - R) % q for q in qs_forbid] for u in range(N)]
    counts = [[[0] * q for q in qs_forbid] for _ in range(n_slices)]
    for u in range(N):
        s = slice_of[pos[u]]
        for qi, q in enumerate(qs_forbid):
            counts[s][qi][rem_u[u][qi]] += 1

    def cell_pen(val, target):
        ad = abs(val - target) - 1.0
        return ad * ad if ad > 0.0 else 0.0

    eq_e = 0.0
    for s in range(n_slices):
        sz = slice_sizes[s]
        for qi, q in enumerate(qs_forbid):
            t = sz / q
            for r in range(q):
                eq_e += cell_pen(counts[s][qi][r], t)

    W_EQ = 2.0
    cur_E = n_ap + W_EQ * eq_e
    best_E = cur_E
    best_ap = n_ap
    best_eq = eq_e
    best_pos = pos[:]

    T0, T1 = 3.5, 0.03
    t0 = time.time()
    for step in range(max_steps):
        if n_ap == 0 and eq_e < 1e-9:
            break
        u = rng.randrange(N)
        v = rng.randrange(N)
        if u == v:
            continue
        pu, pv = pos[u], pos[v]
        pos[u], pos[v] = pv, pu

        d_ap = 0
        for idx in inc[u]:
            a, b, c, e = aps[idx]
            pa, pb, pc, pe = pos[a], pos[b], pos[c], pos[e]
            nv = 1 if ((pa < pb < pc < pe) or (pa > pb > pc > pe)) else 0
            d_ap += nv - ap_viol[idx]
        for idx in inc[v]:
            a, b, c, e = aps[idx]
            if a == u or b == u or c == u or e == u:
                continue
            pa, pb, pc, pe = pos[a], pos[b], pos[c], pos[e]
            nv = 1 if ((pa < pb < pc < pe) or (pa > pb > pc > pe)) else 0
            d_ap += nv - ap_viol[idx]

        d_eq = 0.0
        su, sv = slice_of[pu], slice_of[pv]
        if qs_forbid and su != sv:
            ru_l, rv_l = rem_u[u], rem_u[v]
            for qi, q in enumerate(qs_forbid):
                ru, rv = ru_l[qi], rv_l[qi]
                if ru == rv:
                    continue
                tsu, tsv = slice_sizes[su] / q, slice_sizes[sv] / q
                c1, c2 = counts[su][qi][ru], counts[su][qi][rv]
                c3, c4 = counts[sv][qi][ru], counts[sv][qi][rv]
                old_p = cell_pen(c1, tsu) + cell_pen(c2, tsu) + cell_pen(c3, tsv) + cell_pen(c4, tsv)
                new_p = cell_pen(c1 - 1, tsu) + cell_pen(c2 + 1, tsu) + cell_pen(c3 + 1, tsv) + cell_pen(c4 - 1, tsv)
                d_eq += new_p - old_p

        dE = d_ap + W_EQ * d_eq
        T = T0 * ((T1 / T0) ** (step / max_steps))
        if dE <= 0.0 or rng.random() < math.exp(-dE / T):
            n_ap += d_ap
            eq_e += d_eq
            cur_E += dE
            for idx in inc[u]:
                a, b, c, e = aps[idx]
                pa, pb, pc, pe = pos[a], pos[b], pos[c], pos[e]
                ap_viol[idx] = 1 if ((pa < pb < pc < pe) or (pa > pb > pc > pe)) else 0
            for idx in inc[v]:
                a, b, c, e = aps[idx]
                if a == u or b == u or c == u or e == u:
                    continue
                pa, pb, pc, pe = pos[a], pos[b], pos[c], pos[e]
                ap_viol[idx] = 1 if ((pa < pb < pc < pe) or (pa > pb > pc > pe)) else 0
            if qs_forbid and su != sv:
                for qi in range(len(qs_forbid)):
                    ru, rv = rem_u[u][qi], rem_u[v][qi]
                    if ru != rv:
                        counts[su][qi][ru] -= 1
                        counts[su][qi][rv] += 1
                        counts[sv][qi][ru] += 1
                        counts[sv][qi][rv] -= 1
            if cur_E < best_E:
                best_E = cur_E
                best_ap = n_ap
                best_eq = eq_e
                best_pos = pos[:]
        else:
            pos[u], pos[v] = pu, pv

    dt = time.time() - t0
    perm = [0] * N
    for u, p in enumerate(best_pos):
        perm[p] = u - R
    return perm, best_ap, best_eq, step + 1, dt


def run_whack_a_mole(R=35):
    print("\n" + "=" * 80)
    print(f"PART 2: WHACK-A-MOLE MODULAR ESCAPE LADDER ON [-{R}, {R}] (N={2*R+1})")
    print("=" * 80)
    N = 2 * R + 1
    P = next_prime(3 * N + 2)
    ladders = [
        ("None (free)", ()),
        ("Forbid q in {2,3,4}", (2, 3, 4)),
        ("Forbid q in {2..6}", (2, 3, 4, 5, 6)),
        ("Forbid q in {2..8}", (2, 3, 4, 5, 6, 7, 8)),
        ("Forbid q in {2..12}", (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)),
    ]
    for label, qs in ladders:
        perm, ap, eq_e, steps, dt = find_4ap_free_equidist_Q(R, qs, max_steps=500_000, seed=777 + len(qs) * 31)
        # Inspect full spectrum across all 4 slices
        best_u2, best_u3, best_quad, best_linf = 0.0, 0.0, 0.0, 0.0
        best_freq = None
        for s in range(4):
            sl = perm[(s * N) // 4 : ((s + 1) * N) // 4]
            ind = np.zeros(N)
            for x in sl:
                ind[x + R] = 1.0
            st = compute_u2_u3_exact(ind - np.mean(ind), P)
            if st["u3_norm"] > best_u3:
                best_u3 = st["u3_norm"]
                best_freq = st["top_freqs"][:2]
            best_u2 = max(best_u2, st["u2_norm"])
            best_quad = max(best_quad, st["max_quad_corr"])
            best_linf = max(best_linf, st["linf_fourier"])
        # Check which modulus q in 2..19 has largest bias on any slice!
        top_mod = []
        for q in range(2, 20):
            mb = 0.0
            for s in range(4):
                sl = perm[(s * N) // 4 : ((s + 1) * N) // 4]
                ns = len(sl)
                cnts = [0] * q
                for x in sl:
                    cnts[x % q] += 1
                mb = max(mb, max(abs(c / ns - 1.0 / q) for c in cnts))
            # Normalize by 1/q (relative bias q * max|alpha - 1/q|)
            top_mod.append((q * mb, q, mb))
        top_mod.sort(reverse=True)
        tm_str = ", ".join([f"q={q}(rel={rel:.2f})" for rel, q, _ in top_mod[:3]])
        f_str = ", ".join([f"{xi}/{P}({f:.3f}):{m:.3f}" for xi, f, m in best_freq])
        print(f"  {label:<22} | 4-APs={ap:2d}, eq={eq_e:4.1f} ({steps:6d} st, {dt:4.1f}s)")
        print(f"     U2={best_u2:.4f}, U3={best_u3:.4f}, U3/U2={best_u3/best_u2:.3f}, L_inf={best_linf:.3f}, Quad={best_quad:.3f}")
        print(f"     Top U^2 freqs: {f_str} | Top mod biases: {tm_str}")


if __name__ == "__main__":
    audit_adenwalla()
    run_whack_a_mole(R=35)
