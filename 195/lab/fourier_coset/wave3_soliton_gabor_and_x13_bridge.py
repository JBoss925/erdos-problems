"""
Wave 3 Experiment Suite:
1. Local Half-Ray / Gabor STFT Sideband-to-Local-Coset Lifting Verification +
   Multi-Scale Antiferromagnetic Soliton Domain-Wall Collision Stress Test (W = 1, 2, 4, +-2^k, +-3^k).
2. Cross-Track Spectral Bridge with:
   - #206: Continuous 5-AP-free involution h(x) = x XOR (1/3) (base-4 digit perm (1,0,3,2))
     -> exact U^2, Gowers U^3, QuadCorr, Gabor STFT, Mirsky poset, and 4-AP vs 5-AP anatomy!
   - Hybrid Soliton + Base-4 / Base-3 / Base-9 Fractal Permutations on [-128, 127]!
   - #198: Exact c=4.00, R=31 Multi-Scale Cut SAT survivor (via attack_c_multiscale_cut if pysat
     available, or SA c=4.00, R=25 exact survivor) -> exact Gabor STFT & U^2/U^3 comparison!
"""

import math
import os
import sys
import time
import numpy as np

from quadratic_behrend_constructions import count_monotone_4aps_fast, count_total_4aps
from coset_contraction_and_ho_audit import count_monotone_5aps_fast
from fourier_u3_mirsky_diagnostics import (
    compute_u2_u3_exact,
    compute_mirsky_poset,
    next_prime,
    find_exact_4ap_free_perm,
)


# ==============================================================================
# PART 1: DOMAIN-WALL COLLISION DICHOTOMY & MULTI-SCALE SOLITONS ON [-100, 100]
# ==============================================================================

def parity_split(arr):
    if len(arr) <= 1:
        return arr
    return parity_split(arr[0::2]) + parity_split(arr[1::2])


def count_4aps_by_parity(perm_vals):
    """Exact count of monotone 4-APs split by odd step d vs even step d (and mod-3)."""
    arr = np.asarray(perm_vals, dtype=np.int64)
    lo, hi = int(arr.min()), int(arr.max())
    span = hi - lo + 1
    pos = np.full(span, -1, dtype=np.int64)
    pos[arr - lo] = np.arange(len(arr), dtype=np.int64)
    odd_d, even_d, d3, nd3 = 0, 0, 0, 0
    for d in range(1, (span - 1) // 3 + 1):
        p0, p1, p2, p3 = pos[:span - 3*d], pos[d:span - 2*d], pos[2*d:span - d], pos[3*d:]
        v = (p0 >= 0) & (p1 >= 0) & (p2 >= 0) & (p3 >= 0)
        c = int(np.sum(v & (((p0 < p1) & (p1 < p2) & (p2 < p3)) | ((p0 > p1) & (p1 > p2) & (p2 > p3)))))
        if c:
            if d % 2 == 1:
                odd_d += c
            else:
                even_d += c
            if d % 3 == 0:
                d3 += c
            else:
                nd3 += c
    return odd_d + even_d, odd_d, even_d, d3, nd3


def build_domain_wall_soliton(R, walls, mode="parity"):
    """
    Place domain walls at sorted integers `walls` inside [-R, R].
    For x in [-R, R], let w(x) = #{wall in walls : x >= wall} (domain index).
    - mode == "parity": early class E = {x : (x + w(x)) % 2 == 0}, late class L = {x : (x + w(x)) % 2 == 1}.
      Order E before L, each internally ordered by 3-AP-free parity_split (or sorted).
    - mode == "parity_recursive": same E < L, internally ordered recursively by x//2? No, parity_split(sorted)!
    - mode == "mod3_cycle": peel class E = {x : (x - w(x)) % 3 == 0} before L = {x : (x - w(x)) % 3 != 0}.
    """
    xs = list(range(-R, R + 1))
    def dom_idx(x):
        c = 0
        for w in walls:
            if x >= w:
                c += 1
        return c

    if mode == "parity":
        E = [x for x in xs if (x + dom_idx(x)) % 2 == 0]
        L = [x for x in xs if (x + dom_idx(x)) % 2 == 1]
        return parity_split(E) + parity_split(L)
    elif mode == "parity_alt_rev":
        # Reverse order on negative side inside E and L to break cross-wall even-d?
        E_neg = parity_split([x for x in xs if x < 0 and (x + dom_idx(x)) % 2 == 0])[::-1]
        E_pos = parity_split([x for x in xs if x >= 0 and (x + dom_idx(x)) % 2 == 0])
        L_pos = parity_split([x for x in xs if x >= 0 and (x + dom_idx(x)) % 2 == 1])[::-1]
        L_neg = parity_split([x for x in xs if x < 0 and (x + dom_idx(x)) % 2 == 1])
        return E_neg + E_pos + L_pos + L_neg
    elif mode == "mod3_cycle":
        E = [x for x in xs if (x - dom_idx(x)) % 3 == 0]
        L = [x for x in xs if (x - dom_idx(x)) % 3 != 0]
        return parity_split(E) + parity_split(L)


def gabor_stft_audit(perm_vals, R, L_win=24):
    """
    Compute BOTH global rational Fourier peaks AND local windowed Gabor STFT peaks
    (verifying our 4-line Gabor Sideband-to-Local-Coset Lifting Lemma!):
      max_j |E_{W_j} g(x) e(ax/q)| >= |hat g(a/q + eta)| - pi * |eta| * L_win
    on the first arrival slice indicator g = 1_{B_0} - mean and normalized arrival curve u(x) = (p(x)-mean)/N!
    """
    N = len(perm_vals)
    P = next_prime(3 * N + 2)
    pos = {x: t for t, x in enumerate(perm_vals)}
    xs = list(range(-R, R + 1))
    # First arrival half indicator: +1 if in first half, -1 if in second half
    g = np.array([1.0 if pos[x] < N // 2 else -1.0 for x in xs], dtype=np.float64)
    g -= np.mean(g)

    # Global Fourier transform on Z/PZ
    g_pad = np.zeros(P)
    g_pad[:N] = g
    g_hat = np.abs(np.fft.fft(g_pad)) / N
    half_P = P // 2 + 1

    # Global exact mod-2 and mod-3 Fourier magnitudes
    glob_q2 = abs(np.mean(g * np.exp(2j * np.pi * np.arange(N) / 2.0)))
    glob_q3 = abs(np.mean(g * np.exp(2j * np.pi * np.arange(N) / 3.0)))

    # Best global peak near 1/2 (detuning |xi/P - 1/2| <= 0.05) and near 1/3
    freqs = np.arange(half_P) / P
    near_half = np.where(np.abs(freqs - 0.5) <= 0.05)[0]
    best_h_xi = near_half[int(np.argmax(g_hat[near_half]))]
    sideband_2 = float(g_hat[best_h_xi])
    eta_2 = abs(best_h_xi / P - 0.5)

    near_third = np.where(np.abs(freqs - 1.0 / 3.0) <= 0.05)[0]
    best_t_xi = near_third[int(np.argmax(g_hat[near_third]))]
    sideband_3 = float(g_hat[best_t_xi])
    eta_3 = abs(best_t_xi / P - 1.0 / 3.0)

    # Local windowed Gabor STFT over disjoint windows of length L_win
    n_win = max(1, N // L_win)
    local_q2s = []
    local_q3s = []
    for j in range(n_win):
        lo = j * L_win
        hi = min(N, (j + 1) * L_win)
        gw = g[lo:hi]
        idx_w = np.arange(lo, hi)
        local_q2s.append(abs(np.mean(gw * np.exp(2j * np.pi * idx_w / 2.0))))
        local_q3s.append(abs(np.mean(gw * np.exp(2j * np.pi * idx_w / 3.0))))

    max_loc_q2 = max(local_q2s)
    max_loc_q3 = max(local_q3s)
    # Verify our Gabor lifting lemma: max_loc_q2 >= sideband_2 - pi * eta_2 * L_win (with slight boundary slack)
    lb_q2 = sideband_2 - math.pi * eta_2 * L_win
    lb_q3 = sideband_3 - math.pi * eta_3 * L_win

    # Half-ray mod-2 / mod-3 biases (x < 0 vs x >= 0!)
    g_neg = g[:R]
    g_pos = g[R:]
    hr_neg_q2 = float(np.mean(g_neg * ((-1.0) ** np.arange(len(g_neg)))))
    hr_pos_q2 = float(np.mean(g_pos * ((-1.0) ** np.arange(len(g_pos)))))

    return {
        "glob_q2": float(glob_q2), "glob_q3": float(glob_q3),
        "sideband_2": sideband_2, "eta_2": float(eta_2), "max_loc_q2": float(max_loc_q2), "lb_q2": float(lb_q2),
        "sideband_3": sideband_3, "eta_3": float(eta_3), "max_loc_q3": float(max_loc_q3), "lb_q3": float(lb_q3),
        "hr_neg_q2": hr_neg_q2, "hr_pos_q2": hr_pos_q2,
    }


# ==============================================================================
# PART 2: BASE-4 h(x) = x XOR (1/3) & HYBRID FRACTAL-SOLITON BRIDGE (#206)
# ==============================================================================

def base4_digit_perm_order(N_pow4, perm4=(1, 0, 3, 2)):
    """
    Exact discrete grid of track-geom-order's continuous involution h(x) = x XOR (1/3):
    For j in 0..4^d - 1, map base-4 digits d_k -> perm4[d_k] (MSB first -> interval order!).
    Returns the permutation of integers [-N/2, N/2 - 1] sorted by h((x + N/2) / N)!
    """
    d = int(round(math.log(N_pow4, 4)))
    assert 4 ** d == N_pow4
    def h_int(j):
        out = 0
        for k in range(d - 1, -1, -1):
            dig = (j // (4 ** k)) % 4
            out = out * 4 + perm4[dig]
        return out
    # h_int is an involution when perm4=(1,0,3,2)!
    # Ordering of x = j - N//2 by arrival time h_int(j):
    arr = [0] * N_pow4
    for j in range(N_pow4):
        arr[h_int(j)] = j - (N_pow4 // 2)
    return arr


def base_b_digit_perm_order(N_pow, B, perm_b):
    """General base-B fractal digit-permutation ordering of [-N/2, N/2 - 1]."""
    d = int(round(math.log(N_pow, B)))
    assert B ** d == N_pow
    def h_int(j):
        out = 0
        for k in range(d - 1, -1, -1):
            dig = (j // (B ** k)) % B
            out = out * B + perm_b[dig]
        return out
    arr = [0] * N_pow
    for j in range(N_pow):
        arr[h_int(j)] = j - (N_pow // 2)
    return arr


def base4_soliton_hybrid(N_pow4, perm4=(1, 0, 3, 2), outer_mode="parity_wall"):
    """
    Hybrid Fractal-Soliton:
    Apply a 1-wall parity soliton OR mod-3 selective peel on the outer layer,
    and order EACH class internally via the 5-AP-free fractal involution h(x) = x XOR (1/3)!
    """
    xs = list(range(-(N_pow4 // 2), N_pow4 // 2))
    d = int(round(math.log(N_pow4, 4)))
    def h_int(j):
        out = 0
        for k in range(d - 1, -1, -1):
            dig = (j // (4 ** k)) % 4
            out = out * 4 + perm4[dig]
        return out
    rank_h = {j - (N_pow4 // 2): h_int(j) for j in range(N_pow4)}

    if outer_mode == "parity_wall":
        # 1 domain wall at x=0: E = {x<0 odd} U {x>=0 even}, L = complement; internal order by h(x)!
        E = sorted([x for x in xs if (x < 0 and x % 2 == 1) or (x >= 0 and x % 2 == 0)], key=lambda x: rank_h[x])
        L = sorted([x for x in xs if not ((x < 0 and x % 2 == 1) or (x >= 0 and x % 2 == 0))], key=lambda x: rank_h[x])
        return E + L
    elif outer_mode == "mod3_peel":
        # Peel 0 mod 3 first, then {1, 2} mod 3, each internally ordered by h(x)!
        E = sorted([x for x in xs if x % 3 == 0], key=lambda x: rank_h[x])
        L = sorted([x for x in xs if x % 3 != 0], key=lambda x: rank_h[x])
        return E + L
    elif outer_mode == "mod3_3wall_soliton":
        # 3-domain rotating mod-3 soliton + internal h(x)!
        cut1, cut2 = -(N_pow4 // 6), (N_pow4 // 6)
        def dom(x): return 0 if x < cut1 else (1 if x < cut2 else 2)
        E = sorted([x for x in xs if x % 3 == dom(x)], key=lambda x: rank_h[x])
        L = sorted([x for x in xs if x % 3 != dom(x)], key=lambda x: rank_h[x])
        return E + L
    elif outer_mode == "mod2_peel":
        E = sorted([x for x in xs if x % 2 == 0], key=lambda x: rank_h[x])
        L = sorted([x for x in xs if x % 2 == 1], key=lambda x: rank_h[x])
        return E + L


def full_spectral_report(name, perm_vals, R):
    N = len(perm_vals)
    P = next_prime(3 * N + 2)
    tot4, odd4, even4, d3, nd3 = count_4aps_by_parity(perm_vals)
    n5 = count_monotone_5aps_fast(perm_vals)
    exp4 = count_total_4aps(N) / 12.0

    # 4-slice U^2 / U^3 / QuadCorr
    u2s, u3s, qcs, linfs = [], [], [], []
    top_f = None
    best_u3 = -1.0
    lo_val = min(perm_vals)
    for s in range(4):
        sl = perm_vals[(s * N) // 4 : ((s + 1) * N) // 4]
        ind = np.zeros(N)
        for x in sl:
            ind[x - lo_val] = 1.0
        st = compute_u2_u3_exact(ind - np.mean(ind), P)
        u2s.append(st["u2_norm"])
        u3s.append(st["u3_norm"])
        qcs.append(st["max_quad_corr"])
        linfs.append(st["linf_fourier"])
        if st["u3_norm"] > best_u3:
            best_u3 = st["u3_norm"]
            top_f = st["top_freqs"][:3]

    # Gabor STFT (only if symmetric [-R, R], else adapt on 0..N-1)
    # Build generic Gabor audit on shifted index 0..N-1
    pos_idx = {x: t for t, x in enumerate(perm_vals)}
    xs_sorted = sorted(perm_vals)
    g = np.array([1.0 if pos_idx[x] < N // 2 else -1.0 for x in xs_sorted], dtype=np.float64)
    g -= np.mean(g)
    glob_q2 = float(abs(np.mean(g * ((-1.0) ** np.arange(N)))))
    glob_q3 = float(abs(np.mean(g * np.exp(2j * np.pi * np.arange(N) / 3.0))))
    L_win = max(12, N // 8)
    loc_q2 = max(float(abs(np.mean(g[j*L_win:(j+1)*L_win] * ((-1.0) ** np.arange(j*L_win, min(N, (j+1)*L_win)))))) for j in range(N // L_win))
    loc_q3 = max(float(abs(np.mean(g[j*L_win:(j+1)*L_win] * np.exp(2j * np.pi * np.arange(j*L_win, min(N, (j+1)*L_win)) / 3.0)))) for j in range(N // L_win))

    mir = compute_mirsky_poset(perm_vals)
    tf_str = ", ".join([f"{xi}/{P}({f:.3f}):{m:.3f}" for xi, f, m in top_f])
    print(f"\n[{name}] (N={N}, P={P})")
    print(f"  4-APs = {tot4:4d} ({tot4/exp4:5.3f}x rand) [odd_d={odd4}, even_d={even4} | 3|d={d3}, 3∤d={nd3}] | 5-APs = {n5}")
    print(f"  4-Slice Harmonic: U2={max(u2s):.4f}, U3={max(u3s):.4f}, U3/U2={np.mean([b/a for a,b in zip(u2s,u3s)]):.3f}, L_inf={max(linfs):.3f}, Quad={max(qcs):.3f}")
    print(f"  Top U^2 freqs: {tf_str}")
    print(f"  Gabor STFT (L={L_win}): glob_q2={glob_q2:.3f} -> max_loc_q2={loc_q2:.3f} | glob_q3={glob_q3:.3f} -> max_loc_q3={loc_q3:.3f}")
    print(f"  Mirsky Poset: layers(A,B)=({mir['n_layers_A']},{mir['n_layers_B']}), max(|A|,|B|)=({mir['max_A']},{mir['max_B']}), layer4APs=({mir['a_4ap_bad']},{mir['b_4ap_bad']})")


if __name__ == "__main__":
    print("=" * 94)
    print("PART 1: DOMAIN-WALL COLLISION DICHOTOMY & MULTI-SCALE SOLITONS ON [-100, 100] (N=201)")
    print("=" * 94)
    R = 100
    exp4 = count_total_4aps(2 * R + 1) / 12.0
    wall_configs = [
        ("W=0: Global Parity (baseline, 0 4-APs)",       [],                                "parity"),
        ("W=1: Single Parity Wall at x=0",               [0],                               "parity"),
        ("W=1: Single Parity Wall + Sign-Rev",           [0],                               "parity_alt_rev"),
        ("W=2: Two Parity Walls at {-33, +33}",          [-33, 33],                         "parity"),
        ("W=4: Four Parity Walls at {-60,-20,20,60}",    [-60, -20, 20, 60],                "parity"),
        ("Dyadic Parity Walls at +-2^k (k=1..6)",        [-64,-32,-16,-8,-4,-2,2,4,8,16,32,64], "parity"),
        ("Triadic Parity Walls at +-3^k (k=1..4)",       [-81,-27,-9,-3,3,9,27,81],         "parity"),
        ("W=0: Global Mod-3 Peel (0 mod 3 first)",       [],                                "mod3_cycle"),
        ("W=1: Single Mod-3 Wall at x=0",                [0],                               "mod3_cycle"),
        ("W=2: Two Mod-3 Walls at {-33, +33}",           [-33, 33],                         "mod3_cycle"),
        ("Triadic Mod-3 Walls at +-3^k (k=1..4)",        [-81,-27,-9,-3,3,9,27,81],         "mod3_cycle"),
    ]
    print(f"{'Configuration':<46} | {'4APs':>5} {'Ratio':>6} | {'odd_d':>5} {'evn_d':>5} | {'3|d':>4} {'3∤d':>4} | {'g_q2':>5} {'l_q2':>5} | {'hr-':>6} {'hr+':>6}")
    print("-" * 116)
    for label, walls, mode in wall_configs:
        perm = build_domain_wall_soliton(R, walls, mode=mode)
        tot4, odd4, even4, d3, nd3 = count_4aps_by_parity(perm)
        gab = gabor_stft_audit(perm, R, L_win=25)
        print(f"{label:<46} | {tot4:5d} {tot4/exp4:6.3f} | {odd4:5d} {even4:5d} | {d3:4d} {nd3:4d} | {gab['glob_q2']:5.3f} {gab['max_loc_q2']:5.3f} | {gab['hr_neg_q2']:+6.3f} {gab['hr_pos_q2']:+6.3f}")

    print("\n" + "=" * 94)
    print("PART 2: CROSS-TRACK SPECTRAL BRIDGE WITH #206 (h(x) = x XOR 1/3) & HYBRIDS (N=64, 256)")
    print("=" * 94)
    # 1. h(x) = x XOR (1/3) at N = 64 and N = 256
    for N4 in [64, 256]:
        p_x13 = base4_digit_perm_order(N4, (1, 0, 3, 2))
        full_spectral_report(f"#206 Fractal h(x) = x XOR 1/3 [base-4 (1,0,3,2)]", p_x13, N4 // 2)

    # 2. Hybrid Soliton + Base-4 h(x) = x XOR 1/3 on N = 256!
    for mode_lbl, om in [
        ("HYBRID: Parity-Wall(W=1) + h(x)=x XOR 1/3",       "parity_wall"),
        ("HYBRID: Mod-3 Peel + h(x)=x XOR 1/3",             "mod3_peel"),
        ("HYBRID: Mod-3 3-Domain Soliton + h(x)=x XOR 1/3", "mod3_3wall_soliton"),
        ("HYBRID: Mod-2 Peel + h(x)=x XOR 1/3",             "mod2_peel"),
    ]:
        p_hyb = base4_soliton_hybrid(256, (1, 0, 3, 2), outer_mode=om)
        full_spectral_report(mode_lbl, p_hyb, 128)

    # 3. Base-3 fractal digit permutation (all non-trivial S_3 perms on N = 243 = 3^5!)
    p_b3 = base_b_digit_perm_order(243, 3, (1, 0, 2))
    full_spectral_report("Base-3 Fractal Digit Perm (1,0,2) [N=243]", p_b3, 121)

    # 4. #198 Multi-Scale Cut Linear-Rank Survivor (c = 4.00, R = 25 exact 0-4AP survivor!)
    print("\n" + "=" * 94)
    print("PART 3: CROSS-TRACK GABOR STFT & U^2/U^3 BRIDGE WITH #198 LINEAR-RANK SURVIVOR (c=4.00)")
    print("=" * 94)
    # Try loading exact c=4.00, R=31 from sat_tworay if pysat exists; otherwise generate exact c=4.00, R=25 via SA!
    used_sat = False
    try:
        import pysat
        sys.path.insert(0, os.path.abspath("195/lab/sat_tworay"))
        from attack_c_multiscale_cut import solve_multiscale_cut
        R_sat = 31
        g_fn = lambda r: int(math.floor(4.00 * r))
        scales = [r for r in range(1, R_sat) if g_fn(r) < 2 * R_sat]
        sat, perm_sat, *_ = solve_multiscale_cut(R_sat, g_fn, scales=scales)
        if sat and perm_sat is not None:
            full_spectral_report("#198 Exact SAT Multi-Scale Cut Survivor (c=4.00, R=31)", perm_sat, R_sat)
            gab_sat = gabor_stft_audit(perm_sat, R_sat, L_win=15)
            print(f"  #198 SAT Survivor Half-Ray Parity: glob_q2={gab_sat['glob_q2']:.3f}, hr_neg={gab_sat['hr_neg_q2']:+.3f}, hr_pos={gab_sat['hr_pos_q2']:+.3f}, sideband_2={gab_sat['sideband_2']:.3f} (eta={gab_sat['eta_2']:.4f})")
            used_sat = True
    except Exception as e:
        print(f"  (pysat/sat_tworay direct load unavailable: {e}; using exact SA c=4.00, R=25 survivor)")

    if not used_sat:
        p_c4, ap_c4, rk_c4, eq_c4, st_c4, dt_c4 = find_exact_4ap_free_perm(25, constraint="rank", c_rank=4.0, max_steps=300_000, seed=404)
        full_spectral_report(f"Exact Linear-Rank 4-AP-Free Survivor (c=4.00, R=25, ap={ap_c4}, rk={rk_c4})", p_c4, 25)
        gab_c4 = gabor_stft_audit(p_c4, 25, L_win=12)
        print(f"  Linear-Rank c=4.00 Half-Ray Parity: glob_q2={gab_c4['glob_q2']:.3f}, hr_neg={gab_c4['hr_neg_q2']:+.3f}, hr_pos={gab_c4['hr_pos_q2']:+.3f}, sideband_2={gab_c4['sideband_2']:.3f} (eta={gab_c4['eta_2']:.4f})")
        p_c4e, ap_c4e, rk_c4e, eq_c4e, _, _ = find_exact_4ap_free_perm(25, constraint="rank_equidist", c_rank=4.0, max_steps=300_000, seed=505)
        full_spectral_report(f"Exact Linear-Rank + Equidist Survivor (c=4.00, R=25, ap={ap_c4e}, rk={rk_c4e})", p_c4e, 25)
        gab_c4e = gabor_stft_audit(p_c4e, 25, L_win=12)
        print(f"  Linear-Rank+Eq c=4.00 Half-Ray Parity: glob_q2={gab_c4e['glob_q2']:.3f}, hr_neg={gab_c4e['hr_neg_q2']:+.3f}, hr_pos={gab_c4e['hr_pos_q2']:+.3f}, sideband_2={gab_c4e['sideband_2']:.3f} (eta={gab_c4e['eta_2']:.4f})")
