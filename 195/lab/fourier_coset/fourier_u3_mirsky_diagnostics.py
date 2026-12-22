"""
Experiment Suite 3: Exact Fourier U^2, Gowers U^3, Coset-Bias, and Mirsky Poset
Diagnostics on Near-Extremal & Exact Monotone-4-AP-Free Permutations of [-R, R]!

Goals:
1. Generate EXACT monotone-4-AP-free permutations of [-R, R] for R = 20, 40, 80, 150
   (N = 41, 81, 161, 301) via fast O(N)-delta incremental Simulated Annealing / Local Search:
   (a) Unconstrained exact 4-AP-free permutations of [-R, R] (starting from random!)
   (b) RANK-CONSTRAINED exact 4-AP-free permutations of [-R, R] (enforcing T(r) <= c*r on prefix!)
   (c) MOD-2 & MOD-3 EQUIDISTRIBUTED exact 4-AP-free permutations of [-R, R] (directly testing
       Case C of the Coset-Bias Contraction Lemma: if you FORBID U^2 modular bias on the
       first half / quantile slices, CAN a 4-AP-free permutation still exist, and WHAT does
       its Fourier U^2 vs Gowers U^3 spectrum look like?!)
2. Compute EXACT harmonic & order-theoretic invariants on m=4 quantile arrival slices B_1..B_4:
   - Exact Fourier U^2 norm ||g_i||_{U^2(Z/PZ)} and L^infty Fourier peak ||hat{g_i}||_infty
     (embedded in prime P > 6R to avoid wrap-around)
   - Top Fourier frequencies xi/P (are they rational p/q like 1/2, 1/3, 1/4, or irrational Bohr?)
   - Exact Gowers U^3 norm ||g_i||_{U^3(Z/PZ)} via batched FFT:
       ||g||_{U^3}^8 = E_h ||Delta_h g||_{U^2}^4
   - Ratio ||g_i||_{U^3} / ||g_i||_{U^2} and quadratic-phase correlation max_{a,b} |<g_i, e(ax^2+bx)>|
   - Coset biases alpha_{q,c} for q = 2, 3, ..., 12
   - Mirsky height h_f(x) and dual depth d_f(x) 2D poset embedding Phi_f(x) = (h_f(x), d_f(x)):
     * Verify every layer A_r and B_s is 4-AP-free
     * Layer count R_max, S_max, max layer size, and Gowers U^2 & U^3 norms on the Mirsky layers A_r!
       (Directly bridging Structural Hole #2: order-theory <-> spectral-fourier!)
"""

import math
import random
import time
import numpy as np


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def next_prime(n):
    p = max(2, n)
    while not is_prime(p):
        p += 1
    return p


def find_exact_4ap_free_perm(R, constraint="none", c_rank=4.0, max_steps=1_500_000, seed=42):
    """
    Fast O(N)-delta incremental Simulated Annealing for monotone-4-AP-free permutations of [-R, R].
    Represent state by `pos[idx]` = arrival time of integer `idx - R` (for idx in 0..N-1),
    where `pos` is a permutation of 0..N-1.
    Wait: swapping the arrival times of two integers u, v (i.e. swapping pos[u] and pos[v])
    only affects 4-APs containing u or v!
    How many 4-APs in [0..N-1] contain a given index u?
      - u as 1st term: d = 1 .. (N-1-u)//3
      - u as 2nd term: d = 1 .. min(u, (N-1-u)//2)
      - u as 3rd term: d = 1 .. min(u//2, N-1-u)
      - u as 4th term: d = 1 .. u//3
    Total <= 4 * N / 3 ~ 400 for N = 301!
    We can compute the EXACT delta in a few microseconds using pure Python lists (faster than NumPy
    for small loops of size ~300)!
    Constraints:
      - "none": unconstrained exact monotone-4-AP-free permutation of [-R, R]
      - "rank": also penalize violations of pos[idx] > c_rank * |idx - R| (for |idx - R| >= 4)
      - "equidist": penalize mod-2, mod-3, mod-4 coset bias on EVERY quantile slice B_0, B_1, B_2, B_3!
      - "rank_equidist": BOTH rank constraint AND mod-2, mod-3, mod-4 equidistribution!
    """
    rng = random.Random(seed)
    N = 2 * R + 1

    # Precompute all 4-APs as tuples (a, b, c, d) with a < b < c < d, and incident list per index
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

    # Initialize random permutation pos[0..N-1]
    pos = list(range(N))
    rng.shuffle(pos)

    # For rank constraint: max allowed arrival time for each index u (integer x = u - R)
    max_pos = [N - 1] * N
    if constraint in ("rank", "rank_equidist"):
        for u in range(N):
            r = abs(u - R)
            if r == 0:
                max_pos[u] = min(N - 1, int(math.ceil(c_rank * 2)))
            else:
                max_pos[u] = min(N - 1, int(math.ceil(c_rank * r)))

    # Initial AP violations
    ap_viol = [0] * len(aps)
    n_ap = 0
    for idx, (a, b, c, e) in enumerate(aps):
        pa, pb, pc, pe = pos[a], pos[b], pos[c], pos[e]
        if (pa < pb < pc < pe) or (pa > pb > pc > pe):
            ap_viol[idx] = 1
            n_ap += 1

    # Rank violation energy
    def rank_pen_u(u, p):
        ex = p - max_pos[u]
        return ex if ex > 0 else 0

    n_rank = sum(rank_pen_u(u, pos[u]) for u in range(N)) if constraint in ("rank", "rank_equidist") else 0

    # Equidistribution energy on 4 quantile slices for q in (2, 3, 4)
    use_eq = constraint in ("equidist", "rank_equidist")
    n_slices = 4
    qs = (2, 3, 4)
    # counts[s][q_idx][rem]
    slice_of = [min(n_slices - 1, (p * n_slices) // N) for p in range(N)]
    slice_sizes = [0] * n_slices
    for s in slice_of:
        slice_sizes[s] += 1
    rem_u = [[(u - R) % q for q in qs] for u in range(N)]
    counts = [[[0] * q for q in qs] for _ in range(n_slices)]
    for u in range(N):
        s = slice_of[pos[u]]
        for qi, q in enumerate(qs):
            counts[s][qi][rem_u[u][qi]] += 1

    def eq_energy_from_counts():
        e = 0.0
        for s in range(n_slices):
            sz = slice_sizes[s]
            for qi, q in enumerate(qs):
                target = sz / q
                for r in range(q):
                    diff = counts[s][qi][r] - target
                    # Allow +/- 1 rounding slack for exact integer counts
                    ad = abs(diff) - 1.0
                    if ad > 0:
                        e += ad * ad
        return e

    eq_e = eq_energy_from_counts() if use_eq else 0.0

    # Weights
    W_AP = 1.0
    W_RANK = 2.0
    W_EQ = 1.5

    def total_energy(ap, rk, eq):
        return W_AP * ap + W_RANK * rk + W_EQ * eq

    cur_E = total_energy(n_ap, n_rank, eq_e)
    best_ap = n_ap
    best_E = cur_E
    best_pos = pos[:]

    T0 = 4.0
    T1 = 0.04
    t0 = time.time()

    # Keep list of currently violated APs to focus moves when n_ap is small!
    for step in range(max_steps):
        if n_ap == 0 and n_rank == 0 and eq_e < 1e-9:
            break

        # 50% of time when n_ap > 0, pick u from a random violated AP (actually scan or random u)
        # Picking random u, v is super fast; when n_ap < 50, bias u to be in a violated AP
        if step % 2 == 0 and 0 < n_ap < 80:
            # Find a random violated AP quickly by sampling
            u = rng.randrange(N)
            # Check if u has any violated incident AP; if not, try 4 times
            for _ in range(4):
                if any(ap_viol[idx] for idx in inc[u]):
                    break
                u = rng.randrange(N)
        else:
            u = rng.randrange(N)
        v = rng.randrange(N)
        if u == v:
            continue

        pu, pv = pos[u], pos[v]
        # Swap pos[u] <-> pos[v]
        pos[u], pos[v] = pv, pu

        # Incremental AP delta
        d_ap = 0
        # Fast loop without allocating large set: check inc[u], then inc[v] skipping shared
        # Note: u and v share at most 6 4-APs! So checking if v in tuple is O(1) and ZERO allocations!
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

        # Incremental rank delta
        d_rk = 0
        if constraint in ("rank", "rank_equidist"):
            d_rk = (rank_pen_u(u, pv) + rank_pen_u(v, pu)) - (rank_pen_u(u, pu) + rank_pen_u(v, pv))

        # Incremental eq delta
        d_eq = 0.0
        if use_eq:
            su, sv = slice_of[pu], slice_of[pv]
            if su != sv:
                ru_list, rv_list = rem_u[u], rem_u[v]
                old_eq_part = 0.0
                new_eq_part = 0.0
                for qi, q in enumerate(qs):
                    ru, rv = ru_list[qi], rv_list[qi]
                    if ru == rv:
                        continue
                    t_su = slice_sizes[su] / q
                    t_sv = slice_sizes[sv] / q
                    c_su_ru = counts[su][qi][ru]
                    c_su_rv = counts[su][qi][rv]
                    c_sv_ru = counts[sv][qi][ru]
                    c_sv_rv = counts[sv][qi][rv]
                    for val, t in ((c_su_ru, t_su), (c_su_rv, t_su), (c_sv_ru, t_sv), (c_sv_rv, t_sv)):
                        ad = abs(val - t) - 1.0
                        if ad > 0:
                            old_eq_part += ad * ad
                    for val, t in ((c_su_ru - 1, t_su), (c_su_rv + 1, t_su), (c_sv_ru + 1, t_sv), (c_sv_rv - 1, t_sv)):
                        ad = abs(val - t) - 1.0
                        if ad > 0:
                            new_eq_part += ad * ad
                d_eq = new_eq_part - old_eq_part

        dE = W_AP * d_ap + W_RANK * d_rk + W_EQ * d_eq
        frac = step / max_steps
        T = T0 * ((T1 / T0) ** frac)
        if dE <= 0.0 or rng.random() < math.exp(-dE / T):
            # Accept
            n_ap += d_ap
            n_rank += d_rk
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
            if use_eq:
                su, sv = slice_of[pu], slice_of[pv]
                if su != sv:
                    for qi in range(len(qs)):
                        ru, rv = rem_u[u][qi], rem_u[v][qi]
                        if ru != rv:
                            counts[su][qi][ru] -= 1
                            counts[su][qi][rv] += 1
                            counts[sv][qi][ru] += 1
                            counts[sv][qi][rv] -= 1
            if cur_E < best_E:
                best_E = cur_E
                best_ap = n_ap
                best_pos = pos[:]
        else:
            # Reject
            pos[u], pos[v] = pu, pv

    dt = time.time() - t0
    # Convert pos[u] -> perm_vals[t] = u - R
    perm_vals = [0] * N
    for u, p in enumerate(best_pos):
        perm_vals[p] = u - R
    return perm_vals, best_ap, n_rank, eq_e, step + 1, dt


def compute_u2_u3_exact(indicator_on_interval, P):
    """
    Given a real-valued balanced function g on [0..N-1] (already zero-mean on [0..N-1]),
    embed into Z/PZ (zero-padded to length P, prime P > 3*N) and compute:
      - Exact ||g||_{U^2(Z/PZ)} = ( (1/P) sum_xi |hat{g}(xi)|^4 / P^3 )^{1/4}
        Wait: normalize consistently! Standard additive combinatorics normalization on Z/PZ:
          hat{g}(xi) = E_{x in Z/PZ} g(x) e(-xi*x/P) = (1/P) * np.fft.fft(g)[xi]
          ||g||_{U^2(Z/PZ)}^4 = sum_{xi in Z/PZ} |hat{g}(xi)|^4
                              = E_{x, h1, h2} g(x) g(x+h1) g(x+h2) g(x+h1+h2)
          ||g||_{U^3(Z/PZ)}^8 = E_{h in Z/PZ} ||Delta_h g||_{U^2(Z/PZ)}^4
                              where Delta_h g(x) = g(x) * g((x+h) mod P).
      - Also normalize by the support indicator norm ||1_{[0..N-1]}||_{U^k} so values are O(1)
        scale-free (independent of zero-padding ratio N/P)!
    """
    N = len(indicator_on_interval)
    g = np.zeros(P, dtype=np.float64)
    g[:N] = indicator_on_interval

    # U^2 norm
    g_hat = np.fft.fft(g) / P
    u2_4 = float(np.sum(np.abs(g_hat) ** 4))
    u2 = u2_4 ** 0.25

    # Top Fourier frequencies (excluding DC xi=0, symmetric xi and P-xi)
    mags = np.abs(g_hat)
    half_P = P // 2 + 1
    top_idx = np.argsort(mags[1:half_P])[::-1][:5] + 1
    top_freqs = [(int(xi), float(xi) / P, float(mags[xi] * P / N)) for xi in top_idx]
    linf_fourier = float(np.max(mags[1:half_P]) * P / N)

    # Exact U^3 norm via batched FFT over all h = 0..P-1!
    # Build matrix M[h, x] = g[x] * g[(x + h) % P] of shape (P, P)
    idx_x = np.arange(P)
    idx_h = np.arange(P)[:, None]
    shifted = g[(idx_x[None, :] + idx_h) % P]
    delta = g[None, :] * shifted  # (P, P)
    delta_hat = np.fft.fft(delta, axis=1) / P
    u2_4_each_h = np.sum(np.abs(delta_hat) ** 4, axis=1)
    u3_8 = float(np.mean(u2_4_each_h))
    u3 = u3_8 ** 0.125

    # Reference support norm ||1_{[0..N-1]}||_{U^2} and ||1_{[0..N-1]}||_{U^3}
    ind = np.zeros(P, dtype=np.float64)
    ind[:N] = 1.0
    ind_hat = np.fft.fft(ind) / P
    ref_u2 = float(np.sum(np.abs(ind_hat) ** 4)) ** 0.25
    ind_shift = ind[(idx_x[None, :] + idx_h) % P]
    ind_delta_hat = np.fft.fft(ind[None, :] * ind_shift, axis=1) / P
    ref_u3 = float(np.mean(np.sum(np.abs(ind_delta_hat) ** 4, axis=1))) ** 0.125

    # Quadratic-phase correlation: max_{a in 1..P-1, b in 0..P-1} |E_{x<N} g(x) e((a x^2 + b x)/P)|
    # Vectorized via FFT over b for every a = 1..P-1!
    x_arr = np.arange(P, dtype=np.int64)
    x2_mod = (x_arr * x_arr) % P
    a_arr = np.arange(1, P)[:, None]
    phases = np.exp(-2j * np.pi * ((a_arr * x2_mod[None, :]) % P) / P)
    quad_prod = phases * g[None, :]  # (P-1, P)
    quad_fft = np.abs(np.fft.fft(quad_prod, axis=1)) / N
    best_flat = int(np.argmax(quad_fft))
    best_a = best_flat // P + 1
    best_b = best_flat % P
    max_quad_corr = float(quad_fft[best_a - 1, best_b])

    return {
        "u2_raw": u2,
        "u3_raw": u3,
        "u2_norm": u2 / ref_u2,
        "u3_norm": u3 / ref_u3,
        "ratio_u3_u2": (u3 / ref_u3) / (u2 / ref_u2 + 1e-12),
        "linf_fourier": linf_fourier,
        "top_freqs": top_freqs,
        "max_quad_corr": max_quad_corr,
        "best_quad_ab": (best_a, best_b, P),
    }


def compute_mirsky_poset(perm_vals):
    """
    Compute exact Mirsky height h_f(x) (longest strictly increasing subsequence ending at x)
    and dual depth d_f(x) (longest strictly decreasing subsequence ending at x) for perm_vals.
    Also verify 4-AP-freeness of every layer A_r = {x : h_f(x) = r} and B_s = {x : d_f(x) = s}.
    """
    import bisect
    N = len(perm_vals)
    # Height h_f(x): patience sorting on perm_vals
    tails_inc = []
    h = [0] * N
    for i, x in enumerate(perm_vals):
        k = bisect.bisect_left(tails_inc, x)
        if k == len(tails_inc):
            tails_inc.append(x)
        else:
            tails_inc[k] = x
        h[i] = k + 1

    # Dual depth d_f(x): patience sorting on -perm_vals
    tails_dec = []
    d = [0] * N
    for i, x in enumerate(perm_vals):
        nx = -x
        k = bisect.bisect_left(tails_dec, nx)
        if k == len(tails_dec):
            tails_dec.append(nx)
        else:
            tails_dec[k] = nx
        d[i] = k + 1

    # Check injectivity of (h(x), d(x))
    pairs = set(zip(h, d))
    injective = (len(pairs) == N)

    # Group into layers A_r and B_s
    layers_A = {}
    layers_B = {}
    for i, x in enumerate(perm_vals):
        layers_A.setdefault(h[i], []).append(x)
        layers_B.setdefault(d[i], []).append(x)

    def has_4ap_set(S):
        st = set(S)
        sl = sorted(st)
        m = len(sl)
        for i in range(m):
            a = sl[i]
            for j in range(i + 1, m):
                diff = sl[j] - a
                if (a + 2 * diff) in st and (a + 3 * diff) in st:
                    return True
        return False

    a_4ap_bad = sum(1 for S in layers_A.values() if has_4ap_set(S))
    b_4ap_bad = sum(1 for S in layers_B.values() if has_4ap_set(S))
    max_A = max(len(S) for S in layers_A.values())
    max_B = max(len(S) for S in layers_B.values())
    return {
        "n_layers_A": len(layers_A),
        "n_layers_B": len(layers_B),
        "max_A": max_A,
        "max_B": max_B,
        "injective": injective,
        "a_4ap_bad": a_4ap_bad,
        "b_4ap_bad": b_4ap_bad,
        "layers_A": layers_A,
        "layers_B": layers_B,
        "h": h,
        "d": d,
    }


def analyze_permutation(name, perm_vals, R):
    N = 2 * R + 1
    assert len(perm_vals) == N
    P = next_prime(3 * N + 2)

    # Verify exact 4-AP count
    pos = np.empty(N, dtype=np.int64)
    for t, x in enumerate(perm_vals):
        pos[x + R] = t
    n4 = 0
    for d in range(1, (N - 1) // 3 + 1):
        p0, p1, p2, p3 = pos[:N - 3*d], pos[d:N - 2*d], pos[2*d:N - d], pos[3*d:]
        n4 += int(np.sum(((p0 < p1) & (p1 < p2) & (p2 < p3)) | ((p0 > p1) & (p1 > p2) & (p2 > p3))))

    # Rank ratios T(r)/r over r in [R//4, R//2] and [R//2, R]
    cur_max = 0
    r_mid = []
    r_hi = []
    for r in range(0, R + 1):
        cur_max = max(cur_max, int(pos[R + r]), int(pos[R - r]))
        if R // 4 <= r <= R // 2 and r > 0:
            r_mid.append(cur_max / r)
        if R // 2 <= r <= R and r > 0:
            r_hi.append(cur_max / r)
    max_tr_mid = max(r_mid) if r_mid else 0.0

    # 4 equal arrival slices B_0, B_1, B_2, B_3
    m = 4
    slice_stats = []
    for s in range(m):
        lo_t = (s * N) // m
        hi_t = ((s + 1) * N) // m
        ind = np.zeros(N, dtype=np.float64)
        for t in range(lo_t, hi_t):
            ind[perm_vals[t] + R] = 1.0
        g = ind - np.mean(ind)
        st = compute_u2_u3_exact(g, P)
        slice_stats.append(st)

    max_u2 = max(st["u2_norm"] for st in slice_stats)
    max_u3 = max(st["u3_norm"] for st in slice_stats)
    avg_ratio = float(np.mean([st["ratio_u3_u2"] for st in slice_stats]))
    max_linf = max(st["linf_fourier"] for st in slice_stats)
    max_quad = max(st["max_quad_corr"] for st in slice_stats)
    best_slice_idx = int(np.argmax([st["u3_norm"] for st in slice_stats]))
    top_f = slice_stats[best_slice_idx]["top_freqs"][:3]

    # Coset biases on first half prefix P_{N/2} for q = 2..12
    half = perm_vals[:N // 2]
    nh = len(half)
    biases = {}
    for q in range(2, 13):
        cnts = [0] * q
        for x in half:
            cnts[x % q] += 1
        biases[q] = max(abs(c / nh - 1.0 / q) for c in cnts)

    # Mirsky poset + Gowers U^2/U^3 on the LARGEST Mirsky layer A_r!
    mir = compute_mirsky_poset(perm_vals)
    # Pick largest Mirsky layer A_r
    biggest_r = max(mir["layers_A"], key=lambda k: len(mir["layers_A"][k]))
    big_A = mir["layers_A"][biggest_r]
    ind_A = np.zeros(N, dtype=np.float64)
    for x in big_A:
        ind_A[x + R] = 1.0
    g_A = ind_A - np.mean(ind_A)
    mir_spec = compute_u2_u3_exact(g_A, P)

    print(f"\n[{name}] (R={R}, N={N}, P={P})")
    print(f"  4-APs = {n4} | max T(r)/r [R/4..R/2] = {max_tr_mid:.3f}")
    print(f"  4-Slice Harmonic Spectrum (max across B_0..B_3):")
    print(f"    ||g||_U2(norm) = {max_u2:.4f} | ||g||_U3(norm) = {max_u3:.4f} | U3/U2 = {avg_ratio:.3f}")
    print(f"    ||hat g||_inf  = {max_linf:.4f} | max QuadCorr   = {max_quad:.4f}")
    top_str = ", ".join([f"{xi}/{P}({f:.3f}):{mag:.3f}" for xi, f, mag in top_f])
    print(f"    Top U^2 freqs (slice {best_slice_idx}): {top_str}")
    print(f"  Coset Bias max|alpha-1/q| (first half):")
    print(f"    q=2:{biases[2]:.3f}  q=3:{biases[3]:.3f}  q=4:{biases[4]:.3f}  q=5:{biases[5]:.3f}  q=6:{biases[6]:.3f}  q=8:{biases[8]:.3f}  q=9:{biases[9]:.3f}  q=12:{biases[12]:.3f}")
    print(f"  Mirsky Poset Phi_f = (h_f, d_f): layers(A,B)=({mir['n_layers_A']},{mir['n_layers_B']}) | max|A_r|={mir['max_A']}, max|B_s|={mir['max_B']} | inj={mir['injective']} | layer4APs=({mir['a_4ap_bad']},{mir['b_4ap_bad']})")
    print(f"    Largest Mirsky Layer A_{biggest_r} (size {len(big_A)}, density {len(big_A)/N:.3f}): U2={mir_spec['u2_norm']:.4f}, U3={mir_spec['u3_norm']:.4f}, U3/U2={mir_spec['ratio_u3_u2']:.3f}, QuadCorr={mir_spec['max_quad_corr']:.4f}")
    return {
        "name": name, "R": R, "n4": n4, "max_tr_mid": max_tr_mid,
        "max_u2": max_u2, "max_u3": max_u3, "avg_ratio": avg_ratio,
        "max_linf": max_linf, "max_quad": max_quad, "biases": biases,
        "mir_layers": (mir["n_layers_A"], mir["n_layers_B"]),
        "mir_max": (mir["max_A"], mir["max_B"]),
        "mir_spec": mir_spec,
    }


def parity_split_perm(R):
    def rec(m):
        if m <= 1:
            return list(range(m))
        return [2 * x for x in rec((m + 1) // 2)] + [2 * x + 1 for x in rec(m // 2)]
    return [i - R for i in rec(2 * R + 1)]


if __name__ == "__main__":
    print("=" * 80)
    print("EXPERIMENT SUITE 3: EXACT FOURIER U^2, GOWERS U^3 & MIRSKY DIAGNOSTICS")
    print("=" * 80)

    # First run R = 20 (N = 41), R = 40 (N = 81), R = 80 (N = 161) across:
    #   1. Random baseline
    #   2. Pure modular U^2 parity-split (0 4-APs)
    #   3. SA Unconstrained exact 4-AP-free
    #   4. SA Equidistributed (mod 2,3,4 FORBIDDEN!) exact 4-AP-free
    #   5. SA Rank-constrained (T(r) <= 3.8r or 4.5r) + Equidistributed!
    for R, steps in [(20, 300_000), (40, 600_000), (80, 1_200_000)]:
        print("\n" + "#" * 80)
        print(f"RADIUS R = {R} (N = {2*R+1})")
        print("#" * 80)
        N = 2 * R + 1

        # 1. Random baseline
        rng = random.Random(1000 + R)
        rp = list(range(-R, R + 1))
        rng.shuffle(rp)
        analyze_permutation("Baseline: Random perm", rp, R)

        # 2. Pure modular parity-split
        analyze_permutation("Reference: Parity-Split (pure U^2)", parity_split_perm(R), R)

        # 3. SA Unconstrained
        perm_u, ap_u, _, _, st_u, dt_u = find_exact_4ap_free_perm(R, constraint="none", max_steps=steps, seed=42 + R)
        print(f"  [SA unconstrained finished in {st_u} steps, {dt_u:.2f}s, best_ap={ap_u}]")
        analyze_permutation("SA Exact 4-AP-Free (unconstrained)", perm_u, R)

        # 4. SA Equidistributed (mod 2, 3, 4 FORCED uniform on ALL 4 slices!)
        perm_eq, ap_eq, _, eq_e, st_eq, dt_eq = find_exact_4ap_free_perm(R, constraint="equidist", max_steps=steps, seed=142 + R)
        print(f"  [SA equidist finished in {st_eq} steps, {dt_eq:.2f}s, best_ap={ap_eq}, eq_e={eq_e:.2f}]")
        analyze_permutation("SA Exact 4-AP-Free (MOD-2,3,4 EQUIDIST!)", perm_eq, R)

        # 5. SA Rank-Constrained (T(r) <= 4.0*r) + Equidistributed!
        perm_re, ap_re, rk_re, eq_re, st_re, dt_re = find_exact_4ap_free_perm(R, constraint="rank_equidist", c_rank=4.0, max_steps=steps, seed=242 + R)
        print(f"  [SA rank+equidist finished in {st_re} steps, {dt_re:.2f}s, best_ap={ap_re}, rk={rk_re}, eq={eq_re:.2f}]")
        analyze_permutation("SA 4-AP-Free (RANK<=4.0r + MOD-2,3,4 EQUIDIST!)", perm_re, R)
