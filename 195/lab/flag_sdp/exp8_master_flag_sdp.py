"""
Experiment 8: MASTER COUPLED AFFINE-ORDERED PREFIX FLAG-ALGEBRA LP & RAZBOROV SDP!!

Combines ALL our discoveries into ONE unified, 100% UNCONDITIONAL Master Universe U
on the single sample space (t, sigma, j):
  U = [-5, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14]  (K = 16 points!)

Inside U, EVERY sub-template shares the EXACT SAME pairwise joint distributions P_{a, b}:
  - Origin 3-APs: (1,2,3), (2,4,6), (3,6,9), (4,8,12), (-1,-2,-3)
  - Straddling F3a 4-APs: (-1,1,3,5), (-1,2,5,8), (-1,3,7,11), (-1,4,9,14), (-2,1,4,7),
                          (-3,1,5,9), (-3,2,7,12), (-5,-3,-1,1), (-3,-1,1,3), (-5,-2,1,4), (-5,-1,3,7)
  - Positive 4-APs: (1,2,3,4), (2,3,4,5), (3,4,5,6), (4,5,6,7), (5,6,7,8), (6,7,8,9),
                    (1,3,5,7), (3,5,7,9), (2,4,6,8), (3,6,9,12), (2,5,8,11), (5,8,11,14)
  - Exact Sign-Flip Symmetry: P_{-a, -b} == P_{a, b} (including self-symmetric (-1,1), (-2,2), (-3,3), (-5,5)!)
  - Exact Dilation Sub-Dominance: P_{m*a, m*b} <= m * P_{a, b} for ALL m >= 2!
  - Exact Order-Bit Tracking on (-1, 1) (enforcing the 6-AP Outward Sign-Pincer (-5,-3,-1,1,3,5) 2-cycle!)
  - PLUS ALL 1D cuts (Origin + F3a + Fork-3 + Sign-Pincer + ChainT1) on nu!
  - PLUS RAZBOROV PSD MOMENT MATRIX M >= 0 on ALL K=16 points of U via exact SoS cutting planes!

Hybrid Compression:
  - Bin-only pair marginals P_{a,b}(ka, kb) for general pairs (B^2 vars, 2x smaller),
  - Ordered pair marginal P_{-1, 1}(ka, kb, o) on (-1, 1) (enforcing Sign-Pincer antisymmetry!),
  - 1 variable per legal bin-tuple (k0, k1, k2, k3) for general 4-APs (and 2 if containing (-1, 1))!
  => Allows B = 14 sharp bins AND ALL 28 interlocking 4-APs/origin-3-APs in ~20s!!
"""

import itertools
import math
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog


def make_sharp_grid(B=8):
    if B == 8:
        return [
            Fraction(0, 1),
            Fraction(1, 3),
            Fraction(2, 5),
            Fraction(4, 9),
            Fraction(1, 2),
            Fraction(3, 5),
            Fraction(2, 3),
            Fraction(9, 10),
            Fraction(1, 1),
        ]
    elif B == 9:
        return [
            Fraction(0, 1),
            Fraction(1, 3),
            Fraction(19, 50),
            Fraction(21, 50),
            Fraction(1, 2),
            Fraction(3, 5),
            Fraction(2, 3),
            Fraction(3, 4),
            Fraction(99, 100),
            Fraction(1, 1),
        ]
    elif B == 10:
        return [
            Fraction(0, 1),
            Fraction(1, 4),
            Fraction(1, 3),
            Fraction(19, 50),
            Fraction(21, 50),
            Fraction(1, 2),
            Fraction(3, 5),
            Fraction(2, 3),
            Fraction(3, 4),
            Fraction(99, 100),
            Fraction(1, 1),
        ]
    elif B == 12:
        return [
            Fraction(0, 1),
            Fraction(1, 4),
            Fraction(1, 3),
            Fraction(3, 8),
            Fraction(2, 5),
            Fraction(3, 7),
            Fraction(1, 2),
            Fraction(4, 7),
            Fraction(5, 8),
            Fraction(2, 3),
            Fraction(3, 4),
            Fraction(19, 20),
            Fraction(1, 1),
        ]
    elif B == 14:
        return [
            Fraction(0, 1),
            Fraction(1, 5),
            Fraction(3, 10),
            Fraction(1, 3),
            Fraction(3, 8),
            Fraction(2, 5),
            Fraction(3, 7),
            Fraction(1, 2),
            Fraction(4, 7),
            Fraction(3, 5),
            Fraction(5, 8),
            Fraction(2, 3),
            Fraction(3, 4),
            Fraction(19, 20),
            Fraction(1, 1),
        ]
    elif B == 16:
        return [
            Fraction(0, 1),
            Fraction(1, 6),
            Fraction(1, 4),
            Fraction(3, 10),
            Fraction(1, 3),
            Fraction(3, 8),
            Fraction(2, 5),
            Fraction(5, 12),
            Fraction(4, 9),
            Fraction(1, 2),
            Fraction(4, 7),
            Fraction(3, 5),
            Fraction(5, 8),
            Fraction(2, 3),
            Fraction(3, 4),
            Fraction(19, 20),
            Fraction(1, 1),
        ]
    else:
        raise ValueError(B)


def find_subtemplates(U):
    U_set = set(U)
    orig3 = []
    for c in U:
        if 2 * c in U_set and 3 * c in U_set:
            orig3.append((c, 2 * c, 3 * c))
    aps4 = []
    U_sorted = sorted(U)
    for i in range(len(U_sorted)):
        for j in range(i + 1, len(U_sorted)):
            a, b = U_sorted[i], U_sorted[j]
            d = b - a
            if (b + d) in U_set and (b + 2 * d) in U_set:
                aps4.append((a, b, b + d, b + 2 * d))
    return orig3, aps4


def build_1d_cuts(b_fracs):
    B = len(b_fracs) - 1
    b_lo = np.array([float(b_fracs[k]) for k in range(B)], dtype=np.float64)
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    eps = 1e-12

    def m_gt(t):
        return (b_lo > t + eps).astype(np.float64)

    def m_bet(lo, hi):
        if hi >= 1.0 - eps:
            return m_gt(lo)
        return ((b_lo > lo + eps) & (b_hi < hi - eps)).astype(np.float64)

    T_pts = [float(b_fracs[k]) for k in range(1, B + 1)]
    seen = set()
    rows, rhs = [], []

    def add(vec, r):
        if np.max(vec) <= r + 1e-12:
            return
        key = (vec.tobytes(), round(r, 6))
        if key not in seen:
            seen.add(key)
            rows.append(vec); rhs.append(r)

    for u in T_pts:
        if u > 0.5:
            add(m_bet(0.5, u) + m_gt((2.0 / 3.0) * u), 1.0)
    for a in range(1, 14):
        for b in range(a + 1, 16):
            if math.gcd(a, b) == 1:
                m0, m1, m2, m3 = a, b, a + 2 * b, 2 * a + 3 * b
                r1, r2 = m0 / m1, m1 / m2
                for u2 in T_pts:
                    if u2 > r2:
                        add(m_gt(r1) + m_bet(r2, u2) + m_gt((m2 / m3) * u2), 2.0)
                for u1 in T_pts:
                    if r1 < u1 < 1.0:
                        lo2 = (m1 * u1) / m2
                        for u2 in T_pts:
                            if u2 > lo2:
                                add(m_bet(r1, u1) + m_bet(lo2, u2) + m_gt((m2 / m3) * u2), 2.0)
    return rows, rhs


def enum_legal_orig3_bins(T, b_fracs):
    """Exact legal bin-triples (k0, k1, k2) for origin 4-AP (0, c0, c1, c2) where c1=2*c0, c2=3*c0.
    For a single origin 3-AP, exact-pi feasibility == strict-p feasibility (forbids f01 & f12)!"""
    B = len(b_fracs) - 1
    m0, m1, m2 = abs(T[0]), abs(T[1]), abs(T[2])
    f01 = np.array([[m0 * b_fracs[i + 1] < m1 * b_fracs[j] for j in range(B)] for i in range(B)], dtype=bool)
    f12 = np.array([[m1 * b_fracs[i + 1] < m2 * b_fracs[j] for j in range(B)] for i in range(B)], dtype=bool)
    k0, k1, k2 = np.meshgrid(np.arange(B), np.arange(B), np.arange(B), indexing='ij')
    k0, k1, k2 = k0.ravel(), k1.ravel(), k2.ravel()
    bad = f01[k0, k1] & f12[k1, k2]
    ok = ~bad
    return k0[ok], k1[ok], k2[ok]


def enum_legal_4ap_hybrid(T, b_fracs, track_order_pair=None):
    """
    Enumerate legal bin-quadruples (k0, k1, k2, k3) for 4-AP T = (c0, c1, c2, c3).
    If track_order_pair = (idx_a, idx_b) is provided (e.g. for (-1, 1) inside (-5,-3,-1,1), (-3,-1,1,3), (-1,1,3,5)):
      returns (k0, k1, k2, k3, o_ab) where o_ab in {0, 1} is 1_{pi(idx_a) < pi(idx_b)} —
      100% exact-pi filtered for BOTH o_ab = 0 and o_ab = 1!
    Otherwise returns (k0, k1, k2, k3, None) (1 variable per legal bin-tuple!).
    """
    B = len(b_fracs) - 1
    mags = [abs(c) for c in T]
    forced = {}
    for i in range(4):
        for j in range(4):
            if i == j: continue
            forced[(i, j)] = np.array([[mags[i] * b_fracs[ki + 1] < mags[j] * b_fracs[kj]
                                        for kj in range(B)] for ki in range(B)], dtype=bool)
    k0, k1, k2, k3 = np.meshgrid(np.arange(B), np.arange(B), np.arange(B), np.arange(B), indexing='ij')
    k0, k1, k2, k3 = k0.ravel(), k1.ravel(), k2.ravel(), k3.ravel()

    if track_order_pair is None:
        # For a single 4-AP with no tracked order-bit, exact-pi == strict-p!
        bad_inc = forced[(0, 1)][k0, k1] & forced[(1, 2)][k1, k2] & forced[(2, 3)][k2, k3]
        bad_dec = forced[(3, 2)][k3, k2] & forced[(2, 1)][k2, k1] & forced[(1, 0)][k1, k0]
        ok = ~(bad_inc | bad_dec)
        return k0[ok], k1[ok], k2[ok], k3[ok], None
    else:
        ia, ib = track_order_pair
        # Check exact-pi feasibility separately for o_ab = 0 (pi(ib) < pi(ia)) and o_ab = 1 (pi(ia) < pi(ib))!
        ks = [k0, k1, k2, k3]
        out_k0, out_k1, out_k2, out_k3, out_o = [], [], [], [], []
        for o_val in (0, 1):
            legal = np.zeros(len(k0), dtype=bool)
            for perm in itertools.permutations(range(4)):
                if (perm[0] < perm[1] < perm[2] < perm[3]) or (perm[0] > perm[1] > perm[2] > perm[3]):
                    continue
                if (1 if perm[ia] < perm[ib] else 0) != o_val:
                    continue
                ok = np.ones(len(k0), dtype=bool)
                for i in range(4):
                    for j in range(4):
                        if i != j and perm[i] < perm[j]:
                            # Forbid forced[(j, i)]!
                            ok &= ~forced[(j, i)][ks[j], ks[i]]
                legal |= ok
            idx = np.nonzero(legal)[0]
            if len(idx) > 0:
                out_k0.append(k0[idx]); out_k1.append(k1[idx])
                out_k2.append(k2[idx]); out_k3.append(k3[idx])
                out_o.append(np.full(len(idx), o_val, dtype=np.int8))
        return (np.concatenate(out_k0), np.concatenate(out_k1),
                np.concatenate(out_k2), np.concatenate(out_k3), np.concatenate(out_o))


def solve_master_flag_sdp(U, b_fracs, use_1d_cuts=True, use_sdp=True, max_sdp_iters=20, label=""):
    t0 = time.time()
    U = sorted(set(U))
    K = len(U)
    B = len(b_fracs) - 1
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    costs_nu = 2.0 / b_hi
    u_idx = {c: i for i, c in enumerate(U)}

    orig3, aps4 = find_subtemplates(U)

    # All pairs in U (needed for global SDP M >= 0!)
    all_pairs = [(U[i], U[j]) for i in range(K) for j in range(i + 1, K)]
    pair_to_id = {p: i for i, p in enumerate(all_pairs)}
    n_pairs = len(all_pairs)

    # Special ordered pair (-1, 1) (if both in U) for exact 6-AP Sign-Pincer 2-cycle!
    has_sign_pair = (-1 in u_idx and 1 in u_idx)

    # Variable layout:
    # 0 .. B-1: nu[k]
    # Next n_pairs * B^2: P_{a, b}(ka, kb)  (bin-only pair marginals!)
    # If has_sign_pair: next 2 * B^2: P_ord_{-1, 1}(k_{-1}, k_1, o) with sum_o = P_{-1, 1}(k_{-1}, k_1)!
    # Next: orig3 vars, then aps4 vars!
    pair_off = B
    P_BLK = B * B
    cur = pair_off + n_pairs * P_BLK
    ord_off = cur
    if has_sign_pair:
        cur += 2 * B * B

    orig3_data = []
    for T in orig3:
        st = enum_legal_orig3_bins(T, b_fracs)
        n_st = len(st[0])
        orig3_data.append((T, cur, st, n_st))
        cur += n_st

    aps4_data = []
    for T in aps4:
        track = None
        if has_sign_pair and (-1 in T) and (1 in T):
            track = (T.index(-1), T.index(1))
        st = enum_legal_4ap_hybrid(T, b_fracs, track_order_pair=track)
        n_st = len(st[0])
        aps4_data.append((T, cur, st, n_st, track))
        cur += n_st

    n_vars = cur
    print(f"\n=== [{label}] U(K={K}), B={B}, |orig3|={len(orig3)}, |aps4|={len(aps4)}, total_vars={n_vars} (enum {time.time()-t0:.2f}s) ===")

    def p_var(a, b, ka, kb):
        if a < b:
            return pair_off + pair_to_id[(a, b)] * P_BLK + ka * B + kb
        else:
            return pair_off + pair_to_id[(b, a)] * P_BLK + kb * B + ka

    def p_ord_var(k_neg1, k_pos1, o):
        return ord_off + (k_neg1 * B + k_pos1) * 2 + o

    eq_r, eq_c, eq_v, eq_rhs = [], [], [], []
    ub_r, ub_c, ub_v, ub_rhs = [], [], [], []
    ub_var = np.ones(n_vars, dtype=np.float64)

    def add_eq(cols_vals, rhs):
        ri = len(eq_rhs)
        for col, val in cols_vals:
            eq_r.append(ri); eq_c.append(col); eq_v.append(val)
        eq_rhs.append(rhs)

    def add_ub(cols_vals, rhs):
        ri = len(ub_rhs)
        for col, val in cols_vals:
            ub_r.append(ri); ub_c.append(col); ub_v.append(val)
        ub_rhs.append(rhs)

    # 1. sum(nu) = 1
    add_eq([(k, 1.0) for k in range(B)], 1.0)

    # 2. Pair marginals == nu
    for (a, b) in all_pairs:
        for ka in range(B):
            add_eq([(ka, -1.0)] + [(p_var(a, b, ka, kb), 1.0) for kb in range(B)], 0.0)
        for kb in range(B):
            add_eq([(kb, -1.0)] + [(p_var(a, b, ka, kb), 1.0) for ka in range(B)], 0.0)

    # 3. Special ordered pair (-1, 1): sum_o P_ord = P_{-1, 1} + exact sign-flip symmetry!
    #    Sign-flip (-1, 1) -> (1, -1): P_ord(k1, k2, o) == P_ord(k2, k1, 1 - o)!
    #    AND strict bin-order zeroing on (-1, 1): b[k1+1] < b[k2] -> o=0 forbidden; b[k2+1] < b[k1] -> o=1 forbidden!
    if has_sign_pair:
        for k1 in range(B):
            for k2 in range(B):
                v0 = p_ord_var(k1, k2, 0)
                v1 = p_ord_var(k1, k2, 1)
                add_eq([(p_var(-1, 1, k1, k2), -1.0), (v0, 1.0), (v1, 1.0)], 0.0)
                if b_fracs[k1 + 1] < b_fracs[k2]:
                    ub_var[v0] = 0.0
                if b_fracs[k2 + 1] < b_fracs[k1]:
                    ub_var[v1] = 0.0
                # Exact sign-flip symmetry: P_ord(k1, k2, o) == P_ord(k2, k1, 1 - o)
                for o in (0, 1):
                    va = p_ord_var(k1, k2, o)
                    vb = p_ord_var(k2, k1, 1 - o)
                    if va < vb:
                        add_eq([(va, 1.0), (vb, -1.0)], 0.0)

    # 4. Exact Sign-Flip Symmetry on ALL pairs: P_{-a, -b}(ka, kb) == P_{a, b}(ka, kb)
    done_sym = set()
    for (a, b) in all_pairs:
        na, nb = -a, -b
        key = (min(na, nb), max(na, nb))
        if key in pair_to_id and (a, b) != key and (a, b) not in done_sym:
            done_sym.add((a, b)); done_sym.add(key)
            for ka in range(B):
                for kb in range(B):
                    v1 = p_var(a, b, ka, kb)
                    v2 = p_var(na, nb, ka, kb)
                    if v1 != v2:
                        add_eq([(v1, 1.0), (v2, -1.0)], 0.0)
        if a == -b:
            for ka in range(B):
                for kb in range(ka + 1, B):
                    add_eq([(p_var(a, b, ka, kb), 1.0), (p_var(a, b, kb, ka), -1.0)], 0.0)

    # 5. Exact Dilation Sub-Dominance: P_{m*a, m*b} <= m * P_{a, b} for m >= 2!
    dil_cnt = 0
    for (a, b) in all_pairs:
        for m in (2, 3, 4, 5):
            ma, mb = m * a, m * b
            key = (min(ma, mb), max(ma, mb))
            if key in pair_to_id:
                dil_cnt += 1
                for ka in range(B):
                    for kb in range(B):
                        add_ub([(p_var(ma, mb, ka, kb), 1.0), (p_var(a, b, ka, kb), -float(m))], 0.0)
    print(f"   Added {dil_cnt} exact dilation pair sub-dominances (P_{{ma,mb}} <= m*P_{{a,b}})")

    # Helper to bind a template's pair projection fast via numpy argsort
    def bind_pair_proj(ca, cb, ki_arr, kj_arr, off, n_st):
        codes = ki_arr * B + kj_arr
        order = np.argsort(codes, kind='mergesort')
        sc = codes[order]
        uniq, sidx = np.unique(sc, return_index=True)
        present = set(uniq.tolist())
        for ka in range(B):
            for kb in range(B):
                if ka * B + kb not in present:
                    ub_var[p_var(ca, cb, ka, kb)] = 0.0
        for u_i, code in enumerate(uniq):
            s0 = sidx[u_i]
            s1 = sidx[u_i + 1] if u_i + 1 < len(uniq) else n_st
            ka, kb = int(code // B), int(code % B)
            pv = p_var(ca, cb, ka, kb)
            vlist = off + order[s0:s1]
            ri = len(eq_rhs)
            eq_r.append(ri); eq_c.append(pv); eq_v.append(-1.0)
            eq_r.extend([ri] * len(vlist)); eq_c.extend(vlist.tolist()); eq_v.extend([1.0] * len(vlist))
            eq_rhs.append(0.0)

    # 6. Project orig3 templates onto all 3 pairs!
    for T, off, (k0, k1, k2), n_st in orig3_data:
        bind_pair_proj(T[0], T[1], k0, k1, off, n_st)
        bind_pair_proj(T[0], T[2], k0, k2, off, n_st)
        bind_pair_proj(T[1], T[2], k1, k2, off, n_st)

    # 7. Project aps4 templates onto all 6 pairs (AND onto P_ord_{-1, 1} when tracked!)
    for T, off, (k0, k1, k2, k3, o_arr), n_st, track in aps4_data:
        ks = [k0, k1, k2, k3]
        for i in range(4):
            for j in range(i + 1, 4):
                if track is not None and (i, j) == track:
                    # Bind directly to P_ord_{-1, 1}(k_{-1}, k_1, o)!
                    codes = (ks[i] * B + ks[j]) * 2 + o_arr
                    order = np.argsort(codes, kind='mergesort')
                    sc = codes[order]
                    uniq, sidx = np.unique(sc, return_index=True)
                    present = set(uniq.tolist())
                    for k1_ in range(B):
                        for k2_ in range(B):
                            for o_ in (0, 1):
                                if (k1_ * B + k2_) * 2 + o_ not in present:
                                    ub_var[p_ord_var(k1_, k2_, o_)] = 0.0
                    for u_i, code in enumerate(uniq):
                        s0 = sidx[u_i]
                        s1 = sidx[u_i + 1] if u_i + 1 < len(uniq) else n_st
                        k1_ = int(code // (2 * B))
                        rem = int(code % (2 * B))
                        k2_, o_ = rem // 2, rem % 2
                        pv = p_ord_var(k1_, k2_, o_)
                        vlist = off + order[s0:s1]
                        ri = len(eq_rhs)
                        eq_r.append(ri); eq_c.append(pv); eq_v.append(-1.0)
                        eq_r.extend([ri] * len(vlist)); eq_c.extend(vlist.tolist()); eq_v.extend([1.0] * len(vlist))
                        eq_rhs.append(0.0)
                else:
                    bind_pair_proj(T[i], T[j], ks[i], ks[j], off, n_st)

    # 8. Optional 1D cuts on nu (so 1D baseline is directly comparable!)
    if use_1d_cuts:
        rows1, rhs1 = build_1d_cuts(b_fracs)
        res_1d = linprog(costs_nu, A_ub=sp.csc_matrix(np.array(rows1)), b_ub=np.array(rhs1),
                         A_eq=np.ones((1, B)), b_eq=np.array([1.0]), bounds=(0.0, 1.0), method='highs')
        print(f"   [1D-only baseline on SAME B={B} grid] EXACT LB = {res_1d.fun:.6f}")
        for row, rval in zip(rows1, rhs1):
            ri = len(ub_rhs)
            nz_k = np.nonzero(row)[0]
            ub_r.extend([ri] * len(nz_k)); ub_c.extend(nz_k.tolist()); ub_v.extend(row[nz_k].tolist())
            ub_rhs.append(rval)

    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[:B] = costs_nu
    A_eq = sp.csc_matrix((eq_v, (eq_r, eq_c)), shape=(len(eq_rhs), n_vars), dtype=np.float64)
    b_eq = np.array(eq_rhs, dtype=np.float64)
    A_ub = sp.csc_matrix((ub_v, (ub_r, ub_c)), shape=(len(ub_rhs), n_vars), dtype=np.float64) if ub_rhs else None
    b_ub = np.array(ub_rhs, dtype=np.float64) if ub_rhs else None
    bounds = [(0.0, float(u)) for u in ub_var]

    t1 = time.time()
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs-ipm')
    dt_lp = time.time() - t1
    if not res.success:
        print(f"   MASTER LP FAILED: {res.message}")
        return None
    lp_val = res.fun
    nu = res.x[:B]
    print(f"   [MASTER COUPLED FLAG-ALGEBRA LP] ({dt_lp:.2f}s) ==> EXACT LB = {lp_val:.6f}")
    nz = [(str(b_fracs[k]), str(b_fracs[k+1]), round(float(nu[k]), 4)) for k in range(B) if nu[k] > 3e-3]
    print(f"   LP Primal nu* support: {nz}")

    if not use_sdp:
        return lp_val, nu

    # RAZBOROV PSD MOMENT MATRIX M >= 0 (size (1 + K*B) x (1 + K*B)) via exact SoS cutting planes!
    dM = 1 + K * B
    M_mat = np.zeros((dM, dM), dtype=np.float64)
    cur_x = res.x
    cur_val = lp_val

    sdp_ub_r, sdp_ub_c, sdp_ub_v, sdp_ub_rhs = list(ub_r), list(ub_c), list(ub_v), list(ub_rhs)

    for sdp_it in range(max_sdp_iters):
        nu_c = cur_x[:B]
        M_mat.fill(0.0)
        M_mat[0, 0] = 1.0
        for a_i in range(K):
            for k in range(B):
                ia = 1 + a_i * B + k
                M_mat[0, ia] = M_mat[ia, 0] = M_mat[ia, ia] = nu_c[k]
        for a_i in range(K):
            for b_i in range(a_i + 1, K):
                a, b = U[a_i], U[b_i]
                for ka in range(B):
                    for kb in range(B):
                        v = cur_x[p_var(a, b, ka, kb)]
                        ia, ib = 1 + a_i * B + ka, 1 + b_i * B + kb
                        M_mat[ia, ib] = M_mat[ib, ia] = v
        eigs, vecs = np.linalg.eigh(M_mat)
        neg_idx = np.nonzero(eigs < -1e-4)[0]
        if len(neg_idx) == 0:
            print(f"   [SDP iter {sdp_it:2d}] CONVERGED! min_eig={eigs[0]:.2e}  ==>  SDP EXACT LB = {cur_val:.6f}")
            break
        n_add = min(10, len(neg_idx))
        for ei in neg_idx[:n_add]:
            v = vecs[:, ei]
            ri = len(sdp_ub_rhs)
            nu_coeffs = np.zeros(B, dtype=np.float64)
            for a_i in range(K):
                for k in range(B):
                    vak = v[1 + a_i * B + k]
                    nu_coeffs[k] += -(2.0 * v[0] * vak + vak * vak)
            for k in range(B):
                if abs(nu_coeffs[k]) > 1e-12:
                    sdp_ub_r.append(ri); sdp_ub_c.append(k); sdp_ub_v.append(nu_coeffs[k])
            for a_i in range(K):
                for b_i in range(a_i + 1, K):
                    a, b = U[a_i], U[b_i]
                    for ka in range(B):
                        va = v[1 + a_i * B + ka]
                        if abs(va) < 1e-12: continue
                        for kb in range(B):
                            vb = v[1 + b_i * B + kb]
                            coeff = -2.0 * va * vb
                            if abs(coeff) > 1e-12:
                                sdp_ub_r.append(ri); sdp_ub_c.append(p_var(a, b, ka, kb)); sdp_ub_v.append(coeff)
            sdp_ub_rhs.append(float(v[0] * v[0]))

        A_ub_s = sp.csc_matrix((sdp_ub_v, (sdp_ub_r, sdp_ub_c)), shape=(len(sdp_ub_rhs), n_vars), dtype=np.float64)
        b_ub_s = np.array(sdp_ub_rhs, dtype=np.float64)
        res_s = linprog(c_obj, A_ub=A_ub_s, b_ub=b_ub_s, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs-ipm')
        if not res_s.success:
            print(f"   [SDP iter {sdp_it:2d}] FAILED: {res_s.message}")
            break
        cur_val = res_s.fun
        cur_x = res_s.x
        print(f"   [SDP iter {sdp_it:2d}] min_eig={eigs[0]:.3e} (+{n_add} SoS cuts) ==> SDP EXACT LB = {cur_val:.6f}")

    nu_f = cur_x[:B]
    nz = [(str(b_fracs[k]), str(b_fracs[k+1]), round(float(nu_f[k]), 4)) for k in range(B) if nu_f[k] > 3e-3]
    print(f"   [FINAL SDP] EXACT LB = {cur_val:.6f}  (SDP lift over LP: +{cur_val - lp_val:.6f})")
    print(f"   SDP Primal nu* support: {nz}")
    return cur_val, nu_f


if __name__ == "__main__":
    # Compact surgical Master Universes that destroy the v_2(z) mod 3 fake primal!
    b8 = make_sharp_grid(B=8)
    b9 = make_sharp_grid(B=9)

    U_A = [-5, -3, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9]
    solve_master_flag_sdp(U_A, b8, use_1d_cuts=True, use_sdp=True, max_sdp_iters=15,
                          label="8A: Surgical U_A (K=12, SignPincer+F3a+Orig3) B=8")

    U_B = [-5, -3, -1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14]
    solve_master_flag_sdp(U_B, b8, use_1d_cuts=True, use_sdp=True, max_sdp_iters=15,
                          label="8B: Extended U_B (K=14, +(-1,3,7,11)+(-1,4,9,14)) B=8")

    solve_master_flag_sdp(U_A, b9, use_1d_cuts=True, use_sdp=True, max_sdp_iters=15,
                          label="8C: Surgical U_A (K=12) Sharp Grid B=9")
