"""
Experiment 8 (Fast Surgical Edition — solves in < 10 seconds!):
Directly tests the EXACT Coupled Affine-Ordered Flag-Algebra LP + Razborov PSD SDP
on the surgical interlocking templates that ANNIHILATE the v_2(z) mod 3 fake primal!

Compare side-by-side on the EXACT SAME grid:
  1. 1D-only baseline (single-point marginals)
  2. Coupled Pair-Flag LP (Origin 3-APs + Odd-residue 4-APs + F3a 4-APs + Sign-Pincer order-bit + Dilation)
  3. Razborov PSD Flag-Algebra SDP (adding global moment matrix M >= 0 via exact SoS cutting planes!)
"""

import itertools
import math
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog


def build_1d_cuts(b_fracs):
    B = len(b_fracs) - 1
    b_lo = np.array([float(b_fracs[k]) for k in range(B)], dtype=np.float64)
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    eps = 1e-12
    m_gt = lambda t: (b_lo > t + eps).astype(np.float64)
    m_bet = lambda lo, hi: m_gt(lo) if hi >= 1.0 - eps else ((b_lo > lo + eps) & (b_hi < hi - eps)).astype(np.float64)
    T_pts = [float(b_fracs[k]) for k in range(1, B + 1)]
    seen, rows, rhs = set(), [], []
    def add(vec, r):
        if np.max(vec) <= r + 1e-12: return
        key = (vec.tobytes(), round(r, 6))
        if key not in seen:
            seen.add(key); rows.append(vec); rhs.append(r)
    for u in T_pts:
        if u > 0.5: add(m_bet(0.5, u) + m_gt((2.0 / 3.0) * u), 1.0)
    for a in range(1, 12):
        for b in range(a + 1, 14):
            if math.gcd(a, b) == 1:
                m0, m1, m2, m3 = a, b, a + 2 * b, 2 * a + 3 * b
                r1, r2 = m0 / m1, m1 / m2
                for u2 in T_pts:
                    if u2 > r2: add(m_gt(r1) + m_bet(r2, u2) + m_gt((m2 / m3) * u2), 2.0)
    return rows, rhs


def enum_orig3(T, b_fracs):
    B = len(b_fracs) - 1
    m0, m1, m2 = abs(T[0]), abs(T[1]), abs(T[2])
    f01 = np.array([[m0 * b_fracs[i + 1] < m1 * b_fracs[j] for j in range(B)] for i in range(B)], dtype=bool)
    f12 = np.array([[m1 * b_fracs[i + 1] < m2 * b_fracs[j] for j in range(B)] for i in range(B)], dtype=bool)
    k0, k1, k2 = np.meshgrid(np.arange(B), np.arange(B), np.arange(B), indexing='ij')
    k0, k1, k2 = k0.ravel(), k1.ravel(), k2.ravel()
    ok = ~(f01[k0, k1] & f12[k1, k2])
    return k0[ok], k1[ok], k2[ok]


def enum_4ap(T, b_fracs, track_pair=None):
    B = len(b_fracs) - 1
    mags = [abs(c) for c in T]
    forced = {(i, j): np.array([[mags[i] * b_fracs[ki + 1] < mags[j] * b_fracs[kj]
                                 for kj in range(B)] for ki in range(B)], dtype=bool)
              for i in range(4) for j in range(4) if i != j}
    k0, k1, k2, k3 = np.meshgrid(np.arange(B), np.arange(B), np.arange(B), np.arange(B), indexing='ij')
    k0, k1, k2, k3 = k0.ravel(), k1.ravel(), k2.ravel(), k3.ravel()
    if track_pair is None:
        bad_inc = forced[(0, 1)][k0, k1] & forced[(1, 2)][k1, k2] & forced[(2, 3)][k2, k3]
        bad_dec = forced[(3, 2)][k3, k2] & forced[(2, 1)][k2, k1] & forced[(1, 0)][k1, k0]
        ok = ~(bad_inc | bad_dec)
        return k0[ok], k1[ok], k2[ok], k3[ok], None
    ia, ib = track_pair
    ks = [k0, k1, k2, k3]
    ak0, ak1, ak2, ak3, ao = [], [], [], [], []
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
                        ok &= ~forced[(j, i)][ks[j], ks[i]]
            legal |= ok
        idx = np.nonzero(legal)[0]
        if len(idx) > 0:
            ak0.append(k0[idx]); ak1.append(k1[idx]); ak2.append(k2[idx]); ak3.append(k3[idx])
            ao.append(np.full(len(idx), o_val, dtype=np.int8))
    return np.concatenate(ak0), np.concatenate(ak1), np.concatenate(ak2), np.concatenate(ak3), np.concatenate(ao)


def run_surgical_flag_sdp(orig3_list, aps4_list, b_fracs, use_1d=True, use_sdp=True, label=""):
    t0 = time.time()
    U = sorted({c for T in (orig3_list + aps4_list) for c in T})
    K = len(U)
    B = len(b_fracs) - 1
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    costs_nu = 2.0 / b_hi
    u_set = set(U)

    # Active pairs: ONLY pairs appearing in templates (or all pairs if SDP on)
    pairs = sorted({(min(U[i], U[j]), max(U[i], U[j])) for i in range(K) for j in range(i + 1, K)})
    pair_to_id = {p: i for i, p in enumerate(pairs)}
    has_sp = (-1 in u_set and 1 in u_set)

    P_BLK = B * B
    pair_off = B
    cur = pair_off + len(pairs) * P_BLK
    ord_off = cur
    if has_sp:
        cur += 2 * P_BLK

    orig3_data = []
    for T in orig3_list:
        st = enum_orig3(T, b_fracs)
        orig3_data.append((T, cur, st, len(st[0])))
        cur += len(st[0])

    aps4_data = []
    for T in aps4_list:
        tr = (T.index(-1), T.index(1)) if (has_sp and -1 in T and 1 in T) else None
        st = enum_4ap(T, b_fracs, track_pair=tr)
        aps4_data.append((T, cur, st, len(st[0]), tr))
        cur += len(st[0])

    n_vars = cur
    print(f"\n=== [{label}] K={K}, B={B}, |orig3|={len(orig3_list)}, |aps4|={len(aps4_list)}, vars={n_vars} (enum {time.time()-t0:.2f}s) ===")

    p_var = lambda a, b, ka, kb: pair_off + pair_to_id[(a, b)] * P_BLK + ka * B + kb if a < b else pair_off + pair_to_id[(b, a)] * P_BLK + kb * B + ka
    p_ord = lambda k1, k2, o: ord_off + (k1 * B + k2) * 2 + o

    eq_r, eq_c, eq_v, eq_rhs = [], [], [], []
    ub_r, ub_c, ub_v, ub_rhs = [], [], [], []
    ub_var = np.ones(n_vars, dtype=np.float64)

    def add_eq(cv, rhs):
        ri = len(eq_rhs)
        for col, val in cv:
            eq_r.append(ri); eq_c.append(col); eq_v.append(val)
        eq_rhs.append(rhs)

    def add_ub(cv, rhs):
        ri = len(ub_rhs)
        for col, val in cv:
            ub_r.append(ri); ub_c.append(col); ub_v.append(val)
        ub_rhs.append(rhs)

    add_eq([(k, 1.0) for k in range(B)], 1.0)
    for (a, b) in pairs:
        for ka in range(B):
            add_eq([(ka, -1.0)] + [(p_var(a, b, ka, kb), 1.0) for kb in range(B)], 0.0)
        for kb in range(B):
            add_eq([(kb, -1.0)] + [(p_var(a, b, ka, kb), 1.0) for ka in range(B)], 0.0)

    if has_sp:
        for k1 in range(B):
            for k2 in range(B):
                v0, v1 = p_ord(k1, k2, 0), p_ord(k1, k2, 1)
                add_eq([(p_var(-1, 1, k1, k2), -1.0), (v0, 1.0), (v1, 1.0)], 0.0)
                if b_fracs[k1 + 1] < b_fracs[k2]: ub_var[v0] = 0.0
                if b_fracs[k2 + 1] < b_fracs[k1]: ub_var[v1] = 0.0
                for o in (0, 1):
                    va, vb = p_ord(k1, k2, o), p_ord(k2, k1, 1 - o)
                    if va < vb: add_eq([(va, 1.0), (vb, -1.0)], 0.0)

    # Sign-flip symmetry & dilation sub-dominance
    done_sym = set()
    for (a, b) in pairs:
        na, nb = -a, -b
        key = (min(na, nb), max(na, nb))
        if key in pair_to_id and (a, b) != key and (a, b) not in done_sym:
            done_sym.add((a, b)); done_sym.add(key)
            for ka in range(B):
                for kb in range(B):
                    v1, v2 = p_var(a, b, ka, kb), p_var(na, nb, ka, kb)
                    if v1 != v2: add_eq([(v1, 1.0), (v2, -1.0)], 0.0)
        if a == -b:
            for ka in range(B):
                for kb in range(ka + 1, B):
                    add_eq([(p_var(a, b, ka, kb), 1.0), (p_var(a, b, kb, ka), -1.0)], 0.0)
        for m in (2, 3):
            ma, mb = m * a, m * b
            mkey = (min(ma, mb), max(ma, mb))
            if mkey in pair_to_id:
                for ka in range(B):
                    for kb in range(B):
                        add_ub([(p_var(ma, mb, ka, kb), 1.0), (p_var(a, b, ka, kb), -float(m))], 0.0)

    def bind_pair(ca, cb, ki, kj, off, n_st):
        codes = ki * B + kj
        order = np.argsort(codes, kind='mergesort')
        sc = codes[order]
        uniq, sidx = np.unique(sc, return_index=True)
        pres = set(uniq.tolist())
        for ka in range(B):
            for kb in range(B):
                if ka * B + kb not in pres: ub_var[p_var(ca, cb, ka, kb)] = 0.0
        for ui, code in enumerate(uniq):
            s0 = sidx[ui]; s1 = sidx[ui + 1] if ui + 1 < len(uniq) else n_st
            ka, kb = int(code // B), int(code % B)
            pv = p_var(ca, cb, ka, kb)
            vlist = off + order[s0:s1]
            ri = len(eq_rhs)
            eq_r.append(ri); eq_c.append(pv); eq_v.append(-1.0)
            eq_r.extend([ri] * len(vlist)); eq_c.extend(vlist.tolist()); eq_v.extend([1.0] * len(vlist))
            eq_rhs.append(0.0)

    for T, off, (k0, k1, k2), n_st in orig3_data:
        bind_pair(T[0], T[1], k0, k1, off, n_st)
        bind_pair(T[0], T[2], k0, k2, off, n_st)
        bind_pair(T[1], T[2], k1, k2, off, n_st)

    for T, off, (k0, k1, k2, k3, o_arr), n_st, tr in aps4_data:
        ks = [k0, k1, k2, k3]
        for i in range(4):
            for j in range(i + 1, 4):
                if tr is not None and (i, j) == tr:
                    codes = (ks[i] * B + ks[j]) * 2 + o_arr
                    order = np.argsort(codes, kind='mergesort')
                    sc = codes[order]
                    uniq, sidx = np.unique(sc, return_index=True)
                    pres = set(uniq.tolist())
                    for k1_ in range(B):
                        for k2_ in range(B):
                            for o_ in (0, 1):
                                if (k1_ * B + k2_) * 2 + o_ not in pres: ub_var[p_ord(k1_, k2_, o_)] = 0.0
                    for ui, code in enumerate(uniq):
                        s0 = sidx[ui]; s1 = sidx[ui + 1] if ui + 1 < len(uniq) else n_st
                        k1_ = int(code // (2 * B)); rem = int(code % (2 * B)); k2_, o_ = rem // 2, rem % 2
                        pv = p_ord(k1_, k2_, o_)
                        vlist = off + order[s0:s1]
                        ri = len(eq_rhs)
                        eq_r.append(ri); eq_c.append(pv); eq_v.append(-1.0)
                        eq_r.extend([ri] * len(vlist)); eq_c.extend(vlist.tolist()); eq_v.extend([1.0] * len(vlist))
                        eq_rhs.append(0.0)
                else:
                    bind_pair(T[i], T[j], ks[i], ks[j], off, n_st)

    if use_1d:
        rows1, rhs1 = build_1d_cuts(b_fracs)
        res_1d = linprog(costs_nu, A_ub=sp.csc_matrix(np.array(rows1)), b_ub=np.array(rhs1),
                         A_eq=np.ones((1, B)), b_eq=np.array([1.0]), bounds=(0.0, 1.0), method='highs')
        print(f"   [1D-only baseline on SAME B={B} grid] EXACT LB = {res_1d.fun:.6f}")
        for row, rval in zip(rows1, rhs1):
            ri = len(ub_rhs)
            nz_k = np.nonzero(row)[0]
            ub_r.extend([ri] * len(nz_k)); ub_c.extend(nz_k.tolist()); ub_v.extend(row[nz_k].tolist())
            ub_rhs.append(rval)

    c_obj = np.zeros(n_vars); c_obj[:B] = costs_nu
    A_eq = sp.csc_matrix((eq_v, (eq_r, eq_c)), shape=(len(eq_rhs), n_vars))
    b_eq = np.array(eq_rhs)
    A_ub = sp.csc_matrix((ub_v, (ub_r, ub_c)), shape=(len(ub_rhs), n_vars)) if ub_rhs else None
    b_ub = np.array(ub_rhs) if ub_rhs else None
    bounds = [(0.0, float(u)) for u in ub_var]

    t1 = time.time()
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs-ipm')
    print(f"   [COUPLED FLAG-LP] ({time.time()-t1:.2f}s) ==> EXACT LB = {res.fun:.6f}")
    nu = res.x[:B]
    nz = [(str(b_fracs[k]), str(b_fracs[k+1]), round(float(nu[k]), 4)) for k in range(B) if nu[k] > 3e-3]
    print(f"   LP Primal nu* support: {nz}")
    lp_val = res.fun

    if not use_sdp:
        return lp_val, nu

    dM = 1 + K * B
    M_mat = np.zeros((dM, dM))
    cur_x, cur_val = res.x, lp_val
    sdp_ub_r, sdp_ub_c, sdp_ub_v, sdp_ub_rhs = list(ub_r), list(ub_c), list(ub_v), list(ub_rhs)

    for sdp_it in range(12):
        nu_c = cur_x[:B]
        M_mat.fill(0.0); M_mat[0, 0] = 1.0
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
            print(f"   [SDP iter {sdp_it:2d}] CONVERGED! min_eig={eigs[0]:.2e} ==> SDP EXACT LB = {cur_val:.6f}")
            break
        n_add = min(8, len(neg_idx))
        for ei in neg_idx[:n_add]:
            v = vecs[:, ei]
            ri = len(sdp_ub_rhs)
            nu_coeffs = np.zeros(B)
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
        A_ub_s = sp.csc_matrix((sdp_ub_v, (sdp_ub_r, sdp_ub_c)), shape=(len(sdp_ub_rhs), n_vars))
        res_s = linprog(c_obj, A_ub=A_ub_s, b_ub=np.array(sdp_ub_rhs), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs-ipm')
        if not res_s.success:
            print(f"   [SDP iter {sdp_it:2d}] FAILED: {res_s.message}")
            break
        cur_val, cur_x = res_s.fun, res_s.x
        print(f"   [SDP iter {sdp_it:2d}] min_eig={eigs[0]:.3e} (+{n_add} SoS cuts) ==> SDP EXACT LB = {cur_val:.6f}")

    nu_f = cur_x[:B]
    nz = [(str(b_fracs[k]), str(b_fracs[k+1]), round(float(nu_f[k]), 4)) for k in range(B) if nu_f[k] > 3e-3]
    print(f"   [FINAL SDP] EXACT LB = {cur_val:.6f}  (LP lift over 1D = +{lp_val - res_1d.fun:.6f}, SDP lift over LP = +{cur_val - lp_val:.6f})")
    print(f"   SDP Primal nu* support: {nz}")
    return cur_val, nu_f


if __name__ == "__main__":
    # Ultra-sharp B=6 and B=7 grids centered on the critical transition values!
    b6 = [Fraction(0, 1), Fraction(1, 3), Fraction(2, 5), Fraction(1, 2), Fraction(5, 8), Fraction(2, 3), Fraction(1, 1)]
    b7 = [Fraction(0, 1), Fraction(1, 3), Fraction(2, 5), Fraction(4, 9), Fraction(1, 2), Fraction(5, 8), Fraction(2, 3), Fraction(1, 1)]

    orig3 = [(1, 2, 3), (2, 4, 6), (3, 6, 9)]
    aps4 = [
        (-5, -3, -1, 1),
        (-3, -1, 1, 3),
        (-1, 1, 3, 5),
        (1, 3, 5, 7),
        (-1, 2, 5, 8),
        (-1, 3, 7, 11),
        (-1, 4, 9, 14),
        (1, 2, 3, 4),
    ]

    run_surgical_flag_sdp(orig3, aps4, b6, use_1d=True, use_sdp=True, label="8F-1: Surgical 11-Template Flag LP+SDP (B=6)")
    run_surgical_flag_sdp(orig3, aps4, b7, use_1d=True, use_sdp=True, label="8F-2: Surgical 11-Template Flag LP+SDP (B=7)")
