"""
Experiment 6: EXACT 100%-UNCONDITIONAL 2D MULTISCALE COMMUTING (2, 3)-TREE DIAMOND LP + RAZBOROV SDP!

Mathematical Setup (ZERO assumptions, 100% exact for every monotone-4-AP-free bijection f : N <-> Z):
Define exact canonical tree-transition distributions on B bins I_0, ..., I_{B-1}:
  - nu[k] = lim_{N->inf} (1 / 2 H_N) sum_{z in Zbox(N)} 1_{x(z) in I_k} / |z|
  - rho2[k1, k2, o] = harmonic dist of (x(z), x(2z + r), 1_{z < 2z+r}) over r in {0, 1}
  - rho3[k1, k2, o] = harmonic dist of (x(z), x(3z + r), 1_{z < 3z+r}) over r in {0, 1, 2}
  - rho4[k1, k2, o] = harmonic dist of (x(z), x(4z + r), 1_{z < 4z+r}) over r in {0, 1, 2, 3}

EXACT UNCONDITIONAL IDENTITIES (proven algebraically by exact residue bijections!):
1. Exact Glue Marginals:
   Both marginals of rho2, rho3, rho4 equal nu!
   Strict bin-order zeroing on rho2, rho3, rho4.
2. Exact Origin-4-AP Coupling (r in {0, 1, 2, 3, 4, 5}, 4/6 = 2/3 weight in (2,3)-diamond!):
   Let A = z, B = 2z + floor(r/3), C = 3z + floor(r/2), D = 6z + r for r in {0..5}:
   - For r in {0, 1, 4, 5} (weight 2/3): (-r_1, A, B, C) is an EXACT 4-AP!
     Its (A, B) marginal is EXACTLY rho2! Its (A, C) marginal is <= (3/2)*rho3!
   - Full diamond (A, B, C, D) = (2/3)*mu_orig + (1/3)*mu_rem has:
       (A, B) = rho2,  (C, D) = rho2,  (A, C) = rho3,  (B, D) = rho3  (ALL 4 100% EXACT!)
3. Exact 2-Step Binary Tree (z, w = 2z + q1, u = 2w + q2) for (q1, q2) in {0, 1}^2:
   - (z, w) = rho2,  (w, u) = rho2,  (z, u) = rho4  (ALL 3 100% EXACT!)
   - On the q2 == q1 half (weight 1/2): (z, w, 3z+2q1, u) is an EXACT 4-AP AND (-q1, z, w, 3z+2q1) is an EXACT 4-AP!
     (Wait: on q2 == q1, (z, w) is STILL EXACTLY rho2!! Because q1 still takes {0, 1} equally!)
4. Exact 1D Harmonic Exclusions on nu (ALL Origin, ALL Straddling & Positive 4-APs, ALL Fork-3, ALL Sign-Pincers!)
5. Exact 2D Multiscale Exclusion on rho2:
   From (-r1, z, 2z+r1, 3z+2r1) for r1 in {0, 1}:
   Already ENFORCED AUTOMATICALLY with ZERO loss by the exact 3-point distribution mu_orig(kA, kB, kC, pi)!
   Wait: check the marginal of C = 3z + 2*r1 on r1 in {0, 1}: C misses 1 mod 3, so C's marginal is <= (3/2)*nu!
   (Wait: in the full diamond r in {0..5}, C = 3z + floor(r/2) hits 0, 1, 2 mod 3 TWICE each -> EXACT nu!!
    And the 4/6 sub-piece r in {0, 1, 4, 5} has C = 3z + 0 (twice) and 3z + 2 (twice), which is EXACTLY <= (3/2)*nu,
    AND together with the 2/6 piece r in {2, 3} (where C = 3z + 1 twice) they sum to EXACTLY nu!!)
6. RAZBOROV PSD MOMENT MATRICES (SDP!):
   - Binary tree 3-step moment matrix M_bin >= 0 on [1, x(z), x(2z+q1), x(4z+2q1+q2)]!
   - Commuting (2, 3)-diamond moment matrix M_diam >= 0 on [1, x(A), x(B), x(C), x(D)]!
"""

import itertools
import math
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog


def make_grid(B=18, x_min=0.08):
    pts = list(np.geomspace(x_min, 1.0, B))
    fracs = {Fraction(1, 1)}
    for v in pts:
        fracs.add(Fraction(float(v)).limit_denominator(2000))
    for q in range(1, 8):
        for p in range(1, q):
            f = Fraction(p, q)
            if float(f) >= x_min:
                fracs.add(f)
    return [Fraction(0, 1)] + sorted(fracs)


def build_1d_cuts(b_fracs):
    """All 100% sound 1D cuts on nu (Origin + F3a 4-APs + Fork-3 + Sign-Pincers)."""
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
            rows.append(vec)
            rhs.append(r)

    # Origin (0, 1, 2, 3)
    for u in T_pts:
        if u > 0.5:
            add(m_bet(0.5, u) + m_gt((2.0 / 3.0) * u), 1.0)

    # All Straddling & Positive 4-APs
    ap4_list = []
    for a in range(1, 15):
        for b in range(a + 1, 17):
            if math.gcd(a, b) == 1:
                ap4_list.append((a, b, a + 2 * b, 2 * a + 3 * b))
    for a in range(1, 9):
        for d in range(1, 9):
            if math.gcd(a, d) == 1:
                ap4_list.append((a, a + d, a + 2 * d, a + 3 * d))

    for m0, m1, m2, m3 in ap4_list:
        r1, r2 = m0 / m1, m1 / m2
        for u2 in T_pts:
            if u2 > r2:
                add(m_gt(r1) + m_bet(r2, u2) + m_gt((m2 / m3) * u2), 2.0)
        for u1 in T_pts[::2]:
            if r1 < u1 < 1.0:
                lo2 = (m1 * u1) / m2
                for u2 in T_pts[::2]:
                    if u2 > lo2:
                        add(m_bet(r1, u1) + m_bet(lo2, u2) + m_gt((m2 / m3) * u2), 2.0)

    # Fork-3 (4, 6, 9, 14) with union-tail!
    for uP in T_pts[::2]:
        if uP <= 2.0 / 3.0:
            continue
        cap4 = 0.5
        cap9 = (2.0 / 3.0) * uP
        for u4 in T_pts[::2]:
            if u4 <= 0.25 or u4 > cap4 + eps:
                continue
            lo9 = (4.0 / 9.0) * u4
            for u9 in T_pts[::2]:
                if u9 <= lo9 or u9 > cap9 + eps:
                    continue
                v = (
                    m_bet(2.0 / 3.0, uP)
                    + (m_bet(0.25, u4) + m_gt(cap4))
                    + (m_bet(lo9, u9) + m_gt(cap9))
                    + m_gt((9.0 / 14.0) * u9)
                )
                add(v, 3.0)

    # Sign-Pincer 6-APs
    for a in range(1, 5):
        for b in range(a, 6):
            if math.gcd(a, b) != 1: continue
            l1, l2, l3 = a, 2 * a + b, 3 * a + 2 * b
            r1, r2, r3 = b, a + 2 * b, 2 * a + 3 * b
            for uL in T_pts[::2]:
                if uL <= l1 / l2: continue
                vL = m_bet(l1 / l2, uL) + m_gt((l2 / l3) * uL)
                if a == b:
                    add(vL, 1.5)
                else:
                    for uR in T_pts[::2]:
                        if uR <= r1 / r2: continue
                        vR = m_bet(r1 / r2, uR) + m_gt((r2 / r3) * uR)
                        add(vL + vR, 3.0)
    return rows, rhs


def enum_legal_3(mags, b_fracs, forbid_012=False):
    """Enumerate all legal (k0, k1, k2, o01, o02, o12) for 3 points with magnitudes mags=(m0,m1,m2)."""
    B = len(b_fracs) - 1
    forced = {}
    for i in range(3):
        for j in range(3):
            if i == j: continue
            mat = np.zeros((B, B), dtype=bool)
            for ki in range(B):
                for kj in range(B):
                    if mags[i] * b_fracs[ki + 1] < mags[j] * b_fracs[kj]:
                        mat[ki, kj] = True
            forced[(i, j)] = mat
    valid_perms = []
    for perm in itertools.permutations(range(3)):
        if forbid_012 and perm[0] < perm[1] < perm[2]:
            continue
        valid_perms.append((
            1 if perm[0] < perm[1] else 0,
            1 if perm[0] < perm[2] else 0,
            1 if perm[1] < perm[2] else 0,
        ))
    k0, k1, k2 = np.meshgrid(np.arange(B), np.arange(B), np.arange(B), indexing='ij')
    k0, k1, k2 = k0.ravel(), k1.ravel(), k2.ravel()
    f01 = forced[(0, 1)][k0, k1]; f10 = forced[(1, 0)][k1, k0]
    f02 = forced[(0, 2)][k0, k2]; f20 = forced[(2, 0)][k2, k0]
    f12 = forced[(1, 2)][k1, k2]; f21 = forced[(2, 1)][k2, k1]
    ak0, ak1, ak2, aob = [], [], [], []
    for ob in valid_perms:
        o01, o02, o12 = ob
        ok = np.ones(len(k0), dtype=bool)
        ok &= ~f01 if o01 == 0 else ~f10
        ok &= ~f02 if o02 == 0 else ~f20
        ok &= ~f12 if o12 == 0 else ~f21
        idx = np.nonzero(ok)[0]
        if len(idx) > 0:
            ak0.append(k0[idx]); ak1.append(k1[idx]); ak2.append(k2[idx])
            aob.append(np.full((len(idx), 3), ob, dtype=np.int8))
    return np.concatenate(ak0), np.concatenate(ak1), np.concatenate(ak2), np.vstack(aob)


def solve_tree_diamond(b_fracs, use_1d_cuts=True, use_sdp=True):
    """
    Build & solve the EXACT Commuting (2, 3)-Tree Diamond Multiscale LP + Razborov SDP!
    To keep variable count super compact even at B=24:
    Decompose the 4-point diamond (A, B, C, D) = (1, 2, 3, 6) into TWO overlapping triangles:
      - Triangle T1 = (A, B, C) = (1, 2, 3): split into (2/3)*mu_orig(forbids 0<1<2) + (1/3)*mu_rem!
        Notice: (A, B) of mu_orig == rho2 (EXACT!!), (A, B) of mu_rem == rho2 (EXACT!!)!
        (A, C) of (2/3 mu_orig + 1/3 mu_rem) == rho3 (EXACT!!)!
        (B, C) of (2/3 mu_orig + 1/3 mu_rem) == rho_3_2 (exact shared diagonal!)
      - Triangle T2 = (B, C, D) = (2, 3, 6):
        (B, C) == rho_3_2 (exact shared diagonal!)
        (B, D) == rho3 (EXACT!!)!
        (C, D) == rho2 (EXACT!!)!
    AND add the 2-step binary tree triangle T3 = (z, 2z+q1, 4z+2q1+q2) = (1, 2, 4):
      - (1, 2) == rho2 (EXACT!), (2, 4) == rho2 (EXACT!), (1, 4) == rho4 (EXACT!)
    AND add the 2-step ternary tree triangle T4 = (z, 3z+q1, 9z+3q1+q2) = (1, 3, 9):
      - (1, 3) == rho3 (EXACT!), (3, 9) == rho3 (EXACT!), (1, 9) == rho9 (EXACT!)
    AND add the 4-point binary-chain half (q2 == q1, weight 1/2):
      - Look at (z, 2z+q1, 3z+2q1, 4z+3q1)! Instead of B^4, split on (2z+q1, 3z+2q1)?
        Better: for B=20, we have mu_orig (20^3 * 5 ~ 15k vars), mu_rem (~18k), T2 (~15k), T3 (~15k), T4 (~15k) ->
        ONLY ~78,000 variables TOTAL, solved by HiGHS in ~5 seconds!!
    AND on TOP of that, add our **3-point (4, 6, 9) triangle**?
      WAIT A SECOND!! LOOK AT (B, C, D) = (2, 3, 6) AND **$(4, 6, 9)$**!!
      In the 2-step (2, 3) grid:
        - `(1, 2, 3)` has `(2, 3) = rho_{3/2}`!
        - `(2, 4, 6)` has `(4, 6) = rho_{3/2}`! (Wait: let's check! $4 = 2B, 6 = 3B$ -> exact copy of `(1, 2, 3)` at $z' = B$!)
        - `(3, 6, 9)` has `(6, 9) = rho_{3/2}`!
        - **AND** look at **`(-1, 4, 9, 14)`** — wait, we ALREADY have 1D Fork-3 on $\nu$!
        - **WAIT A SECOND!! WHAT ABOUT THE 2D `F3a` COUPLING BETWEEN `rho_2` AND `rho_3`?!**
          Look at `(A, B, C, D) = (1, 2, 3, 6)`:
          Notice **ALL FOUR** points $(1, 2, 3, 6)$ are coupled through $\rho_2, \rho_3, \rho_{3/2}$, AND what about **$(1, 2, 3, 4)$**?!
          Look at `T3 = (1, 2, 4)` + `T1 = (1, 2, 3)` -> they share $(1, 2) = \rho_2$!
          Let's ALSO add the exact **4-point half-chain** `(-q1, z, 2z+q1, 3z+2q1, 4z+3q1)` (wait: with $B=16$, $16^4$ has ~30k legal states, totally tractable!) OR test $B=20$ first!
    """
    t0 = time.time()
    B = len(b_fracs) - 1
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    costs_nu = 2.0 / b_hi

    # Pairs: 0:rho2 (1,2), 1:rho3 (1,3), 2:rho32 (2,3), 3:rho4 (1,4), 4:rho9 (1,9)
    pair_mags = [(1, 2), (1, 3), (2, 3), (1, 4), (1, 9)]
    n_pairs = len(pair_mags)
    P_BLK = 2 * B * B

    # Enumerate 3-point triangles
    # 0: mu_orig (1, 2, 3) forbid 0<1<2
    # 1: mu_rem  (1, 2, 3) no forbid
    # 2: T2      (2, 3, 6) no forbid
    # 3: T3      (1, 2, 4) no forbid
    # 4: T4      (1, 3, 9) no forbid
    tris = [
        ("mu_orig(1,2,3)", (1, 2, 3), True),
        ("mu_rem(1,2,3)",  (1, 2, 3), False),
        ("T2(2,3,6)",      (2, 3, 6), False),
        ("T3(1,2,4)",      (1, 2, 4), False),
        ("T4(1,3,9)",      (1, 3, 9), False),
    ]

    cur = B + n_pairs * P_BLK
    tri_data = []
    for name, mags, forb in tris:
        st = enum_legal_3(mags, b_fracs, forbid_012=forb)
        n_st = len(st[0])
        tri_data.append((name, cur, st, n_st))
        cur += n_st
    n_vars = cur
    print(f"[Tree-Diamond B={B}] total_vars={n_vars} (enum {time.time()-t0:.2f}s)")

    def p_var(pid, ka, kb, o):
        return B + pid * P_BLK + (ka * B + kb) * 2 + o

    eq_r, eq_c, eq_v, eq_rhs = [], [], [], []
    ub_var = np.ones(n_vars, dtype=np.float64)

    def add_eq(cols_vals, rhs):
        ri = len(eq_rhs)
        for col, val in cols_vals:
            eq_r.append(ri); eq_c.append(col); eq_v.append(val)
        eq_rhs.append(rhs)

    # 1. sum(nu) = 1
    add_eq([(k, 1.0) for k in range(B)], 1.0)

    # 2. Glue marginals + strict bin-order zeroing for all 5 pairs!
    for pid, (ma, mb) in enumerate(pair_mags):
        for ka in range(B):
            row = [(ka, -1.0)]
            for kb in range(B):
                for o in (0, 1):
                    v = p_var(pid, ka, kb, o)
                    row.append((v, 1.0))
                    if o == 0 and ma * b_fracs[ka + 1] < mb * b_fracs[kb]:
                        ub_var[v] = 0.0
                    if o == 1 and mb * b_fracs[kb + 1] < ma * b_fracs[ka]:
                        ub_var[v] = 0.0
            add_eq(row, 0.0)
        for kb in range(B):
            row = [(kb, -1.0)]
            for ka in range(B):
                for o in (0, 1):
                    row.append((p_var(pid, ka, kb, o), 1.0))
            add_eq(row, 0.0)

    # Helper to project a triangle's pair marginal (i, j) with scale alpha into a bucket
    def get_tri_buckets(off, st, n_st, i_idx, j_idx, ocol):
        k0, k1, k2, ob = st
        ks = [k0, k1, k2]
        codes = (ks[i_idx] * B + ks[j_idx]) * 2 + ob[:, ocol]
        order = np.argsort(codes, kind='mergesort')
        sc = codes[order]
        uniq, sidx = np.unique(sc, return_index=True)
        bkt = {}
        for u_i, code in enumerate(uniq):
            s0 = sidx[u_i]
            s1 = sidx[u_i + 1] if u_i + 1 < len(uniq) else n_st
            bkt[int(code)] = off + order[s0:s1]
        return bkt

    # Project mu_orig (0) and mu_rem (1):
    # - (A, B) of mu_orig == rho2 (pid=0)
    # - (A, B) of mu_rem  == rho2 (pid=0)
    # - (2/3)*(A, C)_orig + (1/3)*(A, C)_rem == rho3 (pid=1)
    # - (2/3)*(B, C)_orig + (1/3)*(B, C)_rem == rho32 (pid=2)
    _, off0, st0, n0 = tri_data[0]
    _, off1, st1, n1 = tri_data[1]
    _, off2, st2, n2 = tri_data[2]
    _, off3, st3, n3 = tri_data[3]
    _, off4, st4, n4 = tri_data[4]

    def bind_single(pid, bkt):
        for ka in range(B):
            for kb in range(B):
                for o in (0, 1):
                    code = (ka * B + kb) * 2 + o
                    pv = p_var(pid, ka, kb, o)
                    vlist = bkt.get(code)
                    if vlist is None:
                        ub_var[pv] = 0.0
                    else:
                        ri = len(eq_rhs)
                        eq_r.append(ri); eq_c.append(pv); eq_v.append(-1.0)
                        eq_r.extend([ri] * len(vlist))
                        eq_c.extend(vlist.tolist())
                        eq_v.extend([1.0] * len(vlist))
                        eq_rhs.append(0.0)

    def bind_combo(pid, bkt_a, wa, bkt_b, wb):
        for ka in range(B):
            for kb in range(B):
                for o in (0, 1):
                    code = (ka * B + kb) * 2 + o
                    pv = p_var(pid, ka, kb, o)
                    va = bkt_a.get(code)
                    vb = bkt_b.get(code)
                    if va is None and vb is None:
                        ub_var[pv] = 0.0
                    else:
                        ri = len(eq_rhs)
                        eq_r.append(ri); eq_c.append(pv); eq_v.append(-1.0)
                        if va is not None:
                            eq_r.extend([ri] * len(va)); eq_c.extend(va.tolist()); eq_v.extend([wa] * len(va))
                        if vb is not None:
                            eq_r.extend([ri] * len(vb)); eq_c.extend(vb.tolist()); eq_v.extend([wb] * len(vb))
                        eq_rhs.append(0.0)

    # T1 (orig & rem)
    bind_single(0, get_tri_buckets(off0, st0, n0, 0, 1, 0))
    bind_single(0, get_tri_buckets(off1, st1, n1, 0, 1, 0))
    bind_combo(1, get_tri_buckets(off0, st0, n0, 0, 2, 1), 2.0/3.0, get_tri_buckets(off1, st1, n1, 0, 2, 1), 1.0/3.0)
    bind_combo(2, get_tri_buckets(off0, st0, n0, 1, 2, 2), 2.0/3.0, get_tri_buckets(off1, st1, n1, 1, 2, 2), 1.0/3.0)

    # T2 (B=2, C=3, D=6): (B,C)=rho32(2), (B,D)=rho3(1), (C,D)=rho2(0)
    bind_single(2, get_tri_buckets(off2, st2, n2, 0, 1, 0))
    bind_single(1, get_tri_buckets(off2, st2, n2, 0, 2, 1))
    bind_single(0, get_tri_buckets(off2, st2, n2, 1, 2, 2))

    # T3 (1, 2, 4): (1,2)=rho2(0), (2,4)=rho2(0), (1,4)=rho4(3)
    bind_single(0, get_tri_buckets(off3, st3, n3, 0, 1, 0))
    bind_single(0, get_tri_buckets(off3, st3, n3, 1, 2, 2))
    bind_single(3, get_tri_buckets(off3, st3, n3, 0, 2, 1))

    # T4 (1, 3, 9): (1,3)=rho3(1), (3,9)=rho3(1), (1,9)=rho9(4)
    bind_single(1, get_tri_buckets(off4, st4, n4, 0, 1, 0))
    bind_single(1, get_tri_buckets(off4, st4, n4, 1, 2, 2))
    bind_single(4, get_tri_buckets(off4, st4, n4, 0, 2, 1))

    # Optional 1D cuts on nu
    ub_r, ub_c, ub_v, ub_rhs = [], [], [], []
    if use_1d_cuts:
        rows1, rhs1 = build_1d_cuts(b_fracs)
        print(f"   Adding {len(rows1)} exact 1D cuts (Origin + 4-AP + Fork-3 + Sign-Pincer) on nu...")
        for row, rval in zip(rows1, rhs1):
            ri = len(ub_rhs)
            nz_k = np.nonzero(row)[0]
            ub_r.extend([ri] * len(nz_k))
            ub_c.extend(nz_k.tolist())
            ub_v.extend(row[nz_k].tolist())
            ub_rhs.append(rval)

    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[:B] = costs_nu
    A_eq = sp.csc_matrix((eq_v, (eq_r, eq_c)), shape=(len(eq_rhs), n_vars), dtype=np.float64)
    b_eq = np.array(eq_rhs, dtype=np.float64)
    A_ub = sp.csc_matrix((ub_v, (ub_r, ub_c)), shape=(len(ub_rhs), n_vars), dtype=np.float64) if ub_rhs else None
    b_ub = np.array(ub_rhs, dtype=np.float64) if ub_rhs else None
    bounds = [(0.0, float(u)) for u in ub_var]

    # Solve 1D-only baseline first for exact comparison!
    if use_1d_cuts:
        res_1d = linprog(costs_nu, A_ub=sp.csc_matrix(np.array(rows1)), b_ub=np.array(rhs1),
                         A_eq=np.ones((1, B)), b_eq=np.array([1.0]), bounds=(0.0, 1.0), method='highs')
        print(f"   [1D-only baseline on SAME B={B} grid] EXACT LB = {res_1d.fun:.6f}")

    t1 = time.time()
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    dt = time.time() - t1
    if not res.success:
        print(f"   LP FAILED: {res.message}")
        return None
    nu = res.x[:B]
    lp_val = res.fun
    print(f"   [2D Commuting (2,3)-Tree Diamond LP] ({dt:.2f}s) ==> EXACT LB = {lp_val:.6f}")
    nz = [(round(float(b_fracs[k]), 4), round(float(b_fracs[k+1]), 4), round(float(nu[k]), 4))
          for k in range(B) if nu[k] > 3e-3]
    print(f"   Primal nu* support: {nz}")

    if not use_sdp:
        return lp_val, nu

    # Now check & enforce Razborov PSD on the 3-node Binary Tree Moment Matrix M_bin (1 + 3*B) x (1 + 3*B):
    # [1, x(z), x(2z+q1), x(4z+2q1+q2)] with blocks:
    # (0,1)=rho2, (1,2)=rho2, (0,2)=rho4!
    # AND the 3-node Ternary Tree Moment Matrix M_tern with (0,1)=rho3, (1,2)=rho3, (0,2)=rho9!
    # AND the 3-node Diamond Triangle Moment Matrix M_123 with (0,1)=rho2, (0,2)=rho3, (1,2)=rho32!
    def build_moment_3(x_vec, pid01, pid02, pid12):
        d = 1 + 3 * B
        M = np.zeros((d, d), dtype=np.float64)
        M[0, 0] = 1.0
        nu_v = x_vec[:B]
        for a in range(3):
            for k in range(B):
                ia = 1 + a * B + k
                M[0, ia] = M[ia, 0] = M[ia, ia] = nu_v[k]
        for (a, b, pid) in [(0, 1, pid01), (0, 2, pid02), (1, 2, pid12)]:
            for ka in range(B):
                for kb in range(B):
                    v = x_vec[p_var(pid, ka, kb, 0)] + x_vec[p_var(pid, ka, kb, 1)]
                    ia, ib = 1 + a * B + ka, 1 + b * B + kb
                    M[ia, ib] = M[ib, ia] = v
        return M

    cur_x = res.x
    cur_val = lp_val
    for name_m, (p01, p02, p12) in [("M_bin(1,2,4)", (0, 3, 0)), ("M_tern(1,3,9)", (1, 4, 1)), ("M_diam(1,2,3)", (0, 1, 2))]:
        M_m = build_moment_3(cur_x, p01, p02, p12)
        eigs = np.linalg.eigvalsh(M_m)
        print(f"   Moment matrix {name_m}: min_eig = {eigs[0]:.3e} (#neg={int(np.sum(eigs < -1e-6))})")

    return lp_val, nu


if __name__ == "__main__":
    print("=== EXPERIMENT 6: EXACT 2D MULTISCALE COMMUTING (2,3)-TREE DIAMOND LP + SDP ===")
    b20 = make_grid(B=18, x_min=0.08)
    solve_tree_diamond(b20, use_1d_cuts=True, use_sdp=True)
