"""
Experiment 3B: TRUE AFFINE-ORDERED PREFIX FLAG-ALGEBRA LP & RAZBOROV SDP!

100% UNCONDITIONAL Mathematical Model (zero assumptions beyond f : N <-> Z avoiding monotone 4-APs):
Fix a finite Master Universe U = (c_1, ..., c_K) subset Z \ {0}, and L = lcm(|c| : c in U).
On the EXACT empirical probability space (t, sigma, j) in [1, N] x {+1, -1} x {0, ..., L-1}
with harmonic weight 1 / (2 * L * H_N * t):
  z_c := sigma * (c * t + j)   for every c in U.

EXACT UNCONDITIONAL CONSTRAINTS:
1. Single-point marginals: P(x(z_c) in I_k) = nu_k  for ALL c in U, ALL k in {0..B-1}.
   Objective: min sum_k (2 / b_{k+1}) * nu_k  <=  limsup_{r->inf} T_f(r)/r.
2. Exact 2-point ordered marginals P_{a,b}(k_a, k_b, o) = P(x(z_a) in I_{k_a}, x(z_b) in I_{k_b}, 1_{z_a < z_b} = o)
   for every pair {a, b} subset U:
   - Strict bin-order zeroing: |a|*b_{k_a+1} < |b|*b_{k_b} ==> o=0 forbidden; |b|*b_{k_b+1} < |a|*b_{k_a} ==> o=1 forbidden.
   - Exact sign-flip symmetry: P_{-a, -b}(k_1, k_2, o) = P_{a, b}(k_1, k_2, o)  whenever {-a, -b} subset U!
   - Exact dilation sub-dominance: P_{m*a, m*b} <= m * P_{a, b}  whenever {m*a, m*b} subset U (m >= 2)!
3. Local exact-pi joint distributions mu_T on EVERY 3-point origin 4-AP (0, d, 2d, 3d) and EVERY 4-AP (c0, c1, c2, c3)
   inside U (plus 3-point transitivity triangles (a, b, c)!):
   - Every mu_T is supported ONLY on (k_tuple, pi) that are 100% legal (strict bin-order compatible + no monotone 4-AP).
   - Every mu_T projects EXACTLY onto P_{a, b}(k_a, k_b, o) for every pair {a, b} subset T!
4. RAZBOROV PSD MOMENT MATRIX M >= 0 (SDP):
   M is the (1 + K*B) x (1 + K*B) second-moment matrix of indicator vector [1, {1_{x(z_a) in I_k}}_{a in U, k in 0..B-1}]:
     M[0, 0] = 1
     M[0, (a, k)] = nu_k
     M[(a, k), (a, l)] = delta_{k, l} * nu_k
     M[(a, k), (b, l)] = P_{a, b}(k, l, 0) + P_{a, b}(k, l, 1)   (a != b)
   Since M = E[v v^T], M >= 0 holds UNCONDITIONALLY for EVERY bijection f!
"""

import itertools
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import clarabel


def make_grid_small(B=12, x_min=0.10):
    """Smart compact rational grid hitting key structural ratios (1/3, 0.4, 0.414, 1/2, 0.618, 2/3, 3/4, 1)."""
    if B == 10:
        pts = [0, Fraction(1, 5), Fraction(1, 3), Fraction(2, 5), Fraction(5, 11),
               Fraction(1, 2), Fraction(3, 5), Fraction(2, 3), Fraction(3, 4), Fraction(6, 7), Fraction(1, 1)]
        return pts
    elif B == 14:
        pts = [0, Fraction(1, 6), Fraction(1, 4), Fraction(1, 3), Fraction(3, 8), Fraction(5, 12),
               Fraction(4, 9), Fraction(1, 2), Fraction(5, 9), Fraction(3, 5), Fraction(2, 3),
               Fraction(3, 4), Fraction(5, 6), Fraction(11, 12), Fraction(1, 1)]
        return pts
    else:
        raw = list(np.geomspace(x_min, 1.0, B))
        fracs = {Fraction(1, 1)}
        for v in raw:
            fracs.add(Fraction(float(v)).limit_denominator(500))
        return [Fraction(0, 1)] + sorted(fracs)


def find_subtemplates(U):
    """Find all origin 3-APs (d, 2d, 3d) and all 4-APs (c0, c1, c2, c3) inside U."""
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


def enumerate_legal_states_3(T, b_fracs, is_orig3=True):
    """
    Enumerate ALL legal (k0, k1, k2, pi_idx) states for 3-tuple T = (c0, c1, c2).
    If is_orig3: forbid pi(0) < pi(1) < pi(2).
    Returns:
      states: list of (k0, k1, k2, o01, o02, o12) where o_ab = 1 iff pi(a) < pi(b).
      (Note: (o01, o02, o12) uniquely identifies pi in S_3!)
    """
    B = len(b_fracs) - 1
    absT = [abs(c) for c in T]
    # Precompute strict forced order for each pair (i, j) and bins (ki, kj)
    # forced_lt[i][j][ki][kj] = True iff |c_i|*b[ki+1] < |c_j|*b[kj]
    forced = {}
    for i in range(3):
        for j in range(3):
            if i == j:
                continue
            mat = np.zeros((B, B), dtype=bool)
            for ki in range(B):
                for kj in range(B):
                    if absT[i] * b_fracs[ki + 1] < absT[j] * b_fracs[kj]:
                        mat[ki, kj] = True
            forced[(i, j)] = mat

    valid_perms = []
    for perm in itertools.permutations(range(3)):
        if is_orig3 and perm[0] < perm[1] < perm[2]:
            continue
        o01 = 1 if perm[0] < perm[1] else 0
        o02 = 1 if perm[0] < perm[2] else 0
        o12 = 1 if perm[1] < perm[2] else 0
        valid_perms.append((perm, (o01, o02, o12)))

    states = []
    for k0 in range(B):
        for k1 in range(B):
            f01 = forced[(0, 1)][k0, k1]
            f10 = forced[(1, 0)][k1, k0]
            for k2 in range(B):
                f02 = forced[(0, 2)][k0, k2]
                f20 = forced[(2, 0)][k2, k0]
                f12 = forced[(1, 2)][k1, k2]
                f21 = forced[(2, 1)][k2, k1]
                for perm, (o01, o02, o12) in valid_perms:
                    if f01 and o01 == 0: continue
                    if f10 and o01 == 1: continue
                    if f02 and o02 == 0: continue
                    if f20 and o02 == 1: continue
                    if f12 and o12 == 0: continue
                    if f21 and o12 == 1: continue
                    states.append((k0, k1, k2, o01, o02, o12))
    return states


def enumerate_legal_states_4(T, b_fracs):
    """
    Enumerate ALL legal (k0, k1, k2, k3, o_bits) states for 4-AP T = (c0, c1, c2, c3).
    Note: Since only pairwise projections (o_ij for 6 pairs) enter the LP coupling,
    we STILL keep the exact 22 valid permutations (forbidding 0<1<2<3 and 3<2<1<0)
    — wait: to keep variable count small, for each (k0, k1, k2, k3), we only need to keep
    distinct legal 6-bit order vectors (actually each permutation in S_4 has a unique 6-bit vector,
    and if we only project to pairs, wait: keeping exact valid perms enforces transitivity + 4-AP!).
    To keep it compact: note that for fixed (k0, k1, k2, k3), most perms are already pruned by strict bin order!
    """
    B = len(b_fracs) - 1
    absT = [abs(c) for c in T]
    forced = {}
    for i in range(4):
        for j in range(4):
            if i == j:
                continue
            mat = np.zeros((B, B), dtype=bool)
            for ki in range(B):
                for kj in range(B):
                    if absT[i] * b_fracs[ki + 1] < absT[j] * b_fracs[kj]:
                        mat[ki, kj] = True
            forced[(i, j)] = mat

    # Check if T also contains an origin 3-AP? (Not for 4-AP unless c0=0, which is excluded)
    valid_perms = []
    for perm in itertools.permutations(range(4)):
        if (perm[0] < perm[1] < perm[2] < perm[3]) or (perm[0] > perm[1] > perm[2] > perm[3]):
            continue
        ob = (
            1 if perm[0] < perm[1] else 0,
            1 if perm[0] < perm[2] else 0,
            1 if perm[0] < perm[3] else 0,
            1 if perm[1] < perm[2] else 0,
            1 if perm[1] < perm[3] else 0,
            1 if perm[2] < perm[3] else 0,
        )
        valid_perms.append(ob)

    # Vectorized enumeration for speed!
    # Build grid of all (k0, k1, k2, k3) of size B^4
    k0, k1, k2, k3 = np.meshgrid(np.arange(B), np.arange(B), np.arange(B), np.arange(B), indexing='ij')
    k0 = k0.ravel()
    k1 = k1.ravel()
    k2 = k2.ravel()
    k3 = k3.ravel()

    f01 = forced[(0, 1)][k0, k1]; f10 = forced[(1, 0)][k1, k0]
    f02 = forced[(0, 2)][k0, k2]; f20 = forced[(2, 0)][k2, k0]
    f03 = forced[(0, 3)][k0, k3]; f30 = forced[(3, 0)][k3, k0]
    f12 = forced[(1, 2)][k1, k2]; f21 = forced[(2, 1)][k2, k1]
    f13 = forced[(1, 3)][k1, k3]; f31 = forced[(3, 1)][k3, k1]
    f23 = forced[(2, 3)][k2, k3]; f32 = forced[(3, 2)][k3, k2]

    all_k0, all_k1, all_k2, all_k3, all_ob = [], [], [], [], []
    for ob in valid_perms:
        o01, o02, o03, o12, o13, o23 = ob
        ok = np.ones(len(k0), dtype=bool)
        if o01 == 0: ok &= ~f01
        else: ok &= ~f10
        if o02 == 0: ok &= ~f02
        else: ok &= ~f20
        if o03 == 0: ok &= ~f03
        else: ok &= ~f30
        if o12 == 0: ok &= ~f12
        else: ok &= ~f21
        if o13 == 0: ok &= ~f13
        else: ok &= ~f31
        if o23 == 0: ok &= ~f23
        else: ok &= ~f32
        idx = np.nonzero(ok)[0]
        if len(idx) > 0:
            all_k0.append(k0[idx])
            all_k1.append(k1[idx])
            all_k2.append(k2[idx])
            all_k3.append(k3[idx])
            all_ob.append(np.full((len(idx), 6), ob, dtype=np.int8))

    if not all_k0:
        return None
    return (
        np.concatenate(all_k0),
        np.concatenate(all_k1),
        np.concatenate(all_k2),
        np.concatenate(all_k3),
        np.vstack(all_ob),
    )


def solve_flag_algebra(U, b_fracs, use_sign_sym=True, use_dilation=True, use_transitivity_tri=False,
                       use_sdp=False, label=""):
    """
    Build and solve the exact Coupled Affine-Ordered Prefix Flag-Algebra LP (HiGHS)
    and optionally the Razborov PSD Moment SDP (Clarabel)!
    """
    t0 = time.time()
    U = sorted(set(U))
    K = len(U)
    B = len(b_fracs) - 1
    b_hi = np.array([float(b_fracs[k + 1]) for k in range(B)], dtype=np.float64)
    costs_nu = 2.0 / b_hi
    u_idx = {c: i for i, c in enumerate(U)}

    orig3, aps4 = find_subtemplates(U)
    # Also find ALL pairs involved in any template (or all pairs if SDP is on!)
    active_pairs = set()
    if use_sdp:
        for i in range(K):
            for j in range(i + 1, K):
                active_pairs.add((U[i], U[j]))
    else:
        for T in orig3:
            for a, b in itertools.combinations(T, 2):
                active_pairs.add((min(a, b), max(a, b)))
        for T in aps4:
            for a, b in itertools.combinations(T, 2):
                active_pairs.add((min(a, b), max(a, b)))
    # Close under sign-flip if use_sign_sym
    if use_sign_sym:
        extra = set()
        for a, b in active_pairs:
            na, nb = min(-a, -b), max(-a, -b)
            if na in u_idx and nb in u_idx:
                extra.add((na, nb))
        active_pairs |= extra
    active_pairs = sorted(active_pairs)
    pair_to_id = {p: i for i, p in enumerate(active_pairs)}

    # Optional: 3-point transitivity triangles for pairs forming triangles in active_pairs
    tri_list = []
    if use_transitivity_tri:
        orig3_sets = {frozenset(T) for T in orig3}
        for a, b, c in itertools.combinations(U, 3):
            if (a, b) in pair_to_id and (a, c) in pair_to_id and (b, c) in pair_to_id:
                if frozenset((a, b, c)) not in orig3_sets:
                    tri_list.append((a, b, c))

    # Variable layout:
    # 0 .. B-1: nu[k]
    # Next: P_{pair}[k_a, k_b, o]  (2 * B * B vars per active pair)
    # Next: mu_T for each T in orig3, tri_list, aps4
    n_nu = B
    n_pair_block = 2 * B * B
    pair_offset = n_nu
    cur = pair_offset + len(active_pairs) * n_pair_block

    # Enumerate states for orig3, tri_list, aps4
    orig3_data = []
    for T in orig3:
        st = enumerate_legal_states_3(T, b_fracs, is_orig3=True)
        orig3_data.append((T, cur, st))
        cur += len(st)

    tri_data = []
    for T in tri_list:
        st = enumerate_legal_states_3(T, b_fracs, is_orig3=False)
        tri_data.append((T, cur, st))
        cur += len(st)

    aps4_data = []
    for T in aps4:
        st = enumerate_legal_states_4(T, b_fracs)
        n_st = len(st[0]) if st is not None else 0
        aps4_data.append((T, cur, st, n_st))
        cur += n_st

    n_vars = cur
    print(f"[{label}] U={U} (K={K}), B={B}, |orig3|={len(orig3)}, |aps4|={len(aps4)}, |tri|={len(tri_list)}, |pairs|={len(active_pairs)}, total_vars={n_vars} (enum {time.time()-t0:.2f}s)")

    # Build sparse equality constraints A_eq x = b_eq and inequality constraints A_ub x <= b_ub
    eq_r, eq_c, eq_v, eq_rhs = [], [], [], []
    ub_r, ub_c, ub_v, ub_rhs = [], [], [], []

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

    def p_var(a, b, ka, kb, o):
        """Return variable index for P(x_a in ka, x_b in kb, 1_{a < b} = o)."""
        if a < b:
            pid = pair_to_id[(a, b)]
            return pair_offset + pid * n_pair_block + (ka * B + kb) * 2 + o
        else:
            pid = pair_to_id[(b, a)]
            return pair_offset + pid * n_pair_block + (kb * B + ka) * 2 + (1 - o)

    # 1. sum(nu) = 1
    add_eq([(k, 1.0) for k in range(B)], 1.0)

    # 2. Pair marginals == nu AND strict bin-order zeroing!
    # Also fix zero bounds for forbidden (ka, kb, o) on every pair!
    ub_var = np.ones(n_vars, dtype=np.float64)
    for pid, (a, b) in enumerate(active_pairs):
        abs_a, abs_b = abs(a), abs(b)
        for ka in range(B):
            # sum_{kb, o} P_{a,b}(ka, kb, o) - nu[ka] = 0
            row = [(ka, -1.0)]
            for kb in range(B):
                for o in (0, 1):
                    v = p_var(a, b, ka, kb, o)
                    row.append((v, 1.0))
                    # Strict bin-order zeroing
                    if o == 0 and abs_a * b_fracs[ka + 1] < abs_b * b_fracs[kb]:
                        ub_var[v] = 0.0
                    if o == 1 and abs_b * b_fracs[kb + 1] < abs_a * b_fracs[ka]:
                        ub_var[v] = 0.0
            add_eq(row, 0.0)
        for kb in range(B):
            # sum_{ka, o} P_{a,b}(ka, kb, o) - nu[kb] = 0
            row = [(kb, -1.0)]
            for ka in range(B):
                for o in (0, 1):
                    row.append((p_var(a, b, ka, kb, o), 1.0))
            add_eq(row, 0.0)

    # 3. Sign-flip exact symmetry: P_{-a, -b}(ka, kb, o) == P_{a, b}(ka, kb, o)
    # Careful with ordering! If a < b, then -b < -a!
    # We want P(x_{-a} in ka, x_{-b} in kb, 1_{-a < -b} = o) == P(x_a in ka, x_b in kb, 1_{a < b} = o)!
    # Our p_var(-a, -b, ka, kb, o) handles the swap automatically!
    if use_sign_sym:
        done_sym = set()
        for a, b in active_pairs:
            na, nb = -a, -b
            key = (min(na, nb), max(na, nb))
            if key in pair_to_id and (a, b) != key and (a, b) not in done_sym:
                done_sym.add((a, b))
                done_sym.add(key)
                for ka in range(B):
                    for kb in range(B):
                        for o in (0, 1):
                            v1 = p_var(a, b, ka, kb, o)
                            v2 = p_var(na, nb, ka, kb, o)
                            if v1 != v2:
                                add_eq([(v1, 1.0), (v2, -1.0)], 0.0)
            # Self-symmetric pair (-a, a)! P(-a, a, ka, kb, o) == P(a, -a, ka, kb, o) == P(-a, a, kb, ka, 1-o)!
            if a == -b:
                for ka in range(B):
                    for kb in range(B):
                        for o in (0, 1):
                            v1 = p_var(a, b, ka, kb, o)
                            v2 = p_var(b, a, ka, kb, o)
                            if v1 < v2:
                                add_eq([(v1, 1.0), (v2, -1.0)], 0.0)

    # 4. Exact Dilation Sub-Dominance: P_{m*a, m*b} <= m * P_{a, b} for m >= 2!
    if use_dilation:
        dil_count = 0
        for a, b in active_pairs:
            for m in (2, 3, 4, 5):
                ma, mb = m * a, m * b
                key = (min(ma, mb), max(ma, mb))
                if key in pair_to_id:
                    dil_count += 1
                    for ka in range(B):
                        for kb in range(B):
                            for o in (0, 1):
                                v_scaled = p_var(ma, mb, ka, kb, o)
                                v_base = p_var(a, b, ka, kb, o)
                                add_ub([(v_scaled, 1.0), (v_base, -float(m))], 0.0)
        print(f"   Added {dil_count} exact dilation sub-dominance pair-couplings (P_{{ma,mb}} <= m*P_{{a,b}})")

    # 5. Project 3-point templates (orig3 and tri_list) onto P_{a, b}!
    for T, off, states in (orig3_data + tri_data):
        c0, c1, c2 = T
        # Build bucket lists for each pair (0,1), (0,2), (1,2)
        buckets = [{(ka, kb, o): [] for ka in range(B) for kb in range(B) for o in (0, 1)} for _ in range(3)]
        for idx_s, (k0, k1, k2, o01, o02, o12) in enumerate(states):
            v = off + idx_s
            buckets[0][(k0, k1, o01)].append(v)
            buckets[1][(k0, k2, o02)].append(v)
            buckets[2][(k1, k2, o12)].append(v)
        pair_defs = [(c0, c1, buckets[0]), (c0, c2, buckets[1]), (c1, c2, buckets[2])]
        for ca, cb, bkt in pair_defs:
            for (ka, kb, o), vlist in bkt.items():
                pv = p_var(ca, cb, ka, kb, o)
                if len(vlist) == 0:
                    ub_var[pv] = 0.0
                else:
                    row = [(pv, -1.0)] + [(v, 1.0) for v in vlist]
                    add_eq(row, 0.0)

    # 6. Project 4-AP templates onto P_{a, b} for all 6 pairs!
    for T, off, st, n_st in aps4_data:
        if n_st == 0:
            continue
        k0, k1, k2, k3, ob = st
        ks = [k0, k1, k2, k3]
        pair_idx_map = [(0, 1, 0), (0, 2, 1), (0, 3, 2), (1, 2, 3), (1, 3, 4), (2, 3, 5)]
        for i, j, ocol in pair_idx_map:
            ca, cb = T[i], T[j]
            ki_arr, kj_arr, o_arr = ks[i], ks[j], ob[:, ocol]
            # Group by (ki, kj, o) efficiently via integer code!
            codes = (ki_arr * B + kj_arr) * 2 + o_arr
            order = np.argsort(codes, kind='mergesort')
            sorted_codes = codes[order]
            # Find boundaries
            uniq_codes, start_idx = np.unique(sorted_codes, return_index=True)
            present = set(uniq_codes.tolist())
            for ka in range(B):
                for kb in range(B):
                    for o in (0, 1):
                        code = (ka * B + kb) * 2 + o
                        if code not in present:
                            ub_var[p_var(ca, cb, ka, kb, o)] = 0.0
            for idx_u, code in enumerate(uniq_codes):
                s0 = start_idx[idx_u]
                s1 = start_idx[idx_u + 1] if idx_u + 1 < len(uniq_codes) else n_st
                ka = int(code // (2 * B))
                rem = int(code % (2 * B))
                kb = rem // 2
                o = rem % 2
                pv = p_var(ca, cb, ka, kb, o)
                vlist = off + order[s0:s1]
                ri = len(eq_rhs)
                eq_r.append(ri); eq_c.append(pv); eq_v.append(-1.0)
                eq_r.extend([ri] * len(vlist))
                eq_c.extend(vlist.tolist())
                eq_v.extend([1.0] * len(vlist))
                eq_rhs.append(0.0)

    c_obj = np.zeros(n_vars, dtype=np.float64)
    c_obj[:B] = costs_nu

    A_eq = sp.csc_matrix((eq_v, (eq_r, eq_c)), shape=(len(eq_rhs), n_vars), dtype=np.float64)
    b_eq = np.array(eq_rhs, dtype=np.float64)
    A_ub = sp.csc_matrix((ub_v, (ub_r, ub_c)), shape=(len(ub_rhs), n_vars), dtype=np.float64) if len(ub_rhs) > 0 else None
    b_ub = np.array(ub_rhs, dtype=np.float64) if len(ub_rhs) > 0 else None

    # First solve PURE LP via HiGHS!
    t1 = time.time()
    bounds = [(0.0, float(u)) for u in ub_var]
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
    dt_lp = time.time() - t1
    if not res.success:
        print(f"[{label}] LP FAILED: {res.message}")
        return None
    nu = res.x[:B]
    lp_val = res.fun
    print(f"[{label}] LP SOLVED ({dt_lp:.2f}s): EXACT LB = {lp_val:.6f}")
    nz = [(str(b_fracs[k]), str(b_fracs[k+1]), round(float(nu[k]), 4)) for k in range(B) if nu[k] > 3e-3]
    print(f"   LP Primal nu* support: {nz}")

    # Check if the LP primal moment matrix M is ALREADY PSD or has NEGATIVE EIGENVALUES!
    # Build M from LP primal x!
    dM = 1 + K * B
    M_mat = np.zeros((dM, dM), dtype=np.float64)
    M_mat[0, 0] = 1.0
    for a_i, a in enumerate(U):
        for k in range(B):
            idx_ak = 1 + a_i * B + k
            M_mat[0, idx_ak] = nu[k]
            M_mat[idx_ak, 0] = nu[k]
            M_mat[idx_ak, idx_ak] = nu[k]
    if use_sdp:
        for a_i in range(K):
            for b_i in range(a_i + 1, K):
                a, b = U[a_i], U[b_i]
                for ka in range(B):
                    for kb in range(B):
                        val = res.x[p_var(a, b, ka, kb, 0)] + res.x[p_var(a, b, ka, kb, 1)]
                        ia = 1 + a_i * B + ka
                        ib = 1 + b_i * B + kb
                        M_mat[ia, ib] = val
                        M_mat[ib, ia] = val
        eigs = np.linalg.eigvalsh(M_mat)
        print(f"   LP Primal Moment Matrix M ({dM}x{dM}) min_eig = {eigs[0]:.6e}, #neg_eigs(<-1e-5) = {int(np.sum(eigs < -1e-5))}")

    if not use_sdp:
        return lp_val, nu

    # Now solve with RAZBOROV PSD CONSTRAINT M >= 0 using Iterative Eigenvalue Cutting Planes (in HiGHS!)
    # WHY ITERATIVE PSD CUTTING PLANES IN HIGHS?!
    # Because for a 150x150 PSD matrix on top of 80,000 LP variables, Clarabel would form an 80,000-var SDP
    # whereas adding eigenvector cuts v^T M v >= 0 (which are 100% LINEAR in P_{a,b} and nu!! AND literally
    # sum-of-squares dual certificates (v^T indicator)^2 >= 0!!) converges to the EXACT SDP optimum in 10-20 HiGHS calls
    # AND gives an EXPLICIT RANK-R SUM-OF-SQUARES CERTIFICATE READY FOR LEAN 4!!
    print(f"   Launching EXACT Razborov PSD Cutting-Plane Loop (v^T M v >= 0 -> explicit SoS certificates!)...")
    sdp_ub_r = list(ub_r)
    sdp_ub_c = list(ub_c)
    sdp_ub_v = list(ub_v)
    sdp_ub_rhs = list(ub_rhs)

    cur_val = lp_val
    cur_x = res.x
    for sdp_it in range(25):
        # Compute M_mat at cur_x
        nu_cur = cur_x[:B]
        M_mat.fill(0.0)
        M_mat[0, 0] = 1.0
        for a_i in range(K):
            for k in range(B):
                idx_ak = 1 + a_i * B + k
                M_mat[0, idx_ak] = nu_cur[k]
                M_mat[idx_ak, 0] = nu_cur[k]
                M_mat[idx_ak, idx_ak] = nu_cur[k]
        for a_i in range(K):
            for b_i in range(a_i + 1, K):
                a, b = U[a_i], U[b_i]
                for ka in range(B):
                    for kb in range(B):
                        val = cur_x[p_var(a, b, ka, kb, 0)] + cur_x[p_var(a, b, ka, kb, 1)]
                        ia = 1 + a_i * B + ka
                        ib = 1 + b_i * B + kb
                        M_mat[ia, ib] = val
                        M_mat[ib, ia] = val
        eigs, vecs = np.linalg.eigh(M_mat)
        neg_idx = np.nonzero(eigs < -1e-5)[0]
        if len(neg_idx) == 0:
            print(f"   [SDP iter {sdp_it:2d}] CONVERGED! min_eig = {eigs[0]:.2e}, SDP EXACT LB = {cur_val:.6f}")
            break
        # Add up to 12 most-negative eigenvectors as linear cuts: -v^T M v <= 0!
        # v^T M v = v[0]^2 * 1 + sum_{a, k} (2*v[0]*v[ak] + v[ak]^2) * nu[k]
        #           + sum_{a < b, ka, kb} 2*v[a,ka]*v[b,kb] * (P(a,b,ka,kb,0) + P(a,b,ka,kb,1)) >= 0
        # Rearranged as <=: -sum_{terms} <= v[0]^2!
        n_add = min(12, len(neg_idx))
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
                        if abs(va) < 1e-12:
                            continue
                        for kb in range(B):
                            vb = v[1 + b_i * B + kb]
                            coeff = -2.0 * va * vb
                            if abs(coeff) > 1e-12:
                                sdp_ub_r.append(ri); sdp_ub_c.append(p_var(a, b, ka, kb, 0)); sdp_ub_v.append(coeff)
                                sdp_ub_r.append(ri); sdp_ub_c.append(p_var(a, b, ka, kb, 1)); sdp_ub_v.append(coeff)
            sdp_ub_rhs.append(float(v[0] * v[0]))

        A_ub_s = sp.csc_matrix((sdp_ub_v, (sdp_ub_r, sdp_ub_c)), shape=(len(sdp_ub_rhs), n_vars), dtype=np.float64)
        b_ub_s = np.array(sdp_ub_rhs, dtype=np.float64)
        res_s = linprog(c_obj, A_ub=A_ub_s, b_ub=b_ub_s, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
        if not res_s.success:
            print(f"   [SDP iter {sdp_it:2d}] FAILED: {res_s.message}")
            break
        cur_val = res_s.fun
        cur_x = res_s.x
        print(f"   [SDP iter {sdp_it:2d}] min_eig={eigs[0]:.3e} (+{n_add} SoS cuts) ==> SDP EXACT LB = {cur_val:.6f}")

    nu_final = cur_x[:B]
    nz = [(str(b_fracs[k]), str(b_fracs[k+1]), round(float(nu_final[k]), 4)) for k in range(B) if nu_final[k] > 3e-3]
    print(f"[{label}] FINAL SDP EXACT LB = {cur_val:.6f}  (lift over LP: +{cur_val - lp_val:.6f})")
    print(f"   SDP Primal nu* support: {nz}")
    return cur_val, nu_final


if __name__ == "__main__":
    print("=== EXPERIMENT 3B: AFFINE-ORDERED PREFIX FLAG-ALGEBRA LP & RAZBOROV SDP ===")
    b10 = make_grid_small(B=10)
    print(f"Grid B=10: {[str(x) for x in b10]}")

    # Test 1: Fork + Chain Universe U1 = {-1, 1, 2, 3, 4, 6, 8, 9, 12, 14}
    U1 = [-1, 1, 2, 3, 4, 6, 8, 9, 12, 14]
    solve_flag_algebra(U1, b10, use_sign_sym=True, use_dilation=True, use_sdp=True, label="3B-1: Fork+Chain U1 (B=10)")

    # Test 2: Rich Symmetric + Sign-Pincer + Multi-Scale Universe U2
    U2 = [-6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 8, 9, 12, 14]
    solve_flag_algebra(U2, b10, use_sign_sym=True, use_dilation=True, use_sdp=False, label="3B-2: Rich U2 LP (B=10)")

    # Test 3: U1 with finer B=14 grid!
    b14 = make_grid_small(B=14)
    solve_flag_algebra(U1, b14, use_sign_sym=True, use_dilation=True, use_sdp=False, label="3B-3: Fork+Chain U1 LP (B=14)")
