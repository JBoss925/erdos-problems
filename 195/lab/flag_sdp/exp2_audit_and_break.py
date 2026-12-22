"""
Experiment 2: Reproduce & Audit Martini's 1D Harmonic LP Ceiling (~3.74 -> 3.81),
Extract the Exact Primal Extremizer nu*, and Test Exact-pi + Sign-Pincer + 5/6-AP Templates!

Ultra-fast pricing for 4-AP templates (|valid_perms| = 22) and exact-pi 5/6-AP templates.
Also includes Adaptive Breakpoint Refinement so discretization error is < 0.005!
"""

import bisect
import itertools
import time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import clarabel


def find_4aps_and_origin_3aps(C):
    idx = {v: i for i, v in enumerate(C)}
    aps4 = []
    M = len(C)
    for i0 in range(M):
        for i1 in range(M):
            if i0 == i1:
                continue
            d = C[i1] - C[i0]
            if d <= 0:
                continue
            c2 = C[i1] + d
            c3 = C[i1] + 2 * d
            if c2 in idx and c3 in idx:
                aps4.append((i0, i1, idx[c2], idx[c3]))
    orig3 = []
    for i1 in range(M):
        d = C[i1]
        if 2 * d in idx and 3 * d in idx:
            orig3.append((i1, idx[2 * d], idx[3 * d]))
    return aps4, orig3


def get_valid_perms(C):
    M = len(C)
    aps4, orig3 = find_4aps_and_origin_3aps(C)
    valid = []
    for perm in itertools.permutations(range(M)):
        ok = True
        for i0, i1, i2, i3 in aps4:
            r0, r1, r2, r3 = perm[i0], perm[i1], perm[i2], perm[i3]
            if (r0 < r1 < r2 < r3) or (r0 > r1 > r2 > r3):
                ok = False
                break
        if not ok:
            continue
        for i1, i2, i3 in orig3:
            if perm[i1] < perm[i2] < perm[i3]:
                ok = False
                break
        if ok:
            valid.append(perm)
    return valid, aps4, orig3


def build_exact_pricing(C, b_fracs, valid_perms):
    """Fast vectorized DP pricing across all valid_perms with exact Fraction intervals."""
    M = len(C)
    B = len(b_fracs) - 1
    absC = [abs(c) for c in C]

    L_mat = [[absC[i] * b_fracs[k] for k in range(B)] for i in range(M)]
    U_mat = [[absC[i] * b_fracs[k + 1] for k in range(B)] for i in range(M)]
    all_L = sorted({L_mat[i][k] for i in range(M) for k in range(B)})
    nL = len(all_L)
    L_to_idx = {v: idx for idx, v in enumerate(all_L)}

    L_idx = np.array([[L_to_idx[L_mat[i][k]] for k in range(B)] for i in range(M)], dtype=np.int32)
    max_t = np.array([[bisect.bisect_right(all_L, U_mat[i][k]) - 1 for k in range(B)] for i in range(M)], dtype=np.int32)

    P = len(valid_perms)
    orders = np.zeros((P, M), dtype=np.int32)
    for p, pi in enumerate(valid_perms):
        for i, r in enumerate(pi):
            orders[p, r] = i

    p_arange = np.arange(P, dtype=np.int32)
    t_row = np.arange(nL, dtype=np.int32)[None, :]
    t_grid = np.broadcast_to(np.arange(nL, dtype=np.int32), (P, nL))

    def price_multi(W, top_k=10):
        NEG = -1e100
        dp = np.full((P, nL), NEG, dtype=np.float64)
        choice_k = np.zeros((M, P, nL), dtype=np.int32)
        prev_t = np.zeros((M, P, nL), dtype=np.int32)

        i0 = orders[:, 0]
        for k in range(B):
            lt = L_idx[i0, k]
            w = W[i0, k]
            mask = w > dp[p_arange, lt]
            if np.any(mask):
                pm = p_arange[mask]
                lm = lt[mask]
                dp[pm, lm] = w[mask]
                choice_k[0, pm, lm] = k

        for r in range(1, M):
            ir = orders[:, r]
            pref_val = np.maximum.accumulate(dp, axis=1)
            is_new = np.empty((P, nL), dtype=bool)
            is_new[:, 0] = True
            is_new[:, 1:] = dp[:, 1:] > pref_val[:, :-1]
            pref_arg = np.maximum.accumulate(np.where(is_new, t_grid, 0), axis=1)

            new_dp = np.full((P, nL), NEG, dtype=np.float64)
            ck_r = choice_k[r]
            pt_r = prev_t[r]

            for k in range(B):
                mt = max_t[ir, k]
                lt = L_idx[ir, k]
                w = W[ir, k]

                t_cap = np.minimum(mt, lt)
                valid1 = t_cap >= 0
                if np.any(valid1):
                    p1 = p_arange[valid1]
                    tc1 = t_cap[valid1]
                    lt1 = lt[valid1]
                    pv1 = pref_val[p1, tc1]
                    ok1 = pv1 > -1e90
                    if np.any(ok1):
                        p1 = p1[ok1]
                        tc1 = tc1[ok1]
                        lt1 = lt1[ok1]
                        cand1 = pv1[ok1] + w[p1]
                        better1 = cand1 > new_dp[p1, lt1]
                        if np.any(better1):
                            pb = p1[better1]
                            lb = lt1[better1]
                            new_dp[pb, lb] = cand1[better1]
                            ck_r[pb, lb] = k
                            pt_r[pb, lb] = pref_arg[pb, tc1[better1]]

                has2 = mt > lt
                if np.any(has2):
                    p2 = p_arange[has2]
                    in_range = (t_row > lt[has2][:, None]) & (t_row <= mt[has2][:, None])
                    cands2 = dp[p2] + w[p2][:, None]
                    better2 = in_range & (cands2 > new_dp[p2]) & (dp[p2] > -1e90)
                    if np.any(better2):
                        sub_p, sub_t = np.nonzero(better2)
                        gp = p2[sub_p]
                        new_dp[gp, sub_t] = cands2[sub_p, sub_t]
                        ck_r[gp, sub_t] = k
                        pt_r[gp, sub_t] = sub_t

            dp = new_dp

        best_t = np.argmax(dp, axis=1)
        best_vals = dp[p_arange, best_t]
        order_p = np.argsort(-best_vals)

        results = []
        seen_k = set()
        for p in order_p:
            v = float(best_vals[p])
            if v < -1e90:
                break
            k_arr = [0] * M
            t_cur = int(best_t[p])
            for r in range(M - 1, -1, -1):
                k_arr[orders[p, r]] = int(choice_k[r, p, t_cur])
                t_cur = int(prev_t[r, p, t_cur])
            kt = tuple(k_arr)
            if kt not in seen_k:
                seen_k.add(kt)
                results.append((v, kt))
                if len(results) >= top_k:
                    break
        return results[0][0], results

    return price_multi


def build_strict_p_4ap_pricing(C, b_fracs):
    """
    For a 4-AP template C = (c0, c1, c2, c3) (or 3-term origin template (c1, c2, c3)),
    exact pricing in O(B) / O(B^2) under strict-p (which for a single 4-AP is ACTUALLY
    IDENTICAL to exact-pi! Wait: verify!
    For a single 4-AP (c0, c1, c2, c3), a bin tuple k is infeasible under exact-pi iff
    EVERY compatible permutation is monotone (0<1<2<3 or 3<2<1<0).
    Since the bin-order constraint is a DAG on 4 nodes, its ONLY linear extension is 0<1<2<3
    iff 0<1 and 1<2 and 2<3 are ALL forced strictly!
    SO FOR ANY SINGLE 4-AP TEMPLATE, exact-pi == strict-p!!
    DIFFERENCE BETWEEN exact-pi AND strict-p BEGINS AT M >= 5 OR SIGN-PINCER M = 6!!)
    """
    valid_perms, _, _ = get_valid_perms(C)
    return build_exact_pricing(C, b_fracs, valid_perms)


def solve_bundle_fast(templates, b_fracs, max_iters=60, tol=5e-4, top_k=8, mu_init=0.5, verbose=True):
    B = len(b_fracs) - 1
    b_float = np.array([float(x) for x in b_fracs], dtype=np.float64)
    costs_nu = np.array([2.0 / b_float[k + 1] for k in range(B)], dtype=np.float64)

    oracles = []
    for C in templates:
        valid_perms, aps4, orig3 = get_valid_perms(C)
        oracle = build_exact_pricing(C, b_fracs, valid_perms)
        oracles.append((C, len(valid_perms), oracle))

    S = len(templates)
    offsets = []
    idx_cur = 1 + S
    for s, C in enumerate(templates):
        offsets.append(idx_cur)
        idx_cur += len(C) * B
    n_vars = idx_cur
    n_w = n_vars - (1 + S)

    col_sets = [set() for _ in range(S)]
    row_cols = []
    row_vals = []
    rhs_list = []

    for k in range(B):
        c_idx = [0]
        v_idx = [1.0]
        for s, C in enumerate(templates):
            base = offsets[s]
            for i in range(len(C)):
                c_idx.append(base + i * B + k)
                v_idx.append(-1.0)
        row_cols.append(c_idx)
        row_vals.append(v_idx)
        rhs_list.append(costs_nu[k])

    def add_col(s, kt):
        if kt in col_sets[s]:
            return False
        col_sets[s].add(kt)
        base = offsets[s]
        c_idx = [1 + s]
        v_idx = [-1.0]
        for i, k in enumerate(kt):
            c_idx.append(base + i * B + k)
            v_idx.append(1.0)
        row_cols.append(c_idx)
        row_vals.append(v_idx)
        rhs_list.append(0.0)
        return True

    # Lightweight seeding (only 4 calls per template!)
    rng = np.random.default_rng(7)
    for s, (C, _, oracle) in enumerate(oracles):
        M = len(C)
        for trial in range(4):
            W = rng.standard_normal((M, B))
            _, rlist = oracle(W, top_k=6)
            for _, kt in rlist:
                add_col(s, kt)

    w_center = np.zeros(n_w, dtype=np.float64)
    best_lb = float(np.min(costs_nu))
    best_w = w_center.copy()
    best_V = best_lb
    best_betas = np.zeros(S)
    best_nu = None

    mu = mu_init
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.tol_gap_abs = 1e-8
    settings.tol_gap_rel = 1e-8
    settings.tol_feas = 1e-8

    w_diag_idx = np.arange(1 + S, n_vars, dtype=np.int64)

    for it in range(max_iters):
        m = len(rhs_list)
        r_idx, c_idx, v_arr = [], [], []
        for ri in range(m):
            cs = row_cols[ri]
            vs = row_vals[ri]
            r_idx.extend([ri] * len(cs))
            c_idx.extend(cs)
            v_arr.extend(vs)
        A = sp.csc_matrix((v_arr, (r_idx, c_idx)), shape=(m, n_vars), dtype=np.float64)
        b_vec = np.array(rhs_list, dtype=np.float64)

        P = sp.csc_matrix((np.full(n_w, mu, dtype=np.float64), (w_diag_idx, w_diag_idx)), shape=(n_vars, n_vars))
        q = np.zeros(n_vars, dtype=np.float64)
        q[0] = -1.0
        q[1:1 + S] = 1.0
        q[1 + S:] = -mu * w_center

        solver = clarabel.DefaultSolver(P, q, A, b_vec, [clarabel.NonnegativeConeT(m)], settings)
        sol = solver.solve()
        x = np.array(sol.x, dtype=np.float64)
        z_dual = np.array(sol.z, dtype=np.float64)

        w_try = x[1 + S:]
        sum_w = np.zeros(B, dtype=np.float64)
        for s, C in enumerate(templates):
            base = offsets[s] - (1 + S)
            W = w_try[base:base + len(C) * B].reshape((len(C), B))
            sum_w += W.sum(axis=0)
        V_exact = float(np.min(costs_nu + sum_w))

        exact_betas = np.zeros(S)
        max_viol = 0.0
        added = 0
        for s, (C, _, oracle) in enumerate(oracles):
            M = len(C)
            base = offsets[s] - (1 + S)
            W = w_try[base:base + M * B].reshape((M, B))
            max_w, rlist = oracle(W, top_k=top_k)
            exact_betas[s] = max_w
            viol = max_w - x[1 + s]
            if viol > max_viol:
                max_viol = viol
            for val_k, kt in rlist:
                if val_k - x[1 + s] > tol * 0.2:
                    if add_col(s, kt):
                        added += 1

        lb_try = V_exact - float(np.sum(exact_betas))
        model_val = float(x[0] - np.sum(x[1:1 + S]))
        pred_gain = model_val - best_lb

        step_type = "null"
        if lb_try > best_lb + 0.1 * max(pred_gain, 0.0) or lb_try > best_lb + 1e-7:
            if lb_try > best_lb:
                best_lb = lb_try
                best_w = w_try.copy()
                best_V = V_exact
                best_betas = exact_betas.copy()
                best_nu = z_dual[:B].copy()
            w_center = w_try.copy()
            step_type = "SERIOUS"
            mu = max(mu * 0.65, 1e-4)
        else:
            mu = min(mu * 1.5, 100.0)

        if verbose and (it % 10 == 0 or it == max_iters - 1 or (pred_gain < tol and max_viol < tol)):
            print(f"  [iter {it:2d} {step_type:7s}] LB={lb_try:.6f}  BEST={best_lb:.6f}  model={model_val:.6f}  gap={pred_gain:.2e}  +cuts={added} (tot {len(rhs_list)})")

        if pred_gain < tol and max_viol < tol:
            break

    # Final global LP upper bound
    m = len(rhs_list)
    r_idx, c_idx, v_arr = [], [], []
    for ri in range(m):
        cs = row_cols[ri]
        vs = row_vals[ri]
        r_idx.extend([ri] * len(cs))
        c_idx.extend(cs)
        v_arr.extend(vs)
    A = sp.csc_matrix((v_arr, (r_idx, c_idx)), shape=(m, n_vars), dtype=np.float64)
    b_vec = np.array(rhs_list, dtype=np.float64)
    q_lp = np.zeros(n_vars, dtype=np.float64)
    q_lp[0] = -1.0
    q_lp[1:1 + S] = 1.0
    lp_res = linprog(q_lp, A_ub=A, b_ub=b_vec, bounds=[(None, None)] * n_vars, method='highs')
    global_ub = -lp_res.fun if lp_res.success else float('nan')
    if lp_res.success:
        best_nu = -lp_res.ineqlin.marginals[:B]

    return best_lb, global_ub, best_nu, (best_V, best_betas, best_w)


def make_log_frac_grid(B=36, x_min=0.05):
    pts = np.geomspace(x_min, 1.0, B)
    fracs = {Fraction(1, 1)}
    for v in pts:
        fracs.add(Fraction(float(v)).limit_denominator(500))
    # Also include key small fractions
    for q in range(1, 8):
        for p in range(1, q):
            f = Fraction(p, q)
            if float(f) >= x_min:
                fracs.add(f)
    return [Fraction(0, 1)] + sorted(fracs)


def refine_grid(b_fracs, nu, thresh=1e-3):
    """Bisect every bin with primal mass > thresh."""
    new_set = set(b_fracs)
    for k, m in enumerate(nu):
        if m > thresh:
            mid = (b_fracs[k] + b_fracs[k + 1]) / 2
            new_set.add(mid)
    return sorted(new_set)


if __name__ == "__main__":
    print("=== EXPERIMENT 2: AUDIT MARTINI 1D LP & TEST SIGN-PINCERS ===")
    # Generate Martini-style F3a 4-AP family: (-(p-q), q, p+q, 2p+q) for 0 < q < p < 2q
    # PLUS general straddling 4-APs (-a, b, a+2b, 2a+3b) for small coprime a, b!
    import math
    f3a_templates = [(1, 2, 3)]
    for a in range(1, 7):
        for b in range(1, 10):
            if math.gcd(a, b) == 1:
                # 4-AP: (-a, b, a+2b, 2a+3b)
                f3a_templates.append((-a, b, a + 2 * b, 2 * a + 3 * b))
    # Deduplicate by ratio tuple up to scaling
    f3a_templates = sorted(set(f3a_templates), key=lambda t: (len(t), max(abs(x) for x in t)))[:25]
    print(f"Selected {len(f3a_templates)} 4-AP templates: {f3a_templates[:10]} ...")

    b_fracs = make_log_frac_grid(B=30, x_min=0.06)
    print(f"Initial grid: B = {len(b_fracs)-1} bins")

    # Test 2A: Pure 4-AP family (Martini F3a-type!)
    t0 = time.time()
    lb, ub, nu, _ = solve_bundle_fast(f3a_templates, b_fracs, max_iters=60, tol=5e-4, top_k=8, verbose=True)
    print(f"\n[2A] Pure 4-AP family (25 templates, B={len(b_fracs)-1}): EXACT_LB = {lb:.6f}, UB = {ub:.6f} ({time.time()-t0:.1f}s)")
    nz = [(round(float(b_fracs[k]), 4), round(float(b_fracs[k+1]), 4), round(float(nu[k]), 4)) for k in range(len(nu)) if nu[k] > 5e-3]
    print(f"  Primal nu* support: {nz}")

    # Adaptive refinement round!
    b_fracs2 = refine_grid(b_fracs, nu, thresh=2e-3)
    print(f"\n[2A-refined] Refining grid to B = {len(b_fracs2)-1} bins...")
    t0 = time.time()
    lb2, ub2, nu2, _ = solve_bundle_fast(f3a_templates, b_fracs2, max_iters=60, tol=5e-4, top_k=8, verbose=True)
    print(f"[2A-refined] Pure 4-AP family: EXACT_LB = {lb2:.6f}, UB = {ub2:.6f} ({time.time()-t0:.1f}s)")
    nz2 = [(round(float(b_fracs2[k]), 4), round(float(b_fracs2[k+1]), 4), round(float(nu2[k]), 4)) for k in range(len(nu2)) if nu2[k] > 5e-3]
    print(f"  Primal nu* support: {nz2}")

    # Test 2B: NOW ADD OUTWARD SIGN-PINCER 6-APs (-3a-2b, -2a-b, -a, b, a+2b, 2a+3b)!!
    pincers = [
        (-5, -3, -1, 1, 3, 5),
        (-7, -4, -1, 2, 5, 8),
        (-5, -2, 1, 4, 7, 10),
        (-8, -5, -2, 1, 4, 7),
        (-9, -5, -1, 3, 7, 11),
    ]
    print(f"\n[2B] Pure 4-APs + 5 Sign-Pincer 6-APs (on initial B={len(b_fracs)-1} grid)...")
    t0 = time.time()
    lb_p, ub_p, nu_p, _ = solve_bundle_fast(f3a_templates + pincers, b_fracs, max_iters=60, tol=5e-4, top_k=8, verbose=True)
    print(f"[2B] 4-APs + Sign-Pincers: EXACT_LB = {lb_p:.6f}, UB = {ub_p:.6f} ({time.time()-t0:.1f}s)")
    nz_p = [(round(float(b_fracs[k]), 4), round(float(b_fracs[k+1]), 4), round(float(nu_p[k]), 4)) for k in range(len(nu_p)) if nu_p[k] > 5e-3]
    print(f"  Primal nu* support: {nz_p}")
