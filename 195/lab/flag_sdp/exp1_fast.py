"""
Experiment 1 (Blazing-Fast Vectorized Multi-Cut Edition):
Exact Multi-Template Shifted-Harmonic Dual LP with:
- Vectorized NumPy DP pricing over ALL valid permutations pi in parallel (~1ms/call!)
- Multi-cut generation (adds top violated feasible tuples across permutations per iter)
- Farey rational breakpoints (so 1/2, 2/3, 3/4, 3/5, 4/5, etc. are EXACT!)
- Direct comparison: Strict-p (Martini relaxation) vs Exact-pi (Tie-breaking + Pincers!)
"""

import itertools
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def make_farey_grid(max_den=12, min_val=Fraction(1, 12)):
    """Exact sorted rational breakpoints in (0, 1] with denominator <= max_den."""
    fracs = {Fraction(1, 1)}
    for q in range(1, max_den + 1):
        for p in range(1, q + 1):
            f = Fraction(p, q)
            if f >= min_val:
                fracs.add(f)
    sorted_f = [Fraction(0, 1)] + sorted(fracs)
    return sorted_f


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


def build_vectorized_pricing(C, b_fracs, valid_perms):
    """
    Exact vectorized DP pricing across ALL P = len(valid_perms) permutations simultaneously!
    Uses EXACT Fraction comparisons to build the compatibility tables (zero floating-point bugs!).
    """
    M = len(C)
    B = len(b_fracs) - 1
    absC = [abs(c) for c in C]

    # Exact Fraction endpoints:
    # For bin k (0..B-1), interval is (b_fracs[k], b_fracs[k+1]]
    # L(i, k) = |c_i| * b_fracs[k],  U(i, k) = |c_i| * b_fracs[k+1]
    # Strict bin-order violation for r < s is: U(o_s, k_s) < L(o_r, k_r) (strict <).
    # So ALLOWED iff L(o_r, k_r) <= U(o_s, k_s) for all r < s.
    all_L_set = set()
    L_mat = [[absC[i] * b_fracs[k] for k in range(B)] for i in range(M)]
    U_mat = [[absC[i] * b_fracs[k + 1] for k in range(B)] for i in range(M)]
    for i in range(M):
        for k in range(B):
            all_L_set.add(L_mat[i][k])
    all_L = sorted(all_L_set)
    nL = len(all_L)
    L_to_idx = {v: idx for idx, v in enumerate(all_L)}

    L_idx = np.array([[L_to_idx[L_mat[i][k]] for k in range(B)] for i in range(M)], dtype=np.int32)
    # max_t[i, k] = largest idx such that all_L[idx] <= U_mat[i][k]
    import bisect
    max_t = np.array([[bisect.bisect_right(all_L, U_mat[i][k]) - 1 for k in range(B)] for i in range(M)], dtype=np.int32)

    # Arrival orders: orders[p, r] = item index i at arrival rank r in perm p
    P = len(valid_perms)
    orders = np.zeros((P, M), dtype=np.int32)
    for p, pi in enumerate(valid_perms):
        for i, r in enumerate(pi):
            orders[p, r] = i

    def price_multi(W, top_k=25):
        """
        Given W of shape (M, B):
        Run vectorized DP over all P permutations simultaneously!
        Returns: (global_max_val, list of (val, k_tuple) for top distinct perms)
        """
        # dp shape: (P, nL)
        NEG = -1e100
        dp = np.full((P, nL), NEG, dtype=np.float64)
        choice_k = np.zeros((M, P, nL), dtype=np.int32)
        prev_t = np.zeros((M, P, nL), dtype=np.int32)

        p_arange = np.arange(P)
        # r = 0
        i0 = orders[:, 0]  # (P,)
        for k in range(B):
            lt = L_idx[i0, k]      # (P,)
            w = W[i0, k]           # (P,)
            cur = dp[p_arange, lt]
            mask = w > cur
            if np.any(mask):
                pm = p_arange[mask]
                lm = lt[mask]
                dp[pm, lm] = w[mask]
                choice_k[0, pm, lm] = k

        # r = 1 .. M-1
        for r in range(1, M):
            ir = orders[:, r]  # (P,)
            # Compute prefix max along axis=1 (over t=0..nL-1)
            pref_val = np.maximum.accumulate(dp, axis=1)
            # Compute argmax of prefix max
            # Fast way: where pref_val increases (or t==0), arg is t; else carry forward!
            # Even faster in numpy:
            is_new = np.empty((P, nL), dtype=bool)
            is_new[:, 0] = True
            is_new[:, 1:] = dp[:, 1:] > pref_val[:, :-1]
            t_grid = np.broadcast_to(np.arange(nL, dtype=np.int32), (P, nL))
            pref_arg = np.maximum.accumulate(np.where(is_new, t_grid, 0), axis=1)

            new_dp = np.full((P, nL), NEG, dtype=np.float64)
            ck_r = choice_k[r]
            pt_r = prev_t[r]

            for k in range(B):
                mt = max_t[ir, k]   # (P,)
                lt = L_idx[ir, k]   # (P,)
                w = W[ir, k]        # (P,)

                # Case 1: t_prev <= min(mt, lt) -> new_t = lt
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

                # Case 2: lt < t_prev <= mt -> new_t = t_prev
                # Vectorized via mask over (P, nL) for those p where mt > lt
                has2 = mt > lt
                if np.any(has2):
                    p2 = p_arange[has2]
                    lt2 = lt[has2][:, None]
                    mt2 = mt[has2][:, None]
                    t_row = np.arange(nL, dtype=np.int32)[None, :]
                    in_range = (t_row > lt2) & (t_row <= mt2)
                    cands2 = dp[p2] + w[p2][:, None]
                    better2 = in_range & (cands2 > new_dp[p2]) & (dp[p2] > -1e90)
                    if np.any(better2):
                        sub_p, sub_t = np.nonzero(better2)
                        gp = p2[sub_p]
                        new_dp[gp, sub_t] = cands2[sub_p, sub_t]
                        ck_r[gp, sub_t] = k
                        pt_r[gp, sub_t] = sub_t

            dp = new_dp

        # Best over t for each perm p
        best_t = np.argmax(dp, axis=1)
        best_vals = dp[p_arange, best_t]
        order_p = np.argsort(-best_vals)

        results = []
        seen_k = set()
        for p in order_p:
            v = float(best_vals[p])
            if v < -1e90:
                break
            # Backtrack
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


def solve_multi_template_lp(templates, b_fracs, max_iters=120, tol=1e-6, top_k=25, verbose=True):
    B = len(b_fracs) - 1
    b_float = np.array([float(x) for x in b_fracs], dtype=np.float64)
    costs_nu = np.array([2.0 / b_float[k + 1] for k in range(B)], dtype=np.float64)

    oracles = []
    for C in templates:
        t0 = time.time()
        valid_perms, aps4, orig3 = get_valid_perms(C)
        oracle = build_vectorized_pricing(C, b_fracs, valid_perms)
        oracles.append((C, len(valid_perms), oracle))
        if verbose:
            print(f"  Template {C}: M={len(C)}, |4APs|={len(aps4)}, |orig3|={len(orig3)}, |valid_perms|={len(valid_perms)} ({time.time()-t0:.2f}s)")

    S = len(templates)
    offsets = []
    idx_cur = 1 + S
    for s, C in enumerate(templates):
        offsets.append(idx_cur)
        idx_cur += len(C) * B
    n_vars = idx_cur

    c_obj = np.zeros(n_vars)
    c_obj[0] = -1.0
    for s in range(S):
        c_obj[1 + s] = 1.0

    # Symmetry gauge fixing: without loss of generality, for each template s and position i,
    # we can shift w[s, i, :] by +c_i and beta[s] by +sum c_i without changing ANYTHING!
    # So fix w[s, i, B-1] = 0 for all s, i! That removes gauge degeneracy & speeds up convergence!
    bounds = [(None, None)] + [(None, None)] * S + [(-25.0, 25.0)] * (n_vars - 1 - S)
    for s, C in enumerate(templates):
        base = offsets[s]
        for i in range(len(C)):
            bounds[base + i * B + (B - 1)] = (0.0, 0.0)

    # Seed initial feasible columns
    rng = np.random.default_rng(123)
    col_sets = [set() for _ in range(S)]
    row_list = []
    rhs_list = []

    # Constraint (1): V - sum_{s, i} w[s, i, k] <= 2 / b_{k+1}
    for k in range(B):
        r = [(0, 1.0)]
        for s, C in enumerate(templates):
            base = offsets[s]
            for i in range(len(C)):
                r.append((base + i * B + k, -1.0))
        row_list.append(r)
        rhs_list.append(costs_nu[k])

    def add_col(s, kt):
        if kt in col_sets[s]:
            return False
        col_sets[s].add(kt)
        base = offsets[s]
        r = [(1 + s, -1.0)]
        for i, k in enumerate(kt):
            r.append((base + i * B + k, 1.0))
        row_list.append(r)
        rhs_list.append(0.0)
        return True

    for s, (C, _, oracle) in enumerate(oracles):
        M = len(C)
        for k in range(B):
            W = np.zeros((M, B))
            W[:, k] = 1.0
            _, res_list = oracle(W, top_k=5)
            for _, kt in res_list:
                add_col(s, kt)
        for _ in range(15):
            W = rng.standard_normal((M, B))
            _, res_list = oracle(W, top_k=10)
            for _, kt in res_list:
                add_col(s, kt)

    best_exact_lb = 0.0
    best_dual = None

    for it in range(max_iters):
        n_rows = len(row_list)
        rows_i, cols_j, vals = [], [], []
        for ri, r in enumerate(row_list):
            for cj, v in r:
                rows_i.append(ri)
                cols_j.append(cj)
                vals.append(v)
        A_ub = csc_matrix((vals, (rows_i, cols_j)), shape=(n_rows, n_vars))
        b_ub = np.array(rhs_list, dtype=np.float64)

        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
        if not res.success:
            print(f"  [iter {it}] LP failed: {res.message}")
            break

        x = res.x
        V = x[0]
        betas = x[1:1 + S]
        rmp_ub = -res.fun

        max_viol = 0.0
        added = 0
        exact_betas = np.zeros(S)
        for s, (C, _, oracle) in enumerate(oracles):
            M = len(C)
            base = offsets[s]
            W = x[base:base + M * B].reshape((M, B))
            max_w, res_list = oracle(W, top_k=top_k)
            exact_betas[s] = max_w
            viol = max_w - betas[s]
            if viol > max_viol:
                max_viol = viol
            for val_k, kt in res_list:
                if val_k - betas[s] > tol * 0.5:
                    if add_col(s, kt):
                        added += 1

        exact_lb = V - float(np.sum(exact_betas))
        if exact_lb > best_exact_lb:
            best_exact_lb = exact_lb
            nu = -res.ineqlin.marginals[:B]
            Ws = [x[offsets[s]:offsets[s] + len(templates[s]) * B].reshape((len(templates[s]), B)).copy() for s in range(S)]
            best_dual = (V, exact_betas.copy(), Ws, nu.copy())

        if verbose and (it % 5 == 0 or added == 0 or max_viol <= tol):
            print(f"  [iter {it:3d}] RMP_UB={rmp_ub:.6f}  EXACT_LB={exact_lb:.6f}  best_LB={best_exact_lb:.6f}  max_viol={max_viol:.2e}  added={added}  cuts={len(row_list)}")

        if max_viol <= tol or added == 0:
            break

    return best_exact_lb, best_dual


if __name__ == "__main__":
    print("=== EXPERIMENT 1 (FAST VECTORIZED): MULTI-TEMPLATE HARMONIC LP ===")
    b_fracs = make_farey_grid(max_den=10, min_val=Fraction(1, 10))
    print(f"Farey grid (max_den=10, min=1/10): B = {len(b_fracs)-1} bins")

    configs = [
        ("1A: (1,2,3) exact Farey", [(1, 2, 3)]),
        ("1B: (1,2,3,4) exact Farey", [(1, 2, 3, 4)]),
        ("1C: (1,2,3,4,5) exact Farey", [(1, 2, 3, 4, 5)]),
        ("1D: Sign-Pincer (-5,-3,-1,1,3,5) + (1,2,3)", [(1, 2, 3), (-5, -3, -1, 1, 3, 5)]),
        ("1E: Symmetric (-3,-2,-1,1,2,3) + (-5,-3,-1,1,3,5)", [(-3, -2, -1, 1, 2, 3), (-5, -3, -1, 1, 3, 5)]),
        ("1F: Rich 6-template suite", [
            (1, 2, 3, 4, 5),
            (-5, -3, -1, 1, 3, 5),
            (-3, -2, -1, 1, 2, 3),
            (-1, 1, 2, 3, 4, 5),
            (-4, -1, 2, 5, 8),
            (-5, -2, 1, 4, 7, 10),
        ]),
    ]

    for name, templates in configs:
        print(f"\n--- {name} ---")
        t0 = time.time()
        lb, sol = solve_multi_template_lp(templates, b_fracs, max_iters=100, tol=1e-6, top_k=25, verbose=True)
        print(f"RESULT {name}: EXACT LB = {lb:.6f}  (time {time.time()-t0:.1f}s)")
        if sol is not None:
            V, betas, Ws, nu = sol
            nz = [(str(b_fracs[k]), str(b_fracs[k+1]), round(float(nu[k]), 4)) for k in range(len(nu)) if nu[k] > 1e-3]
            print(f"  Primal nu* support: {nz}")
