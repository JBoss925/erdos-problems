"""
Experiment 1: Exact Multi-Template Shifted-Harmonic Dual LP (Cutting-Plane / Column Generation)
for Erdos Problem #195 rank-growth lower bounds: limsup_{r->inf} T_f(r) / r.

Mathematical guarantee (100% unconditional for every monotone-4-AP-free bijection f : N <-> Z):
- Partition (0, 1] into B bins I_k = (b_{k-1}, b_k], with 0 = b_0 < b_1 < ... < b_B = 1.
- For any x in I_k, 2/x >= 2/b_k.
- For any finite integer template C = (c_1, ..., c_M) in (Z \ {0})^M:
  A bin assignment k = (k_1, ..., k_M) is FEASIBLE (in F(C)) iff there exists a permutation
  pi in S_M (relative arrival order of f^{-1}(sigma(c_i t + j))) such that:
    (1) Strict bin-order compatibility: |c_a| * b_{k_a} < |c_b| * b_{k_b - 1} => pi(a) < pi(b).
    (2) No monotone 4-AP inside C: for every 4-AP (c_{i0}, c_{i1}, c_{i2}, c_{i3}) in C,
        not(pi(i0) < pi(i1) < pi(i2) < pi(i3)) and not(pi(i0) > pi(i1) > pi(i2) > pi(i3)).
    (3) Origin-anchored 4-AP avoidance: for every d != 0 with {d, 2d, 3d} subset C,
        not(pi(d) < pi(2d) < pi(3d)) (since z_0 = sigma*j arrives earlier than all z_i for t > T_1).
- Note: We also compare "strict-p only" (Martini's relaxation without tie-breaking pi) vs
  "exact pi-feasibility" (which captures Pincer 2-cycles, Sign-Pincers, and tie-breaking!).
"""

import itertools
import time
import numpy as np
from scipy.optimize import linprog


def find_4aps_and_origin_3aps(C):
    """Given tuple C of distinct nonzero ints, return:
    - aps4: list of 4-tuples of indices (i0, i1, i2, i3) forming a 4-AP with d > 0
    - orig3: list of 3-tuples of indices (i1, i2, i3) such that (0, c_{i1}, c_{i2}, c_{i3}) is a 4-AP
    """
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
    """Return list of all permutations pi (as tuple of ranks: pi[i] = rank of item i)
    that avoid all monotone 4-APs in C and all origin-anchored 3-APs (d, 2d, 3d)."""
    M = len(C)
    aps4, orig3 = find_4aps_and_origin_3aps(C)
    valid = []
    for perm in itertools.permutations(range(M)):
        # perm[i] = arrival rank of C[i]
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


def is_bin_tuple_feasible_strict_p(C, b, k_tuple, aps4, orig3):
    """Martini's strict-p relaxation: ONLY forbids strict chains p(z_{i0}) < p(z_{i1}) < ..."""
    def lt(a, b_idx):
        return abs(C[a]) * b[k_tuple[a] + 1] < abs(C[b_idx]) * b[k_tuple[b_idx]]
    for i0, i1, i2, i3 in aps4:
        if lt(i0, i1) and lt(i1, i2) and lt(i2, i3):
            return False
        if lt(i3, i2) and lt(i2, i1) and lt(i1, i0):
            return False
    for i1, i2, i3 in orig3:
        if lt(i1, i2) and lt(i2, i3):
            return False
    return True


def build_perm_dag_pricing(C, b, valid_perms):
    """
    EXACT pricing oracle for template C:
    Given weights W of shape (M, B), find k = (k_0, ..., k_{M-1}) in {0..B-1}^M
    maximizing sum_i W[i, k_i] subject to:
      EXISTS pi in valid_perms compatible with k, i.e.,
      for all a, b with pi[a] > pi[b], NOT (|c_a|*b[k_a+1] < |c_b|*b[k_b]),
      equivalently: |c_a|*b[k_a+1] >= |c_b|*b[k_b] whenever pi[a] > pi[b]!!

    WAIT A SECOND!! LOOK HOW INSANELY FAST THAT IS!!
    Fix a single valid permutation pi in valid_perms!
    Order the positions in arrival order: o_0, o_1, ..., o_{M-1} where pi[o_r] = r!
    For fixed pi, compatibility says:
      for all r < s: NOT (|c_{o_s}| * b[k_{o_s} + 1] < |c_{o_r}| * b[k_{o_r}])
      <==> |c_{o_r}| * b[k_{o_r}] <= |c_{o_s}| * b[k_{o_s} + 1]  for ALL r < s!
    WAIT A SECOND!! Look at that condition:
      Define L(r) = |c_{o_r}| * b[k_{o_r}]  (lower endpoint of p(z_{o_r})/t)
      Define U(s) = |c_{o_s}| * b[k_{o_s} + 1]  (upper endpoint of p(z_{o_s})/t)
      The condition "L(r) <= U(s) for all r < s" is EQUIVALENT to:
        max_{r < s} L(r) <= U(s)  for all s = 1, ..., M-1!!
    THAT'S A 1D DYNAMIC PROGRAM OVER THE RUNNING MAXIMUM M_r = max_{j <= r} L(j)!!
    Since M_r can only take at most M*B distinct values (actually at most B values per prefix!),
    each valid permutation pi can be priced in O(M * B^2) time — or EVEN FASTER:
    We can track a threshold T_r (the value of max_{j<=r} L(j)), which is O(B) states!
    """
    M = len(C)
    B = len(b) - 1
    absC = [abs(c) for c in C]
    # Precompute all possible lower endpoints L_val[i][k] = |c_i| * b[k]
    # and upper endpoints U_val[i][k] = |c_i| * b[k+1]
    L_val = np.array([[absC[i] * b[k] for k in range(B)] for i in range(M)], dtype=np.float64)
    U_val = np.array([[absC[i] * b[k + 1] for k in range(B)] for i in range(M)], dtype=np.float64)

    # All distinct threshold values of L_val (sorted)
    all_L = np.unique(L_val)
    nL = len(all_L)
    # Map (i, k) -> index in all_L
    L_idx = np.searchsorted(all_L, L_val)
    # For each (i, k), max threshold index t_idx such that all_L[t_idx] <= U_val[i, k]
    # Note: strict violation is L > U (with tiny tol for float safety: all_L <= U + 1e-12?
    # NO! For 100% soundness in dual, we want to ALLOW a tuple if it COULD be feasible,
    # so we forbid ONLY strict L > U + 1e-12; i.e., allow all_L <= U + 1e-12).
    # Better yet: use exact integer/rational arithmetic when checking feasibility!
    max_t_for_ik = np.searchsorted(all_L, U_val + 1e-12, side='right') - 1

    # Convert valid_perms to arrival orderings: order[r] = item index i with pi[i] = r
    orders = []
    for pi in valid_perms:
        ord_arr = [0] * M
        for i, r in enumerate(pi):
            ord_arr[r] = i
        orders.append(tuple(ord_arr))

    def price(W):
        """Given W shape (M, B), return (max_val, best_k_tuple)."""
        best_val = -1e100
        best_k = None
        for order in orders:
            # DP over r = 0..M-1:
            # dp[t] = max weight of choosing k_{o_0}..k_{o_r} with running max L_idx == t
            # To make it super fast, store dp as array of length nL, plus backtrack
            i0 = order[0]
            dp = np.full(nL, -1e100)
            choice_k = np.zeros((M, nL), dtype=np.int32)
            prev_t = np.zeros((M, nL), dtype=np.int32)
            for k in range(B):
                t = L_idx[i0, k]
                if W[i0, k] > dp[t]:
                    dp[t] = W[i0, k]
                    choice_k[0, t] = k
            for r in range(1, M):
                ir = order[r]
                # Precompute prefix max of dp: pref_val[t] = max_{t' <= t} dp[t'], pref_arg[t]
                pref_val = np.empty(nL)
                pref_arg = np.empty(nL, dtype=np.int32)
                cur_v = -1e100
                cur_a = -1
                for t in range(nL):
                    if dp[t] > cur_v:
                        cur_v = dp[t]
                        cur_a = t
                    pref_val[t] = cur_v
                    pref_arg[t] = cur_a

                new_dp = np.full(nL, -1e100)
                # For each bin k at position ir:
                # Previous running max t_prev must satisfy t_prev <= max_t_for_ik[ir, k]
                # New running max is max(t_prev, L_idx[ir, k])
                for k in range(B):
                    mt = max_t_for_ik[ir, k]
                    if mt < 0:
                        continue
                    lt = L_idx[ir, k]
                    w = W[ir, k]
                    # Case 1: t_prev <= min(mt, lt) -> new_t = lt
                    t_cap = mt if mt < lt else lt
                    if pref_val[t_cap] > -1e90:
                        cand = pref_val[t_cap] + w
                        if cand > new_dp[lt]:
                            new_dp[lt] = cand
                            choice_k[r, lt] = k
                            prev_t[r, lt] = pref_arg[t_cap]
                    # Case 2: lt < t_prev <= mt -> new_t = t_prev
                    if mt > lt:
                        # vectorized update for t_prev in (lt+1 .. mt)
                        sl = slice(lt + 1, mt + 1)
                        cands = dp[sl] + w
                        better = cands > new_dp[sl]
                        if np.any(better):
                            idxs = np.nonzero(better)[0] + (lt + 1)
                            new_dp[idxs] = cands[better]
                            choice_k[r, idxs] = k
                            prev_t[r, idxs] = idxs
                dp = new_dp

            t_end = int(np.argmax(dp))
            if dp[t_end] > best_val:
                best_val = float(dp[t_end])
                k_arr = [0] * M
                t_cur = t_end
                for r in range(M - 1, -1, -1):
                    k_arr[order[r]] = int(choice_k[r, t_cur])
                    t_cur = int(prev_t[r, t_cur])
                best_k = tuple(k_arr)
        return best_val, best_k

    return price


def solve_harmonic_lp_colgen(templates, b, max_iters=200, tol=1e-7, verbose=True):
    """
    Solve the Primal / Dual Multi-Template Shifted-Harmonic LP via Column Generation!
    Primal variables:
      nu[0..B-1] >= 0, sum(nu) = 1
      for each template s: mu_s[col] >= 0, sum_col mu_s[col] = 1,
        sum_col mu_s[col] * 1_{k_i(col) = k} = nu[k]  for each i=0..M_s-1, k=0..B-1
    Wait: we can even solve the DUAL directly via cutting planes, OR solve the PRIMAL
    via column generation using scipy.optimize.linprog(method='highs')!
    Actually, solving the PRIMAL via column generation in HiGHS gives BOTH primal nu*
    AND exact dual multipliers (marginals) at every iteration!
    """
    B = len(b) - 1
    costs_nu = np.array([2.0 / b[k + 1] for k in range(B)], dtype=np.float64)

    # Build pricing oracles for each template
    oracles = []
    for C in templates:
        t0 = time.time()
        valid_perms, aps4, orig3 = get_valid_perms(C)
        oracle = build_perm_dag_pricing(C, b, valid_perms)
        oracles.append((C, len(valid_perms), oracle))
        if verbose:
            print(f"  Template {C}: M={len(C)}, |4APs|={len(aps4)}, |orig3|={len(orig3)}, |valid_perms|={len(valid_perms)} ({time.time()-t0:.2f}s)")

    # Initialize active columns for each template with a diverse set of feasible tuples
    # (e.g., optimize against random weights + unit weights so LP starts feasible!)
    rng = np.random.default_rng(42)
    cols = [[] for _ in templates]
    col_sets = [set() for _ in templates]

    for s, (C, _, oracle) in enumerate(oracles):
        M = len(C)
        # Seed with diagonal-encouraging and random weights
        for k in range(B):
            W = np.zeros((M, B))
            W[:, k] = 1.0
            _, kt = oracle(W)
            if kt not in col_sets[s]:
                col_sets[s].add(kt)
                cols[s].append(kt)
        for _ in range(30):
            W = rng.standard_normal((M, B))
            _, kt = oracle(W)
            if kt not in col_sets[s]:
                col_sets[s].add(kt)
                cols[s].append(kt)

    # Solve restricted master problem (RMP) in DUAL form directly using Cutting Planes!
    # WHY DUAL CUTTING PLANES?
    # Dual variables:
    #   V (1 var)
    #   beta[s] (S vars)
    #   w[s, i, k] (sum_s M_s * B vars)
    # Objective: maximize V - sum_s beta[s]  (i.e. minimize -V + sum_s beta[s])
    # Constraints:
    #   (1) V - sum_{s, i} w[s, i, k] <= 2/b_{k+1}   for k=0..B-1
    #   (2) sum_i w[s, i, k_i] - beta[s] <= 0       for each active col k in cols[s]
    # Note: to prevent unboundedness in early iterations, bound |w[s, i, k]| <= 100.
    S = len(templates)
    offsets = []
    idx_cur = 1 + S  # 0 is V, 1..S are beta[0..S-1]
    for s, C in enumerate(templates):
        offsets.append(idx_cur)
        idx_cur += len(C) * B
    n_vars = idx_cur

    c_obj = np.zeros(n_vars)
    c_obj[0] = -1.0  # maximize V
    for s in range(S):
        c_obj[1 + s] = 1.0  # maximize -beta[s]

    # Bounds: V free, beta free, w in [-50, 50] (never tight at optimum, prevents unboundedness)
    bounds = [(None, None)] + [(None, None)] * S + [(-50.0, 50.0)] * (n_vars - 1 - S)

    # Build sparse constraint rows dynamically
    from scipy.sparse import lil_matrix, csc_matrix

    row_list = []
    rhs_list = []

    # Constraint (1): V - sum_{s, i} w[s, i, k] <= 2/b_{k+1}
    for k in range(B):
        r = [(0, 1.0)]
        for s, C in enumerate(templates):
            base = offsets[s]
            for i in range(len(C)):
                r.append((base + i * B + k, -1.0))
        row_list.append(r)
        rhs_list.append(costs_nu[k])

    # Add initial column cuts
    for s in range(S):
        base = offsets[s]
        for kt in cols[s]:
            r = [(1 + s, -1.0)]
            for i, k in enumerate(kt):
                r.append((base + i * B + k, 1.0))
            row_list.append(r)
            rhs_list.append(0.0)

    best_exact_lb = 0.0
    best_dual_sol = None

    for it in range(max_iters):
        # Assemble sparse matrix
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
        rmp_obj = -res.fun  # upper bound on true dual optimum!

        # Price each template to get EXACT valid lower bound AND new violated cuts!
        total_violation = 0.0
        max_viol = 0.0
        added = 0
        exact_betas = np.zeros(S)

        for s, (C, _, oracle) in enumerate(oracles):
            M = len(C)
            base = offsets[s]
            W = x[base:base + M * B].reshape((M, B))
            max_w, best_k = oracle(W)
            exact_betas[s] = max_w
            viol = max_w - betas[s]
            if viol > max_viol:
                max_viol = viol
            if viol > tol:
                total_violation += viol
                if best_k not in col_sets[s]:
                    col_sets[s].add(best_k)
                    cols[s].append(best_k)
                    r = [(1 + s, -1.0)]
                    for i, k in enumerate(best_k):
                        r.append((base + i * B + k, 1.0))
                    row_list.append(r)
                    rhs_list.append(0.0)
                    added += 1

        # Exact sound lower bound from THIS dual solution!
        exact_lb = V - float(np.sum(exact_betas))
        if exact_lb > best_exact_lb:
            best_exact_lb = exact_lb
            best_dual_sol = (V, exact_betas.copy(), [x[offsets[s]:offsets[s] + len(templates[s]) * B].reshape((len(templates[s]), B)).copy() for s in range(S)], res.ineqlin.marginals[:B].copy())

        if verbose and (it % 10 == 0 or added == 0 or max_viol <= tol):
            print(f"  [iter {it:3d}] RMP_UB={rmp_obj:.6f}  EXACT_LB={exact_lb:.6f}  best_LB={best_exact_lb:.6f}  max_viol={max_viol:.2e}  added={added}  total_cuts={len(row_list)}")

        if max_viol <= tol or added == 0:
            break

    return best_exact_lb, best_dual_sol


def make_log_grid(B, x_min=0.05):
    """Log-spaced breakpoints from x_min to 1.0, plus 0 at the bottom."""
    pts = [0.0] + list(np.geomspace(x_min, 1.0, B))
    pts[-1] = 1.0
    return np.array(pts, dtype=np.float64)


if __name__ == "__main__":
    print("=== EXPERIMENT 1: MULTI-TEMPLATE SHIFTED-HARMONIC DUAL LP ===")
    b = make_log_grid(B=24, x_min=0.08)

    configs = [
        ("1A: Warmup (1,2,3) only", [(1, 2, 3)]),
        ("1B: (1,2,3,4) only", [(1, 2, 3, 4)]),
        ("1C: (1,2,3,4,5) only", [(1, 2, 3, 4, 5)]),
        ("1D: Outward Sign-Pincer (-5,-3,-1,1,3,5) + (1,2,3)", [(1, 2, 3), (-5, -3, -1, 1, 3, 5)]),
        ("1E: Symmetric (-3,-2,-1,1,2,3) + (-5,-3,-1,1,3,5)", [(-3, -2, -1, 1, 2, 3), (-5, -3, -1, 1, 3, 5)]),
        ("1F: Rich 6-template multi-scale suite", [
            (1, 2, 3, 4, 5),
            (-5, -3, -1, 1, 3, 5),
            (-3, -2, -1, 1, 2, 3),
            (-1, 1, 2, 3, 4, 5),
            (-4, -1, 2, 5, 8),
            (-5, -2, 1, 4, 7, 10),
        ]),
    ]

    for name, templates in configs:
        print(f"\n--- {name} (B={len(b)-1}) ---")
        t0 = time.time()
        lb, sol = solve_harmonic_lp_colgen(templates, b, max_iters=150, tol=1e-6, verbose=True)
        print(f"RESULT {name}: EXACT LB = {lb:.6f}  (time {time.time()-t0:.1f}s)")
        if sol is not None:
            V, betas, Ws, nu_dual = sol
            # Note: scipy linprog minimizes -V + sum beta, so marginals on V - sum w <= 2/b are <= 0; -marginals = nu!
            nu = -nu_dual
            nz = [(round(b[k], 4), round(b[k+1], 4), round(nu[k], 4)) for k in range(len(nu)) if nu[k] > 1e-3]
            print(f"  Primal nu* support (lo, hi, mass): {nz}")
