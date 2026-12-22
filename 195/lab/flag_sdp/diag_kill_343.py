"""
Diagnostic: Take the 5-atom primal nu* (value 3.430) that survived Exp 4,
and test which multi-point templates C = (c_1, ..., c_M) are INFEASIBLE for nu*
(meaning NO legal joint distribution mu_C has 1-point marginals == nu*!).

For ANY 5-atom distribution (only 5 support values!), checking exact feasibility on ANY
template of size M <= 7 takes < 0.05 seconds (5^6 = 15,625 tuples max!) via HiGHS LP!
AND better yet, we can ALSO solve the EXACT continuous/multi-atom 1D LP over ALL those
infeasible templates simultaneously to see the EXACT bound jump!!
"""

import itertools
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def find_4aps_and_orig3(C):
    idx = {v: i for i, v in enumerate(C)}
    aps4 = []
    M = len(C)
    for i0 in range(M):
        for i1 in range(M):
            if i0 == i1: continue
            d = C[i1] - C[i0]
            if d <= 0: continue
            c2, c3 = C[i1] + d, C[i1] + 2 * d
            if c2 in idx and c3 in idx:
                aps4.append((i0, i1, idx[c2], idx[c3]))
    orig3 = []
    for i1 in range(M):
        d = C[i1]
        if 2 * d in idx and 3 * d in idx:
            orig3.append((i1, idx[2 * d], idx[3 * d]))
    return aps4, orig3


def test_template_against_nu(C, xs, ps, strict_p_only=False):
    """
    Check if there exists a probability distribution mu on legal tuples k in {0..K-1}^M
    whose single-point marginals all equal ps (for values xs)!
    Returns: (feasible: bool, min_slack: float, dual_w if infeasible)
    """
    M = len(C)
    K = len(xs)
    absC = [abs(c) for c in C]
    aps4, orig3 = find_4aps_and_orig3(C)

    # Enumerate ALL K^M tuples and filter legal ones!
    # For K=5, M<=6 -> at most 15,625 tuples!
    # Check legal under strict_p_only OR exact_pi!
    if not strict_p_only:
        valid_perms = []
        for perm in itertools.permutations(range(M)):
            ok = True
            for i0, i1, i2, i3 in aps4:
                r0, r1, r2, r3 = perm[i0], perm[i1], perm[i2], perm[i3]
                if (r0 < r1 < r2 < r3) or (r0 > r1 > r2 > r3):
                    ok = False; break
            if not ok: continue
            for i1, i2, i3 in orig3:
                if perm[i1] < perm[i2] < perm[i3]:
                    ok = False; break
            if ok:
                valid_perms.append(perm)
        # Convert valid_perms to list of forced-conflict edges? Easier: check per tuple!
        # Vectorized check over all K^M tuples!
    grids = np.meshgrid(*([np.arange(K)] * M), indexing='ij')
    tuples = np.stack([g.ravel() for g in grids], axis=1)  # (N, M)
    N = len(tuples)
    pvals = np.array([[absC[i] * xs[k] for k in range(K)] for i in range(M)])  # (M, K)
    P = np.column_stack([pvals[i, tuples[:, i]] for i in range(M)])  # (N, M)

    eps = 1e-9
    if strict_p_only:
        legal = np.ones(N, dtype=bool)
        for i0, i1, i2, i3 in aps4:
            bad_inc = (P[:, i0] + eps < P[:, i1]) & (P[:, i1] + eps < P[:, i2]) & (P[:, i2] + eps < P[:, i3])
            bad_dec = (P[:, i3] + eps < P[:, i2]) & (P[:, i2] + eps < P[:, i1]) & (P[:, i1] + eps < P[:, i0])
            legal &= ~(bad_inc | bad_dec)
        for i1, i2, i3 in orig3:
            bad = (P[:, i1] + eps < P[:, i2]) & (P[:, i2] + eps < P[:, i3])
            legal &= ~bad
    else:
        # Legal iff EXISTS perm in valid_perms such that for all a, b with perm[a] < perm[b]: P[a] <= P[b] + eps!
        # Equivalent: ordering P along arrival order o_0, ..., o_{M-1} has P[o_r] <= P[o_s] + eps for all r < s
        # i.e. P[o_0] <= P[o_1] <= ... <= P[o_{M-1}] (with eps tol)!
        legal = np.zeros(N, dtype=bool)
        for perm in valid_perms:
            order = [0] * M
            for i, r in enumerate(perm):
                order[r] = i
            ok = np.ones(N, dtype=bool)
            for r in range(M - 1):
                ok &= (P[:, order[r]] <= P[:, order[r + 1]] + eps)
            legal |= ok

    L_tuples = tuples[legal]
    nL = len(L_tuples)
    if nL == 0:
        return False, 1.0, None

    # Check feasibility of A_eq mu = b_eq (marginals == ps) with slack s >= 0:
    # min sum(s) s.t. marginal_i(k) - ps[k] <= s, ps[k] - marginal_i(k) <= s, sum(mu) = 1, mu >= 0
    # Easier: just test pure feasibility with dummy obj 0, or minimize L1 error!
    # Build marginal matrix of shape (M*K, nL)
    rows_i, cols_j, vals = [], [], []
    for i in range(M):
        r_idx = i * K + L_tuples[:, i]
        rows_i.append(r_idx)
        cols_j.append(np.arange(nL))
        vals.append(np.ones(nL))
    rows_i = np.concatenate(rows_i)
    cols_j = np.concatenate(cols_j)
    vals = np.concatenate(vals)

    # Solve min t s.t. |M_mat mu - target| <= t, sum mu = 1, mu >= 0!
    # Variables: [mu (nL), t (1)]
    M_mat = csc_matrix((vals, (rows_i, cols_j)), shape=(M * K, nL))
    target = np.tile(ps, M)
    # A_ub: [M_mat, -1] <= target; [-M_mat, -1] <= -target
    ones_col = csc_matrix(np.full((M * K, 1), -1.0))
    A_ub = sp_vstack([sp_hstack([M_mat, ones_col]), sp_hstack([-M_mat, ones_col])])
    b_ub = np.concatenate([target, -target])
    A_eq = csc_matrix(([1.0] * nL, ([0] * nL, list(range(nL)))), shape=(1, nL + 1))
    b_eq = np.array([1.0])
    c = np.zeros(nL + 1); c[-1] = 1.0
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
    return (res.fun < 1e-6), float(res.fun), (nL, N)


from scipy.sparse import vstack as sp_vstack, hstack as sp_hstack


if __name__ == "__main__":
    # The exact 5-atom primal from Exp 4 (value 3.430)
    xs = np.array([0.380, 0.415, 0.586, 0.635, 1.000])
    ps = np.array([1/6, 1/6, 1/6, 1/6, 1/3])
    print(f"Testing 5-atom primal nu* (E[2/x] = {np.sum(ps * 2.0 / xs):.4f}): xs={xs}, ps={np.round(ps, 4)}")

    candidates = [
        # Single 4-APs & origin
        (1, 2, 3),
        (1, 2, 3, 4),
        (1, 2, 3, 4, 5),
        (1, 2, 3, 4, 5, 6),
        (-1, 2, 5, 8),
        (-1, 3, 7, 11),
        (-2, 5, 12, 19),
        (-3, 7, 17, 27),
        # Chains & Forks (size 5, 6, 7)
        (1, 2, 3, 4, 6),
        (1, 2, 3, 4, 6, 8),
        (1, 2, 3, 4, 6, 9),
        (2, 3, 4, 6, 9, 14),
        (-1, 2, 3, 4, 6, 9, 14),
        (-1, 1, 2, 3, 4, 6, 9),
        (1, 2, 3, 4, 6, 8, 9),
        (1, 2, 3, 4, 6, 8, 12),
        # Multi-scale powers (2, 3) & (2, 5)
        (2, 3, 4, 6, 8, 9, 12),
        (2, 4, 6, 8, 12, 16),
        (3, 4, 6, 8, 9, 12),
        (1, 2, 3, 5, 6, 10),
        (-1, 1, 2, 3, 5, 8),
        (-1, 2, 3, 5, 6, 8),
        (-2, 1, 2, 4, 5, 7),
        # Sign-pincers & symmetric
        (-5, -3, -1, 1, 3, 5),
        (-3, -2, -1, 1, 2, 3),
        (-4, -2, -1, 1, 2, 4),
        (-6, -4, -2, 1, 2, 4, 6),
        # 5-APs / 6-APs straddling
        (-1, 1, 3, 5, 7),
        (-1, 1, 3, 5, 7, 9),
        (-3, -1, 1, 3, 5, 7),
        (-2, 1, 4, 7, 10),
        (-1, 2, 5, 8, 11),
        (-1, 2, 5, 8, 11, 14),
        (-1, 3, 7, 11, 15),
        # Odd-cycle candidates: (4, 6, 9) + (1, 2, 3) + (-1, 4, 9, 14) etc.
        (-1, 4, 6, 9, 14),
        (-2, 5, 8, 12, 19),
        (-2, 4, 5, 6, 12, 19),
        (1, 2, 4, 5, 8, 12, 19),
    ]

    print(f"\n{'Template':32s} | {'strict-p':18s} | {'exact-pi':18s}")
    print("-" * 76)
    for C in candidates:
        if len(C) > 7:
            continue
        f_sp, sl_sp, cnt_sp = test_template_against_nu(C, xs, ps, strict_p_only=True)
        if len(C) <= 6:
            f_pi, sl_pi, cnt_pi = test_template_against_nu(C, xs, ps, strict_p_only=False)
            s_pi = f"FEAS ({cnt_pi[0]}/{cnt_pi[1]})" if f_pi else f"KILL! err={sl_pi:.4f}"
        else:
            s_pi = "(M=7 skip)"
        s_sp = f"FEAS ({cnt_sp[0]}/{cnt_sp[1]})" if f_sp else f"KILL! err={sl_sp:.4f}"
        if (not f_sp) or ("KILL" in s_pi):
            print(f"{str(C):32s} | {s_sp:18s} | {s_pi:18s}   <=== HIT!!")
        else:
            print(f"{str(C):32s} | {s_sp:18s} | {s_pi:18s}")
