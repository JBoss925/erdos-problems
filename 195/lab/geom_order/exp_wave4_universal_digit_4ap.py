import time
from pysat.solvers import Cadical195

def has_cont_4ap_quad(i0, i1, i2, i3):
    """
    True iff there exist x_k in (i_k, i_k + 1) forming a strict 4-AP:
    x_k = x_0 + k*d, d > 0.
    Exact feasibility: exists x_0, d > 0 such that i_k < x_0 + k*d < i_k + 1 for k=0,1,2,3.
    Equivalent to:
      max_k (i_k - k*d) < min_k (i_k + 1 - k*d) for some d > 0
    <=> for all j, k: i_j - j*d < i_k + 1 - k*d
    <=> max_{k > j} (i_k - i_j - 1) / (k - j) < min_{k > j} (i_k - i_j + 1) / (k - j)
    and the upper bound > 0.
    """
    lo = 0.0
    hi = 1e18
    idx = (i0, i1, i2, i3)
    for j in range(4):
        for k in range(j + 1, 4):
            num_lo = idx[k] - idx[j] - 1
            num_hi = idx[k] - idx[j] + 1
            den = k - j
            lo = max(lo, num_lo / den)
            hi = min(hi, num_hi / den)
    return lo < hi - 1e-12

def test_base_B_4ap_free(B, alternating=False):
    """
    Check if there exists pi in S_B (or alternating (pi0, pi1) in S_B x S_B) such that
    the self-similar base-B digit map on [0, 1) avoids positive-measure continuous monotone 4-APs
    at Level 1 (single-digit intervals) AND Level 2 (2-digit intervals of length 1/B^2)!
    For alternating=False: pi0 = pi1 = pi.
    """
    # Represent order of pi0 and pi1 by pairwise variables lt0(i,j) and lt1(i,j)
    # (equivalent to a permutation pi in S_B!)
    n_maps = 2 if alternating else 1
    lt = [[[0] * B for _ in range(B)] for _ in range(n_maps)]
    nxt = 1
    for m in range(n_maps):
        for i in range(B):
            for j in range(i + 1, B):
                lt[m][i][j] = nxt
                lt[m][j][i] = -nxt
                nxt += 1

    clauses = []
    # 1. Transitivity for each map
    for m in range(n_maps):
        for i in range(B):
            for j in range(i + 1, B):
                for k in range(j + 1, B):
                    a, b, c = lt[m][i][j], lt[m][j][k], lt[m][k][i]
                    clauses.append((-a, -b, -c))
                    clauses.append((a, b, c))

    # 2. Level-1 continuous 4-APs across 4 distinct digits i0 < i1 < i2 < i3
    l1_quads = []
    for i0 in range(B):
        for i1 in range(i0 + 1, B):
            for i2 in range(i1 + 1, B):
                for i3 in range(i2 + 1, B):
                    if has_cont_4ap_quad(i0, i1, i2, i3):
                        l1_quads.append((i0, i1, i2, i3))
    for m in range(n_maps):
        for i0, i1, i2, i3 in l1_quads:
            v1, v2, v3 = lt[m][i0][i1], lt[m][i1][i2], lt[m][i2][i3]
            clauses.append((-v1, -v2, -v3))
            clauses.append((v1, v2, v3))

    # 3. Level-2 continuous 4-APs (2-digit intervals of width 1/B^2)!
    # A 2-digit interval is (u, d) representing [u/B + d/B^2, u/B + (d+1)/B^2) = [u*B+d, u*B+d+1)/B^2.
    # Its order under h: compare pi_0(u) first; if equal, compare pi_1(d)!
    # Check ALL continuous 4-APs on 2-digit intervals that split across at least 2 distinct top digits
    # (specifically: 2+2 across u < u+1, or 1+3 / 3+1 across u < u+1, or 1+2+1 across u < u+1 < u+2)!
    # Even simpler: for any two adjacent top digits (u, u+1), the 2-digit subintervals in [0, 2B)
    # with a0 < a1 < a2 < a3 forming a continuous 4-AP AND spanning BOTH [0, B) and [B, 2B):
    #   - 2+2: a0 < a1 < B <= a2 < a3 < 2B
    #   - 1+3: a0 < B <= a1 < a2 < a3 < 2B (requires pi_1(a1-B) < pi_1(a2-B) < pi_1(a3-B) in SAME dir as u -> u+1!)
    #   - 3+1: a0 < a1 < a2 < B <= a3 < 2B (requires pi_1(a0) < pi_1(a1) < pi_1(a2) in SAME dir as u -> u+1!)
    # Note: for alternating=True, level 2 -> level 3 ALSO applies with (pi_0, pi_1) swapped!
    pairs_to_check = [(0, 0)] if not alternating else [(0, 1), (1, 0)]

    # Precompute continuous 4-APs in [0, 2B) spanning B:
    span_22 = []
    span_13 = []
    span_31 = []
    for a0 in range(B):
        for a1 in range(a0 + 1, 2 * B):
            for a2 in range(a1 + 1, 2 * B):
                for a3 in range(a2 + 1, 2 * B):
                    if a3 < B:
                        continue
                    # Quick bound before exact check
                    if a3 - a0 > 3 * (a1 - a0 + 2):
                        continue
                    if not has_cont_4ap_quad(a0, a1, a2, a3):
                        continue
                    if a1 < B and a2 >= B:
                        span_22.append((a0, a1, a2 - B, a3 - B))
                    elif a1 >= B:
                        span_13.append((a0, a1 - B, a2 - B, a3 - B))
                    elif a2 < B:
                        span_31.append((a0, a1, a2, a3 - B))

    # Auxiliary indicators: inc_adj[m] <=> exists u with pi_m(u) < pi_m(u+1)
    #                       dec_adj[m] <=> exists u with pi_m(u) > pi_m(u+1)
    # Since pi_m is a total order on B >= 2 elements:
    # Actually we can just encode directly: for each u in 0..B-2, lt[m0][u][u+1] triggers the inc clauses,
    # and -lt[m0][u][u+1] triggers the dec clauses!
    # Even cleaner: introduce 2 booleans has_inc[m0], has_dec[m0]:
    # lt[m0][u][u+1] => has_inc[m0],  -lt[m0][u][u+1] => has_dec[m0]!
    has_inc = [nxt + 2 * m for m in range(n_maps)]
    has_dec = [nxt + 2 * m + 1 for m in range(n_maps)]
    nxt += 2 * n_maps

    for m0 in range(n_maps):
        for u in range(B - 1):
            clauses.append((-lt[m0][u][u + 1], has_inc[m0]))
            clauses.append((lt[m0][u][u + 1], has_dec[m0]))

    for m0, m1 in pairs_to_check:
        hi_var = has_inc[m0]
        hd_var = has_dec[m0]
        for d0, d1, d2, d3 in span_22:
            # if has_inc[m0]: forbid d0 < d1 and d2 < d3 in m1
            clauses.append((-hi_var, -lt[m1][d0][d1], -lt[m1][d2][d3]))
            # if has_dec[m0]: forbid d0 > d1 and d2 > d3 in m1
            clauses.append((-hd_var, lt[m1][d0][d1], lt[m1][d2][d3]))
        for d0, d1, d2, d3 in span_13:
            clauses.append((-hi_var, -lt[m1][d1][d2], -lt[m1][d2][d3]))
            clauses.append((-hd_var, lt[m1][d1][d2], lt[m1][d2][d3]))
        for d0, d1, d2, d3 in span_31:
            clauses.append((-hi_var, -lt[m1][d0][d1], -lt[m1][d1][d2]))
            clauses.append((-hd_var, lt[m1][d0][d1], lt[m1][d1][d2]))

    t0 = time.time()
    solver = Cadical195(bootstrap_with=clauses)
    sat = solver.solve()
    dt = time.time() - t0
    perms = None
    if sat:
        model = set(solver.get_model())
        perms = []
        for m in range(n_maps):
            p = [sum(1 for j in range(B) if i != j and lt[m][j][i] in model) for i in range(B)]
            perms.append(tuple(p))
    solver.delete()
    return sat, dt, perms

print("=== 1. Single-level self-similar base-B digit permutations (Level 1 + adjacent Level 2) ===")
for B in range(2, 29):
    sat, dt, perms = test_base_B_4ap_free(B, alternating=False)
    print(f"  B={B:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.4f}s)" + (f" pi={perms[0]}" if sat else ""))

print("\n=== 2. 2-level alternating base-B digit permutations (pi0, pi1) in S_B x S_B ===")
for B in range(2, 16):
    sat, dt, perms = test_base_B_4ap_free(B, alternating=True)
    print(f"  B={B:2d} (alt): {'SAT' if sat else 'UNSAT':5s} ({dt:.4f}s)" + (f" pi0={perms[0]}, pi1={perms[1]}" if sat else ""))
