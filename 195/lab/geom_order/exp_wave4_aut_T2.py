import time
from pysat.solvers import Cadical195

def has_cont_4ap_quad(i0, i1, i2, i3):
    lo = 0.0; hi = 1e18
    idx = (i0, i1, i2, i3)
    for j in range(4):
        for k in range(j + 1, 4):
            lo = max(lo, (idx[k] - idx[j] - 1) / (k - j))
            hi = min(hi, (idx[k] - idx[j] + 1) / (k - j))
    return lo < hi - 1e-12

def test_aut_T2(depth):
    """
    Test if there exists an arbitrary non-uniform binary tree automorphism phi in Aut(T_2)
    (independent bit-flip s_w in {0, 1} at every internal dyadic node w of depth 0..depth-1)
    avoiding ALL positive-measure continuous monotone 4-APs across the 2^depth leaves!
    Note: for two leaves x < y in [0, 2^depth), let k = bit_length(x ^ y) - 1 (MSB diff),
    and prefix w = x >> (k + 1) at level (depth - 1 - k).
    Then phi(x) < phi(y) iff s(level, w) == 0 (no swap)!
    """
    N = 1 << depth
    # Assign variable ID 1..(N-1) to each internal node (level, prefix)
    # Level 0 has 1 node (root), level d has 2^d nodes -> total 2^depth - 1 variables!
    node_var = {}
    nxt = 1
    for lvl in range(depth):
        for pref in range(1 << lvl):
            node_var[(lvl, pref)] = nxt
            nxt += 1

    def lt_lit(x, y):
        # assumes x < y: returns literal that is True iff phi(x) < phi(y)
        # MSB diff bit position from LSB (0-indexed)
        k = (x ^ y).bit_length() - 1
        lvl = depth - 1 - k
        pref = x >> (k + 1)
        # True means no swap (0 < 1) -> positive literal
        return node_var[(lvl, pref)]

    clauses = []
    # Symmetry break: fix root = True (no swap)
    clauses.append([node_var[(0, 0)]])

    # Enumerate ALL continuous 4-AP quads (i0, i1, i2, i3) in [0, N)
    # Optimization: i0 < i1 < i2 < i3 with has_cont_4ap_quad
    # Notice i1 - i0 = d_approx, i2 - i1 in [d_approx-2, d_approx+2], i3 - i2 in [d_approx-2, d_approx+2]
    n_quads = 0
    for i0 in range(N):
        for i1 in range(i0 + 1, N):
            d1 = i1 - i0
            for i2 in range(max(i1 + 1, i1 + d1 - 2), min(N, i1 + d1 + 3)):
                # quick check on (i0, i1, i2)
                if abs((i2 - i1) - d1) > 2:
                    continue
                for i3 in range(max(i2 + 1, i2 + d1 - 3), min(N, i2 + d1 + 4)):
                    if has_cont_4ap_quad(i0, i1, i2, i3):
                        n_quads += 1
                        v1, v2, v3 = lt_lit(i0, i1), lt_lit(i1, i2), lt_lit(i2, i3)
                        # forbid all True (inc) and all False (dec)
                        clauses.append([-v1, -v2, -v3])
                        clauses.append([v1, v2, v3])

    t0 = time.time()
    solver = Cadical195(bootstrap_with=clauses, with_proof=True)
    sat = solver.solve()
    dt = time.time() - t0
    plen = None
    model_str = None
    if sat:
        m = set(solver.get_model())
        # Compute image permutation of leaves
        perm = []
        for x in range(N):
            out = 0
            for lvl in range(depth):
                bit = (x >> (depth - 1 - lvl)) & 1
                pref = x >> (depth - lvl)
                if node_var[(lvl, pref)] not in m:
                    bit ^= 1
                out = (out << 1) | bit
            perm.append(out)
        model_str = str(perm[:16])
    else:
        proof = solver.get_proof()
        plen = len(proof) if proof else 0
    solver.delete()
    return sat, dt, n_quads, plen, model_str

print("=== Testing ALL non-uniform binary tree automorphisms phi in Aut(T_2) on [0, 1) ===")
for depth in range(2, 8):
    sat, dt, nq, plen, mstr = test_aut_T2(depth)
    print(f"  depth={depth} (N={1<<depth:3d} leaves, {(1<<depth)-1:3d} node bits, {nq:6d} cont-4APs): "
          f"{'SAT' if sat else 'UNSAT':5s} ({dt:.4f}s)" + (f" DRAT={plen}" if not sat else f" sample={mstr}"))
    if not sat:
        break
