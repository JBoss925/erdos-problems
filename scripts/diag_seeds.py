"""Diagnostic: check exact initial energies of LM+inf and Furedi quotient subsets BEFORE melting."""
import numpy as np
from furedi_frontier import build_furedi_f13, build_furedi_f9
from export_small_certificates import build_lm_f9_f3, build_lm_f8_f4
from verify import verify_k2t_coloring

# 1. LM27 + inf for R_3(K_{2,4}) on K_28
lm27 = build_lm_f9_f3()
verts27 = [(a, b, y) for a in range(3) for b in range(3) for y in range(3)]
for mode in range(3):
    c28 = np.zeros((28, 28), dtype=int)
    c28[:27, :27] = lm27
    for i, v in enumerate(verts27):
        c28[i, 27] = c28[27, i] = v[mode]
    vi = verify_k2t_coloring(c28, 3, 4)
    print(f"LM27+inf mode={mode}: viols={vi['violations']} max_cd={vi['max_codegree']} edges={vi['edge_counts']}")

# 2. LM32 + inf for R_4(K_{2,3}) on K_33
lm32 = build_lm_f8_f4()
verts32 = [(x, y) for x in range(8) for y in range(4)]
for name, fn in [("x&3", lambda x, y: x & 3), ("y", lambda x, y: y), ("(x>>1)&3", lambda x, y: (x >> 1) & 3)]:
    c33 = np.zeros((33, 33), dtype=int)
    c33[:32, :32] = lm32
    for i, (x, y) in enumerate(verts32):
        c33[i, 32] = c33[32, i] = fn(x, y)
    vi = verify_k2t_coloring(c33, 4, 3)
    print(f"LM32+inf {name}: viols={vi['violations']} max_cd={vi['max_codegree']}")


def greedy_fill(sub, k, t):
    n = sub.shape[0]
    L = t - 1
    c = sub.copy()
    adj = [[0] * n for _ in range(k)]
    for i in range(n):
        for j in range(i + 1, n):
            if c[i, j] >= 0:
                adj[c[i, j]][i] |= 1 << j
                adj[c[i, j]][j] |= 1 << i
    miss = [(i, j) for i in range(n) for j in range(i + 1, n) if c[i, j] < 0]
    for i, j in miss:
        best_col, best_inc = 0, 10**9
        for col_id in range(k):
            inc = 0
            for u, v in [(i, j), (j, i)]:
                m = adj[col_id][v]
                while m:
                    lsb = m & -m
                    w = lsb.bit_length() - 1
                    m ^= lsb
                    if w != u:
                        cd = (adj[col_id][u] & adj[col_id][w]).bit_count()
                        if cd >= L:
                            inc += 1
            if inc < best_inc:
                best_inc = inc
                best_col = col_id
        c[i, j] = c[j, i] = best_col
        adj[best_col][i] |= 1 << j
        adj[best_col][j] |= 1 << i
    return c


print("\n--- Furedi F_13 greedy fill (ZERO melting!) ---")
for ftype in ["anisotropic", "hyperbolic"]:
    col42, lid42 = build_furedi_f13(ftype)
    by_line = {}
    for i, l in enumerate(lid42):
        by_line.setdefault(l, []).append(i)
    lines_sorted = sorted(by_line.keys())
    # First check whole lines deleted (try deleting one line from orthogonal pairs!)
    # Find orthogonal pairs of lines
    pairs = []
    seen_l = set()
    for l1 in lines_sorted:
        if l1 in seen_l:
            continue
        v1 = by_line[l1][0]
        orth = [l2 for l2 in lines_sorted if col42[v1, by_line[l2][0]] == -1 and l2 != l1]
        if orth:
            l2 = orth[0]
            pairs.append((l1, l2))
            seen_l.add(l1)
            seen_l.add(l2)
        else:
            pairs.append((l1, None))
            seen_l.add(l1)
    print(f"F13 {ftype} line pairs: {pairs}")
    # Delete 1 line from each of d pairs!
    for d in range(1, min(7, len(pairs) + 1)):
        del_lines = set(p[0] for p in pairs[:d] if p[1] is not None)
        sub_idx = [i for i, l in enumerate(lid42) if l not in del_lines]
        cg = greedy_fill(col42[np.ix_(sub_idx, sub_idx)], 3, 5)
        vi = verify_k2t_coloring(cg, 3, 5)
        print(f"  del {d} pair-lines -> n={len(sub_idx)}: greedy viols={vi['violations']} max_cd={vi['max_codegree']} edges={vi['edge_counts']}")

print("\n--- Furedi F_9 greedy fill (ZERO melting!) ---")
for ftype in ["anisotropic", "hyperbolic"]:
    col40, lid40 = build_furedi_f9(ftype)
    by_line = {}
    for i, l in enumerate(lid40):
        by_line.setdefault(l, []).append(i)
    lines_sorted = sorted(by_line.keys())
    pairs = []
    seen_l = set()
    for l1 in lines_sorted:
        if l1 in seen_l:
            continue
        v1 = by_line[l1][0]
        orth = [l2 for l2 in lines_sorted if col40[v1, by_line[l2][0]] == -1 and l2 != l1]
        if orth:
            l2 = orth[0]
            pairs.append((l1, l2))
            seen_l.add(l1)
            seen_l.add(l2)
        else:
            pairs.append((l1, None))
            seen_l.add(l1)
    print(f"F9 {ftype} line pairs: {pairs}")
    for d in range(1, min(6, len(pairs) + 1)):
        del_lines = set(p[0] for p in pairs[:d] if p[1] is not None)
        sub_idx = [i for i, l in enumerate(lid40) if l not in del_lines]
        cg = greedy_fill(col40[np.ix_(sub_idx, sub_idx)], 4, 3)
        vi = verify_k2t_coloring(cg, 4, 3)
        print(f"  del {d} pair-lines -> n={len(sub_idx)}: greedy viols={vi['violations']} max_cd={vi['max_codegree']} edges={vi['edge_counts']}")
