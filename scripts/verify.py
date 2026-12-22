"""Independent brute-force verifier & certificate exporter for R_k(K_{s,t}) lower-bound colorings."""
import json
from itertools import combinations
from pathlib import Path
import numpy as np


def verify_k2t_coloring(col, k, t):
    """Independent brute-force check that `col` (n x n matrix of ints in 0..k-1) is a valid
    symmetric k-coloring of K_n with NO monochromatic K_{2,t} (every pair has codegree <= t-1)."""
    col = np.asarray(col, dtype=int)
    n = col.shape[0]
    assert col.shape == (n, n), f"Not square: {col.shape}"
    for i in range(n):
        for j in range(i + 1, n):
            c = int(col[i, j])
            assert 0 <= c < k, f"Color out of range at ({i},{j}): {c}"
            assert int(col[j, i]) == c, f"Asymmetric at ({i},{j}): {c} vs {col[j,i]}"

    max_cd = 0
    violations = 0
    deg_min = [n] * k
    deg_max = [0] * k
    edge_counts = [0] * k
    cd_hists = [{} for _ in range(k)]

    for c in range(k):
        adj = [[j for j in range(n) if j != i and col[i, j] == c] for i in range(n)]
        adj_sets = [set(a) for a in adj]
        for i in range(n):
            d = len(adj[i])
            deg_min[c] = min(deg_min[c], d)
            deg_max[c] = max(deg_max[c], d)
            edge_counts[c] += d
        edge_counts[c] //= 2
        for u in range(n):
            for v in range(u + 1, n):
                cd = len(adj_sets[u] & adj_sets[v])
                if cd > max_cd:
                    max_cd = cd
                if cd >= t:
                    violations += 1
                cd_hists[c][cd] = cd_hists[c].get(cd, 0) + 1

    return {
        "n": n,
        "k": k,
        "s": 2,
        "t": t,
        "valid": violations == 0,
        "violations": violations,
        "max_codegree": max_cd,
        "edge_counts": edge_counts,
        "deg_ranges": [(deg_min[c], deg_max[c]) for c in range(k)],
        "cd_hists": [dict(sorted(h.items())) for h in cd_hists],
    }


def verify_kst_coloring(col, k, s, t):
    """General brute-force check for K_{s,t}-free k-coloring of K_n."""
    if s == 2:
        return verify_k2t_coloring(col, k, t)
    col = np.asarray(col, dtype=int)
    n = col.shape[0]
    assert col.shape == (n, n)
    for i in range(n):
        for j in range(i + 1, n):
            assert 0 <= col[i, j] < k and col[i, j] == col[j, i]
    violations = 0
    max_common = 0
    for c in range(k):
        adj_masks = [0] * n
        for i in range(n):
            m = 0
            for j in range(n):
                if j != i and col[i, j] == c:
                    m |= (1 << j)
            adj_masks[i] = m
        for tup in combinations(range(n), s):
            m = adj_masks[tup[0]]
            for v in tup[1:]:
                m &= adj_masks[v]
            cnt = m.bit_count()
            if cnt > max_common:
                max_common = cnt
            if cnt >= t:
                violations += 1
    return {
        "n": n,
        "k": k,
        "s": s,
        "t": t,
        "valid": violations == 0,
        "violations": violations,
        "max_common_neighbors": max_common,
    }


def verify_turan_graph(adj, t):
    """Independent brute-force check that adj (n x n 0/1 symmetric) is K_{2,t}-free."""
    adj = np.asarray(adj, dtype=int)
    n = adj.shape[0]
    edges = 0
    for i in range(n):
        assert adj[i, i] == 0
        for j in range(i + 1, n):
            assert adj[i, j] in (0, 1) and adj[i, j] == adj[j, i]
            edges += int(adj[i, j])
    max_cd = 0
    violations = 0
    nbrs = [set(j for j in range(n) if adj[i, j] == 1) for i in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            cd = len(nbrs[u] & nbrs[v])
            if cd > max_cd:
                max_cd = cd
            if cd >= t:
                violations += 1
    degs = sorted((len(s) for s in nbrs), reverse=True)
    return {
        "n": n,
        "t": t,
        "edges": edges,
        "valid": violations == 0,
        "violations": violations,
        "max_codegree": max_cd,
        "deg_seq": degs,
    }


def save_coloring_certificate(path, col, k, s, t, description=""):
    res = verify_kst_coloring(col, k, s, t)
    assert res["valid"], f"Refusing to save invalid coloring: {res}"
    col = np.asarray(col, dtype=int)
    n = col.shape[0]
    # Compact upper-triangular string (digits 0..k-1) for Lean 4 embedding
    upper = "".join(str(int(col[i, j])) for i in range(n) for j in range(i + 1, n))
    payload = {
        "description": description,
        "proves": f"R_{k}(K_{{{s},{t}}}) >= {n + 1}",
        "verification": res,
        "upper_triangle": upper,
        "matrix": col.tolist(),
    }
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    return payload
