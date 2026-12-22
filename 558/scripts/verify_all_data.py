"""Independent brute-force verification of ALL coloring certificates and Symmetric GH matrices in data/."""
import json
from pathlib import Path
import numpy as np
from verify import verify_k2t_coloring


def verify_symm_gh_matrix(path, group_name, L):
    F = np.loadtxt(path, dtype=int)
    m = F.shape[0]
    assert F.shape == (m, m), f"Not square: {F.shape}"
    assert np.array_equal(F, F.T), f"Not symmetric: {path}"
    if group_name == "Z2xZ2":
        k = 4
        assert np.all((F >= 0) & (F < 4))
        sub = lambda a, b: a ^ b
    else:
        k = int(group_name.split("_")[1])
        assert np.all((F >= 0) & (F < k))
        sub = lambda a, b: (a - b) % k
    max_mult = 0
    for i in range(m):
        for j in range(i + 1, m):
            counts = [0] * k
            for u in range(m):
                counts[sub(int(F[i, u]), int(F[j, u]))] += 1
            max_mult = max(max_mult, max(counts))
            assert max(counts) <= L, f"GH violation at ({i},{j}): {counts}"
    print(f"[GH OK]   {path.name:38s} | group={group_name:5s} m={m:2d} L={L} max_mult={max_mult} => R_{k}(K_{{2,{L+1}}}) >= {k*m+1}")


if __name__ == "__main__":
    data_dir = Path("data")
    print("=== 1. Independent Verification of All Symmetric GH Matrices ===")
    gh_specs = [
        ("GH_3_4_order12.txt", "Z_3", 4),
        ("FOUND_R4_K24_K48_GH_Z2xZ2_matrix.txt", "Z2xZ2", 3),
        ("FOUND_R5_K23_K50_GH_Z5_matrix.txt", "Z_5", 2),
    ]
    for fname, grp, L in gh_specs:
        verify_symm_gh_matrix(data_dir / fname, grp, L)

    print("\n=== 2. Independent Brute-Force Verification of All JSON Coloring Certificates ===")
    for p in sorted(data_dir.glob("*.json")):
        with open(p, "r", encoding="utf-8") as f:
            obj = json.load(f)
        v0 = obj["verification"]
        mat = np.array(obj["matrix"], dtype=int)
        v = verify_k2t_coloring(mat, v0["k"], v0["t"])
        assert v["valid"], f"FAILED verification: {p}"
        assert v["violations"] == 0 and v["max_codegree"] <= v0["t"] - 1
        print(f"[CERT OK] {p.name:38s} | {obj['proves']:20s} | n={v['n']:2d} k={v['k']} t={v['t']} max_cd={v['max_codegree']} edges={v['edge_counts']}")
    print("\nALL CERTIFICATES AND SYMMETRIC GH MATRICES PASSED 100% INDEPENDENT BRUTE-FORCE VERIFICATION!")
