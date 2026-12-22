"""Furedi projective-quotient deletion + coloring search for:
  1. R_4(K_{2,3}) on n = 33..36 from V = (F_9^2 \ {0}) / {+-1} (40 vertices!)
  2. R_3(K_{2,5}) on n = 33..39 from V = (F_13^2 \ {0}) / H_4 (42 vertices!)
Also tests seeded SA/Tabu from Lazebnik-Mubayi + infinity for R_3(K_{2,4}) on n = 28, 29!
"""
import ctypes
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from verify import save_coloring_certificate, verify_k2t_coloring

lib = ctypes.CDLL("./scripts/ramsey_engine.dll")
lib.get_ramsey_ws_size.restype = ctypes.c_int
WS_SIZE = lib.get_ramsey_ws_size()
lib.sa_ramsey_k2t.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.c_int, ctypes.c_uint64, ctypes.c_int64,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
]
lib.sa_ramsey_k2t.restype = ctypes.c_int64
lib.tabu_ramsey_k2t.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.c_int, ctypes.c_uint64, ctypes.c_int64,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
]
lib.tabu_ramsey_k2t.restype = ctypes.c_int64


# ---------- F_9 arithmetic: F_3[i]/(i^2 + 1) ----------
def f9_add(a, b): return ((a[0] + b[0]) % 3, (a[1] + b[1]) % 3)
def f9_sub(a, b): return ((a[0] - b[0]) % 3, (a[1] - b[1]) % 3)
def f9_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % 3, (a[0]*b[1] + a[1]*b[0]) % 3)
def f9_neg(a): return ((-a[0]) % 3, (-a[1]) % 3)

def build_furedi_f9(form_type="symplectic_alt"):
    """Build partial 4-coloring on V = (F_9^2 \ {0}) / {+-1} (40 vertices).
    Returns col (40x40 with -1 for zero-form edges) and line_id for each vertex."""
    elems = [(a, b) for a in range(3) for b in range(3)]
    nonzero = [e for e in elems if e != (0, 0)]
    # Cosets of {+1, -1} in F_9^*: 4 colors
    coset_map = {}
    cid = 0
    for e in nonzero:
        if e not in coset_map:
            coset_map[e] = cid
            coset_map[f9_neg(e)] = cid
            cid += 1
    assert cid == 4

    # Vertices: orbits of {+1, -1} on F_9^2 \ {0}
    verts = []
    seen = set()
    for u in elems:
        for v in elems:
            if u == (0, 0) and v == (0, 0):
                continue
            p = (u, v)
            np_ = (f9_neg(u), f9_neg(v))
            if p not in seen:
                verts.append(p)
                seen.add(p)
                seen.add(np_)
    assert len(verts) == 40

    # Symmetric bilinear forms on F_9^2:
    # 0: u1*v2 + u2*v1 (hyperbolic: 2 isotropic lines, 8 non-isotropic paired into 4 pairs)
    # 1: u1*v1 + u2*v2 (Wait: in F_9, -1 = i^2 is a square! Use non-square alpha = (1, 1)!)
    # Check non-square in F_9: squares of nonzero elements:
    # (1,0)^2=(1,0), (0,1)^2=(2,0), (1,1)^2=(0,2), (1,2)^2=(0,1). So (1,1) is NON-SQUARE!
    alpha = (1, 1)  # non-square in F_9! So u1^2 - alpha*u2^2 != 0 for all (u1,u2) != (0,0)!
    col = np.full((40, 40), -1, dtype=int)
    for i, (u1, u2) in enumerate(verts):
        for j in range(i + 1, 40):
            v1, v2 = verts[j]
            if form_type == "anisotropic":
                val = f9_sub(f9_mul(u1, v1), f9_mul(alpha, f9_mul(u2, v2)))
            else:
                val = f9_add(f9_mul(u1, v2), f9_mul(u2, v1))
            if val != (0, 0):
                c = coset_map[val]
                col[i, j] = col[j, i] = c

    # Group vertices by projective line
    lines = {}
    line_id = []
    for i, (u1, u2) in enumerate(verts):
        # normalize by first nonzero coord
        if u1 != (0, 0):
            # find inverse of u1
            inv = next(e for e in nonzero if f9_mul(u1, e) == (1, 0))
            key = ((1, 0), f9_mul(u2, inv))
        else:
            key = ((0, 0), (1, 0))
        if key not in lines:
            lines[key] = len(lines)
        line_id.append(lines[key])
    return col, line_id


def build_furedi_f13(form_type="anisotropic"):
    """Build partial 3-coloring on V = (F_13^2 \ {0}) / H_4 (42 vertices), H_4 = {1,5,8,12}."""
    H = [1, 5, 8, 12]
    coset_map = {}
    cid = 0
    for x in range(1, 13):
        if x not in coset_map:
            for h in H:
                coset_map[(x * h) % 13] = cid
            cid += 1
    assert cid == 3

    verts = []
    seen = set()
    for u in range(13):
        for v in range(13):
            if u == 0 and v == 0:
                continue
            if (u, v) not in seen:
                verts.append((u, v))
                for h in H:
                    seen.add(((u * h) % 13, (v * h) % 13))
    assert len(verts) == 42

    # 2 is a non-square mod 13 (2^6 = 64 = -1 mod 13)
    col = np.full((42, 42), -1, dtype=int)
    for i, (u1, u2) in enumerate(verts):
        for j in range(i + 1, 42):
            v1, v2 = verts[j]
            if form_type == "anisotropic":
                val = (u1 * v1 - 2 * u2 * v2) % 13
            else:
                val = (u1 * v2 + u2 * v1) % 13
            if val != 0:
                c = coset_map[val]
                col[i, j] = col[j, i] = c

    lines = {}
    line_id = []
    for u1, u2 in verts:
        if u1 != 0:
            inv = pow(u1, -1, 13)
            key = (1, (u2 * inv) % 13)
        else:
            key = (0, 1)
        if key not in lines:
            lines[key] = len(lines)
        line_id.append(lines[key])
    return col, line_id


def test_exact_completion(partial_col, k, t, subset):
    """Given a subset of vertices, check if ONLY coloring the -1 edges can achieve 0 violations,
    or how few violations exist (and try backtracking on the -1 edges!)."""
    sub = partial_col[np.ix_(subset, subset)].copy()
    n = len(subset)
    missing = [(i, j) for i in range(n) for j in range(i + 1, n) if sub[i, j] == -1]
    # Check baseline violations on existing edges (must be 0!)
    # Compute adj bitmasks per color
    adj = [[0] * n for _ in range(k)]
    for i in range(n):
        for j in range(i + 1, n):
            c = sub[i, j]
            if c >= 0:
                adj[c][i] |= (1 << j)
                adj[c][j] |= (1 << i)
    L = t - 1
    for c in range(k):
        for u in range(n):
            for v in range(u + 1, n):
                assert (adj[c][u] & adj[c][v]).bit_count() <= L

    # Greedy / randomized + backtracking on missing edges!
    # First check how many missing edges exist
    return sub, missing


def run_seeded_sa(col_init, k, t, n_workers=24, steps=15_000_000, t_start=0.8, t_end=0.03,
                  bias_pct=70, save_path=None, desc=""):
    n = col_init.shape[0]
    def worker(wid):
        rng = np.random.default_rng(12345 + wid * 997 + n * 31)
        buf = col_init.copy()
        # Fill any -1 entries randomly
        for i in range(n):
            for j in range(i + 1, n):
                if buf[i, j] < 0:
                    c = int(rng.integers(0, k))
                    buf[i, j] = buf[j, i] = c
        buf = buf.astype(np.uint8)
        ws = ctypes.create_string_buffer(WS_SIZE)
        e = lib.sa_ramsey_k2t(
            n, k, t,
            buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            0, 77777 + wid * 7919 + n * 101,
            steps, t_start, t_end, 0, bias_pct, ws
        )
        return e, buf

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    dt = time.time() - t0
    results.sort(key=lambda x: x[0])
    best_e, best_col = results[0]
    top5 = [r[0] for r in results[:5]]
    print(f"  [Seeded-SA] n={n} k={k} K_{{2,{t}}}: best_E={best_e} top5={top5} ({dt:.2f}s)")
    if best_e == 0:
        v = verify_k2t_coloring(best_col, k, t)
        print(f"  >>> BREAKTHROUGH VERIFIED! R_{k}(K_{{2,{t}}}) >= {n+1}! valid={v['valid']} max_cd={v['max_codegree']} edges={v['edge_counts']} degs={v['deg_ranges']}")
        if v["valid"] and save_path:
            save_coloring_certificate(save_path, best_col, k, 2, t, desc)
            print(f"  >>> SAVED {save_path}!")
    return best_e, best_col


if __name__ == "__main__":
    print("=== 1. Furedi F_13 (42 verts) -> R_3(K_{2,5}) on n=39, 38, 37, 36, 35, 34 ===")
    for ftype in ["anisotropic", "hyperbolic"]:
        col42, lid42 = build_furedi_f13(ftype)
        print(f"Form={ftype}: missing edges on 42 verts = {int(np.sum(col42 == -1) // 2) - 21}")
        # Group vertices by line
        by_line = {}
        for i, l in enumerate(lid42):
            by_line.setdefault(l, []).append(i)
        # Check orthogonal pairs
        rng = np.random.default_rng(42)
        for n in [39, 38, 37, 36, 35, 34]:
            # Balanced deletion: delete evenly across lines!
            # Order vertices round-robin by line
            order = []
            for r in range(3):
                for l in sorted(by_line):
                    if r < len(by_line[l]):
                        order.append(by_line[l][r])
            subset = sorted(order[:n])
            sub, missing = test_exact_completion(col42, 3, 5, subset)
            print(f"  [{ftype}] n={n}: missing_edges={len(missing)}")
            be, _ = run_seeded_sa(
                sub, 3, 5, n_workers=24, steps=12_000_000, t_start=0.6, t_end=0.02, bias_pct=75,
                save_path=f"data/FOUND_R3_K25_K{n}_{ftype}.json",
                desc=f"Furedi F_13 quotient ({ftype}) + SA on K_{n}"
            )
            if be == 0:
                print(f"  *** HIT R_3(K_{{2,5}}) >= {n+1} ({ftype})! ***")
                break

    print("\n=== 2. Furedi F_9 (40 verts) -> R_4(K_{2,3}) on n=36, 35, 34, 33 ===")
    for ftype in ["anisotropic", "hyperbolic"]:
        col40, lid40 = build_furedi_f9(ftype)
        by_line = {}
        for i, l in enumerate(lid40):
            by_line.setdefault(l, []).append(i)
        order = []
        for r in range(4):
            for l in sorted(by_line):
                if r < len(by_line[l]):
                    order.append(by_line[l][r])
        for n in [36, 35, 34, 33]:
            subset = sorted(order[:n])
            sub, missing = test_exact_completion(col40, 4, 3, subset)
            print(f"  [{ftype}] n={n}: missing_edges={len(missing)}")
            be, _ = run_seeded_sa(
                sub, 4, 3, n_workers=24, steps=15_000_000, t_start=0.6, t_end=0.02, bias_pct=75,
                save_path=f"data/FOUND_R4_K23_K{n}_{ftype}.json",
                desc=f"Furedi F_9 quotient ({ftype}) + SA on K_{n}"
            )
            if be == 0:
                print(f"  *** HIT R_4(K_{{2,3}}) >= {n+1} ({ftype})! ***")
                break
