"""Fast exhaustive Cayley / Circulant / Group coloring sweeps using ramsey_engine.dll."""
import ctypes
import time
import numpy as np
from verify import save_coloring_certificate, verify_k2t_coloring

lib = ctypes.CDLL("./scripts/ramsey_engine.dll")
lib.search_cayley_k2t.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_int),
    ctypes.POINTER(ctypes.c_int),
    ctypes.c_void_p,
]
lib.search_cayley_k2t.restype = ctypes.c_int


def build_group_cyclic(n):
    mul = [[(a + b) % n for b in range(n)] for a in range(n)]
    inv = [(-a) % n for a in range(n)]
    return f"Z_{n}", mul, inv


def build_group_product(dims):
    """Abelian product Z_{d0} x Z_{d1} x ..."""
    elems = [()]
    for d in dims:
        elems = [e + (x,) for e in elems for x in range(d)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    mul = [[idx[tuple((elems[a][r] + elems[b][r]) % dims[r] for r in range(len(dims)))] for b in range(n)] for a in range(n)]
    inv = [idx[tuple((-elems[a][r]) % dims[r] for r in range(len(dims)))] for a in range(n)]
    name = "x".join(f"Z_{d}" for d in dims)
    return name, mul, inv


def build_group_dihedral(m):
    """Dihedral group D_m of order 2m: (f, r) with f in {0,1}, r in Z_m.
    (0, r1)(0, r2) = (0, r1+r2)
    (0, r1)(1, r2) = (1, r2 - r1)
    (1, r1)(0, r2) = (1, r1 + r2)
    (1, r1)(1, r2) = (0, r2 - r1)"""
    elems = [(f, r) for f in range(2) for r in range(m)]
    idx = {e: i for i, e in enumerate(elems)}
    n = 2 * m
    mul = [[0] * n for _ in range(n)]
    inv = [0] * n
    for a, (f1, r1) in enumerate(elems):
        for b, (f2, r2) in enumerate(elems):
            if f1 == 0 and f2 == 0:
                res = (0, (r1 + r2) % m)
            elif f1 == 0 and f2 == 1:
                res = (1, (r2 - r1) % m)
            elif f1 == 1 and f2 == 0:
                res = (1, (r1 + r2) % m)
            else:
                res = (0, (r2 - r1) % m)
            mul[a][b] = idx[res]
        inv[a] = idx[(0, (-r1) % m)] if f1 == 0 else idx[(1, r1)]
    return f"D_{m}(ord={n})", mul, inv


def run_cayley_search(name, mul, inv, k, t, max_deg=None, save_prefix=None):
    n = len(mul)
    # Build inverse orbits {g, g^{-1}} for g != 0
    seen = {0}
    orbits = []
    for g in range(1, n):
        if g in seen:
            continue
        ig = inv[g]
        if ig == g:
            orbits.append([g])
            seen.add(g)
        else:
            orbits.append([g, ig])
            seen.add(g)
            seen.add(ig)
    # Put size-2 orbits first (stronger pruning)
    orbits.sort(key=lambda o: -len(o))
    m = len(orbits)
    if max_deg is None:
        # Strict single-color KST regular degree bound: d(d-1) <= (t-1)*(n-1)
        d = 0
        while (d + 1) * d <= (t - 1) * (n - 1):
            d += 1
        max_deg = d

    orb_mask = (ctypes.c_uint64 * m)()
    orb_shift = (ctypes.c_uint64 * (m * n))()
    orb_size = (ctypes.c_int * m)()
    assign_out = (ctypes.c_int * m)()

    for oi, orb in enumerate(orbits):
        mask = 0
        for g in orb:
            mask |= (1 << g)
        orb_mask[oi] = mask
        orb_size[oi] = len(orb)
        for d in range(n):
            smask = 0
            for g in orb:
                # common neighbor x of e and d in undirected Cayley graph:
                # edges are {u, v} where u^{-1} v in S.
                # x adjacent to e <=> x in S; x adjacent to d <=> d^{-1} x in S <=> x in d * S!
                smask |= (1 << mul[d][g])
            orb_shift[oi * n + d] = smask

    ws = ctypes.create_string_buffer(65536)
    t0 = time.time()
    res = lib.search_cayley_k2t(n, k, t, m, max_deg, orb_mask, orb_shift, orb_size, assign_out, ws)
    dt = time.time() - t0
    print(f"[Cayley] {name} (n={n}, k={k}, K_{{2,{t}}}, orbits={m}, max_deg={max_deg}): found={res} in {dt:.3f}s")
    if res == 1:
        # Reconstruct full coloring matrix: col[u, v] = color(u^{-1} v)
        elem_color = {}
        for oi, orb in enumerate(orbits):
            c = assign_out[oi]
            for g in orb:
                elem_color[g] = c
        col = np.zeros((n, n), dtype=int)
        for u in range(n):
            iu = inv[u]
            for v in range(n):
                if u != v:
                    col[u, v] = elem_color[mul[iu][v]]
        vinfo = verify_k2t_coloring(col, k, t)
        print(f"  >>> VERIFIED! valid={vinfo['valid']} max_cd={vinfo['max_codegree']} degs={vinfo['deg_ranges']} edges={vinfo['edge_counts']}")
        if vinfo["valid"] and save_prefix:
            path = f"data/{save_prefix}_{name.replace('(', '_').replace(')', '').replace('=', '')}.json"
            save_coloring_certificate(path, col, k, 2, t, f"Cayley coloring on {name}")
            print(f"  >>> SAVED {path}!")
        return col
    return None


if __name__ == "__main__":
    print("=== 1. R_3(K_{2,4}) Cayley sweeps on n=28, 29, 30 ===")
    for grp in [
        build_group_product([2, 14]),
        build_group_dihedral(14),
        build_group_cyclic(28),
        build_group_cyclic(29),
        build_group_cyclic(30),
        build_group_dihedral(15),
    ]:
        run_cayley_search(*grp, k=3, t=4, save_prefix="FOUND_R3_K24")

    print("\n=== 2. R_4(K_{2,3}) Cayley sweeps on n=33, 34, 35 ===")
    for grp in [
        build_group_cyclic(33),
        build_group_cyclic(34),
        build_group_dihedral(17),
        build_group_cyclic(35),
    ]:
        run_cayley_search(*grp, k=4, t=3, save_prefix="FOUND_R4_K23")

    print("\n=== 3. R_3(K_{2,5}) Cayley sweeps on n=32..39 ===")
    for grp in [
        build_group_cyclic(39),
        build_group_cyclic(38),
        build_group_dihedral(19),
        build_group_cyclic(37),
        build_group_cyclic(36),
        build_group_product([6, 6]),
        build_group_product([2, 18]),
        build_group_product([3, 12]),
        build_group_dihedral(18),
        build_group_cyclic(35),
        build_group_cyclic(34),
        build_group_cyclic(33),
        build_group_cyclic(32),
        build_group_product([2, 16]),
    ]:
        run_cayley_search(*grp, k=3, t=5, save_prefix="FOUND_R3_K25")
