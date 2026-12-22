"""TWISTED (color-permuting) group-orbit symmetry search across ALL open frontier targets!
A twisted symmetry generator is (perm, color_shift) meaning c(perm(u), perm(v)) = (c(u, v) + color_shift) mod k.
This captures Paley, Lazebnik-Woldar, Lazebnik-Mubayi, twisted circulants, twisted multi-block circulants,
and finite-field affine/multiplicative actions!
"""
import ctypes
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from verify import save_coloring_certificate, verify_k2t_coloring

lib = ctypes.CDLL("./scripts/twisted_engine.dll")
lib.get_twisted_ws_size.restype = ctypes.c_int
WS_SIZE = lib.get_twisted_ws_size()

lib.sa_twisted_k2t.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.c_int, ctypes.c_uint64, ctypes.c_int64,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_void_p,
]
lib.sa_twisted_k2t.restype = ctypes.c_int64

lib.tabu_twisted_k2t.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.c_int, ctypes.c_uint64, ctypes.c_int64,
    ctypes.c_int, ctypes.c_int,
    ctypes.c_void_p,
]
lib.tabu_twisted_k2t.restype = ctypes.c_int64


def twisted_orbits(n, k, gen_pairs):
    """gen_pairs: list of (perm, shift) where perm is list of length n and shift in 0..k-1.
    Returns (orbits, gsize) where each orbit is list of (u, v, sh), or (None, 0) if inconsistent."""
    ident = tuple(range(n))
    group = {ident: 0}
    q = [ident]
    while q:
        p = q.pop()
        sp = group[p]
        for gp, gsh in gen_pairs:
            np_ = tuple(gp[p[i]] for i in range(n))
            nsh = (sp + gsh) % k
            if np_ in group:
                if group[np_] != nsh:
                    return None, 0  # inconsistent homomorphism!
            else:
                group[np_] = nsh
                q.append(np_)
    edge_seen = set()
    orbits = []
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) in edge_seen:
                continue
            orb_map = {}
            for p, sh in group.items():
                a, b = p[u], p[v]
                if a > b:
                    a, b = b, a
                if (a, b) in orb_map:
                    if orb_map[(a, b)] != sh:
                        return None, 0  # edge stabilizer has nonzero color shift!
                else:
                    orb_map[(a, b)] = sh
            for e in orb_map:
                edge_seen.add(e)
            orbits.append([(a, b, sh) for (a, b), sh in sorted(orb_map.items())])
    return orbits, len(group)


def twisted_block_shift(b, m, k, r=0, block_color_shift=1, inner_shift=0):
    """b blocks of size m + r fixed vertices.
    - Inner generator: cyclic shift +1 inside every block (color shift = inner_shift).
    - Block generator (if b == k or k | b): cyclic shift of blocks blk -> (blk+1)%b (color shift = block_color_shift)."""
    n = b * m + r
    gens = []
    if m > 1:
        inner = list(range(n))
        for blk in range(b):
            base = blk * m
            for x in range(m):
                inner[base + x] = base + (x + 1) % m
        gens.append((inner, inner_shift % k))
    if b > 1 and block_color_shift is not None:
        blk_p = list(range(n))
        for blk in range(b):
            nblk = (blk + 1) % b
            for x in range(m):
                blk_p[blk * m + x] = nblk * m + x
        gens.append((blk_p, block_color_shift % k))
    return n, gens


def twisted_cyclic_shift(m, k, r=0):
    """Z_m acting on m vertices + r fixed, where +1 shifts color by +1 mod k (requires k | m)."""
    n = m + r
    p = [(x + 1) % m for x in range(m)] + list(range(m, n))
    return n, [(p, 1 % k)]


def twisted_mult_cyclic(m, mult, k, r=0, shift_col=0, mult_col=1):
    """Z_m with shift +1 (shift_col) and multiplication by `mult` (mult_col) + r fixed."""
    n = m + r
    p1 = [(x + 1) % m for x in range(m)] + list(range(m, n))
    p2 = [(mult * x) % m for x in range(m)] + list(range(m, n))
    return n, [(p1, shift_col % k), (p2, mult_col % k)]


def twisted_abelian_block(b, dims, k, r=0, block_shift=1):
    elems = [()]
    for d in dims:
        elems = [e + (x,) for e in elems for x in range(d)]
    m = len(elems)
    idx = {e: i for i, e in enumerate(elems)}
    n = b * m + r
    gens = []
    for axis, d in enumerate(dims):
        perm = list(range(n))
        for blk in range(b):
            base = blk * m
            for i, e in enumerate(elems):
                ne = list(e)
                ne[axis] = (ne[axis] + 1) % d
                perm[base + i] = base + idx[tuple(ne)]
        gens.append((perm, 0))
    if b > 1 and block_shift is not None:
        blk_p = list(range(n))
        for blk in range(b):
            nblk = (blk + 1) % b
            for i in range(m):
                blk_p[blk * m + i] = nblk * m + i
        gens.append((blk_p, block_shift % k))
    return n, gens


def run_twisted(name, n, gens, k, t, n_workers=24, sa_steps=2_000_000, tabu_iters=25_000, save_prefix=None):
    orbits, gsize = twisted_orbits(n, k, gens)
    if orbits is None:
        print(f"[Twisted] {name:24s}: INCONSISTENT (skipped)")
        return -1, None
    M = len(orbits)
    orb_off = np.zeros(M + 1, dtype=np.int32)
    eu, ev, esh = [], [], []
    for o, orb in enumerate(orbits):
        orb_off[o] = len(eu)
        for u, v, sh in orb:
            eu.append(u); ev.append(v); esh.append(sh)
    orb_off[M] = len(eu)
    a_u = np.array(eu, dtype=np.uint8)
    a_v = np.array(ev, dtype=np.uint8)
    a_sh = np.array(esh, dtype=np.uint8)

    p_off = orb_off.ctypes.data_as(ctypes.POINTER(ctypes.c_int32))
    p_u = a_u.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
    p_v = a_v.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
    p_sh = a_sh.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))

    avg_osize = len(eu) / M
    t_starts = [0.5 * avg_osize, 1.2 * avg_osize, 2.5 * avg_osize, 0.25 * avg_osize]

    def sa_w(wid):
        ocol = np.zeros(M, dtype=np.uint8)
        ws = ctypes.create_string_buffer(WS_SIZE)
        ts = t_starts[wid % len(t_starts)]
        te = max(0.05, 0.02 * avg_osize)
        e = lib.sa_twisted_k2t(
            n, k, t, M, p_off, p_u, p_v, p_sh,
            ocol.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            1, 20011 + wid * 7919 + n * 131 + M * 19,
            sa_steps, ts, te, ws
        )
        return e, ocol

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        res = list(ex.map(sa_w, range(n_workers)))
    res.sort(key=lambda x: x[0])
    best_e, best_ocol = res[0]

    if best_e > 0 and M <= 180 and tabu_iters > 0:
        seeds = [r[1] for r in res[:8]]
        def tabu_w(wid):
            ocol = seeds[wid % len(seeds)].copy()
            ws = ctypes.create_string_buffer(WS_SIZE)
            tmin = max(3, min(15, M // 6))
            tmax = max(tmin + 5, min(30, M // 3))
            e = lib.tabu_twisted_k2t(
                n, k, t, M, p_off, p_u, p_v, p_sh,
                ocol.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                0 if wid < 12 else 1,
                880001 + wid * 104729 + M * 37,
                tabu_iters, tmin, tmax, ws
            )
            return e, ocol
        with ThreadPoolExecutor(max_workers=n_workers) as ex:
            tres = list(ex.map(tabu_w, range(n_workers)))
        tres.sort(key=lambda x: x[0])
        if tres[0][0] < best_e:
            best_e, best_ocol = tres[0]
    dt = time.time() - t0

    print(f"[Twisted] R_{k}(K_{{2,{t}}}) K_{n} {name:24s} (|G|={gsize:2d}, M={M:3d}): best_E={best_e:3d} ({dt:.2f}s)")
    if best_e == 0:
        col = np.zeros((n, n), dtype=int)
        for o, orb in enumerate(orbits):
            base = int(best_ocol[o])
            for u, v, sh in orb:
                col[u, v] = col[v, u] = (base + sh) % k
        vi = verify_k2t_coloring(col, k, t)
        print(f"  >>> BREAKTHROUGH VERIFIED!! R_{k}(K_{{2,{t}}}) >= {n+1}!! valid={vi['valid']} max_cd={vi['max_codegree']} edges={vi['edge_counts']} degs={vi['deg_ranges']}")
        if vi["valid"] and save_prefix:
            safe = name.replace("(", "").replace(")", "").replace("+", "p").replace(",", "_").replace(" ", "_")
            path = f"data/{save_prefix}_K{n}_{safe}.json"
            save_coloring_certificate(path, col, k, 2, t, f"Twisted {name} coloring on K_{n}")
            print(f"  >>> SAVED {path}!!")
        return 0, col
    return best_e, None


if __name__ == "__main__":
    print("=== 1. R_3(K_{2,5}) TWISTED Frontier Search (push past 35 -> 36, 37, 38, 39!) ===")
    specs_3_5 = [
        ("tw_Z36", *twisted_cyclic_shift(36, 3, 0)),
        ("tw_3xZ12", *twisted_block_shift(3, 12, 3, 0, block_color_shift=1, inner_shift=0)),
        ("tw_3xZ12_i1", *twisted_block_shift(3, 12, 3, 0, block_color_shift=0, inner_shift=1)),
        ("tw_3xZ2xZ6", *twisted_abelian_block(3, [2, 6], 3, 0, block_shift=1)),
        ("tw_6xZ6_b1", *twisted_block_shift(6, 6, 3, 0, block_color_shift=1, inner_shift=0)),
        ("tw_3xZ11+2", *twisted_block_shift(3, 11, 3, 2, block_color_shift=1, inner_shift=0)),
        ("tw_5xZ7_Z35", *twisted_block_shift(5, 7, 3, 0, block_color_shift=0, inner_shift=0)),
        ("tw_3xZ12+1", *twisted_block_shift(3, 12, 3, 1, block_color_shift=1, inner_shift=0)),
        ("tw_Z36+1", *twisted_cyclic_shift(36, 3, 1)),
        ("tw_Z37_m10", *twisted_mult_cyclic(37, 10, 3, 0, shift_col=0, mult_col=1)),
        ("tw_Z39", *twisted_cyclic_shift(39, 3, 0)),
        ("tw_3xZ13", *twisted_block_shift(3, 13, 3, 0, block_color_shift=1, inner_shift=0)),
        ("tw_3xZ13_i0", *twisted_block_shift(3, 13, 3, 0, block_color_shift=0, inner_shift=0)),
        ("tw_Z39_m16", *twisted_mult_cyclic(39, 16, 3, 0, shift_col=0, mult_col=1)),
        ("tw_3xZ11+1_K34", *twisted_block_shift(3, 11, 3, 1, block_color_shift=1, inner_shift=0)),
        ("tw_Z33+2_K35", *twisted_cyclic_shift(33, 3, 2)),
    ]
    for name, n, gens in specs_3_5:
        run_twisted(name, n, gens, k=3, t=5, sa_steps=1_500_000, tabu_iters=15_000, save_prefix="FOUND_R3_K25")

    print("\n=== 2. R_3(K_{2,4}) TWISTED Frontier Search (K_28, K_29, K_30!) ===")
    specs_3_4 = [
        ("tw_Z27+1", *twisted_cyclic_shift(27, 3, 1)),
        ("tw_3xZ9+1", *twisted_block_shift(3, 9, 3, 1, block_color_shift=1, inner_shift=0)),
        ("tw_3x(Z3xZ3)+1", *twisted_abelian_block(3, [3, 3], 3, 1, block_shift=1)),
        ("tw_3xZ9_i1+1", *twisted_block_shift(3, 9, 3, 1, block_color_shift=0, inner_shift=1)),
        ("tw_Z28_m9", *twisted_mult_cyclic(28, 9, 3, 0, shift_col=0, mult_col=1)),
        ("tw_3xZ7+7", *twisted_block_shift(3, 7, 3, 7, block_color_shift=1, inner_shift=0)),
        ("tw_3xZ9+2_K29", *twisted_block_shift(3, 9, 3, 2, block_color_shift=1, inner_shift=0)),
        ("tw_Z30", *twisted_cyclic_shift(30, 3, 0)),
        ("tw_3xZ10", *twisted_block_shift(3, 10, 3, 0, block_color_shift=1, inner_shift=0)),
        ("tw_6xZ5_b1", *twisted_block_shift(6, 5, 3, 0, block_color_shift=1, inner_shift=0)),
        ("tw_3xZ8+4_K28", *twisted_block_shift(3, 8, 3, 4, block_color_shift=1, inner_shift=0)),
    ]
    for name, n, gens in specs_3_4:
        run_twisted(name, n, gens, k=3, t=4, sa_steps=2_000_000, tabu_iters=20_000, save_prefix="FOUND_R3_K24")

    print("\n=== 3. R_4(K_{2,3}) TWISTED Frontier Search (K_33, K_34, K_35, K_36!) ===")
    specs_4_3 = [
        ("tw_Z32+1", *twisted_cyclic_shift(32, 4, 1)),
        ("tw_4xZ8+1", *twisted_block_shift(4, 8, 4, 1, block_color_shift=1, inner_shift=0)),
        ("tw_4x(Z2^3)+1", *twisted_abelian_block(4, [2, 2, 2], 4, 1, block_shift=1)),
        ("tw_4x(Z2xZ4)+1", *twisted_abelian_block(4, [2, 4], 4, 1, block_shift=1)),
        ("tw_4xZ8+2_K34", *twisted_block_shift(4, 8, 4, 2, block_color_shift=1, inner_shift=0)),
        ("tw_Z35_m8", *twisted_mult_cyclic(35, 8, 4, 0, shift_col=0, mult_col=1)),
        ("tw_Z36", *twisted_cyclic_shift(36, 4, 0)),
        ("tw_4xZ9", *twisted_block_shift(4, 9, 4, 0, block_color_shift=1, inner_shift=0)),
        ("tw_4x(Z3xZ3)", *twisted_abelian_block(4, [3, 3], 4, 0, block_shift=1)),
    ]
    for name, n, gens in specs_4_3:
        run_twisted(name, n, gens, k=4, t=3, sa_steps=2_000_000, tabu_iters=20_000, save_prefix="FOUND_R4_K23")

    print("\n=== 4. R_5(C_4) TWISTED Frontier Search (K_27!) ===")
    specs_5_2 = [
        ("tw_Z25+2", *twisted_cyclic_shift(25, 5, 2)),
        ("tw_5xZ5+2", *twisted_block_shift(5, 5, 5, 2, block_color_shift=1, inner_shift=0)),
    ]
    for name, n, gens in specs_5_2:
        run_twisted(name, n, gens, k=5, t=2, sa_steps=2_000_000, tabu_iters=25_000, save_prefix="FOUND_R5_C4")
