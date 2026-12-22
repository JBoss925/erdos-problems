"""High-impact frontier sprint combining:
  1. Order-3 twisted color-permuting symmetry (k=3 odd -> 100% consistent on ALL edges!) for:
     - R_3(K_{2,4}) on K_28 (9xZ_3+1 twisted, M=126) and K_30 (10xZ_3 twisted, M=145)
     - R_3(K_{2,5}) on K_36 (12xZ_3 twisted, M=210) and K_37 (12xZ_3+1 twisted, M=222)
     - Plus fast small-M twisted symmetries (tw_Z27+1, tw_3xZ9+1, tw_Z28_m9, tw_Z37_m10, etc.)
  2. R_4(K_{2,3}) on K_33: deep 4x(Z_2xZ_4)+1 (already hit E=24!) + 8xZ_4+1 + 4xD_4+1 + FREE-EDGE relaxation from E<=24!
  3. R_3(K_{2,5}) on K_35, K_36: 7xZ_5, 5xZ_7 + FREE-EDGE relaxation, AND K_34(2xZ_17)+inf -> K_35!
  4. R_5(C_4) on K_27: 9xZ_3 + medium-temp SA from LW26+inf (E=10)!
"""
import ctypes
import json
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from verify import save_coloring_certificate, verify_k2t_coloring
from twisted_frontier_search import (
    lib as tw_lib, WS_SIZE as TW_WS, twisted_orbits,
    twisted_block_shift, twisted_cyclic_shift, twisted_mult_cyclic, twisted_abelian_block
)
from orbit_frontier_search import (
    lib as orb_lib, WS_SIZE as ORB_WS, orbits_from_generators,
    gen_block_cyclic, gen_block_abelian, gen_block_dihedral
)
from seeded_frontier_attack import lib as raw_lib, WS_SIZE as RAW_WS, best_inf_extension
from export_small_certificates import build_lw_fq


def run_twisted_fast(name, n, gens, k, t, n_workers=24, edge_budget=18_000_000, tabu_budget=120_000, save_prefix=None):
    orbits, gsize = twisted_orbits(n, k, gens)
    if orbits is None:
        print(f"[Twisted] {name:24s}: INCONSISTENT", flush=True)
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
    sa_steps = max(200_000, int(edge_budget / max(1.0, avg_osize)))
    t_starts = [0.4 * avg_osize, 0.9 * avg_osize, 1.8 * avg_osize, 0.2 * avg_osize]

    def sa_w(wid):
        ocol = np.zeros(M, dtype=np.uint8)
        ws = ctypes.create_string_buffer(TW_WS)
        ts = t_starts[wid % len(t_starts)]
        te = max(0.03, 0.015 * avg_osize)
        e = tw_lib.sa_twisted_k2t(
            n, k, t, M, p_off, p_u, p_v, p_sh,
            ocol.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            1, 31001 + wid * 7919 + n * 131 + M * 19,
            sa_steps, ts, te, ws
        )
        return e, ocol

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        res = list(ex.map(sa_w, range(n_workers)))
    res.sort(key=lambda x: x[0])
    best_e, best_ocol = res[0]

    if best_e > 0 and M <= 240 and tabu_budget > 0:
        tabu_iters = max(1500, int(tabu_budget / max(1.0, M * avg_osize / 30.0)))
        seeds = [r[1] for r in res[:8]]
        def tabu_w(wid):
            ocol = seeds[wid % len(seeds)].copy()
            ws = ctypes.create_string_buffer(TW_WS)
            tmin = max(4, min(18, M // 6))
            tmax = max(tmin + 6, min(35, M // 3))
            e = tw_lib.tabu_twisted_k2t(
                n, k, t, M, p_off, p_u, p_v, p_sh,
                ocol.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                0 if wid < 16 else 1,
                770001 + wid * 104729 + M * 37,
                tabu_iters, tmin, tmax, ws
            )
            return e, ocol
        with ThreadPoolExecutor(max_workers=n_workers) as ex:
            tres = list(ex.map(tabu_w, range(n_workers)))
        tres.sort(key=lambda x: x[0])
        if tres[0][0] < best_e:
            best_e, best_ocol = tres[0]
    dt = time.time() - t0

    col = np.zeros((n, n), dtype=np.uint8)
    for o, orb in enumerate(orbits):
        base = int(best_ocol[o])
        for u, v, sh in orb:
            col[u, v] = col[v, u] = (base + sh) % k

    print(f"[Twisted] R_{k}(K_{{2,{t}}}) K_{n} {name:24s} (|G|={gsize:2d}, M={M:3d}): best_E={best_e:3d} ({dt:.2f}s)", flush=True)
    if best_e == 0:
        vi = verify_k2t_coloring(col, k, t)
        print(f"  >>> BREAKTHROUGH VERIFIED!! R_{k}(K_{{2,{t}}}) >= {n+1}!! valid={vi['valid']} max_cd={vi['max_codegree']} edges={vi['edge_counts']} degs={vi['deg_ranges']}", flush=True)
        if vi["valid"] and save_prefix:
            safe = name.replace("(", "").replace(")", "").replace("+", "p").replace(",", "_")
            path = f"data/{save_prefix}_K{n}_{safe}.json"
            save_coloring_certificate(path, col, k, 2, t, f"Twisted {name} coloring on K_{n}")
            print(f"  >>> SAVED {path}!!", flush=True)
    return best_e, col


def run_free_relax(name, init_col, k, t, save_path, n_workers=24, steps=12_000_000, tabu_iters=40_000):
    n = init_col.shape[0]
    temps = [0.25, 0.40, 0.55, 0.70, 0.85, 1.05]
    def sa_w(wid):
        buf = np.array(init_col, dtype=np.uint8, copy=True)
        ws = ctypes.create_string_buffer(RAW_WS)
        ts = temps[wid % len(temps)]
        e = raw_lib.sa_ramsey_k2t(
            n, k, t, buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            0, 44444 + wid * 7919 + n * 101,
            steps, ts, 0.02, 0, 70, ws
        )
        return e, ts, buf
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        res = list(ex.map(sa_w, range(n_workers)))
    res.sort(key=lambda x: x[0])
    best_e, best_ts, best_col = res[0]
    dt = time.time() - t0
    print(f"  [FreeRelax-SA] {name}: best_E={best_e} (ts={best_ts}) top5={[r[0] for r in res[:5]]} ({dt:.2f}s)", flush=True)
    if best_e == 0:
        vi = verify_k2t_coloring(best_col, k, t)
        print(f"  >>> BREAKTHROUGH VERIFIED!! R_{k}(K_{{2,{t}}}) >= {n+1}!! valid={vi['valid']} max_cd={vi['max_codegree']} edges={vi['edge_counts']}", flush=True)
        save_coloring_certificate(save_path, best_col, k, 2, t, f"{name} (FreeRelax-SA)")
        print(f"  >>> SAVED {save_path}!!", flush=True)
        return 0, best_col

    if tabu_iters > 0:
        seeds = [init_col] + [r[2] for r in res[:7]]
        def tb_w(wid):
            buf = np.array(seeds[wid % len(seeds)], dtype=np.uint8, copy=True)
            ws = ctypes.create_string_buffer(RAW_WS)
            e = raw_lib.tabu_ramsey_k2t(
                n, k, t, buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                0, 66666 + wid * 104729 + n * 31,
                tabu_iters, 8, 28, 0, ws
            )
            return e, buf
        t1 = time.time()
        with ThreadPoolExecutor(max_workers=n_workers) as ex:
            tres = list(ex.map(tb_w, range(n_workers)))
        tres.sort(key=lambda x: x[0])
        if tres[0][0] < best_e:
            best_e, best_col = tres[0]
        print(f"  [FreeRelax-Tabu] {name}: best_E={best_e} top5={[r[0] for r in tres[:5]]} ({time.time()-t1:.2f}s)", flush=True)
        if best_e == 0:
            vi = verify_k2t_coloring(best_col, k, t)
            print(f"  >>> BREAKTHROUGH VERIFIED!! R_{k}(K_{{2,{t}}}) >= {n+1}!! valid={vi['valid']} max_cd={vi['max_codegree']} edges={vi['edge_counts']}", flush=True)
            save_coloring_certificate(save_path, best_col, k, 2, t, f"{name} (FreeRelax-Tabu)")
            print(f"  >>> SAVED {save_path}!!", flush=True)
    return best_e, best_col


def gen_order_k_blocks(b, k, r=0):
    """b blocks of size k + r fixed vertices, with single generator cycling within each block AND shifting color +1."""
    n = b * k + r
    p = list(range(n))
    for blk in range(b):
        base = blk * k
        for x in range(k):
            p[base + x] = base + (x + 1) % k
    return n, [(p, 1)]


if __name__ == "__main__":
    print("=== PART 1: R_3(K_{2,5}) push past 35 -> 36, 37, 38! ===", flush=True)
    # 1a. K_34(2xZ_17) + inf -> K_35!
    with open("data/FOUND_R3_K25_K34_2xZ_17.json") as f:
        col34 = np.array(json.load(f)["matrix"], dtype=np.uint8)
    e_ext35, ext35 = best_inf_extension(col34, 3, 5, trials=300)
    print(f"[R_3(K_{{2,5}})] K_34(2xZ_17) + inf -> K_35 initial E={e_ext35}", flush=True)
    run_free_relax("R3_K25_K35_from_K34", ext35, 3, 5, "data/FOUND_R3_K25_K35_ext.json", steps=10_000_000, tabu_iters=30_000)

    # 1b. K_35, K_36, K_37, K_39 twisted & untwisted symmetries!
    for name, n, gens in [
        ("tw_3xZ11+2_K35", *twisted_block_shift(3, 11, 3, 2, block_color_shift=1, inner_shift=0)),
        ("tw_12xZ3_K36", *gen_order_k_blocks(12, 3, 0)),
        ("tw_12xZ3+1_K37", *gen_order_k_blocks(12, 3, 1)),
        ("tw_Z37_m10", *twisted_mult_cyclic(37, 10, 3, 0, shift_col=0, mult_col=1)),
        ("tw_3xZ13_K39", *twisted_block_shift(3, 13, 3, 0, block_color_shift=1, inner_shift=0)),
        ("tw_2xZ18_i1_K36", *twisted_block_shift(2, 18, 3, 0, block_color_shift=None, inner_shift=1)),
        ("tw_4xZ9_i1_K36", *twisted_block_shift(4, 9, 3, 0, block_color_shift=None, inner_shift=1)),
    ]:
        e, col = run_twisted_fast(name, n, gens, k=3, t=5, edge_budget=12_000_000, tabu_budget=60_000, save_prefix="FOUND_R3_K25")

    print("\n=== PART 2: R_3(K_{2,4}) on K_28, K_29, K_30! ===", flush=True)
    for name, n, gens in [
        ("tw_9xZ3+1_K28", *gen_order_k_blocks(9, 3, 1)),
        ("tw_3xZ9+1_K28", *twisted_block_shift(3, 9, 3, 1, block_color_shift=1, inner_shift=0)),
        ("tw_3x(Z3^2)+1_K28", *twisted_abelian_block(3, [3, 3], 3, 1, block_shift=1)),
        ("tw_Z27+1_K28", *twisted_cyclic_shift(27, 3, 1)),
        ("tw_Z28_m9_K28", *twisted_mult_cyclic(28, 9, 3, 0, shift_col=0, mult_col=1)),
        ("untw_7xZ4_K28", *twisted_block_shift(7, 4, 3, 0, block_color_shift=None, inner_shift=0)),
        ("tw_10xZ3_K30", *gen_order_k_blocks(10, 3, 0)),
    ]:
        e, col = run_twisted_fast(name, n, gens, k=3, t=4, edge_budget=12_000_000, tabu_budget=60_000, save_prefix="FOUND_R3_K24")
        if 0 < e <= 45 and n == 28:
            run_free_relax(f"R3_K24_K28_from_{name}", col, 3, 4, f"data/FOUND_R3_K24_K28_{name}.json")

    print("\n=== PART 3: R_4(K_{2,3}) on K_33 (deep 4x(Z_2xZ_4)+1 + free relax!) ===", flush=True)
    for name, n, gens in [
        ("untw_4x(Z2xZ4)+1", *twisted_abelian_block(4, [2, 4], 4, 1, block_shift=None)),
        ("tw_4x(Z2xZ4)+1", *twisted_abelian_block(4, [2, 4], 4, 1, block_shift=1)),
        ("tw_4x(Z2^3)+1", *twisted_abelian_block(4, [2, 2, 2], 4, 1, block_shift=1)),
        ("untw_8xZ4+1", *twisted_block_shift(8, 4, 4, 1, block_color_shift=None, inner_shift=0)),
        ("tw_Z35_m8", *twisted_mult_cyclic(35, 8, 4, 0, shift_col=0, mult_col=1)),
    ]:
        e, col = run_twisted_fast(name, n, gens, k=4, t=3, edge_budget=15_000_000, tabu_budget=80_000, save_prefix="FOUND_R4_K23")
        if 0 < e <= 48 and n == 33:
            run_free_relax(f"R4_K23_K33_from_{name}", col, 4, 3, f"data/FOUND_R4_K23_K33_{name}.json")

    print("\n=== PART 4: R_5(C_4) on K_27 ===", flush=True)
    e27_o, col27_o = run_twisted_fast("untw_9xZ3_K27", *twisted_block_shift(9, 3, 5, 0, block_color_shift=None, inner_shift=0), k=5, t=2, edge_budget=12_000_000, tabu_budget=60_000, save_prefix="FOUND_R5_C4")
    lw26 = build_lw_fq(5)
    e_ext27, ext27 = best_inf_extension(lw26, 5, 2, trials=300)
    print(f"[R_5(C_4)] LW26 + inf -> K_27 initial E={e_ext27}", flush=True)
    run_free_relax("R5_C4_K27_from_LW26", ext27, 5, 2, "data/FOUND_R5_C4_K27_relax.json")
