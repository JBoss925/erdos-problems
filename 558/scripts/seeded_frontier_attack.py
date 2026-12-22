"""Seeded low-temperature SA + Tabu + greedy-extension attack on ALL FOUR open frontier targets:
  1. R_3(K_{2,4}) on K_28 (seeded from LM27 + inf, baseline E=63)
  2. R_4(K_{2,3}) on K_33 (seeded from LM32 + inf, baseline E=48)
  3. R_3(K_{2,5}) on K_33, K_34, K_35 (seeded from Z_2xZ_16 K_32 + inf!)
  4. R_5(C_4)     on K_27 (seeded from LW26 + inf!)
"""
import ctypes
import json
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from export_small_certificates import build_lm_f9_f3, build_lm_f8_f4, build_lw_fq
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


def best_inf_extension(base_col, k, t, trials=2000):
    """Find the lowest-violation 1-vertex extension of base_col (n x n -> (n+1) x (n+1))
    by optimizing ONLY the n edges incident to the new vertex using greedy + local swaps."""
    n = base_col.shape[0]
    L = t - 1
    # Precompute codegree matrices on base_col
    adj = [[0] * n for _ in range(k)]
    for i in range(n):
        for j in range(i + 1, n):
            c = int(base_col[i, j])
            adj[c][i] |= 1 << j
            adj[c][j] |= 1 << i
    # For each color c, mark pairs (u, v) with cd_c(u, v) == L (saturated!)
    # Also note: adding (inf, u) in color c increases cd_c(inf, w) for w in N_c(u),
    # and increases cd_c(u, v) for all v in S_c!
    sat = [[0] * n for _ in range(k)]
    for c in range(k):
        for u in range(n):
            for v in range(u + 1, n):
                if (adj[c][u] & adj[c][v]).bit_count() >= L:
                    sat[c][u] |= 1 << v
                    sat[c][v] |= 1 << u

    rng = np.random.default_rng(42)
    best_e = 10**9
    best_assign = None

    for tr in range(trials):
        assign = [int(x) for x in rng.integers(0, k, size=n)]
        sets = [0] * k
        for i in range(n):
            sets[assign[i]] |= (1 << i)

        def eval_assign():
            e = 0
            for c in range(k):
                sc = sets[c]
                m = sc
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    m ^= lsb
                    e += (sat[c][u] & m).bit_count()
                for w in range(n):
                    cd = (sc & adj[c][w]).bit_count()
                    if cd > L:
                        e += cd - L
            return e

        cur = eval_assign()
        improved = True
        while improved:
            improved = False
            for i in map(int, rng.permutation(n)):
                old_c = assign[i]
                best_c = old_c
                best_val = cur
                sets[old_c] ^= (1 << i)
                for c in range(k):
                    if c == old_c:
                        continue
                    sets[c] ^= (1 << i)
                    val = eval_assign()
                    if val < best_val:
                        best_val = val
                        best_c = c
                    sets[c] ^= (1 << i)
                sets[best_c] ^= (1 << i)
                if best_c != old_c:
                    assign[i] = best_c
                    cur = best_val
                    improved = True
        if cur < best_e:
            best_e = cur
            best_assign = assign.copy()
            if best_e == 0:
                break

    ext = np.zeros((n + 1, n + 1), dtype=np.uint8)
    ext[:n, :n] = base_col
    for i in range(n):
        ext[i, n] = ext[n, i] = best_assign[i]
    return best_e, ext


def attack_seeded(name, init_col, k, t, save_path, n_workers=24):
    n = init_col.shape[0]
    v0 = verify_k2t_coloring(init_col, k, t)
    print(f"\n=== [{name}] n={n}, k={k}, K_{{2,{t}}} | initial viols={v0['violations']} max_cd={v0['max_codegree']} ===")
    if v0["valid"]:
        print("  ALREADY VALID WITH 0 VIOLATIONS!!")
        save_coloring_certificate(save_path, init_col, k, 2, t, name)
        return 0, init_col

    # Phase A: Multi-temperature low-T SA (different workers try different t_start so we don't melt!)
    temps = [0.10, 0.15, 0.20, 0.25, 0.30, 0.35, 0.45, 0.60]
    def sa_worker(wid):
        buf = np.array(init_col, dtype=np.uint8, copy=True)
        ws = ctypes.create_string_buffer(WS_SIZE)
        ts = temps[wid % len(temps)]
        te = 0.015
        bias = 85 if (wid % 2 == 0) else 60
        e = lib.sa_ramsey_k2t(
            n, k, t,
            buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            0, 90001 + wid * 7919 + n * 101,
            25_000_000, ts, te, 0, bias, ws
        )
        return e, ts, bias, buf

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        res = list(ex.map(sa_worker, range(n_workers)))
    dt = time.time() - t0
    res.sort(key=lambda x: x[0])
    best_e, best_ts, best_bias, best_col = res[0]
    print(f"  [LowT-SA] best_E={best_e} (t_start={best_ts}, bias={best_bias}) top6={[(r[0], r[1]) for r in res[:6]]} ({dt:.2f}s)")
    if best_e == 0:
        v = verify_k2t_coloring(best_col, k, t)
        print(f"  >>> BREAKTHROUGH VERIFIED! R_{k}(K_{{2,{t}}}) >= {n+1}! valid={v['valid']} max_cd={v['max_codegree']} edges={v['edge_counts']} degs={v['deg_ranges']}")
        save_coloring_certificate(save_path, best_col, k, 2, t, f"{name} (LowT-SA)")
        return 0, best_col

    # Phase B: Seeded Tabu Search starting from BOTH init_col and the best SA states!
    seeds = [init_col] + [r[3] for r in res[:7]]
    def tabu_worker(wid):
        buf = np.array(seeds[wid % len(seeds)], dtype=np.uint8, copy=True)
        ws = ctypes.create_string_buffer(WS_SIZE)
        tmin = 5 + (wid % 4) * 5
        tmax = tmin + 12 + (wid % 3) * 8
        e = lib.tabu_ramsey_k2t(
            n, k, t,
            buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            0, 500001 + wid * 104729 + n * 37,
            300_000, tmin, tmax, 0, ws
        )
        return e, tmin, tmax, buf

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        tres = list(ex.map(tabu_worker, range(n_workers)))
    dt = time.time() - t0
    tres.sort(key=lambda x: x[0])
    tbest_e, _, _, tbest_col = tres[0]
    print(f"  [Seeded-Tabu] best_E={tbest_e} top6={[r[0] for r in tres[:6]]} ({dt:.2f}s)")
    if tbest_e == 0:
        v = verify_k2t_coloring(tbest_col, k, t)
        print(f"  >>> BREAKTHROUGH VERIFIED! R_{k}(K_{{2,{t}}}) >= {n+1}! valid={v['valid']} max_cd={v['max_codegree']} edges={v['edge_counts']} degs={v['deg_ranges']}")
        save_coloring_certificate(save_path, tbest_col, k, 2, t, f"{name} (Seeded-Tabu)")
        return 0, tbest_col
    return min(best_e, tbest_e), (best_col if best_e <= tbest_e else tbest_col)


if __name__ == "__main__":
    # 1. R_3(K_{2,5}) iterative extension from our NEW Z_2xZ_16 K_32!
    with open("data/FOUND_R3_K25_Z_2xZ_16.json") as f:
        cur32 = np.array(json.load(f)["matrix"], dtype=np.uint8)
    cur = cur32
    for target_n in [33, 34, 35, 36, 37]:
        e_ext, ext = best_inf_extension(cur, 3, 5, trials=400)
        print(f"\n[R_3(K_{{2,5}})] best pure 1-vertex extension to K_{target_n}: E={e_ext}")
        be, sol = attack_seeded(f"R3_K25_K{target_n}", ext, 3, 5, f"data/FOUND_R3_K25_K{target_n}.json")
        if be == 0:
            cur = sol
        else:
            break

    # 2. R_3(K_{2,4}) on K_28 seeded from LM27 + best inf!
    lm27 = build_lm_f9_f3()
    e_ext, ext28 = best_inf_extension(lm27, 3, 4, trials=400)
    print(f"\n[R_3(K_{{2,4}})] best pure 1-vertex extension of LM27 to K_28: E={e_ext}")
    be28, sol28 = attack_seeded("R3_K24_K28_from_LM27", ext28, 3, 4, "data/FOUND_R3_K24_K28.json")
    if be28 == 0:
        e_ext29, ext29 = best_inf_extension(sol28, 3, 4, trials=400)
        attack_seeded("R3_K24_K29", ext29, 3, 4, "data/FOUND_R3_K24_K29.json")

    # 3. R_4(K_{2,3}) on K_33 seeded from LM32 + best inf!
    lm32 = build_lm_f8_f4()
    e_ext33, ext33 = best_inf_extension(lm32, 4, 3, trials=400)
    print(f"\n[R_4(K_{{2,3}})] best pure 1-vertex extension of LM32 to K_33: E={e_ext33}")
    be33, sol33 = attack_seeded("R4_K23_K33_from_LM32", ext33, 4, 3, "data/FOUND_R4_K23_K33.json")
    if be33 == 0:
        e_ext34, ext34 = best_inf_extension(sol33, 4, 3, trials=400)
        attack_seeded("R4_K23_K34", ext34, 4, 3, "data/FOUND_R4_K23_K34.json")

    # 4. R_5(C_4) on K_27 seeded from LW26 + best inf!
    lw26 = build_lw_fq(5)
    e_ext27, ext27 = best_inf_extension(lw26, 5, 2, trials=400)
    print(f"\n[R_5(C_4)] best pure 1-vertex extension of LW26 to K_27: E={e_ext27}")
    attack_seeded("R5_C4_K27_from_LW26", ext27, 5, 2, "data/FOUND_R5_C4_K27.json")
