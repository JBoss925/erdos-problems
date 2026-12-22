"""Final targeted frontier push (~45s):
  1. R_4(K_{2,3}) on K_33: Iterated Tabu Search starting from untw_4x(Z_2 x Z_4)+1 (already hit E=24 -> E=16!)
  2. R_3(K_{2,5}) on K_37: Check 1-vertex extension + Tabu from our newly discovered GH(3,4) K_36!
"""
import ctypes
import json
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from verify import save_coloring_certificate, verify_k2t_coloring
from frontier_sprint import run_twisted_fast, twisted_abelian_block
from seeded_frontier_attack import lib as raw_lib, WS_SIZE as RAW_WS, best_inf_extension


def iterated_tabu(name, init_col, k, t, save_path, rounds=3, n_workers=24, iters=120_000):
    n = init_col.shape[0]
    best_col = init_col.copy()
    best_e = verify_k2t_coloring(best_col, k, t)["violations"]
    print(f"\n=== [ILS-Tabu] {name} (n={n}, k={k}, K_{{2,{t}}}): start E={best_e} ===", flush=True)

    for rd in range(rounds):
        def worker(wid):
            buf = best_col.copy()
            rng = np.random.default_rng(700001 + rd * 10007 + wid * 7919)
            # Kick a small number of edges (0 for first 4 workers, 3..15 for others)
            if wid >= 4:
                kicks = 2 + (wid % 12)
                for _ in range(kicks):
                    u = int(rng.integers(0, n))
                    v = int(rng.integers(0, n - 1))
                    if v >= u:
                        v += 1
                    nc = (int(buf[u, v]) + int(rng.integers(1, k))) % k
                    buf[u, v] = buf[v, u] = nc
            ws = ctypes.create_string_buffer(RAW_WS)
            tmin = 5 + (wid % 5) * 4
            tmax = tmin + 10 + (wid % 4) * 6
            pm = 0 if (wid % 3 != 2) else 1  # mix linear and quadratic excess penalties!
            e = raw_lib.tabu_ramsey_k2t(
                n, k, t, buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                0, 910001 + rd * 31337 + wid * 104729,
                iters, tmin, tmax, pm, ws
            )
            # Re-evaluate true linear violations count
            vi = verify_k2t_coloring(buf, k, t)
            return vi["violations"], buf

        t0 = time.time()
        with ThreadPoolExecutor(max_workers=n_workers) as ex:
            res = list(ex.map(worker, range(n_workers)))
        res.sort(key=lambda x: x[0])
        rd_e, rd_col = res[0]
        print(f"  round {rd+1}/{rounds}: best_viols={rd_e} top6={[r[0] for r in res[:6]]} ({time.time()-t0:.2f}s)", flush=True)
        if rd_e < best_e:
            best_e = rd_e
            best_col = rd_col
        if best_e == 0:
            vi = verify_k2t_coloring(best_col, k, t)
            print(f"  >>> BREAKTHROUGH VERIFIED!! R_{k}(K_{{2,{t}}}) >= {n+1}!! {vi}", flush=True)
            assert vi["valid"]
            save_coloring_certificate(save_path, best_col, k, 2, t, f"{name} ILS-Tabu")
            print(f"  >>> SAVED {save_path}!!", flush=True)
            return 0, best_col
    return best_e, best_col


if __name__ == "__main__":
    # 1. R_4(K_{2,3}) on K_33 from untw_4x(Z_2 x Z_4)+1 (E=24 -> 16 -> ??)
    e33, col33 = run_twisted_fast(
        "untw_4x(Z2xZ4)+1", *twisted_abelian_block(4, [2, 4], 4, 1, block_shift=None),
        k=4, t=3, edge_budget=15_000_000, tabu_budget=80_000
    )
    if e33 > 0:
        iterated_tabu("R4_K23_K33", col33, 4, 3, "data/FOUND_R4_K23_K33_ILS.json", rounds=3, iters=100_000)

    # 2. R_3(K_{2,5}) on K_37 from GH(3,4) K_36 + inf!
    with open("data/FOUND_R3_K25_K36_GH34.json") as f:
        col36 = np.array(json.load(f)["matrix"], dtype=np.uint8)
    e_ext37, ext37 = best_inf_extension(col36, 3, 5, trials=300)
    print(f"\n[R_3(K_{{2,5}})] GH(3,4) K_36 + inf -> K_37 initial E={e_ext37}", flush=True)
    if e_ext37 > 0:
        iterated_tabu("R3_K25_K37", ext37, 3, 5, "data/FOUND_R3_K25_K37_ILS.json", rounds=2, iters=60_000)
