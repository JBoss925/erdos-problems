"""Multi-core SA + Tabu search for K_{2,t}-free k-colorings of K_n using ramsey_engine.dll."""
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
    ctypes.c_int, ctypes.c_int,
    ctypes.c_void_p,
]
lib.sa_ramsey_k2t.restype = ctypes.c_int64

lib.tabu_ramsey_k2t.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.c_int, ctypes.c_uint64, ctypes.c_int64,
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.c_void_p,
]
lib.tabu_ramsey_k2t.restype = ctypes.c_int64


def run_sa_batch(n, k, t, n_workers=24, steps=15_000_000, t_start=1.2, t_end=0.05,
                 pen_mode=0, bias_pct=50, seed_matrix=None, seed_base=1000, save_path=None, desc=""):
    def worker(wid):
        if seed_matrix is not None:
            buf = np.array(seed_matrix, dtype=np.uint8, copy=True)
            init_rand = 0
        else:
            buf = np.zeros((n, n), dtype=np.uint8)
            init_rand = 1
        ws = ctypes.create_string_buffer(WS_SIZE)
        e = lib.sa_ramsey_k2t(
            n, k, t,
            buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            init_rand,
            seed_base + wid * 7919 + n * 101 + k * 31 + t * 7,
            steps, t_start, t_end, pen_mode, bias_pct, ws
        )
        return e, buf

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    dt = time.time() - t0
    results.sort(key=lambda x: x[0])
    best_e, best_col = results[0]
    top5 = [r[0] for r in results[:5]]
    print(f"[SA]   R_{k}(K_{{2,{t}}}) on K_{n}: best_E={best_e} top5={top5} (steps={steps/1e6:.1f}M x {n_workers}, {dt:.2f}s)")
    if best_e == 0:
        v = verify_k2t_coloring(best_col, k, t)
        print(f"  >>> BREAKTHROUGH VERIFIED! R_{k}(K_{{2,{t}}}) >= {n+1}! valid={v['valid']} max_cd={v['max_codegree']} edges={v['edge_counts']} degs={v['deg_ranges']}")
        if v["valid"] and save_path:
            save_coloring_certificate(save_path, best_col, k, 2, t, desc or f"SA witness for R_{k}(K_{{2,{t}}}) >= {n+1}")
            print(f"  >>> SAVED {save_path}")
    return best_e, best_col


def run_tabu_batch(n, k, t, n_workers=24, iters=500_000, tmin=8, tmax=25,
                   pen_mode=0, seed_matrix=None, seed_base=50000, save_path=None, desc=""):
    def worker(wid):
        if seed_matrix is not None:
            buf = np.array(seed_matrix, dtype=np.uint8, copy=True)
            init_rand = 0
        else:
            buf = np.zeros((n, n), dtype=np.uint8)
            init_rand = 1
        ws = ctypes.create_string_buffer(WS_SIZE)
        e = lib.tabu_ramsey_k2t(
            n, k, t,
            buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            init_rand,
            seed_base + wid * 104729 + n * 131 + k * 17 + t * 5,
            iters, tmin, tmax, pen_mode, ws
        )
        return e, buf

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    dt = time.time() - t0
    results.sort(key=lambda x: x[0])
    best_e, best_col = results[0]
    top5 = [r[0] for r in results[:5]]
    print(f"[Tabu] R_{k}(K_{{2,{t}}}) on K_{n}: best_E={best_e} top5={top5} (iters={iters/1e3:.0f}K x {n_workers}, {dt:.2f}s)")
    if best_e == 0:
        v = verify_k2t_coloring(best_col, k, t)
        print(f"  >>> BREAKTHROUGH VERIFIED! R_{k}(K_{{2,{t}}}) >= {n+1}! valid={v['valid']} max_cd={v['max_codegree']} edges={v['edge_counts']} degs={v['deg_ranges']}")
        if v["valid"] and save_path:
            save_coloring_certificate(save_path, best_col, k, 2, t, desc or f"Tabu witness for R_{k}(K_{{2,{t}}}) >= {n+1}")
            print(f"  >>> SAVED {save_path}")
    return best_e, best_col


if __name__ == "__main__":
    print("=== Wave 1: Fast Frontier Probing via SA + Tabu ===")
    # 1. R_3(K_{2,4}) on K_28 (gap [28, 31] -> beats 28!)
    e28, _ = run_sa_batch(28, 3, 4, n_workers=24, steps=12_000_000, t_start=1.2, t_end=0.05,
                          bias_pct=50, save_path="data/FOUND_R3_K24_K28.json")
    if e28 > 0:
        e28, _ = run_tabu_batch(28, 3, 4, n_workers=24, iters=200_000, tmin=10, tmax=30,
                                save_path="data/FOUND_R3_K24_K28.json")
    if e28 == 0:
        # Immediately try K_29!
        run_sa_batch(29, 3, 4, n_workers=24, steps=15_000_000, t_start=1.2, t_end=0.05,
                     bias_pct=50, save_path="data/FOUND_R3_K24_K29.json")

    # 2. R_4(K_{2,3}) on K_33 (gap [33, 37] -> beats 33!)
    e33, _ = run_sa_batch(33, 4, 3, n_workers=24, steps=12_000_000, t_start=1.2, t_end=0.05,
                          bias_pct=50, save_path="data/FOUND_R4_K23_K33.json")
    if e33 > 0:
        e33, _ = run_tabu_batch(33, 4, 3, n_workers=24, iters=200_000, tmin=10, tmax=30,
                                save_path="data/FOUND_R4_K23_K33.json")
    if e33 == 0:
        run_sa_batch(34, 4, 3, n_workers=24, steps=15_000_000, t_start=1.2, t_end=0.05,
                     bias_pct=50, save_path="data/FOUND_R4_K23_K34.json")

    # 3. R_3(K_{2,5}) on K_35, K_36, K_37, K_38 (push way past 33!)
    for n in [35, 36, 37, 38]:
        en, _ = run_sa_batch(n, 3, 5, n_workers=24, steps=12_000_000, t_start=1.2, t_end=0.05,
                             bias_pct=50, save_path=f"data/FOUND_R3_K25_K{n}.json")
        if en > 0:
            en, _ = run_tabu_batch(n, 3, 5, n_workers=24, iters=200_000, tmin=10, tmax=30,
                                   save_path=f"data/FOUND_R3_K25_K{n}.json")
        if en > 0:
            break

    # 4. R_5(C_4) on K_27 (classic gap [27, 29])
    e27, _ = run_sa_batch(27, 5, 2, n_workers=24, steps=15_000_000, t_start=1.0, t_end=0.04,
                          bias_pct=60, save_path="data/FOUND_R5_C4_K27.json")
    if e27 > 0:
        run_tabu_batch(27, 5, 2, n_workers=24, iters=200_000, tmin=10, tmax=30,
                       save_path="data/FOUND_R5_C4_K27.json")
