"""Parallel Turan probe: test whether single-color K_{2,t}-free graphs exist at Ramsey decoupling thresholds."""
import ctypes
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from verify import verify_turan_graph

lib = ctypes.CDLL("./scripts/ramsey_engine.dll")
lib.get_turan_ws_size.restype = ctypes.c_int
lib.sa_turan_k2t.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.c_int, ctypes.c_uint64, ctypes.c_int64,
    ctypes.c_double, ctypes.c_double,
    ctypes.c_void_p,
]
lib.sa_turan_k2t.restype = ctypes.c_int64
WS_SIZE = lib.get_turan_ws_size()


def probe_turan(n, t, target_edges, n_workers=24, steps=10_000_000, t_start=1.5, t_end=0.05):
    def worker(wid):
        buf = np.zeros((n, n), dtype=np.uint8)
        ws = ctypes.create_string_buffer(WS_SIZE)
        e = lib.sa_turan_k2t(
            n, t, target_edges,
            buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            1, 100003 * (wid + 1) + n * 97 + target_edges * 13,
            steps, t_start, t_end, ws
        )
        return e, buf

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    dt = time.time() - t0
    best_e, best_adj = min(results, key=lambda x: x[0])
    zeros = sum(1 for e, _ in results if e == 0)
    status = "EXISTS!" if best_e == 0 else f"NOT FOUND (min_energy={best_e})"
    print(f"ex({n}, K_{{2,{t}}}) >= {target_edges}?  {status}  (hits={zeros}/{n_workers}, {dt:.2f}s)")
    if best_e == 0:
        v = verify_turan_graph(best_adj, t)
        assert v["valid"] and v["edges"] == target_edges
        print(f"   verified deg_seq={v['deg_seq'][:8]}...{v['deg_seq'][-4:]}")
    return best_e, best_adj


if __name__ == "__main__":
    print("=== Turan decoupling probes ===")
    # R_3(K_{2,4}) <= 30 needs ex(30, K_{2,4}) <= 144 (since C(30,2)/3 = 435/3 = 145)
    for e in [147, 146, 145, 144, 143]:
        be, _ = probe_turan(30, 4, e, n_workers=24, steps=6_000_000)
        if be == 0:
            break
    # R_3(K_{2,4}) <= 29 needs ex(29, K_{2,4}) <= 135 (since C(29,2) = 406, ceil(406/3) = 136)
    for e in [137, 136, 135, 134]:
        be, _ = probe_turan(29, 4, e, n_workers=24, steps=6_000_000)
        if be == 0:
            break
    # R_4(K_{2,3}) <= 36 needs ex(36, K_{2,3}) <= 157 (since C(36,2) = 630, ceil(630/4) = 158)
    for e in [159, 158, 157, 156]:
        be, _ = probe_turan(36, 3, e, n_workers=24, steps=6_000_000)
        if be == 0:
            break
    # R_5(C_4) <= 28 needs ex(28, C_4) <= 75 (since C(28,2) = 378, ceil(378/5) = 76)
    for e in [76, 75, 74, 73, 72]:
        be, _ = probe_turan(28, 2, e, n_workers=24, steps=6_000_000)
        if be == 0:
            break
    # R_3(K_{2,5}) <= 39 needs ex(39, K_{2,5}) <= 246 (since C(39,2) = 741 = 3 * 247)
    for e in [248, 247, 246]:
        be, _ = probe_turan(39, 5, e, n_workers=24, steps=6_000_000)
        if be == 0:
            break
    # SmallValues check: ex(11, C_4) = 18
    for e in [19, 18]:
        probe_turan(11, 2, e, n_workers=12, steps=2_000_000)
