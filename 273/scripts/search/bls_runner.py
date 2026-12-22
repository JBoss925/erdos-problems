import ctypes
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np

lib = ctypes.CDLL(r"C:\Users\jagge\.t3\projects\erdos-558\273\scripts\search\cover_engine.dll")
lib.bls_cover_solve.argtypes = [
    ctypes.c_uint32,
    ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32),
    ctypes.c_int32,
    ctypes.c_int32,
    ctypes.c_uint64,
    ctypes.c_int32,
    ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint8),
    ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint32),
]
lib.bls_cover_solve.restype = ctypes.c_uint32

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small_primes:
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True

def get_valid_qs(M: int, forbid_q2: bool = True) -> np.ndarray:
    qs = []
    d = 1
    while d * d <= M:
        if M % d == 0:
            d1, d2 = d, M // d
            if d1 >= 2 and (not forbid_q2 or d1 != 2) and is_prime(2 * d1 + 1):
                qs.append(d1)
            if d2 != d1 and d2 >= 2 and (not forbid_q2 or d2 != 2) and is_prime(2 * d2 + 1):
                qs.append(d2)
        d += 1
    qs.sort()
    return np.array(qs, dtype=np.uint32)

def run_worker(M, qs, seed, max_sweeps, decay_period, noise_pct):
    nq = len(qs)
    max_q = int(qs[-1])
    as_io = np.zeros(nq, dtype=np.uint32)
    cov = np.zeros(M, dtype=np.uint8)
    wt = np.zeros(M, dtype=np.uint32)
    unc_list = np.zeros(M, dtype=np.uint32)
    unc_pos = np.zeros(M, dtype=np.int32)
    scores = np.zeros(max_q + 1, dtype=np.uint64)
    touched = np.zeros(max_q + 1, dtype=np.uint32)
    order = np.zeros(nq, dtype=np.int32)
    best_as = np.zeros(nq, dtype=np.uint32)

    t0 = time.time()
    best_unc = lib.bls_cover_solve(
        M, nq,
        qs.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        as_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        0, max_sweeps, seed, decay_period, noise_pct,
        cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
        wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
        touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        best_as.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
    )
    dt = time.time() - t0
    return best_unc, as_io, dt

def test_M(M, n_workers=12, max_sweeps=200):
    qs = get_valid_qs(M, forbid_q2=True)
    S = float(np.sum(1.0 / qs.astype(np.float64)))
    print(f"\n=== Testing M={M:,} (|Q|={len(qs)}, S={S:.5f}), {n_workers} workers x {max_sweeps} sweeps ===", flush=True)
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        futs = [
            ex.submit(run_worker, M, qs, 1000 + i, max_sweeps, 30 if i % 2 == 0 else 60, 0 if i % 3 == 0 else 2)
            for i in range(n_workers)
        ]
        results = [f.result() for f in futs]
    best_unc = min(r[0] for r in results)
    all_uncs = sorted(r[0] for r in results)
    dt = time.time() - t0
    print(f"  Done in {dt:.2f}s | best_unc={best_unc:,} (dens={best_unc/M:.6e}) | all={all_uncs[:6]}", flush=True)
    return best_unc, qs, results

if __name__ == "__main__":
    for M, nw, sw in [
        (75600, 16, 400),
        (831600, 16, 250),
        (1663200, 12, 150),
        (21621600, 6, 40),
    ]:
        best_unc, qs, results = test_M(M, n_workers=nw, max_sweeps=sw)
        if best_unc == 0:
            print(f"*** JACKPOT!! SYSTEM O SOLVED AT M={M}!! ***")
            break
