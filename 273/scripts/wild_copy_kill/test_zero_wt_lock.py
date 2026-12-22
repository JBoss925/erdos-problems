"""Test Zero-Weight Target-Locking at M0 = 982,800 (Pool E) and M0 = 831,600 (Pool O)!
Can we drive ALL classes (y % K != 0) to EXACT ZERO for K = 6, 12, 18, 21, 30, 36, 42, 60, 63?!
If YES, then substituting y = K*z amplifies ALL remaining unused moduli above S_rem_eff = 2.0+!!"""
import ctypes
import math
import os
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from diag_copy_kill import is_prime, get_divisors, max_prime_factor

DLL_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fast_lock_bls.dll")
lib = ctypes.CDLL(DLL_PATH)
lib.bls_lock_solve.argtypes = [
    ctypes.c_uint32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint64),
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint32),
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32),
]
lib.bls_lock_solve.restype = ctypes.c_uint32


def run_lock_bls(M: int, qs: list[int], active_mask: np.ndarray, n_workers: int = 16, max_sweeps: int = 200):
    nq = len(qs)
    qs_arr = np.array(qs, dtype=np.uint32)
    q_mults = np.array([(1 << 64) // q for q in qs], dtype=np.uint64)
    max_q = max(qs)

    def worker(wid: int):
        choice = np.zeros(nq, dtype=np.uint32)
        cov = np.zeros(M, dtype=np.uint8)
        wt = np.zeros(M, dtype=np.uint32)
        unc_list = np.zeros(M, dtype=np.uint32)
        unc_pos = np.zeros(M, dtype=np.int32)
        scores = np.zeros(max_q + 2, dtype=np.uint64)
        touched = np.zeros(max_q + 2, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        best_choice = np.zeros(nq, dtype=np.uint32)
        noise = (wid % 4) * 3
        decay = 25 if (wid % 2 == 0) else 40
        unc = lib.bls_lock_solve(
            M, nq,
            qs_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            q_mults.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            active_mask.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 100003 * (wid + 1) + 17, decay, noise,
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        return int(unc), choice

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    dt = time.time() - t0
    best_unc, best_choice = min(results, key=lambda x: x[0])
    # Count how many points remain uncovered INSIDE the locked class (active_mask == 0)!
    cov_full = np.zeros(M, dtype=np.uint8)
    for q, r in zip(qs, best_choice):
        cov_full[int(r)::int(q)] += 1
    unc_outside = int(np.sum((cov_full == 0) & (active_mask == 1)))
    unc_inside = int(np.sum((cov_full == 0) & (active_mask == 0)))
    assert unc_outside == best_unc
    return best_unc, unc_inside, best_choice, dt


def get_eff_moduli(B: int, pp: dict[int, int], pool_pred):
    pp_tot = dict(pp)
    tmp = B
    for p in [2, 3, 5, 7, 11, 13, 17, 19]:
        while tmp % p == 0:
            pp_tot[p] = pp_tot.get(p, 0) + 1
            tmp //= p
    M = 1
    for p, e in pp.items():
        M *= p ** e
    res = []
    for q in get_divisors(pp_tot):
        if q <= 2:
            continue
        qe = q // math.gcd(B, q)
        if M % qe == 0 and pool_pred(q):
            res.append((qe, q))
    res.sort()
    return res


def main():
    E_primes = {7, 13, 19, 29, 37, 43, 53, 61}
    def pred_E_split1(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        mp = max_prime_factor(q)
        if mp <= 3:
            return (q % 2 == 0)
        return mp in E_primes

    E_even_primes = {2, 3, 7, 13, 19, 29, 37, 43, 47, 59}
    def pred_E_even(q: int) -> bool:
        if q <= 2 or (q % 2 != 0) or not is_prime(2 * q + 1):
            return False
        return max_prime_factor(q) in E_even_primes

    def pred_O_cons(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        if q % 2 == 1:
            return True
        return max_prime_factor(q) not in E_even_primes

    # Test Pool E Split 1 at M0 = 982,800
    pp_E = {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}
    M_E = 982_800
    eff_E = get_eff_moduli(2, pp_E, pred_E_split1)
    qs_E = [m for m, _ in eff_E]
    print(f"=== Pool E Split 1: M0={M_E:,}, nq={len(qs_E)}, S={sum(1/m for m in qs_E):.4f} ===", flush=True)
    idx_E = np.arange(M_E, dtype=np.uint32)
    for K in [1, 2, 3, 6, 9, 12, 18, 21, 30, 36, 42, 60, 63, 72]:
        mask = np.ones(M_E, dtype=np.uint8) if K == 1 else (idx_E % K != 0).astype(np.uint8)
        unc_out, unc_in, _, dt = run_lock_bls(M_E, qs_E, mask, n_workers=16, max_sweeps=250)
        in_tot = 0 if K == 1 else M_E // K
        in_dens = (unc_in / in_tot) if in_tot > 0 else 0.0
        print(f"  K={K:3d} (target={in_tot:7,d}): unc_OUT={unc_out:7,d} | unc_IN={unc_in:7,d} ({in_dens:6.2%}) | {dt:5.2f}s", flush=True)

    # Test Pool O Cons-Opt at M0 = 831,600
    pp_O = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M_O = 831_600
    eff_O = get_eff_moduli(1, pp_O, pred_O_cons)
    qs_O = [m for m, _ in eff_O]
    print(f"\n=== Pool O Cons-Opt: M0={M_O:,}, nq={len(qs_O)}, S={sum(1/m for m in qs_O):.4f} ===", flush=True)
    idx_O = np.arange(M_O, dtype=np.uint32)
    for K in [1, 2, 3, 6, 12, 15, 18, 21, 30, 36, 42, 45, 60]:
        mask = np.ones(M_O, dtype=np.uint8) if K == 1 else (idx_O % K != 0).astype(np.uint8)
        unc_out, unc_in, _, dt = run_lock_bls(M_O, qs_O, mask, n_workers=16, max_sweeps=250)
        in_tot = 0 if K == 1 else M_O // K
        in_dens = (unc_in / in_tot) if in_tot > 0 else 0.0
        print(f"  K={K:3d} (target={in_tot:7,d}): unc_OUT={unc_out:7,d} | unc_IN={unc_in:7,d} ({in_dens:6.2%}) | {dt:5.2f}s", flush=True)


if __name__ == "__main__":
    main()
