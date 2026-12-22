"""Track 1 (Wild Idea 2A): Dynamic Coupled Lagrangian / Primal-Dual BLS Solver
for Joint (System O, System E) of Erdős Problem #273!

Tests:
1. Coupled Flat Dynamic Lagrangian BLS (simultaneously holding U_O and U_E, optimizing BOTH
   modulus ownership owner[i] in {O, E} and residue r[i] under MWU dual prices lam_O, lam_E).
2. Compares `all_free` vs `even_only_E` (exact conservation-optimal 2*S_O + S_E = 2*S_all)
   vs `pareto_sweep` (sweeping fixed dual price ratio lam_E / lam_O).
3. Inspects the EXACT emergent modulus ownership discovered automatically (no human partition!).
4. Runs Coupled Sparse Lifting across higher prime powers and fresh primes.
"""
import ctypes
import json
import math
import os
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

DIR = os.path.dirname(os.path.abspath(__file__))
DLL_PATH = os.path.join(DIR, "coupled_lagrangian.dll")
lib = ctypes.CDLL(DLL_PATH)

u8p = ctypes.POINTER(ctypes.c_uint8)
u32p = ctypes.POINTER(ctypes.c_uint32)
i32p = ctypes.POINTER(ctypes.c_int32)
u64p = ctypes.POINTER(ctypes.c_uint64)

lib.coupled_flat_lagrangian.argtypes = [
    ctypes.c_uint32, ctypes.c_uint32, ctypes.c_int32,
    u32p, u32p, u8p, u8p, u8p, u32p,
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.c_int32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
    u32p, u32p,
    u8p, u32p, u32p, i32p,
    u8p, u32p, u32p, i32p,
    u64p, u32p, i32p, u8p, u32p, u32p,
]
lib.coupled_flat_lagrangian.restype = ctypes.c_uint64

lib.coupled_sparse_lagrangian.argtypes = [
    ctypes.c_uint32, ctypes.c_uint32, ctypes.c_int32,
    u8p, u8p,
    u32p, u32p, u32p, u32p, u32p,
    u32p, u32p, u32p, u32p, u32p,
    u8p, u32p,
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.c_int32, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_uint32,
    ctypes.c_uint64, ctypes.c_uint64,
    u32p, u32p,
    u8p, u32p, u32p, i32p,
    u8p, u32p, u32p, i32p,
    u64p, u32p, i32p, u8p, u32p, u32p,
]
lib.coupled_sparse_lagrangian.restype = ctypes.c_uint64


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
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


def get_divisors(pp: dict[int, int]) -> list[int]:
    divs = [1]
    for p, e in pp.items():
        cur = []
        pe = 1
        for _ in range(e):
            pe *= p
            for d in divs:
                cur.append(d * pe)
        divs.extend(cur)
    divs.sort()
    return divs


def pmax(n: int) -> int:
    m = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            m = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        m = n
    return m


def run_coupled_flat(
    pp: dict[int, int],
    even_only_E: bool = True,
    mwu_mode: int = 1,
    lam_O_init: int = 1024,
    lam_E_init: int = 2048,
    mwu_step_bps: int = 400,
    max_sweeps: int = 200,
    n_workers: int = 16,
    base_wt_O: np.ndarray | None = None,
    base_wt_E: np.ndarray | None = None,
):
    M_O = 1
    for p, e in pp.items():
        M_O *= p ** e
    assert M_O % 2 == 0
    M_E = M_O // 2

    qs = [q for q in get_divisors(pp) if q >= 3 and is_prime(2 * q + 1)]
    nq = len(qs)
    q_O = np.array(qs, dtype=np.uint32)
    q_E = np.array([q // 2 if q % 2 == 0 else q for q in qs], dtype=np.uint32)
    allow_O = np.ones(nq, dtype=np.uint8)
    allow_E = np.array([1 if (not even_only_E or q % 2 == 0) else 0 for q in qs], dtype=np.uint8)
    max_q = int(q_O[-1])

    if base_wt_O is None:
        base_wt_O = np.ones(M_O, dtype=np.uint32)
    if base_wt_E is None:
        base_wt_E = np.ones(M_E, dtype=np.uint32)

    S_all = sum(1.0 / q for q in qs)
    S_odd = sum(1.0 / q for q in qs if q % 2 == 1)
    S_even = sum(1.0 / q for q in qs if q % 2 == 0)

    def worker(idx):
        owner_io = np.zeros(nq, dtype=np.uint8)
        res_io = np.zeros(nq, dtype=np.uint32)
        cov_O = np.zeros(M_O, dtype=np.uint8)
        wt_O = np.zeros(M_O, dtype=np.uint32)
        unc_list_O = np.zeros(M_O, dtype=np.uint32)
        unc_pos_O = np.zeros(M_O, dtype=np.int32)
        cov_E = np.zeros(M_E, dtype=np.uint8)
        wt_E = np.zeros(M_E, dtype=np.uint32)
        unc_list_E = np.zeros(M_E, dtype=np.uint32)
        unc_pos_E = np.zeros(M_E, dtype=np.int32)
        scores = np.zeros(max_q + 1, dtype=np.uint64)
        touched = np.zeros(max_q + 1, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        best_owner = np.zeros(nq, dtype=np.uint8)
        best_res = np.zeros(nq, dtype=np.uint32)
        out_best = np.zeros(4, dtype=np.uint32)

        # Diversify initial dual ratio slightly across workers when MWU is active
        lo = lam_O_init
        le = lam_E_init
        if mwu_mode == 1 and n_workers > 1:
            factor = 0.6 + 0.8 * (idx / max(1, n_workers - 1))
            tot = lo + le
            le = int(max(64, min(tot - 64, tot * factor / (1.0 + factor))))
            lo = tot - le

        metric = lib.coupled_flat_lagrangian(
            M_O, M_E, nq,
            q_O.ctypes.data_as(u32p), q_E.ctypes.data_as(u32p),
            allow_O.ctypes.data_as(u8p), allow_E.ctypes.data_as(u8p),
            owner_io.ctypes.data_as(u8p), res_io.ctypes.data_as(u32p),
            0, max_sweeps, 777001 + idx * 997,
            30 if idx % 2 == 0 else 45,
            0 if idx % 3 == 0 else 2,
            mwu_mode, lo, le, mwu_step_bps,
            base_wt_O.ctypes.data_as(u32p), base_wt_E.ctypes.data_as(u32p),
            cov_O.ctypes.data_as(u8p), wt_O.ctypes.data_as(u32p),
            unc_list_O.ctypes.data_as(u32p), unc_pos_O.ctypes.data_as(i32p),
            cov_E.ctypes.data_as(u8p), wt_E.ctypes.data_as(u32p),
            unc_list_E.ctypes.data_as(u32p), unc_pos_E.ctypes.data_as(i32p),
            scores.ctypes.data_as(u64p), touched.ctypes.data_as(u32p),
            order.ctypes.data_as(i32p), best_owner.ctypes.data_as(u8p),
            best_res.ctypes.data_as(u32p), out_best.ctypes.data_as(u32p),
        )
        uO, uE, fLO, fLE = [int(x) for x in out_best]
        dO = uO / M_O
        dE = uE / M_E
        return (max(dO, dE), dO + dE, uO, uE, fLO, fLE, owner_io, res_io)

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    dt = time.time() - t0
    results.sort(key=lambda x: (x[0], x[1]))
    max_d, sum_d, uO, uE, fLO, fLE, owner, res = results[0]

    # Exact verification of uncovered sets
    covO = np.zeros(M_O, dtype=np.uint8)
    covE = np.zeros(M_E, dtype=np.uint8)
    congs_O, congs_E = [], []
    for i, q in enumerate(qs):
        if owner[i] == 0:
            r = int(res[i])
            covO[r::q] = 1
            congs_O.append((q, r))
        else:
            mE = int(q_E[i])
            r = int(res[i])
            covE[r::mE] = 1
            congs_E.append((q, mE, r))

    U_O = np.nonzero(covO == 0)[0]
    U_E = np.nonzero(covE == 0)[0]
    assert len(U_O) == uO and len(U_E) == uE, f"Mismatch {len(U_O)}!={uO} or {len(U_E)}!={uE}"

    sO = sum(1.0 / q for q, _ in congs_O)
    sE = sum(1.0 / mE for _, mE, _ in congs_E)
    print(f"[Coupled Flat M_O={M_O:,}, M_E={M_E:,} | nq={nq}, even_only_E={even_only_E}, mwu={mwu_mode}] {dt:.2f}s")
    print(f"  Pool: S_all={S_all:.4f} (S_odd={S_odd:.4f}, S_even={S_even:.4f}, S*={2*S_all/3:.4f})")
    print(f"  BEST: unc_O={uO:,}/{M_O:,} (dO={uO/M_O:.5f}) | unc_E={uE:,}/{M_E:,} (dE={uE/M_E:.5f}) | max_d={max_d:.5f}")
    print(f"  Budget: O uses {len(congs_O)} mods (S_O={sO:.4f}), E uses {len(congs_E)} mods (S_E={sE:.4f}), 2*S_O+S_E={2*sO+sE:.4f} | final lam=({fLO},{fLE})")

    # Inspect emergent ownership of small moduli q <= 120 and by P^+(q)!
    small_O = [q for q, _ in congs_O if q <= 120 and q % 2 == 0]
    small_E = [q for q, _, _ in congs_E if q <= 120]
    print(f"  Emergent even q<=120 -> O: {small_O}")
    print(f"  Emergent ALL  q<=120 -> E: {small_E}")
    pm_O = Counter(pmax(q) for q, _ in congs_O if q % 2 == 0)
    pm_E = Counter(pmax(q) for q, _, _ in congs_E if q % 2 == 0)
    all_pms = sorted(set(pm_O.keys()) | set(pm_E.keys()))
    pm_str = ", ".join(f"{p}:{pm_O[p]}O/{pm_E[p]}E" for p in all_pms)
    print(f"  Even ownership by P^+(q): {pm_str}", flush=True)
    return U_O, U_E, congs_O, congs_E, (uO / M_O, uE / M_E)


def main():
    print("=" * 88, flush=True)
    print("EXPERIMENT 1: Coupled Flat Dynamic Lagrangian BLS at M_O = 831,600 (11-smooth)", flush=True)
    print("=" * 88, flush=True)
    pp11 = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    run_coupled_flat(pp11, even_only_E=True, mwu_mode=1, max_sweeps=300, n_workers=16)
    run_coupled_flat(pp11, even_only_E=False, mwu_mode=1, max_sweeps=300, n_workers=16)

    print("\n" + "=" * 88, flush=True)
    print("EXPERIMENT 2: Exact Lagrangian Shadow-Price Pareto Frontier at M_O = 831,600", flush=True)
    print("=" * 88, flush=True)
    for ratio in [0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 4.0]:
        lo = 1024
        le = int(round(1024 * ratio))
        print(f"\n--- Fixed Dual Ratio lam_E/lam_O = {ratio:.2f} ---", flush=True)
        run_coupled_flat(pp11, even_only_E=True, mwu_mode=0, lam_O_init=lo, lam_E_init=le, max_sweeps=200, n_workers=8)

    print("\n" + "=" * 88, flush=True)
    print("EXPERIMENT 3: Coupled Flat Dynamic Lagrangian BLS at M_O = 10,810,800 (13-smooth)", flush=True)
    print("=" * 88, flush=True)
    pp13 = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1, 13: 1}
    run_coupled_flat(pp13, even_only_E=True, mwu_mode=1, max_sweeps=50, n_workers=4)


if __name__ == "__main__":
    main()
