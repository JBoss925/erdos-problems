"""Head-to-head Coupled Dynamic Lagrangian Benchmark comparing 5 Strategies:
  1. Dynamic Lagrangian MWU (`even_only_E=True`, 100% conservation-optimal)
  2. Dynamic Lagrangian MWU (`all_free`, unconstrained O/E swap)
  3. Cunningham Doubling-Chain Mirror Coupling (`q -> O, 2q -> E` locked, unmatched free via MWU!)
  4. Mod-3 Chebotarev Static Split (`p == 1 mod 3` even -> E, `p == 2 mod 3` + all odd -> O)
  5. Classical P^+(q) Zero-Cross-Term Static Split (`{2,3,7,13} -> E`, `{5,11} -> O`)

Evaluates at M_O = 75,600 (7-smooth), M_O = 831,600 (11-smooth), and M_O = 982,800 (2^4*3^3*5^2*7*13)!
Exports exact quantitative table to 273/data/wild_lagrangian/coupled_lagrangian_benchmarks.json.
"""
import ctypes
import json
import os
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from run_coupled_lagrangian import (
    lib, u8p, u32p, i32p, u64p, is_prime, get_divisors, pmax
)

DATA_DIR = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\wild_lagrangian"


def eval_strategy(pp: dict[int, int], strategy_name: str, allow_fn, max_sweeps: int = 120, n_workers: int = 12):
    M_O = 1
    for p, e in pp.items():
        M_O *= p ** e
    M_E = M_O // 2
    qs = [q for q in get_divisors(pp) if q >= 3 and is_prime(2 * q + 1)]
    q_set = set(qs)
    nq = len(qs)
    q_O = np.array(qs, dtype=np.uint32)
    q_E = np.array([q // 2 if q % 2 == 0 else q for q in qs], dtype=np.uint32)

    allow_O = np.zeros(nq, dtype=np.uint8)
    allow_E = np.zeros(nq, dtype=np.uint8)
    for i, q in enumerate(qs):
        aO, aE = allow_fn(q, q_set)
        allow_O[i] = aO
        allow_E[i] = aE

    max_q = int(q_O[-1])
    bwO = np.ones(M_O, dtype=np.uint32)
    bwE = np.ones(M_E, dtype=np.uint32)

    def worker(idx):
        owner_io = np.zeros(nq, dtype=np.uint8)
        res_io = np.zeros(nq, dtype=np.uint32)
        cov_O = np.zeros(M_O, dtype=np.uint8)
        wt_O = np.zeros(M_O, dtype=np.uint32)
        ul_O = np.zeros(M_O, dtype=np.uint32)
        up_O = np.zeros(M_O, dtype=np.int32)
        cov_E = np.zeros(M_E, dtype=np.uint8)
        wt_E = np.zeros(M_E, dtype=np.uint32)
        ul_E = np.zeros(M_E, dtype=np.uint32)
        up_E = np.zeros(M_E, dtype=np.int32)
        sc = np.zeros(max_q + 1, dtype=np.uint64)
        tc = np.zeros(max_q + 1, dtype=np.uint32)
        ord_ = np.zeros(nq, dtype=np.int32)
        b_own = np.zeros(nq, dtype=np.uint8)
        b_res = np.zeros(nq, dtype=np.uint32)
        out_b = np.zeros(4, dtype=np.uint32)

        lo = 1024
        le = int(1024 * (1.2 + 1.6 * idx / max(1, n_workers - 1)))
        lib.coupled_flat_lagrangian(
            M_O, M_E, nq,
            q_O.ctypes.data_as(u32p), q_E.ctypes.data_as(u32p),
            allow_O.ctypes.data_as(u8p), allow_E.ctypes.data_as(u8p),
            owner_io.ctypes.data_as(u8p), res_io.ctypes.data_as(u32p),
            0, max_sweeps, 333001 + idx * 719, 30, 0 if idx % 3 == 0 else 2,
            1, lo, le, 400,
            bwO.ctypes.data_as(u32p), bwE.ctypes.data_as(u32p),
            cov_O.ctypes.data_as(u8p), wt_O.ctypes.data_as(u32p), ul_O.ctypes.data_as(u32p), up_O.ctypes.data_as(i32p),
            cov_E.ctypes.data_as(u8p), wt_E.ctypes.data_as(u32p), ul_E.ctypes.data_as(u32p), up_E.ctypes.data_as(i32p),
            sc.ctypes.data_as(u64p), tc.ctypes.data_as(u32p), ord_.ctypes.data_as(i32p),
            b_own.ctypes.data_as(u8p), b_res.ctypes.data_as(u32p), out_b.ctypes.data_as(u32p),
        )
        uO, uE, fLO, fLE = [int(x) for x in out_b]
        dO, dE = uO / M_O, uE / M_E
        return (max(dO, dE), dO + dE, uO, uE, fLO, fLE, owner_io, res_io)

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        res = list(ex.map(worker, range(n_workers)))
    dt = time.time() - t0
    res.sort(key=lambda x: (x[0], x[1]))
    max_d, _, uO, uE, fLO, fLE, owner, r_arr = res[0]

    sO = sum(1.0 / qs[i] for i in range(nq) if owner[i] == 0)
    sE = sum(1.0 / int(q_E[i]) for i in range(nq) if owner[i] == 1)
    nO = int(np.sum(owner == 0))
    nE = int(np.sum(owner == 1))
    dO, dE = uO / M_O, uE / M_E
    effO = (1.0 - dO) / sO if sO > 0 else 0
    effE = (1.0 - dE) / sE if sE > 0 else 0

    print(
        f"  {strategy_name:34s} | dO={dO:.5f} dE={dE:.5f} max={max_d:.5f} | "
        f"S_O={sO:.4f}(eff={effO:.3f},{nO:2d}m) S_E={sE:.4f}(eff={effE:.3f},{nE:2d}m) | {dt:.1f}s",
        flush=True,
    )
    return {
        "strategy": strategy_name, "M_O": M_O, "M_E": M_E, "nq": nq,
        "uO": uO, "uE": uE, "dO": dO, "dE": dE, "max_d": max_d,
        "S_O": sO, "S_E": sE, "eff_O": effO, "eff_E": effE, "nO": nO, "nE": nE,
        "time_s": dt,
    }


def main():
    strategies = [
        ("1. Dynamic Lagrangian (even_only_E)", lambda q, qs: (1, 1 if q % 2 == 0 else 0)),
        ("2. Dynamic Lagrangian (all_free)", lambda q, qs: (1, 1)),
        ("3. Cunningham Mirror + MWU", lambda q, qs: (
            (1, 0) if (q % 2 == 1 and (2 * q) in qs) else
            (0, 1) if (q % 2 == 0 and (q // 2) in qs and (q // 2) % 2 == 1) else
            (1, 1 if q % 2 == 0 else 0)
        )),
        ("4. Mod-3 Chebotarev Static", lambda q, qs: (
            (0, 1) if (q % 2 == 0 and (pmax(q) <= 3 or pmax(q) % 3 == 1)) else (1, 0)
        )),
        ("5. P^+(q) Zero-Cross Static", lambda q, qs: (
            (0, 1) if (q % 2 == 0 and pmax(q) in {2, 3, 7, 13, 19, 29}) else (1, 0)
        )),
    ]

    all_rows = []
    for label, pp, sw in [
        ("M_O = 75,600 (7-smooth)", {2: 4, 3: 3, 5: 2, 7: 1}, 200),
        ("M_O = 831,600 (11-smooth)", {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}, 50),
        ("M_O = 982,800 (2^4*3^3*5^2*7*13)", {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}, 50),
    ]:
        print(f"\n================ {label} ================", flush=True)
        for sname, sfn in strategies:
            row = eval_strategy(pp, sname, sfn, max_sweeps=sw, n_workers=12)
            row["label"] = label
            all_rows.append(row)

    os.makedirs(DATA_DIR, exist_ok=True)
    out = os.path.join(DATA_DIR, "coupled_lagrangian_benchmarks.json")
    with open(out, "w") as f:
        json.dump(all_rows, f, indent=2)
    print(f"\nSaved {out}", flush=True)


if __name__ == "__main__":
    main()
