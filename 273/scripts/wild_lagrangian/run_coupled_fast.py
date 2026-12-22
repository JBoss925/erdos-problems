"""Fast Track 1 Benchmark + Coupled Sparse Lifting Pipeline (Wild Idea 2A).

1. Benchmarks Coupled Flat Dynamic Lagrangian BLS at M_O = 75,600 and M_O = 831,600
   comparing:
     (a) even_only_E=True (conservation-optimal 2*S_O + S_E = 2*S_all)
     (b) even_only_E=False (100% unconstrained O/E swap)
     (c) Pareto frontier sweep of fixed dual ratio lam_E / lam_O
     (d) Distortion-weighted coupled BLS (forcing residue-class collapse!)
2. Runs Coupled Sparse Lifting (coupled_sparse_lagrangian) from the best base state
   across fresh primes and prime powers, dynamically assigning EVERY new modulus to O or E!
"""
import ctypes
import math
import os
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from run_coupled_lagrangian import (
    lib, u8p, u32p, i32p, u64p, is_prime, get_divisors, pmax, run_coupled_flat
)


def make_distortion_weights_pair(M_O: int, M_E: int, mode: str):
    idxO = np.arange(M_O, dtype=np.uint32)
    idxE = np.arange(M_E, dtype=np.uint32)
    bwO = np.ones(M_O, dtype=np.uint32)
    bwE = np.ones(M_E, dtype=np.uint32)
    if mode == "funnel_mod6":
        # Push to wipe out 4 of 6 classes mod 6 (concentrate survivors into {1, 5} mod 6 -> 3x boost!)
        bwO[(idxO % 6) == 0] = 30
        bwO[(idxO % 6) == 2] = 20
        bwO[(idxO % 6) == 3] = 30
        bwO[(idxO % 6) == 4] = 20
        bwE[(idxE % 6) == 0] = 30
        bwE[(idxE % 6) == 2] = 20
        bwE[(idxE % 6) == 3] = 30
        bwE[(idxE % 6) == 4] = 20
    elif mode == "funnel_mod30":
        # Push to concentrate survivors into coprime-to-30 residues (8/30 = 3.75x boost!)
        bwO[(idxO % 2) == 0] *= 4
        bwO[(idxO % 3) == 0] *= 5
        bwO[(idxO % 5) == 0] *= 3
        bwE[(idxE % 2) == 0] *= 4
        bwE[(idxE % 3) == 0] *= 5
        bwE[(idxE % 5) == 0] *= 3
    elif mode == "kill_one_parity":
        # Push to kill 0 mod 2 completely -> 2x boost for all even moduli!
        bwO[(idxO % 2) == 0] = 25
        bwE[(idxE % 2) == 0] = 25
    return bwO, bwE


def build_csr_side(U: np.ndarray, qs_eff: list[int], allow: list[int]):
    """Build CSR buckets for explicit uncovered set U (int64) and candidate moduli qs_eff."""
    N = len(U)
    nq = len(qs_eff)
    mod_base = np.zeros(nq, dtype=np.uint32)
    nbuckets = np.zeros(nq, dtype=np.uint32)
    ebucket = np.full((nq, N), 0xFFFFFFFF, dtype=np.uint32)
    boff_list = []
    belems_list = []
    cur_elem_off = 0
    cur_boff = 0

    for i in range(nq):
        mod_base[i] = cur_boff
        if not allow[i] or N == 0:
            boff_list.append(cur_elem_off)
            cur_boff += 1
            continue
        q = qs_eff[i]
        rems = U % q
        # Map unique residues to 0..nb-1
        uniq, inv = np.unique(rems, return_inverse=True)
        nb = len(uniq)
        nbuckets[i] = nb
        ebucket[i] = inv.astype(np.uint32)
        order = np.argsort(inv, kind="mergesort")
        counts = np.bincount(inv, minlength=nb)
        # Store offsets for this modulus (nb + 1 entries)
        offs = np.empty(nb + 1, dtype=np.uint32)
        offs[0] = cur_elem_off
        np.cumsum(counts, out=offs[1:])
        offs[1:] += cur_elem_off
        boff_list.extend(offs.tolist())
        belems_list.append(order.astype(np.uint32))
        cur_elem_off += N
        cur_boff += nb + 1

    boff = np.array(boff_list, dtype=np.uint32)
    belems = np.concatenate(belems_list) if belems_list else np.zeros(1, dtype=np.uint32)
    return mod_base, nbuckets, boff, belems, ebucket.reshape(-1)


def run_coupled_sparse_stage(
    U_O: list[int], M_O: int,
    U_E: list[int], M_E: int,
    p_lift: int,
    new_qs: list[int],
    even_only_E: bool = True,
    max_sweeps: int = 80,
    n_workers: int = 12,
):
    """Lift BOTH U_O and U_E by p_lift and run Coupled Sparse Dynamic Lagrangian BLS!"""
    t0 = time.time()
    # Lift U_O by p_lift: u + j * M_O
    UO_arr = np.array([u + j * M_O for u in U_O for j in range(p_lift)], dtype=np.int64)
    UE_arr = np.array([v + j * M_E for v in U_E for j in range(p_lift)], dtype=np.int64)
    new_MO = M_O * p_lift
    new_ME = M_E * p_lift
    N_O = len(UO_arr)
    N_E = len(UE_arr)
    nq = len(new_qs)

    q_O_list = new_qs
    q_E_list = [q // 2 if q % 2 == 0 else q for q in new_qs]
    allow_O = [1] * nq
    allow_E = [1 if (not even_only_E or q % 2 == 0) else 0 for q in new_qs]

    mbO, nbO, boffO, belO, ebO = build_csr_side(UO_arr, q_O_list, allow_O)
    mbE, nbE, boffE, belE, ebE = build_csr_side(UE_arr, q_E_list, allow_E)
    max_nb = int(max(int(nbO.max()) if nq else 1, int(nbE.max()) if nq else 1, 1))

    # Scale for comparing density unc_O/new_MO vs unc_E/new_ME:
    # Since new_MO = 2 * new_ME, scale_O = 1, scale_E = 2!
    g_m = math.gcd(new_MO, new_ME)
    scale_O = new_ME // g_m
    scale_E = new_MO // g_m

    aO = np.array(allow_O, dtype=np.uint8)
    aE = np.array(allow_E, dtype=np.uint8)
    bwO = np.ones(max(1, N_O), dtype=np.uint32)
    bwE = np.ones(max(1, N_E), dtype=np.uint32)

    def worker(idx):
        owner_io = np.zeros(nq, dtype=np.uint8)
        bucket_io = np.full(nq, 0xFFFFFFFF, dtype=np.uint32)
        cov_O = np.zeros(max(1, N_O), dtype=np.uint8)
        wt_O = np.zeros(max(1, N_O), dtype=np.uint32)
        ul_O = np.zeros(max(1, N_O), dtype=np.uint32)
        up_O = np.zeros(max(1, N_O), dtype=np.int32)
        cov_E = np.zeros(max(1, N_E), dtype=np.uint8)
        wt_E = np.zeros(max(1, N_E), dtype=np.uint32)
        ul_E = np.zeros(max(1, N_E), dtype=np.uint32)
        up_E = np.zeros(max(1, N_E), dtype=np.int32)
        scores = np.zeros(max_nb + 1, dtype=np.uint64)
        touched = np.zeros(max_nb + 1, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        b_own = np.zeros(nq, dtype=np.uint8)
        b_bkt = np.zeros(nq, dtype=np.uint32)
        out_best = np.zeros(4, dtype=np.uint32)

        lo = 1024
        le = int(1024 * (1.2 + 1.6 * idx / max(1, n_workers - 1)))
        lib.coupled_sparse_lagrangian(
            N_O, N_E, nq,
            aO.ctypes.data_as(u8p), aE.ctypes.data_as(u8p),
            mbO.ctypes.data_as(u32p), nbO.ctypes.data_as(u32p), boffO.ctypes.data_as(u32p),
            belO.ctypes.data_as(u32p), ebO.ctypes.data_as(u32p),
            mbE.ctypes.data_as(u32p), nbE.ctypes.data_as(u32p), boffE.ctypes.data_as(u32p),
            belE.ctypes.data_as(u32p), ebE.ctypes.data_as(u32p),
            owner_io.ctypes.data_as(u8p), bucket_io.ctypes.data_as(u32p),
            0, max_sweeps, 991001 + idx * 1013, 25, 0 if idx % 3 == 0 else 2,
            1, lo, le, 400, scale_O, scale_E,
            bwO.ctypes.data_as(u32p), bwE.ctypes.data_as(u32p),
            cov_O.ctypes.data_as(u8p), wt_O.ctypes.data_as(u32p), ul_O.ctypes.data_as(u32p), up_O.ctypes.data_as(i32p),
            cov_E.ctypes.data_as(u8p), wt_E.ctypes.data_as(u32p), ul_E.ctypes.data_as(u32p), up_E.ctypes.data_as(i32p),
            scores.ctypes.data_as(u64p), touched.ctypes.data_as(u32p),
            order.ctypes.data_as(i32p), b_own.ctypes.data_as(u8p), b_bkt.ctypes.data_as(u32p),
            out_best.ctypes.data_as(u32p),
        )
        uO, uE, fLO, fLE = [int(x) for x in out_best]
        dO = uO / new_MO
        dE = uE / new_ME
        return (max(dO, dE), dO + dE, uO, uE, fLO, fLE, owner_io, bucket_io)

    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        res = list(ex.map(worker, range(n_workers)))
    res.sort(key=lambda x: (x[0], x[1]))
    max_d, _, uO, uE, fLO, fLE, owner, bkt = res[0]

    # Reconstruct surviving uncovered sets!
    covO = np.zeros(N_O, dtype=np.uint8)
    covE = np.zeros(N_E, dtype=np.uint8)
    nO_used, nE_used = 0, 0
    for i in range(nq):
        b = int(bkt[i])
        if b == 0xFFFFFFFF:
            continue
        if owner[i] == 0:
            s = int(boffO[mbO[i] + b])
            e = int(boffO[mbO[i] + b + 1])
            covO[belO[s:e]] = 1
            nO_used += 1
        else:
            s = int(boffE[mbE[i] + b])
            e = int(boffE[mbE[i] + b + 1])
            covE[belE[s:e]] = 1
            nE_used += 1

    new_UO = UO_arr[covO == 0].tolist()
    new_UE = UE_arr[covE == 0].tolist()
    assert len(new_UO) == uO and len(new_UE) == uE
    print(
        f"  [Coupled Sparse *{p_lift:2d} -> M_O={new_MO:,}, nq={nq}] {time.time()-t0:.2f}s | "
        f"O: {N_O:,}->{uO:,} (dO={uO/new_MO:.5f}, +{nO_used}m) | "
        f"E: {N_E:,}->{uE:,} (dE={uE/new_ME:.5f}, +{nE_used}m) | lam=({fLO},{fLE})",
        flush=True,
    )
    return new_UO, new_MO, new_UE, new_ME


def main():
    print("=" * 88, flush=True)
    print("A. COUPLED FLAT DYNAMIC LAGRANGIAN AT M_O = 75,600 (7-smooth: 2^4 * 3^3 * 5^2 * 7)", flush=True)
    print("=" * 88, flush=True)
    pp7 = {2: 4, 3: 3, 5: 2, 7: 1}
    run_coupled_flat(pp7, even_only_E=True, mwu_mode=1, max_sweeps=250, n_workers=12)
    run_coupled_flat(pp7, even_only_E=False, mwu_mode=1, max_sweeps=250, n_workers=12)

    print("\n--- Pareto Frontier Sweep at M_O = 75,600 (even_only_E=True) ---", flush=True)
    for ratio in [0.8, 1.2, 1.6, 2.0, 2.4, 3.0]:
        run_coupled_flat(pp7, even_only_E=True, mwu_mode=0, lam_O_init=1024, lam_E_init=int(1024 * ratio),
                         max_sweeps=200, n_workers=8)

    print("\n" + "=" * 88, flush=True)
    print("B. COUPLED FLAT DYNAMIC LAGRANGIAN AT M_O = 831,600 (11-smooth: 2^4 * 3^3 * 5^2 * 7 * 11)", flush=True)
    print("=" * 88, flush=True)
    pp11 = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    UO, UE, cO, cE, (dO, dE) = run_coupled_flat(pp11, even_only_E=True, mwu_mode=1, max_sweeps=60, n_workers=8)
    run_coupled_flat(pp11, even_only_E=False, mwu_mode=1, max_sweeps=60, n_workers=8)

    print("\n--- Distortion-Weighted Coupled BLS at M_O = 75,600 (funnel_mod6) ---", flush=True)
    bwO, bwE = make_distortion_weights_pair(75600, 37800, "funnel_mod6")
    UO_d, UE_d, _, _, _ = run_coupled_flat(pp7, even_only_E=True, mwu_mode=1, max_sweeps=200, n_workers=8,
                                           base_wt_O=bwO, base_wt_E=bwE)
    print("  Distorted U_O mod 6:", dict(sorted(Counter((UO_d % 6).tolist()).items())), flush=True)
    print("  Distorted U_E mod 6:", dict(sorted(Counter((UE_d % 6).tolist()).items())), flush=True)

    print("\n" + "=" * 88, flush=True)
    print("C. END-TO-END COUPLED SPARSE LIFTING FROM M_O = 75,600 (*11 -> *2 -> *13 -> *3 -> *7 -> *17)", flush=True)
    print("=" * 88, flush=True)
    # Start from uniform M_O=75,600 best state and lift dynamically!
    UO_base, UE_base, _, _, _ = run_coupled_flat(pp7, even_only_E=True, mwu_mode=1, max_sweeps=200, n_workers=8)
    cur_pp = dict(pp7)
    cur_UO = UO_base.tolist()
    cur_UE = UE_base.tolist()
    cur_MO, cur_ME = 75600, 37800
    used = set(q for q in get_divisors(cur_pp) if q >= 3 and is_prime(2 * q + 1))

    for p in [11, 2, 13, 3, 2, 7, 17]:
        if len(cur_UO) * p > 600_000 or len(cur_UE) * p > 600_000:
            print(f"  Stopping before *{p}: lifted size ({len(cur_UO)*p:,}, {len(cur_UE)*p:,})", flush=True)
            break
        cur_pp[p] = cur_pp.get(p, 0) + 1
        pe = p ** cur_pp[p]
        new_qs = [q for q in get_divisors(cur_pp) if q % pe == 0 and q >= 3 and q not in used and is_prime(2 * q + 1)]
        cur_UO, cur_MO, cur_UE, cur_ME = run_coupled_sparse_stage(
            cur_UO, cur_MO, cur_UE, cur_ME, p, new_qs, even_only_E=True, max_sweeps=60, n_workers=8
        )
        used.update(new_qs)
        if not cur_UO and not cur_UE:
            print("*** FULL JOINT ERDŐS #273 SOLVED BY COUPLED LAGRANGIAN!! ***", flush=True)
            break


if __name__ == "__main__":
    main()
