"""Track 2/3 Experiment: Minimum-Shadow-Cost System E Solver + Exact Complement System O Audit!

Idea:
By the exact conservation law S_O + 0.5 * S_E <= S_all(P), EVERY bit of reciprocal sum
we save on System E (using even-only moduli q = 2k, 4k+1 prime) pays back 100% directly
to System O (which keeps 100% of ALL odd moduli + ALL unused even moduli!).

Let's solve System E (even-only, k in K_E) to EXACT ZERO UNCOVERED under multiple
shadow-cost budgets (e.g., penalizing/withholding small primes O needs, and pruning with
exact greedy/hypergraph redundancy elimination + symbolic box-tree cover-tree pruning!),
then measure the EXACT remaining (S_O, eta_O) on Q \\ Q_E and IMMEDIATELY TRY CLOSING
SYSTEM O ON THE EXACT COMPLEMENT!!
"""
import ctypes
import math
import os
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

# Reuse existing fast C engines (read-only!) from 273/scripts/search
SEARCH_DIR = r"C:\Users\jagge\.t3\projects\erdos-558\273\scripts\search"
THEORY_DIR = r"C:\Users\jagge\.t3\projects\erdos-558\273\scripts\theory"
sys.path.insert(0, SEARCH_DIR)
sys.path.insert(0, THEORY_DIR)

from hierarchical_bls import is_prime, get_divisors
from test_KE_and_order import solve_sparse_custom
from solve_complete_273 import build_adaptive_cover_tree
from conservation_law_pools import bbmst_fast

cov_lib = ctypes.CDLL(os.path.join(SEARCH_DIR, "cover_engine.dll"))
cov_lib.bls_cover_solve.argtypes = [
    ctypes.c_uint32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32),
]
cov_lib.bls_cover_solve.restype = ctypes.c_uint32


def solve_flat_single(M: int, qs_py: list[int], n_workers: int = 12, max_sweeps: int = 120):
    qs = np.array(qs_py, dtype=np.uint32)
    nq = len(qs)
    max_q = int(qs[-1])

    def worker(idx):
        as_io = np.zeros(nq, dtype=np.uint32)
        cov = np.zeros(M, dtype=np.uint8)
        wt = np.zeros(M, dtype=np.uint32)
        ul = np.zeros(M, dtype=np.uint32)
        up = np.zeros(M, dtype=np.int32)
        sc = np.zeros(max_q + 1, dtype=np.uint64)
        tc = np.zeros(max_q + 1, dtype=np.uint32)
        ord_ = np.zeros(nq, dtype=np.int32)
        bas = np.zeros(nq, dtype=np.uint32)
        u = cov_lib.bls_cover_solve(
            M, nq,
            qs.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            as_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 42000 + idx * 131, 35, 0 if idx % 3 == 0 else 2,
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            ul.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            up.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            sc.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            tc.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            ord_.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            bas.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        return int(u), as_io

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        res = list(ex.map(worker, range(n_workers)))
    res.sort(key=lambda x: x[0])
    unc, best_as = res[0]
    cov = np.zeros(M, dtype=np.uint8)
    congs = []
    for q, a in zip(qs_py, best_as.tolist()):
        cov[a::q] = 1
        congs.append((q, a))
    U = np.nonzero(cov == 0)[0].tolist()
    assert len(U) == unc
    print(f"  [Flat M={M:,}, nq={nq}, S={sum(1/q for q in qs_py):.4f}] {time.time()-t0:.2f}s | unc={unc:,} ({unc/M:.5f})", flush=True)
    return U, congs


def prune_congs_smallest_first(congs: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """Aggressively prune redundant congruences, testing SMALLEST moduli FIRST
    (so we free up the highest-reciprocal-sum moduli for System O!!)."""
    # Build adaptive cover tree — Wait: we can also test removing each small modulus k
    # and checking if build_adaptive_cover_tree still covers 100%!
    # First get baseline pruned set from build_adaptive_cover_tree (which drops unused leaves)
    tree, pruned, nc, lc = build_adaptive_cover_tree(congs)
    # Now try deleting small moduli one by one (smallest k first!) using exact symbolic check!
    cur = sorted(pruned, key=lambda x: x[0])
    kept = list(cur)
    for item in cur[:60]:  # try dropping the 60 smallest (most expensive!) moduli!
        trial = [c for c in kept if c != item]
        try:
            t2, p2, _, _ = build_adaptive_cover_tree(trial)
            if t2 is not None:
                kept = p2
                print(f"    [PRUNE] Dropped k={item[0]} (raw q={2*item[0]}, freed 1/q={1/(2*item[0]):.4f})! S_E now {sum(1/k for k,_ in kept):.4f}", flush=True)
        except Exception:
            pass
    return kept


def audit_complement_O(used_k_E: set[int], label: str):
    """Exact audit of System O on Q \\ ({2} U {2k : k in used_k_E}) across B-smooth pools!"""
    used_q_E = {2} | {2 * k for k in used_k_E}
    sE = sum(1.0 / k for k in used_k_E)
    print(f"\n  --- Complement System O Audit [{label}] (E used {len(used_k_E)} mods, S_E={sE:.4f}, raw O-cost={0.5*sE:.4f}) ---", flush=True)
    small_used_q = sorted([2 * k for k in used_k_E if 2 * k <= 100])
    print(f"    E consumed small raw q<=100: {small_used_q}", flush=True)
    all_ps = [n for n in range(2, 54) if is_prime(n)]
    for B in [17, 23, 31]:
        ps = [p for p in all_ps if p <= B]
        sm = [1]
        for p in ps:
            ns = []
            for x in sm:
                v = x * p
                while v <= 100_000:
                    ns.append(v)
                    v *= p
            sm.extend(ns)
        QO = sorted([q for q in sm if q >= 3 and q not in used_q_E and is_prime(2 * q + 1)])
        sO = sum(1.0 / q for q in QO)
        eO = bbmst_fast(QO)
        print(f"    O complement ({B:2d}-smooth, q<=100k): |QO|={len(QO):4d}, S_O={sO:.4f}, eta_O={eO:.4f}", flush=True)


def try_system_E_variant(label: str, forbid_k: set[int], base_pp: dict[int, int], lift_seq: list[int]):
    print(f"\n================ {label} (forbid_k={sorted(forbid_k)}) ================", flush=True)
    M = 1
    for p, e in base_pp.items():
        M *= p ** e
    qs = sorted([k for k in get_divisors(base_pp) if k >= 3 and k not in forbid_k and is_prime(4 * k + 1)])
    U, congs = solve_flat_single(M, qs, n_workers=12, max_sweeps=100)
    used = set(qs) | set(forbid_k)
    pp = dict(base_pp)

    for p in lift_seq:
        if not U:
            break
        if len(U) * p > 600_000:
            print(f"  Stopping before *{p}: lifted N={len(U)*p:,}", flush=True)
            break
        pp_try = dict(pp)
        pp_try[p] = pp_try.get(p, 0) + 1
        pe = p ** pp_try[p]
        new_qs = sorted([k for k in get_divisors(pp_try) if k % pe == 0 and k >= 3 and k not in used and is_prime(4 * k + 1)])
        U, M, pp, new_c = solve_sparse_custom(U, M, pp, p, new_qs, n_workers=12, max_sweeps=100)
        congs.extend(new_c)
        used |= {k for k, _ in new_c}

    if not U:
        tree, pruned, nc, lc = build_adaptive_cover_tree(congs)
        s_raw = sum(1.0 / k for k, _ in congs)
        s_pruned = sum(1.0 / k for k, _ in pruned)
        print(f"*** {label} SOLVED!! raw={len(congs)} (S={s_raw:.4f}) -> pruned={len(pruned)} (S={s_pruned:.4f}), tree={nc:,} ***", flush=True)
        pruned2 = prune_congs_smallest_first(pruned)
        audit_complement_O({k for k, _ in pruned2}, label)
        return pruned2
    else:
        print(f"  {label} stalled at unc={len(U):,} / {M:,} ({len(U)/M:.5f})", flush=True)
        return None


def main():
    # Variant 1: Unrestricted even-only System E (K_E), see how LOW S_E gets after pruning!
    base_pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    lift_seq = [13, 2, 3, 7, 17, 2, 5, 19, 23]
    try_system_E_variant("K_E unrestricted", set(), base_pp, lift_seq)

    # Variant 2: Spare System O's critical 5-multiples! Forbid k in {10, 15, 25, 30, 45, 60} (raw q in {20, 30, 50, 60, 90, 120})!
    try_system_E_variant("K_E sparing {10,15,25,45,60}", {10, 15, 25, 45, 60}, base_pp, lift_seq)

    # Variant 3: Spare k=4 (raw q=8) AND {10, 15} (raw q=20, 30) for System O!
    try_system_E_variant("K_E sparing {4,10,15}", {4, 10, 15}, base_pp, lift_seq)

    # Variant 4: Spare ALL 5-multiples? No, try sparing {4, 10, 15, 25, 45, 60, 75, 90, 100}!
    try_system_E_variant("K_E sparing {4} + small 5-mults", {4, 10, 15, 25, 45, 60, 75, 90, 100}, base_pp, lift_seq)


if __name__ == "__main__":
    main()
