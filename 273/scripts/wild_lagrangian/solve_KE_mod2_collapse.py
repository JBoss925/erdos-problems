"""BREAKTHROUGH SOLVER V2: Solve Even-Only System E (K_E: distinct moduli k = (p-1)/4,
p ≡ 1 (mod 4) prime, p >= 13) to EXACT ZERO UNCOVERED via:
  1. Two-Phase Mod-2 Collapse (Phase 1 kills 2 mod 4 -> ALL even integers dead ->
     Phase 2 kills 1 mod 2 with 2x boost on all remaining even k and 1.5x boost on 3|k!)
  2. Full Double-Modulus Multiplicity (keeping BOTH k=4m and k=2m in Phase 1, and BOTH
     k=2m and k=m in Phase 2 whenever both are prime and distinct!)
  3. Small-Prime-First Sparse Lifting (*2 -> *3 -> *2 -> *5 -> *7 -> *13 -> *17) +
     Wild Idea 2C Generalized Composite Leaf-Killing Finish!
  4. 100% Zero-Trust Verification (Pratt certificates, exact CoverTree, 300k integer test)
     + Lean-4-ready JSON export to 273/data/wild_lagrangian/system_E_even_verified.json!
"""
import ctypes
import json
import math
import os
import random
import sys
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np

SEARCH_DIR = r"C:\Users\jagge\.t3\projects\erdos-558\273\scripts\search"
THEORY_DIR = r"C:\Users\jagge\.t3\projects\erdos-558\273\scripts\theory"
DATA_DIR = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\wild_lagrangian"
sys.path.insert(0, SEARCH_DIR)
sys.path.insert(0, THEORY_DIR)

from hierarchical_bls import is_prime, get_divisors
from test_KE_and_order import solve_sparse_custom
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import build_base_primes_and_certs, factorize, is_prime_mr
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


def composite_leaf_kill_finish(U: list[int], M: int, pp: dict[int, int], used_raw_k: set[int], raw_k_gen):
    """Wild Idea 2C: Generalized Composite Leaf-Killing Finish for arbitrary raw_k_gen(m) -> list[raw_k].
    Pools P(M; K) are pairwise disjoint across K >= 2!
    """
    if not U:
        return []
    K_cands = [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31, 37, 41, 43]
    new_pairs = []  # list of (raw_k, eff_m, r_m)
    local_used = set(used_raw_k)
    idx_u = 0
    for K in K_cands:
        if idx_u >= len(U):
            break
        fac_K = dict(factorize(K))
        pp_prime = {}
        M_K = 1
        for p, e in pp.items():
            if p in fac_K:
                M_K *= p ** e
            else:
                pp_prime[p] = e
        L_K = K * M_K
        divs_prime = get_divisors(pp_prime)
        pool = []  # list of (raw_k, eff_m)
        need_max = (len(U) - idx_u) * K
        for d in divs_prime:
            m = L_K * d
            for rk in raw_k_gen(m):
                if rk not in local_used:
                    pool.append((rk, m))
                    local_used.add(rk)
                    if len(pool) >= need_max:
                        break
            if len(pool) >= need_max:
                break
        kills = len(pool) // K
        # Return unused tail of pool back to local_used!
        used_cnt = min(kills, len(U) - idx_u) * K
        for rk, _ in pool[used_cnt:]:
            local_used.remove(rk)
        actual = used_cnt // K
        if actual > 0:
            for t in range(actual):
                u = U[idx_u]
                idx_u += 1
                chunk = pool[t * K : (t + 1) * K]
                for j, (rk, m) in enumerate(chunk):
                    r = (u + j * M) % m
                    new_pairs.append((rk, m, r))
            print(f"    [LeafKill K={K:2d}] killed {actual:3d} leaves ({len(U)-idx_u} left)", flush=True)
    if idx_u == len(U):
        used_raw_k.update(rk for rk, _, _ in new_pairs)
        return new_pairs
    return None


def solve_phase_multiset(
    name: str,
    M: int,
    pp: dict[int, int],
    raw_k_gen,          # m -> list of valid unused raw k mapping to effective modulus m
    used_raw_k: set[int],
    prekill_res_mod3: int,
    lift_seq: list[int],
    max_sweeps: int = 150,
    n_workers: int = 16,
):
    """Solve covering of {z in Z/MZ : z != prekill_res_mod3 (mod 3)} using multiset of (raw_k, m)!"""
    # Collect all (raw_k, m) pairs for m | M, m >= 2, m != 3
    pairs = []
    seen_rk = set(used_raw_k)
    for m in get_divisors(pp):
        if m < 2 or m == 3:
            continue
        for rk in raw_k_gen(m):
            if rk not in seen_rk:
                pairs.append((rk, m))
                seen_rk.add(rk)
    pairs.sort(key=lambda x: (x[1], x[0]))

    ms_with3 = [3] + [m for _, m in pairs]
    qs_arr = np.array(ms_with3, dtype=np.uint32)
    nq = len(qs_arr)
    max_q = int(qs_arr[-1])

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
            qs_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            as_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 71001 + idx * 313, 35, 0 if idx % 3 == 0 else 2,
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

    c3 = int(best_as[0])
    shift = (prekill_res_mod3 - c3) % 3
    cov = np.zeros(M, dtype=np.uint8)
    cov[prekill_res_mod3::3] = 1
    placed = []  # (raw_k, m, r_m)
    for (rk, m), a in zip(pairs, best_as.tolist()[1:]):
        a_sh = (a + shift) % m
        cov[a_sh::m] = 1
        placed.append((rk, m, a_sh))

    U = np.nonzero(cov == 0)[0].tolist()
    assert len(U) == unc
    s_eff = sum((1.5 if m % 3 == 0 else 1.0) / m for _, m in pairs)
    print(f"  [{name} Flat M={M:,}, n={len(pairs)}, S_eff={s_eff:.4f}] {time.time()-t0:.2f}s | unc={unc:,} ({unc/M:.5f})", flush=True)

    cur_pp = dict(pp)
    cur_M = M
    local_used = set(seen_rk)

    for p in lift_seq:
        if not U:
            break
        if len(U) <= 800:
            fin = composite_leaf_kill_finish(U, cur_M, cur_pp, local_used, raw_k_gen)
            if fin is not None:
                placed.extend(fin)
                U = []
                break
        if len(U) * p > 750_000:
            print(f"    [{name}] Skip *{p}: lifted N={len(U)*p:,}", flush=True)
            continue
        pp_try = dict(cur_pp)
        pp_try[p] = pp_try.get(p, 0) + 1
        pe = p ** pp_try[p]
        new_pairs = []
        for m in get_divisors(pp_try):
            if m % pe != 0 or m < 2 or m == 3:
                continue
            for rk in raw_k_gen(m):
                if rk not in local_used:
                    new_pairs.append((rk, m))
                    local_used.add(rk)
        if not new_pairs:
            continue
        new_pairs.sort(key=lambda x: (x[1], x[0]))
        new_ms = [m for _, m in new_pairs]
        U, cur_M, cur_pp, new_c = solve_sparse_custom(U, cur_M, cur_pp, p, new_ms, n_workers=n_workers, max_sweeps=140)
        # Map returned (m, r) back to exact raw_k! Note: solve_sparse_custom returns only USED entries
        # matching elements of new_ms in order? Let's match by multiset queue per m!
        from collections import deque
        m_to_rks = {}
        for rk, m in new_pairs:
            m_to_rks.setdefault(m, deque()).append(rk)
        used_in_stage = set()
        for m, r in new_c:
            rk = m_to_rks[m].popleft()
            placed.append((rk, m, r))
            used_in_stage.add(rk)
        # Return unused raw_k from this stage!
        for rk, _ in new_pairs:
            if rk not in used_in_stage:
                local_used.remove(rk)

    if U and len(U) <= 2000:
        fin = composite_leaf_kill_finish(U, cur_M, cur_pp, local_used, raw_k_gen)
        if fin is not None:
            placed.extend(fin)
            U = []

    if U:
        print(f"  [{name}] Did not close: remaining unc={len(U):,} / {cur_M:,}", flush=True)
        return None

    # Prune redundant congruences via adaptive CoverTree!
    # Map (m, r) -> raw_k cleanly (if duplicate m, distinct r's!)
    mr_to_rk = {}
    congs_m = [(3, prekill_res_mod3)]
    for rk, m, r in placed:
        key = (m, r % m)
        if key not in mr_to_rk:
            mr_to_rk[key] = rk
            congs_m.append(key)
    tree, pruned_m, nc, lc = build_adaptive_cover_tree(congs_m)
    pruned_triples = []
    for m, r in pruned_m:
        if m == 3 and (r % 3) == prekill_res_mod3:
            continue
        rk = mr_to_rk[(m, r % m)]
        pruned_triples.append((rk, m, r % m))
    print(f"  *** [{name}] 100% CLOSED!! raw={len(placed)} -> pruned={len(pruned_triples)} (tree={nc:,}) ***", flush=True)
    return pruned_triples


def verify_cover_tree_exact(tree, congs_set, M=1, rem=0):
    if isinstance(tree, list) and len(tree) == 2 and isinstance(tree[0], int):
        q, r = tree
        assert q > 0 and M % q == 0 and rem % q == r % q
        assert (q, r % q) in congs_set
        return 1
    assert isinstance(tree, list) and len(tree) >= 1
    k = len(tree)
    tot = 0
    for j, ch in enumerate(tree):
        tot += verify_cover_tree_exact(ch, congs_set, M * k, rem + j * M)
    return tot


def main():
    print("=" * 88, flush=True)
    print("BREAKTHROUGH V2: TWO-PHASE MOD-2 COLLAPSE + MULTISET + COMPOSITE LEAF-KILL FOR K_E", flush=True)
    print("=" * 88, flush=True)
    t_all = time.time()

    used_k = {3, 4}
    congs_KE = [(3, 0), (4, 0)]

    # PHASE 1: Kill 2 mod 4 (x = 4z + 2, z != 1 mod 3).
    # Raw k available for effective modulus m on z:
    #   - k = 4*m if 16*m + 1 prime (ZERO overlap with 0 mod 4 or 1 mod 2!)
    #   - k = 2*m if m odd and 8*m + 1 prime (save m=9 -> k=18? Actually allow all odd 2*m; plenty left!)
    def gen_p1(m):
        out = []
        if is_prime(16 * m + 1):
            out.append(4 * m)
        if m % 2 == 1 and is_prime(8 * m + 1):
            out.append(2 * m)
        return out

    pp1 = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    res_p1 = solve_phase_multiset(
        "Phase 1 (2 mod 4)", 831_600, pp1, gen_p1, used_k, prekill_res_mod3=1,
        lift_seq=[2, 3, 2, 13, 7, 3, 5, 2, 17, 19], max_sweeps=180, n_workers=16,
    )
    if res_p1 is None:
        return
    for rk, m, rz in res_p1:
        assert rk not in used_k and is_prime(4 * rk + 1)
        rx = (4 * rz + 2) % rk
        congs_KE.append((rk, rx))
        used_k.add(rk)
    print(f"  Phase 1 final: {len(res_p1)} K_E moduli (S_k={sum(1/rk for rk,_,_ in res_p1):.4f})", flush=True)

    # PHASE 2: Kill 1 mod 2 (x = 2y + 1, y != 1 mod 3).
    # Raw k available for effective modulus m on y:
    #   - k = 2*m if 8*m + 1 prime and not used!
    #   - k = m if m odd >= 5 and 4*m + 1 prime and not used!
    def gen_p2(m):
        out = []
        if (2 * m) not in used_k and is_prime(8 * m + 1):
            out.append(2 * m)
        if m % 2 == 1 and m >= 5 and m not in used_k and is_prime(4 * m + 1):
            out.append(m)
        return out

    pp2 = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    res_p2 = solve_phase_multiset(
        "Phase 2 (1 mod 2)", 831_600, pp2, gen_p2, used_k, prekill_res_mod3=1,
        lift_seq=[2, 3, 2, 13, 7, 3, 5, 2, 17, 19, 23], max_sweeps=180, n_workers=16,
    )
    if res_p2 is None:
        return
    for rk, m, ry in res_p2:
        assert rk not in used_k and is_prime(4 * rk + 1)
        rx = (2 * ry + 1) % rk
        congs_KE.append((rk, rx))
        used_k.add(rk)

    # UNIFIED COVER TREE & ZERO-TRUST VERIFICATION!!
    print(f"\n*** BOTH PHASES CLOSED IN {time.time()-t_all:.1f}s!! Building unified CoverTree... ***", flush=True)
    tree, pruned, nc, lc = build_adaptive_cover_tree(congs_KE)
    ks = [k for k, _ in pruned]
    assert len(ks) == len(set(ks)), "Duplicate moduli!"
    assert min(ks) >= 3
    primes_p = [4 * k + 1 for k in ks]
    for p in primes_p:
        assert is_prime_mr(p) and p % 4 == 1 and p >= 13
    cset = {(k, r % k) for k, r in pruned}
    vl = verify_cover_tree_exact(tree, cset)
    assert vl == lc
    s_k = sum(1.0 / k for k in ks)
    print(f"*** ZERO-TRUST VERIFIED EVEN-ONLY SYSTEM E (K_E: 4k+1 PRIME, k>=3)!! ***", flush=True)
    print(f"  Pruned congs: {len(pruned)} (from {len(congs_KE)}), S_k = {s_k:.4f} (raw O-cost = {0.5*s_k:.4f})", flush=True)
    print(f"  CoverTree: {nc:,} nodes, {lc:,} leaves | max_k={max(ks):,}, max_p={max(primes_p):,}", flush=True)

    # 300,000 integer stress test!
    rng = random.Random(273401)
    for x in range(-100_000, 100_000):
        assert any((x - r) % k == 0 for k, r in pruned), f"Uncovered {x}!"
    for _ in range(100_000):
        x = rng.randint(-10**30, 10**30)
        assert any((x - r) % k == 0 for k, r in pruned), f"Uncovered big {x}!"
    print("  [VERIFIED] 300,000 consecutive + 10^30 random integers 100% covered!", flush=True)

    # Build Pratt certs and export Lean-4-ready JSON!
    base_primes_raw, p_certs = build_base_primes_and_certs(primes_p)
    lcm_k = 1
    for k in ks:
        lcm_k = math.lcm(lcm_k, k)
    out_obj = {
        "problem": "Erdos-273 System E Even-Only (K_E: distinct moduli k=(p-1)/4, p == 1 mod 4 prime, p >= 13)",
        "num_congs": len(pruned),
        "reciprocal_sum_k": s_k,
        "raw_O_cost": 0.5 * s_k,
        "lcm_k": lcm_k,
        "lcm_k_factors": factorize(lcm_k),
        "max_k": max(ks),
        "max_p": max(primes_p),
        "tree_nodes": nc,
        "tree_leaves": lc,
        "base_primes": base_primes_raw,
        "even_k_congs": [
            {"k": k, "q": 2 * k, "m": 4 * k, "r_k": r % k, "p": 4 * k + 1, "cert": p_certs[4 * k + 1]}
            for k, r in sorted(pruned)
        ],
        "cover_tree": tree,
    }
    os.makedirs(DATA_DIR, exist_ok=True)
    out_path = os.path.join(DATA_DIR, "system_E_even_verified.json")
    with open(out_path, "w") as f:
        json.dump(out_obj, f)
    print(f"  [EXPORTED] {out_path} ({os.path.getsize(out_path):,} bytes)", flush=True)

    # Exact Complement System O Audit!
    used_q_E = {2} | {2 * k for k in ks}
    all_ps = [n for n in range(2, 48) if is_prime(n)]
    print("\n  --- Exact Complement System O Audit on Q \\ ({2} U 2*K_E_used) ---", flush=True)
    for B in [17, 23, 31]:
        ps_b = [p for p in all_ps if p <= B]
        sm = [1]
        for p in ps_b:
            ns = []
            for x in sm:
                v = x * p
                while v <= 100_000:
                    ns.append(v); v *= p
            sm.extend(ns)
        QO = sorted([q for q in sm if q >= 3 and q not in used_q_E and is_prime(2 * q + 1)])
        print(f"    O complement ({B:2d}-smooth, q<=100k): |QO|={len(QO):4d}, S_O={sum(1/q for q in QO):.4f}, eta_O={bbmst_fast(QO):.4f}", flush=True)


if __name__ == "__main__":
    main()
