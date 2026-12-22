"""Fast System O Compaction & Multi-Depth Fiber Collapse Record Attempt!
1. Check if 273/data/system_O_verified.json (432 congs) can be further compacted via
   exact largest-first pruning or 2-for-1 / 1-for-0 replacement.
2. Run 3 blazing-fast M0=831,600 (8s!) schedules + Multi-Depth Fiber Collapse ({2,4,4},
   {2,3,6,6}, {2,3,4,6,12}) + Exact Largest-First Pruning to beat 432 congs & 121M max_p!
3. Also test M0=720,720 -> *3^3 -> *5^2 -> *2^5 -> *3^4 -> *7^2 -> *17 (small lifts FIRST!)."""
import json
import math
import os
import sys
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from exp_low_density_copy_kill import solve_sparse_mask
from solve_lean_KE_10M import run_flat_fast, multi_depth_fiber_kill
from solve_compact_system_O import is_covered_recursive, exact_prune_largest_first

SEARCH_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "search"))
sys.path.insert(0, SEARCH_DIR)
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import build_base_primes_and_certs, factorize, find_lucas_witness


def run_fast_schedule(name: str, pp0: dict[int, int], lift_order: list[int], fiber_thresh: int = 400):
    pred_O = lambda q: q >= 3 and is_prime(2 * q + 1)
    M = 1
    for p, e in pp0.items():
        M *= p ** e
    pp = dict(pp0)
    qs = sorted([q for q in get_divisors(pp) if pred_O(q)])
    print(f"\n=== [{name}] M0={M:,} (|Q|={len(qs)}, S={sum(1/q for q in qs):.4f}) ===", flush=True)
    unc, ch0 = run_flat_fast(M, qs, n_workers=12, max_sweeps=180)

    cov = np.zeros(M, dtype=np.uint8)
    all_congs = []
    used_q = set()
    for q, r in zip(qs, ch0):
        cov[int(r)::int(q)] += 1
        all_congs.append((int(q), int(r)))
        used_q.add(int(q))
    U = np.nonzero(cov == 0)[0].astype(np.int64)
    assert len(U) == unc

    for p in lift_order:
        if len(U) == 0:
            break
        if len(U) <= fiber_thresh:
            rem_f, added_f = multi_depth_fiber_kill(U, M, pp, set(used_q), pred_O)
            if len(rem_f) == 0:
                print(f"  *** MULTI-DEPTH FIBER COLLAPSE KILLED ALL {len(U)} LEAVES with {len(added_f)} congs! ***", flush=True)
                all_congs.extend(added_f)
                used_q |= {q for q, _ in added_f}
                U = np.array([], dtype=np.int64)
                break
        if len(U) * p > 400_000:
            print(f"  Skipping *{p}: {len(U)*p:,} > 400k", flush=True)
            continue
        M_new = M * p
        pp_new = dict(pp)
        pp_new[p] = pp_new.get(p, 0) + 1
        new_qs = sorted([q for q in get_divisors(pp_new) if q not in used_q and pred_O(q)])
        if not new_qs:
            continue
        U_lift = np.concatenate([U + j * M for j in range(p)])
        mask_s = np.ones(len(U_lift), dtype=np.uint8)
        t0 = time.time()
        unc_s, ch_s, brm_s = solve_sparse_mask(U_lift, new_qs, mask_s, n_workers=12, max_sweeps=150)
        dt = time.time() - t0
        cov_s = np.zeros(len(U_lift), dtype=np.uint8)
        for i, q in enumerate(new_qs):
            b = int(ch_s[i])
            if b == 0xFFFFFFFF:
                continue
            r = int(brm_s[i][b])
            cov_s[(U_lift % q) == r] += 1
            all_congs.append((int(q), int(r)))
            used_q.add(int(q))
        U = U_lift[cov_s == 0]
        M, pp = M_new, pp_new
        print(f"  [Lift *{p}^{pp[p]}] M={M:,} | new_Q={len(new_qs):3d} | unc={len(U):,} [{dt:.2f}s]", flush=True)

    if len(U) == 0:
        t0 = time.time()
        tree1, pruned1, nc1, lc1 = build_adaptive_cover_tree(all_congs)
        print(f"  SOLVED [{name}]! raw={len(all_congs)} -> CoverTree={len(pruned1)} ({nc1:,} nodes) [{time.time()-t0:.2f}s]", flush=True)
        t1 = time.time()
        pruned2 = exact_prune_largest_first(pruned1)
        tree2, pruned2, nc2, lc2 = build_adaptive_cover_tree(pruned2)
        max_p = max(2 * q + 1 for q, _ in pruned2)
        lcm_q = 1
        for q, _ in pruned2:
            lcm_q = math.lcm(lcm_q, q)
        print(f"  *** EXACT PRUNED [{name}]: {len(pruned2)} congs (vs 432!) | tree={nc2:,} nodes ({lc2:,} leaves) | max_p={max_p:,} (vs 121M!) | lcm={lcm_q:,} [{time.time()-t1:.2f}s] ***", flush=True)
        return pruned2, tree2, nc2, lc2, lcm_q, max_p
    return None


def main():
    # First check direct exact pruning of existing 273/data/system_O_verified.json (read-only!)
    orig_path = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "data", "system_O_verified.json"))
    with open(orig_path) as f:
        orig_data = json.load(f)
    orig_congs = [(int(c["q"]), int(c["r"])) for c in orig_data["odd_congs"]]
    print(f"Existing system_O_verified.json: {len(orig_congs)} congs, max_p={max(2*q+1 for q,_ in orig_congs):,}", flush=True)
    t0 = time.time()
    p_orig = exact_prune_largest_first(orig_congs)
    tree_o, p_orig, nc_o, lc_o = build_adaptive_cover_tree(p_orig)
    print(f"  Exact largest-first prune of existing: {len(orig_congs)} -> {len(p_orig)} congs, tree={nc_o:,} nodes, max_p={max(2*q+1 for q,_ in p_orig):,} [{time.time()-t0:.2f}s]", flush=True)

    best = (p_orig, tree_o, nc_o, lc_o, math.lcm(*[q for q, _ in p_orig]), max(2 * q + 1 for q, _ in p_orig))

    # Now run fast compact schedules!
    # Schedule 1: M0 = 720,720 -> *3^3 -> *5^2 -> *2^5 -> *3^4 -> *7^2 -> *17 -> *2^6
    # Schedule 2: M0 = 831,600 -> *2^5 -> *3^4 -> *13 -> *7^2 -> *17 -> *2^6
    # Schedule 3: M0 = 720,720 -> *3^3 -> *5^2 -> *2^5 -> *3^4 -> *17 -> *7^2 -> *2^6
    # Schedule 4: M0 = 831,600 -> *13 -> *2^5 -> *3^4 -> *7^2 -> *17 -> *2^6 -> *23
    for name, pp0, order in [
        ("720k-small-then-17", {2:4, 3:2, 5:1, 7:1, 11:1, 13:1}, [3, 5, 2, 3, 17, 7, 2, 23]),
        ("831k-13-small-17",   {2:4, 3:3, 5:2, 7:1, 11:1},       [13, 2, 3, 7, 17, 2, 23]),
        ("720k-small-then-23", {2:4, 3:2, 5:1, 7:1, 11:1, 13:1}, [3, 5, 2, 3, 23, 7, 17, 2]),
    ]:
        res = run_fast_schedule(name, pp0, order, fiber_thresh=450)
        if res is not None and len(res[0]) < len(best[0]):
            best = res

    pruned2, tree2, nc2, lc2, lcm_q, max_p = best
    S_u = sum(1.0 / q for q, _ in pruned2)
    print(f"\n=== OVERALL BEST SYSTEM O: {len(pruned2)} congs (old: 432) | {nc2:,} nodes (old: 1,880) | max_p={max_p:,} (old: 121,080,961) | S={S_u:.4f} ===", flush=True)

    # Export & 100% zero-trust verify!
    primes_needed = []
    pratt_congs = []
    for q, r in pruned2:
        p = 2 * q + 1
        facs = factorize(p - 1)
        for fp, _ in facs:
            primes_needed.append(fp)
        a = find_lucas_witness(p, facs)
        pratt_congs.append({"q": q, "r": r, "p": p, "a": a, "factors": [[fp, fe] for fp, fe in facs]})
    base_primes = build_base_primes_and_certs(primes_needed)
    assert len({q for q, _ in pruned2}) == len(pruned2)
    assert all(q >= 3 and is_prime(2 * q + 1) for q, _ in pruned2)
    cong_set = set(pruned2)
    def check_tree(node, Mc=1, rc=0):
        if "leaf" in node:
            q, r = node["leaf"]
            assert (q, r) in cong_set and Mc % q == 0 and rc % q == r % q
        else:
            ch = node["split"]
            k = len(ch)
            assert k >= 2
            for j, child in enumerate(ch):
                check_tree(child, Mc * k, rc + j * Mc)
    check_tree(tree2)
    rng = np.random.default_rng(273)
    for x in range(300_000):
        assert any(x % q == r for q, r in pruned2), f"Fail at {x}"
    for _ in range(50_000):
        x = int(rng.integers(0, 10**18))
        assert any(x % q == r for q, r in pruned2), f"Fail at {x}"

    out_data = {
        "problem": "Erdos-273-System-O-Compact",
        "description": "Compact System O covering Z with distinct q=(p-1)/2, p>=7 prime (no p=3, no p=5)",
        "num_congruences": len(pruned2),
        "tree_nodes": nc2,
        "tree_leaves": lc2,
        "lcm_q": lcm_q,
        "max_p": max_p,
        "reciprocal_sum_q": round(S_u, 6),
        "base_primes": base_primes,
        "congs": [[q, r] for q, r in pruned2],
        "pratt_certs": pratt_congs,
        "tree": tree2,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "wild_copy_kill", "system_O_compact_verified.json")
    with open(out_path, "w") as f:
        json.dump(out_data, f)
    print(f"ZERO-TRUST VERIFIED & SAVED: {out_path} (distinct=OK, primality=OK, Pratt=OK, CoverTree=OK, 350k_stress=PASS!)", flush=True)


if __name__ == "__main__":
    main()
