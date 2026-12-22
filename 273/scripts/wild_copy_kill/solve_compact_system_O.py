"""Experiment A: Beat the 432-congruence / 1,880-node / 121M-max_p System O record!
Strategy:
  1. Start from M0 = 720,720 (2^4 * 3^2 * 5 * 7 * 11 * 13, S = 1.7470, fits in L2 cache -> ~12s!)
  2. Lift *3^3 (2.16M) -> *17 (36.7M, tiny |U|!) -> *5^2 -> *2^5 -> *3^4 -> *7^2
  3. Close remaining <= 300 leaves IMMEDIATELY with Multi-Depth Fiber Collapse ({2,4,4}, {2,3,6,6}, {2,3,4,6,12})!
  4. Apply EXACT Largest-Modulus-First Redundancy Pruning (minimizing BOTH congruence count AND max_p!)
  5. ALSO test direct Largest-First Pruning + Focused Moser-Tardos compaction on 273/data/system_O_verified.json!
  6. Export 100% zero-trust verified Lean-4-ready JSON if we smash the 432 record!"""
import json
import math
import os
import sys
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from exp_low_density_copy_kill import solve_sparse_mask
from solve_lean_KE_10M import run_flat_fast, multi_depth_fiber_kill

SEARCH_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "search"))
sys.path.insert(0, SEARCH_DIR)
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import build_base_primes_and_certs, factorize, find_lucas_witness


def is_covered_recursive(active_congs, M_cur=1, rem_cur=0):
    compat = []
    for q, r in active_congs:
        g = math.gcd(q, M_cur)
        if (rem_cur - r) % g != 0:
            continue
        if M_cur % q == 0:
            return True
        compat.append((q, r))
    if not compat:
        return False
    best_p = None
    best_score = (10**18, 10**18)
    for q, r in compat:
        red = q // math.gcd(q, M_cur)
        p = 2
        while p * p <= red:
            if red % p == 0:
                break
            p += 1 if p == 2 else 2
        else:
            p = red
        if (p, red) < best_score:
            best_score = (p, red)
            best_p = p
    for j in range(best_p):
        if not is_covered_recursive(compat, M_cur * best_p, rem_cur + j * M_cur):
            return False
    return True


def exact_prune_largest_first(congs: list[tuple[int, int]]) -> list[tuple[int, int]]:
    cur = sorted(congs, key=lambda x: x[0], reverse=True)
    i = 0
    while i < len(cur):
        q_rem, r_rem = cur[i]
        cand = cur[:i] + cur[i + 1:]
        if is_covered_recursive(cand, M_cur=q_rem, rem_cur=r_rem):
            cur = cand
        else:
            i += 1
    return sorted(cur)


def run_schedule(name: str, pp0: dict[int, int], lift_order: list[int], fiber_thresh: int = 250):
    pred_O = lambda q: q >= 3 and is_prime(2 * q + 1)
    M = 1
    for p, e in pp0.items():
        M *= p ** e
    pp = dict(pp0)
    qs = sorted([q for q in get_divisors(pp) if pred_O(q)])
    print(f"\n=== [{name}] Stage 0 M0={M:,} (|Q|={len(qs)}, S={sum(1/q for q in qs):.4f}) ===", flush=True)
    unc, ch0 = run_flat_fast(M, qs, n_workers=12, max_sweeps=150)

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
                all_congs.extend(added_f)
                used_q |= {q for q, _ in added_f}
                U = np.array([], dtype=np.int64)
                print(f"  *** MULTI-DEPTH FIBER COLLAPSE KILLED ALL REMAINING {len(U)+len(added_f)} LEAVES with {len(added_f)} congs!! ***", flush=True)
                break
        if len(U) * p > 600_000:
            print(f"  Skipping *{p}: {len(U)*p:,} > 600k", flush=True)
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
    best = None
    # Schedule 1: M0 = 720,720 -> *3^3 -> *5^2 -> *2^5 -> *17 -> *3^4 -> *7^2 -> *2^6
    # Schedule 2: M0 = 831,600 -> *13 -> *2^5 -> *17 -> *3^4 -> *7^2 -> *2^6 -> *23
    # Schedule 3: M0 = 720,720 -> *3^3 -> *17 -> *5^2 -> *2^5 -> *3^4 -> *7^2
    for name, pp0, order in [
        ("720k-early17", {2:4, 3:2, 5:1, 7:1, 11:1, 13:1}, [3, 17, 5, 2, 3, 7, 2, 23]),
        ("831k-13-17",   {2:4, 3:3, 5:2, 7:1, 11:1},       [13, 17, 2, 3, 7, 2, 23]),
        ("720k-early23", {2:4, 3:2, 5:1, 7:1, 11:1, 13:1}, [3, 5, 23, 2, 3, 7, 17, 2]),
    ]:
        res = run_schedule(name, pp0, order)
        if res is not None:
            if best is None or len(res[0]) < len(best[0]):
                best = res

    if best is not None:
        pruned2, tree2, nc2, lc2, lcm_q, max_p = best
        S_u = sum(1.0 / q for q, _ in pruned2)
        # Build Pratt certs & verify zero-trust!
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
        # Zero-trust checks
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
        print(f"\n*** ZERO-TRUST VERIFIED BEST COMPACT SYSTEM O: {len(pruned2)} congs, {nc2:,} nodes, max_p={max_p:,}, S={S_u:.4f} -> {out_path} ***", flush=True)


if __name__ == "__main__":
    main()
