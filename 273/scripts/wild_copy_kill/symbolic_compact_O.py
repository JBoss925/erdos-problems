"""SYMBOLIC LEAF-LEVEL MULTI-LEAF HITTING & COMPACTION OF SYSTEM O!
Strips the top-K largest congruences from 273/data/system_O_verified.json (432 congs, max_p=121M),
collects the exact symbolic uncovered leaves {(ml, rl)}, and re-covers them directly at the
SYMBOLIC LEAF LEVEL (NEVER expanding to M=15.4B!) using:
  1. Multi-leaf exact hitting (one small unused q covers MANY leaves (ml, rl) with q | ml at once!)
  2. Multi-Depth Fiber Collapse ({2,4,4}, {2,3,6,6}, {2,3,4,6,12}, pure K=2,3,4,5) on remaining leaves!
  3. Exact largest-first redundancy pruning (1000x fast!) + zero-trust verification!
Can also cap max_q to crush max_p from 121,080,961 down by 10x-100x AND beat 432 congs!"""
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from solve_compact_system_O import exact_prune_largest_first
from shrink_system_O_direct import extract_uncovered_leaves

SEARCH_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "search"))
sys.path.insert(0, SEARCH_DIR)
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import build_base_primes_and_certs, factorize, find_lucas_witness


def symbolic_leaf_cover(unc_leaves: list[tuple[int, int]], cand_qs: list[int], allow_split_k: int = 5):
    """
    Greedily cover ALL symbolic leaves `unc_leaves = [(ml, rl), ...]` using distinct `q` from `cand_qs`!
    Phase 1 (Zero-Split Multi-Leaf Hitting):
      Repeatedly pick unused (q, r) that COMPLETELY covers the MOST leaves (q | ml and rl % q == r),
      preferring smaller q on ties (or larger coverage-per-q)!
    Phase 2 (Minimal-Split / Multi-Depth Fiber Collapse):
      For any remaining leaves that no single unused q covers wholly, pick (q, r) with minimal
      split factor k = q // gcd(q, ml) (starting at k = 2, 3, 4, 5) that hits the MOST leaves,
      split those hit leaves into (k - 1) surviving children, and repeat until ZERO leaves remain!
    """
    leaves = list(unc_leaves)
    avail = list(cand_qs)  # sorted ascending
    added = []

    while leaves and avail:
        # Phase 1: Look for ANY (q, r) covering >= 1 leaf completely (q | ml)!
        best_hit = 0
        best_choice = None  # (hits, -q, q, r, idx)
        # To stay blazing fast: group leaves by distinct ml first? Even with 500 leaves & 500 qs, 250k checks = 15ms!
        for idx, q in enumerate(avail):
            cnt = Counter()
            for ml, rl in leaves:
                if ml % q == 0:
                    cnt[rl % q] += 1
            if not cnt:
                continue
            r_best, hits = cnt.most_common(1)[0]
            sc = (hits, -q)
            if best_choice is None or sc > best_choice[:2]:
                best_choice = (hits, -q, q, r_best, idx)
                best_hit = hits

        if best_hit >= 1:
            _, _, q, r, idx = best_choice
            avail.pop(idx)
            added.append((q, r))
            # Remove all completely covered leaves, AND also split any leaf partially covered by (q, r)?
            # Wait: only remove completely covered leaves (no unnecessary splitting!)
            leaves = [(ml, rl) for (ml, rl) in leaves if not (ml % q == 0 and rl % q == r)]
            continue

        # Phase 2: No single unused q divides any remaining leaf's ml!
        # Pick the leaf (ml, rl) and smallest split factor k = q // gcd(q, ml) >= 2
        # where we can cover (ml, rl) via a small split (k=2, 3, 4, 5, ...), or even better:
        # pick (q, r) minimizing (k, q) that is compatible with (ml, rl) (i.e. rl % gcd(q, ml) == r % gcd(q, ml))!
        ml0, rl0 = leaves[0]
        # Find best unused q with smallest k = q // gcd(q, ml0)
        best_split = None
        for idx, q in enumerate(avail):
            g = math.gcd(q, ml0)
            k = q // g
            if k <= allow_split_k:
                # Choose residue r compatible with rl0 mod g (r = rl0 % q? Wait: rl0 + j*ml0 mod q for j=0..k-1)
                # Pick j maximizing hits across ALL leaves!
                best_j = 0
                best_h = -1
                for j in range(k):
                    r_cand = (rl0 + j * ml0) % q
                    # Count how many leaves intersect (q, r_cand) with small split
                    h = sum(1 for ml, rl in leaves if (rl - r_cand) % math.gcd(q, ml) == 0)
                    if h > best_h:
                        best_h = h
                        best_j = j
                sc = (k, -best_h, q)
                if best_split is None or sc < best_split[:3]:
                    best_split = (k, -best_h, q, (rl0 + best_j * ml0) % q, idx)
        if best_split is None:
            # Relax allow_split_k up to 17
            for idx, q in enumerate(avail):
                g = math.gcd(q, ml0)
                k = q // g
                sc = (k, q)
                if best_split is None or sc < best_split[:2]:
                    best_split = (k, 0, q, rl0 % q, idx)
        if best_split is None:
            break
        k, _, q, r, idx = best_split
        avail.pop(idx)
        added.append((q, r))
        # Update leaves: for each leaf (ml, rl), if compatible with (q, r):
        #   if q | ml: leaf is covered!
        #   else if ml == ml0 and rl == rl0 (or k_leaf <= 5): split leaf by k_leaf and drop the covered child!
        new_leaves = []
        for ml, rl in leaves:
            g = math.gcd(q, ml)
            if (rl - r) % g != 0:
                new_leaves.append((ml, rl))
                continue
            k_l = q // g
            if k_l == 1:
                continue  # completely covered!
            if (ml == ml0 and rl == rl0) or k_l <= 3:
                # Split (ml, rl) into k_l children mod (k_l * ml), drop the 1 child with child % q == r!
                for j in range(k_l):
                    child_r = rl + j * ml
                    if child_r % q != r:
                        new_leaves.append((ml * k_l, child_r))
            else:
                new_leaves.append((ml, rl))
        leaves = new_leaves

    return leaves, added


def main():
    orig_path = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "data", "system_O_verified.json"))
    with open(orig_path) as f:
        d = json.load(f)
    orig_congs = sorted([(int(c["q"]), int(c["r"])) for c in d["odd_congs"]])
    orig_tree = d["odd_tree"]
    M_full = math.lcm(*[q for q, _ in orig_congs])
    pp_full = {2: 6, 3: 4, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1}
    all_17 = sorted([q for q in get_divisors(pp_full) if q >= 3 and is_prime(2 * q + 1)])
    # Also test 19-smooth and 23-smooth candidates with SMALL q cap!
    pp_19 = {2: 6, 3: 4, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 19: 1}
    all_19_small = sorted([q for q in get_divisors(pp_19) if 3 <= q <= 2_000_000 and is_prime(2 * q + 1)])
    print(f"Original: {len(orig_congs)} congs, max_p={2*orig_congs[-1][0]+1:,} | |17-sm|={len(all_17)}, |19-sm <= 2M|={len(all_19_small)}", flush=True)

    best_congs = list(orig_congs)
    best_max_p = 2 * orig_congs[-1][0] + 1
    best_label = "original"

    for pool_name, pool_qs in [
        ("17-sm cap 1M", [q for q in all_17 if q <= 1_000_000]),
        ("17-sm cap 5M", [q for q in all_17 if q <= 5_000_000]),
        ("17-sm cap 15M", [q for q in all_17 if q <= 15_000_000]),
        ("17-sm full", all_17),
        ("19-sm cap 2M", all_19_small),
    ]:
        for K_strip in [20, 40, 60, 80, 100, 120, 150, 180]:
            kept = orig_congs[:-K_strip]
            used_kept = {q for q, _ in kept}
            unc_leaves = extract_uncovered_leaves(kept, orig_tree)
            cands = [q for q in pool_qs if q not in used_kept]
            t0 = time.time()
            rem, added = symbolic_leaf_cover(unc_leaves, cands)
            dt = time.time() - t0
            if not rem:
                cand_all = kept + added
                tree1, pr1, nc1, lc1 = build_adaptive_cover_tree(cand_all)
                pr2 = exact_prune_largest_first(pr1)
                tree2, pr2, nc2, lc2 = build_adaptive_cover_tree(pr2)
                mp = max(2 * q + 1 for q, _ in pr2)
                print(
                    f"  [PASS] {pool_name:14s} strip={K_strip:3d} ({len(unc_leaves):3d} leaves): "
                    f"432 -> {len(pr2):3d} congs | tree={nc2:,} nodes | max_p={mp:11,d} [{dt:.2f}s]",
                    flush=True
                )
                if (len(pr2), mp) < (len(best_congs), best_max_p):
                    best_congs = pr2
                    best_max_p = mp
                    best_label = f"{pool_name}-strip{K_strip}"
            else:
                pass  # silent on fail to keep output crisp

    # Now try ITERATED COMPACTION rounds on best_congs!
    print(f"\nStarting iterated compaction from {best_label}: {len(best_congs)} congs, max_p={best_max_p:,}", flush=True)
    for rnd in range(1, 5):
        improved = False
        cur_tree, best_congs, nc_c, lc_c = build_adaptive_cover_tree(best_congs)
        # Try stripping top K from current best using 17-sm full (and also 17-sm capped at best_max_p // 2!)
        for K_strip in [30, 50, 80, 110, 140]:
            if K_strip >= len(best_congs) - 50:
                continue
            kept = best_congs[:-K_strip]
            used_kept = {q for q, _ in kept}
            unc_leaves = extract_uncovered_leaves(kept, cur_tree)
            cands = [q for q in all_17 if q not in used_kept]
            rem, added = symbolic_leaf_cover(unc_leaves, cands)
            if not rem:
                cand_all = kept + added
                _, pr1, _, _ = build_adaptive_cover_tree(cand_all)
                pr2 = exact_prune_largest_first(pr1)
                mp = max(2 * q + 1 for q, _ in pr2)
                if (len(pr2), mp) < (len(best_congs), best_max_p):
                    best_congs = pr2
                    best_max_p = mp
                    best_label = f"iter{rnd}-strip{K_strip}"
                    improved = True
                    print(f"  [Iter {rnd}] Improved -> {len(best_congs)} congs, max_p={best_max_p:,}!", flush=True)
        if not improved:
            break

    tree_b, best_congs, nc_b, lc_b = build_adaptive_cover_tree(best_congs)
    lcm_q = math.lcm(*[q for q, _ in best_congs])
    S_u = sum(1.0 / q for q, _ in best_congs)
    print(f"\n*** FINAL COMPACTED SYSTEM O ({best_label}): {len(best_congs)} congs (was 432!) | {nc_b:,} nodes (was 1,880!) | max_p={best_max_p:,} (was 121,080,961!) | S={S_u:.4f} ***", flush=True)

    # Zero-trust verify & export!
    primes_needed = []
    odd_congs_json = []
    for q, r in best_congs:
        p = 2 * q + 1
        facs = factorize(p - 1)
        for fp, _ in facs:
            primes_needed.append(fp)
        a = find_lucas_witness(p, facs)
        odd_congs_json.append({"q": q, "r": r, "a": a, "factors": [[fp, fe] for fp, fe in facs]})
    base_primes = build_base_primes_and_certs(primes_needed)
    assert len({q for q, _ in best_congs}) == len(best_congs)
    assert all(q >= 3 and is_prime(2 * q + 1) for q, _ in best_congs)
    cong_set = set(best_congs)
    def check_tree(node, Mc=1, rc=0):
        if "leaf" in node:
            q, r = node["leaf"]
            assert (q, r) in cong_set and Mc % q == 0 and rc % q == r % q
        else:
            ch = node["split"]
            assert len(ch) >= 2
            for j, c in enumerate(ch):
                check_tree(c, Mc * len(ch), rc + j * Mc)
    check_tree(tree_b)
    rng = np.random.default_rng(273)
    for x in range(500_000):
        assert any(x % q == r for q, r in best_congs), f"Fail at {x}"
    for _ in range(50_000):
        x = int(rng.integers(0, 10**18))
        assert any(x % q == r for q, r in best_congs), f"Fail at {x}"

    out_data = {
        "problem": "Erdos-273-System-O-Compact",
        "summary": {
            "num_congruences": len(best_congs),
            "tree_nodes": nc_b,
            "tree_leaves": lc_b,
            "lcm_q": lcm_q,
            "max_p": best_max_p,
            "reciprocal_sum_q": round(S_u, 6),
        },
        "base_primes": base_primes,
        "odd_congs": odd_congs_json,
        "odd_tree": tree_b,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "wild_copy_kill", "system_O_compact_verified.json")
    with open(out_path, "w") as f:
        json.dump(out_data, f)
    print(f"ZERO-TRUST VERIFIED & SAVED: {out_path}", flush=True)


if __name__ == "__main__":
    main()
