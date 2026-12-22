"""Inspect system_O_compact_verified.json (259 congs, 938 nodes, max_p=1,108,801)
and push THREE huge extensions in <20s:
  1. Can we compact System O EVEN FURTHER (below 250 congs, or purely 13-SMOOTH!!)?
  2. Can we strip {q=6, q=8} (i.e. p=13, 17) from System O -> verified System O avoiding {p=3,5,13,17}!
  3. Can we strip {q=3} (p=7) -> verified System O avoiding BOTH p=5 AND p=7 (min p >= 11)!"""
import json
import math
import os
import sys
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from solve_compact_system_O import exact_prune_largest_first
from shrink_system_O_direct import extract_uncovered_leaves
from symbolic_compact_O import symbolic_leaf_cover

SEARCH_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "search"))
sys.path.insert(0, SEARCH_DIR)
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import build_base_primes_and_certs, factorize, find_lucas_witness


def export_verified(name: str, congs: list[tuple[int, int]], out_filename: str, min_q: int = 3, forbid: set[int] = frozenset()):
    tree, pruned, nc, lc = build_adaptive_cover_tree(congs)
    pruned = exact_prune_largest_first(pruned)
    tree, pruned, nc, lc = build_adaptive_cover_tree(pruned)
    max_p = max(2 * q + 1 for q, _ in pruned)
    lcm_q = math.lcm(*[q for q, _ in pruned])
    S_u = sum(1.0 / q for q, _ in pruned)
    # Factor lcm_q
    facs_lcm = factorize(lcm_q)

    # Zero-trust checks!
    assert len({q for q, _ in pruned}) == len(pruned), "Duplicate q!"
    assert all(q >= min_q and q not in forbid and is_prime(2 * q + 1) for q, _ in pruned), "Invalid q!"
    cong_set = set(pruned)
    def check_tree(node, Mc=1, rc=0):
        if "leaf" in node:
            q, r = node["leaf"]
            assert (q, r) in cong_set and Mc % q == 0 and rc % q == r % q
        else:
            ch = node["split"]
            assert len(ch) >= 2
            for j, c in enumerate(ch):
                check_tree(c, Mc * len(ch), rc + j * Mc)
    check_tree(tree)
    rng = np.random.default_rng(273)
    for x in range(500_000):
        assert any(x % q == r for q, r in pruned), f"Fail at {x}"
    for _ in range(50_000):
        x = int(rng.integers(0, 10**18))
        assert any(x % q == r for q, r in pruned), f"Fail at {x}"

    # Build Pratt certificates
    base_primes = build_base_primes_and_certs([2 * q + 1 for q, _ in pruned])
    odd_congs_json = []
    for q, r in pruned:
        p = 2 * q + 1
        facs = factorize(p - 1)
        a = find_lucas_witness(p, facs)
        odd_congs_json.append({"q": q, "r": r, "a": a, "factors": [[fp, fe] for fp, fe in facs]})

    out_data = {
        "problem": name,
        "summary": {
            "num_congruences": len(pruned),
            "tree_nodes": nc,
            "tree_leaves": lc,
            "lcm_q": lcm_q,
            "lcm_factors": facs_lcm,
            "max_p": max_p,
            "reciprocal_sum_q": round(S_u, 6),
            "max_smooth_prime": max(fp for fp, _ in facs_lcm),
        },
        "base_primes": base_primes,
        "odd_congs": odd_congs_json,
        "odd_tree": tree,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "wild_copy_kill", out_filename)
    with open(out_path, "w") as f:
        json.dump(out_data, f)
    print(f"  [VERIFIED & SAVED] {out_filename}: {len(pruned)} congs | {nc:,} nodes ({lc:,} leaves) | max_p={max_p:,} | smooth={max(fp for fp,_ in facs_lcm)} | lcm={facs_lcm} | S={S_u:.4f}", flush=True)
    return pruned, tree


def main():
    in_path = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "data", "wild_copy_kill", "system_O_compact_verified.json"))
    with open(in_path) as f:
        d = json.load(f)
    congs = sorted([(int(c["q"]), int(c["r"])) for c in d["odd_congs"]])
    tree = d["odd_tree"]
    lcm_q = d["summary"]["lcm_q"]
    facs_lcm = factorize(lcm_q)
    print(f"Current 259-cong System O: lcm={lcm_q:,} = {facs_lcm}, max_p={d['summary']['max_p']:,}, nodes={d['summary']['tree_nodes']:,}", flush=True)
    print(f"  Count divisible by 17: {sum(1 for q,_ in congs if q % 17 == 0)}", flush=True)
    print(f"  Count divisible by 13: {sum(1 for q,_ in congs if q % 13 == 0)}", flush=True)
    print(f"  Smallest 15 q: {[q for q,_ in congs[:15]]}", flush=True)

    # 1. Try PURELY 13-SMOOTH SYSTEM O by stripping ALL 17-multiples from our 259-cong System O!
    pp_13 = {2: 7, 3: 5, 5: 3, 7: 2, 11: 2, 13: 2}
    all_13 = sorted([q for q in get_divisors(pp_13) if q >= 3 and is_prime(2 * q + 1)])
    kept_no17 = [(q, r) for q, r in congs if q % 17 != 0]
    used_no17 = {q for q, _ in kept_no17}
    unc_no17 = extract_uncovered_leaves(kept_no17, tree)
    print(f"\n=== TEST 1: PURE 13-SMOOTH SYSTEM O (strip {len(congs)-len(kept_no17)} 17-multiples -> {len(unc_no17)} leaves) ===", flush=True)
    cands_13 = [q for q in all_13 if q not in used_no17 and q <= 10_000_000]
    t0 = time.time()
    rem13, add13 = symbolic_leaf_cover(unc_no17, cands_13)
    print(f"  13-smooth cover result: rem={len(rem13)}, added={len(add13)} [{time.time()-t0:.2f}s]", flush=True)
    if not rem13:
        export_verified("Erdos-273-System-O-13smooth", kept_no17 + add13, "system_O_13smooth_verified.json")

    # 2. Try EVEN SMALLER 17-smooth System O (iterated compaction below 259!)
    print(f"\n=== TEST 2: PUSH SYSTEM O BELOW 259 CONGRUENCES ===", flush=True)
    pp_17 = {2: 6, 3: 4, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1}
    all_17 = sorted([q for q in get_divisors(pp_17) if q >= 3 and is_prime(2 * q + 1)])
    best = list(congs)
    best_tree = tree
    for rnd in range(1, 8):
        improved = False
        for K in [10, 20, 30, 45, 60, 80, 100, 120]:
            if K >= len(best) - 40:
                continue
            kept = best[:-K]
            used_k = {q for q, _ in kept}
            unc_l = extract_uncovered_leaves(kept, best_tree)
            # Try multiple max_q caps!
            for cap in [500_000, 1_000_000, 5_000_000]:
                cands = [q for q in all_17 if q not in used_k and q <= cap]
                rem, added = symbolic_leaf_cover(unc_l, cands)
                if not rem:
                    cand_all = kept + added
                    _, pr1, _, _ = build_adaptive_cover_tree(cand_all)
                    pr2 = exact_prune_largest_first(pr1)
                    mp_new = max(2 * q + 1 for q, _ in pr2)
                    mp_old = max(2 * q + 1 for q, _ in best)
                    if (len(pr2), mp_new) < (len(best), mp_old):
                        best = pr2
                        best_tree, best, nc_b, _ = build_adaptive_cover_tree(best)
                        improved = True
                        print(f"  [Round {rnd}, strip={K}, cap={cap:,}] NEW BEST: {len(best)} congs | {nc_b:,} nodes | max_p={mp_new:,}!", flush=True)
                        break
        if not improved:
            break
    if (len(best), max(2*q+1 for q,_ in best)) < (len(congs), d["summary"]["max_p"]):
        export_verified("Erdos-273-System-O-Compact", best, "system_O_compact_verified.json")

    # 3. Try SYSTEM O AVOIDING {q=6, q=8} (leaving {2, 6, 8} 100% free for System E!)
    #    AND SYSTEM O AVOIDING {q=6, q=8, q=14} (leaving {2, 6, 8, 14} 100% free for System E!)
    pp_23 = {2: 6, 3: 4, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1}
    all_23 = sorted([q for q in get_divisors(pp_23) if 3 <= q <= 20_000_000 and is_prime(2 * q + 1)])
    for label, forbid_set, fname in [
        ("System O avoiding {6, 8} (p=13, 17 free for E!)", {6, 8}, "system_O_no_6_8_verified.json"),
        ("System O avoiding {6, 8, 14} (p=13, 17, 29 free!)", {6, 8, 14}, "system_O_no_6_8_14_verified.json"),
        ("System O avoiding {3} (p=5, 7 BOTH avoided!)", {3}, "system_O_no_p5_p7_verified.json"),
    ]:
        print(f"\n=== TEST 3: {label} ===", flush=True)
        kept = [(q, r) for q, r in best if q not in forbid_set]
        used_k = {q for q, _ in kept}
        unc_l = extract_uncovered_leaves(kept, best_tree)
        print(f"  Stripped {forbid_set} -> {len(unc_l)} uncovered leaves", flush=True)
        cands = [q for q in all_23 if q not in used_k and q not in forbid_set]
        t0 = time.time()
        rem, added = symbolic_leaf_cover(unc_l, cands, allow_split_k=7)
        print(f"  Result: rem={len(rem)}, added={len(added)} [{time.time()-t0:.2f}s]", flush=True)
        if not rem:
            export_verified(label, kept + added, fname, min_q=3, forbid=forbid_set)


if __name__ == "__main__":
    main()
