"""Solve System O avoiding {2, 6} (no p=3,5,13) and {2, 6, 8} (no p=3,5,13,17 -> reserving
@theory-273's exact System E seed!) from M0=831,600 + sparse lifts + symbolic compaction!
Also push one more max_p-minimization compaction pass on our 252-cong System O record!"""
import json
import math
import os
import sys
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from exp_low_density_copy_kill import solve_sparse_mask
from solve_lean_KE_10M import run_flat_fast, multi_depth_fiber_kill
from solve_compact_system_O import exact_prune_largest_first
from shrink_system_O_direct import extract_uncovered_leaves
from symbolic_compact_O import symbolic_leaf_cover
from push_compact_and_avoid import export_verified

SEARCH_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "search"))
sys.path.insert(0, SEARCH_DIR)
from solve_complete_273 import build_adaptive_cover_tree


def solve_O_forbid(label: str, forbid: set[int], out_name: str):
    pred = lambda q: q >= 3 and q not in forbid and is_prime(2 * q + 1)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M = 831_600
    qs = sorted([q for q in get_divisors(pp) if pred(q)])
    print(f"\n=== {label}: M0={M:,} (|Q|={len(qs)}, S={sum(1/q for q in qs):.4f}) ===", flush=True)
    unc, ch0 = run_flat_fast(M, qs, n_workers=12, max_sweeps=150)

    cov = np.zeros(M, dtype=np.uint8)
    all_congs = []
    used_q = set(forbid)
    for q, r in zip(qs, ch0):
        cov[int(r)::int(q)] += 1
        all_congs.append((int(q), int(r)))
        used_q.add(int(q))
    U = np.nonzero(cov == 0)[0].astype(np.int64)

    for p in [13, 2, 3, 7, 17, 2, 5, 23, 19]:
        if len(U) == 0:
            break
        if len(U) <= 450:
            rem_f, added_f = multi_depth_fiber_kill(U, M, pp, set(used_q), pred)
            if len(rem_f) == 0:
                print(f"  *** MULTI-DEPTH FIBER COLLAPSE CLOSED {len(U)} LEAVES with {len(added_f)} congs! ***", flush=True)
                all_congs.extend(added_f)
                used_q |= {q for q, _ in added_f}
                U = np.array([], dtype=np.int64)
                break
        if len(U) * p > 450_000:
            print(f"  Skipping *{p}: {len(U)*p:,} > 450k", flush=True)
            continue
        M_new = M * p
        pp_new = dict(pp)
        pp_new[p] = pp_new.get(p, 0) + 1
        new_qs = sorted([q for q in get_divisors(pp_new) if q not in used_q and pred(q)])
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
        tree, pruned, nc, lc = build_adaptive_cover_tree(all_congs)
        pruned = exact_prune_largest_first(pruned)
        tree, pruned, nc, lc = build_adaptive_cover_tree(pruned)
        print(f"  SOLVED {label}! Initial pruned: {len(pruned)} congs, {nc:,} nodes, max_p={max(2*q+1 for q,_ in pruned):,}", flush=True)
        # Apply symbolic leaf-level compaction!
        all_pool = sorted([q for q in get_divisors(pp) if pred(q)])
        best = pruned
        best_tree = tree
        for K in [40, 80, 120, 160]:
            if K >= len(best) - 50:
                continue
            kept = best[:-K]
            used_k = {q for q, _ in kept}
            unc_l = extract_uncovered_leaves(kept, best_tree)
            cands = [q for q in all_pool if q not in used_k]
            rem, added = symbolic_leaf_cover(unc_l, cands)
            if not rem:
                _, pr1, _, _ = build_adaptive_cover_tree(kept + added)
                pr2 = exact_prune_largest_first(pr1)
                if (len(pr2), max(2*q+1 for q,_ in pr2)) < (len(best), max(2*q+1 for q,_ in best)):
                    best = pr2
                    best_tree, best, _, _ = build_adaptive_cover_tree(best)
        export_verified(label, best, out_name, min_q=3, forbid=forbid)
        return best
    print(f"  Did not close {label} (remaining |U|={len(U):,})", flush=True)
    return None


def main():
    solve_O_forbid("Erdos-273-System-O-No-p13", {6}, "system_O_no_q6_verified.json")
    solve_O_forbid("Erdos-273-System-O-No-p13-p17", {6, 8}, "system_O_no_q6_q8_verified.json")


if __name__ == "__main__":
    main()
