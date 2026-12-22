r"""One-Prime-Per-Round Affine Renormalization-Group BLS Solver for Erdős #273!

Golden Principle:
  NEVER burn fresh primes (13, 19, 29, 37) in Round 0 before B is amplified!
  - Round 0 (B=2): Use ONLY P^+ in {2, 3, 7} (at M_y = 75,600 -> 1 second!) to lock mod 2 -> B=4
    (or mod 6 -> B=12!), keeping 100% of P^+ = 13, 19, 29, 37 fresh!
  - Round 1 (B=4 or 12): Unlock P^+ = 13 (amplified 4x-12x!) to lock mod 3 or mod 6 -> B=12 or 36!
  - Round 2 (B=12 or 36): Unlock P^+ = 19 (amplified 12x-36x!) to lock next factor or kill to 0!
  - Round 3 (B=36 or 72+): Unlock P^+ = 29, 37, ... -> EXACT ZERO!!
"""
import json
import math
import time
from collections import Counter
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import max_prime_factor, make_pool_E_pred, make_pool_O_pred, get_reduced_moduli, run_sparse_bls_weighted
from true_rg_v2 import solve_affine_rg_v2
from solve_complete_273 import build_adaptive_cover_tree


def test_pool_E_one_prime_per_round(give_8=True):
    pred_E = make_pool_E_pred(give_8_to_E=give_8)
    print(f"\n######################################################################", flush=True)
    print(f"ONE-PRIME-PER-ROUND AFFINE RG ON POOL E (give_8={give_8})", flush=True)
    print(f"######################################################################", flush=True)

    # First check what Round 0 with ONLY {2,3,5,7} (M_y = 75,600) can lock: mod 2, mod 3, mod 4, or mod 6!
    init_pp_E = {2: 4, 3: 3, 5: 2, 7: 1}  # M_y = 75,600 (NO 13 YET! 100% of 13 saved for Round 1!)
    rounds_E = [
        {
            # Round 0 (B=2, M_y=75,600): ONLY P^+ in {2, 3, 7}! Lock mod 6 -> B = 12 directly!!
            # Wait: let's lock mod 2 first (B=2->4) or mod 6 directly (B=2->12)?
            # Try mod 6 directly (with 7^2 and 2^5 as straggler killers BEFORE touching 13!)
            "lift_primes": [],
            "lock_mod": 6,
            "lock_wt": 800,
            "sweeps": 300,
            "strag_lifts": [2, 3, 7, 13, 19],
        },
        {
            # Round 1 (B=12!! M_y = 12,600!): NOW unlock 13 -> M_y = 163,800, 100% of P^+=13 amplified 12x!!
            # Lock mod 6 (or mod 3 -> B=36, or mod 2 -> B=24)!
            "lift_primes": [13],
            "lock_mod": 3,
            "lock_wt": 800,
            "sweeps": 250,
            "strag_lifts": [2, 3, 7, 11, 19, 29],
        },
        {
            # Round 2 (B=36!!): Unlock 19 -> amplified 36x! Lock mod 2 -> B=72!
            "lift_primes": [19],
            "lock_mod": 2,
            "lock_wt": 800,
            "sweeps": 200,
            "strag_lifts": [2, 3, 5, 11, 29, 37],
        },
        {
            # Round 3 (B=72!!): Unlock 29 -> FINAL KILL!!
            "lift_primes": [29],
            "lock_mod": None,
            "sweeps": 250,
            "final_ext": [2, 3, 5, 7, 11, 17, 37, 23, 43],
        },
    ]
    congs_E = solve_affine_rg_v2(
        f"System E (Pool E, 1-prime/round, give_8={give_8})", 1, 2, [(2, 0)], pred_E, init_pp_E, rounds_E
    )
    if congs_E is not None:
        tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(congs_E)
        S_cost = sum(1.0 / q for q, _ in pruned_E if q != 2)
        print(f"\n*** BOOM!! SYSTEM E SOLVED (give_8={give_8})!! pruned={len(pruned_E)} (from {len(congs_E)}), tree={nc_E:,}, cost_to_O={S_cost:.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,} ***", flush=True)
        with open(rf"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_1pr_g8_{int(give_8)}.json", "w") as f:
            json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)
        return pruned_E
    return None


if __name__ == "__main__":
    test_pool_E_one_prime_per_round(give_8=True)
    test_pool_E_one_prime_per_round(give_8=False)
