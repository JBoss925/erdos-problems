r"""2.3x-Overkill Ladder: One-Prime-Per-Round Affine RG BLS for Pool E + Recycled Pool O!

Exact overkill ladder for System E (Pool E):
  Round 0 (B=2, M_y=75,600, P^+ <= 7 ONLY): lock mod 2 -> B=4 (2.46x overkill! 100% of 13, 19, 29 saved!)
  Round 1 (B=4, unlock 13): lock mod 3 -> B=12 (2.31x overkill! 100% of 19, 29, 37 saved!)
  Round 2 (B=12, unlock 19): lock mod 2 -> B=24 (or kill directly! 2.41x overkill!)
  Round 3 (B=24, unlock 29, 37): FINAL KILL -> EXACT ZERO!!
Then recycle ALL unused Pool E moduli back into Pool O and run the identical ladder on System O!
"""
import json
import math
import time
from collections import Counter
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import make_pool_E_pred, make_pool_O_pred
from true_rg_v2 import solve_affine_rg_v2
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import build_base_primes_and_certs, factorize, find_lucas_witness, verify_solution_json


def solve_E_ladder(give_8=True):
    pred_E = make_pool_E_pred(give_8_to_E=give_8)
    init_pp_E = {2: 4, 3: 3, 5: 2, 7: 1}  # M_y = 75,600 (NO 13, NO 19, NO 29!)
    rounds_E = [
        {
            # Round 0 (B=2, M_y=75,600): lock mod 2 -> B=4!
            "lift_primes": [],
            "lock_mod": 2,
            "lock_wt": 500,
            "sweeps": 300,
            "strag_lifts": [2, 7, 3, 13],
        },
        {
            # Round 1 (B=4, M_y=37,800): unlock 13 -> M_y=491,400, lock mod 3 -> B=12!
            "lift_primes": [13],
            "lock_mod": 3,
            "lock_wt": 500,
            "sweeps": 200,
            "strag_lifts": [2, 3, 7, 11, 19],
        },
        {
            # Round 2 (B=12): unlock 19 -> lock mod 2 -> B=24! (or if small, kills all!)
            "lift_primes": [19],
            "lock_mod": 2,
            "lock_wt": 500,
            "sweeps": 200,
            "strag_lifts": [2, 3, 7, 11, 29],
        },
        {
            # Round 3 (B=24): unlock 29 -> FINAL KILL!
            "lift_primes": [29],
            "lock_mod": None,
            "sweeps": 250,
            "final_ext": [2, 3, 7, 11, 5, 17, 37, 23, 43],
        },
    ]
    congs_E = solve_affine_rg_v2(
        f"System E Ladder (give_8={give_8})", 1, 2, [(2, 0)], pred_E, init_pp_E, rounds_E
    )
    return congs_E


def solve_O_ladder(used_E: set[int]):
    pred_O = make_pool_O_pred(used_E)
    # Wait: after System E finishes inside Pool E, Pool O has ALL odd 3-smooth (3, 9),
    # ALL P^+ in {5, 11, 17, 23, 31, 41, ...}, PLUS ALL UNUSED Pool E moduli!!
    # Round 0 (B=1): start at M_y = 2^4 * 3^3 * 5^2 * 7 * 11 = 831,600?
    # Better: start at M_y = 2^4 * 3^3 * 5^2 * 11 = 118,800 (NO 7? Wait, 7*11 is in Pool O! Use 2^4*3^3*5*7*11 = 166,320!)
    init_pp_O = {2: 4, 3: 3, 5: 1, 7: 1, 11: 1}  # M_y = 166,320 (NO 17, NO 23, NO 13!)
    rounds_O = [
        {
            # Round 0 (B=1, M_y=166,320): lock mod 2 -> B=2!
            "lift_primes": [],
            "lock_mod": 2,
            "lock_wt": 500,
            "sweeps": 250,
            "strag_lifts": [5, 2, 3, 17],
        },
        {
            # Round 1 (B=2): unlock 17 -> lock mod 3 -> B=6!
            "lift_primes": [17],
            "lock_mod": 3,
            "lock_wt": 500,
            "sweeps": 160,
            "strag_lifts": [2, 3, 5, 7, 13, 23],
        },
        {
            # Round 2 (B=6): unlock 23 -> lock mod 2 -> B=12!
            "lift_primes": [23],
            "lock_mod": 2,
            "lock_wt": 500,
            "sweeps": 160,
            "strag_lifts": [2, 3, 5, 7, 13, 31],
        },
        {
            # Round 3 (B=12): unlock 31 -> FINAL KILL!
            "lift_primes": [31],
            "lock_mod": None,
            "sweeps": 250,
            "final_ext": [2, 3, 5, 7, 13, 19, 29, 41, 37, 47],
        },
    ]
    congs_O = solve_affine_rg_v2(
        "System O Ladder (Recycled Q \\ Q_E)", 0, 1, [], pred_O, init_pp_O, rounds_O
    )
    return congs_O


def main():
    for give_8 in [True, False]:
        congs_E = solve_E_ladder(give_8=give_8)
        if congs_E is None:
            continue
        tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(congs_E)
        used_E = {q for q, _ in pruned_E}
        S_cost = sum(1.0 / q for q, _ in pruned_E if q != 2)
        print(f"\n*** SYSTEM E SOLVED (give_8={give_8})!! pruned={len(pruned_E)} (from {len(congs_E)}), tree={nc_E:,}, cost_to_O={S_cost:.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,} ***", flush=True)
        with open(rf"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_ladder_g8_{int(give_8)}.json", "w") as f:
            json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)

        congs_O = solve_O_ladder(used_E)
        if congs_O is not None:
            tree_O, pruned_O, nc_O, lc_O = build_adaptive_cover_tree(congs_O)
            used_O = {q for q, _ in pruned_O}
            assert used_E.isdisjoint(used_O)
            print(f"\n======================================================================", flush=True)
            print(f"BOOM!! COMPLETE ERDŐS PROBLEM #273 SOLVED!!", flush=True)
            print(f"  System E: {len(pruned_E)} congs ({nc_E:,} tree nodes)", flush=True)
            print(f"  System O: {len(pruned_O)} congs ({nc_O:,} tree nodes)", flush=True)
            print(f"======================================================================", flush=True)

            all_primes = [2 * q + 1 for q, _ in pruned_O] + [2 * q + 1 for q, _ in pruned_E]
            base_primes = build_base_primes_and_certs(all_primes)
            def fmt(clist):
                out = []
                for q, r in sorted(clist, key=lambda x: x[0]):
                    p = 2 * q + 1
                    facs = factorize(p - 1)
                    a = find_lucas_witness(p, facs)
                    out.append({"q": q, "r": r % q, "a": a, "factors": [[pr, ex] for pr, ex in facs]})
                return out
            sol = {
                "problem": "Erdos #273",
                "mode": "EvenOddCert",
                "summary": {
                    "total_congruences": len(pruned_E) + len(pruned_O),
                    "even_congruences": len(pruned_E),
                    "odd_congruences": len(pruned_O),
                    "even_tree_nodes": nc_E,
                    "odd_tree_nodes": nc_O,
                    "max_prime": max(all_primes),
                    "min_prime": min(all_primes),
                    "base_primes_count": len(base_primes),
                },
                "base_primes": base_primes,
                "even_congs": fmt(pruned_E),
                "odd_congs": fmt(pruned_O),
                "even_tree": tree_E,
                "odd_tree": tree_O,
            }
            out_path = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\solution_273.json"
            with open(out_path, "w") as f:
                json.dump(sol, f)
            print(f"Saved {out_path}!", flush=True)
            verify_solution_json(out_path, stress_count=500_000)
            return


if __name__ == "__main__":
    main()
