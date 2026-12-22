"""Even/Odd Split Solver with Theory-Guided System E Reservation ({2, 6, 8, ...})!

1. Solves System O using Q \ RESERVE_E (using hierarchical flat + sparse BLS).
2. Builds minimal adaptive CoverTree for System O and prunes ALL unused congruences back to the pool!
3. Solves System E using Q \ Q_O_used (which includes RESERVE_E!).
4. Builds minimal adaptive CoverTree for System E, generates Pratt certificates, exports solution_273.json,
   and runs independent zero-trust verify_273.py!
"""
import json
import time
import numpy as np

from hierarchical_bls import (
    is_prime, get_divisors, solve_flat_stage, solve_sparse_stage
)
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import (
    build_base_primes_and_certs, factorize, find_lucas_witness, verify_solution_json
)


def solve_half(name: str, init_pp: dict, init_M: int, ext_schedule: list[int], forbidden: set[int], n_flat_sweeps: int = 500):
    print(f"\n==================== SOLVING {name} (forbidden={len(forbidden)}) ====================", flush=True)
    U, all_congs, used_q = solve_flat_stage(
        init_M, init_pp, forbid_q2=(2 in forbidden), used_init=forbidden,
        n_workers=20, max_sweeps=n_flat_sweeps
    )
    used_q = set(used_q) | set(forbidden)
    M = init_M
    pp = dict(init_pp)

    for p in ext_schedule:
        if not U:
            break
        if len(U) * p > 500_000:
            print(f"[{name}] STOPPING before *{p}: N={len(U)*p:,} too large!", flush=True)
            break
        nw = 16 if len(U) * p <= 150_000 else 8
        sw = 300 if len(U) * p <= 40_000 else (150 if len(U) * p <= 150_000 else 60)
        U, M, pp, new_congs, used_q = solve_sparse_stage(
            U, M, pp, p, used_q, forbid_q2=(2 in forbidden), n_workers=nw, max_sweeps=sw
        )
        all_congs.extend(new_congs)
        if not U:
            break

    if U:
        print(f"[{name}] FAILED with {len(U):,} uncovered!", flush=True)
        return None
    tree, pruned_congs, nc, lc = build_adaptive_cover_tree(all_congs)
    max_p = max(2 * q + 1 for q, _ in pruned_congs)
    print(f"*** {name} SOLVED!! pruned_congs={len(pruned_congs)} (from {len(all_congs)}), tree_nodes={nc:,}, leaves={lc:,}, max_p={max_p:,} ***", flush=True)
    return tree, pruned_congs, nc, lc


def main():
    # Try theory-273's recommended reservations for System E!
    for reserve_E in [
        {2, 6, 8, 14},
        {2, 6, 8},
        {2, 6, 8, 14, 18},
    ]:
        print(f"\n\n######################################################################", flush=True)
        print(f"TRYING RESERVE_E = {sorted(reserve_E)}", flush=True)
        print(f"######################################################################", flush=True)

        # Solve System O (excluding reserve_E)
        init_pp_O = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
        init_M_O = 831_600
        # Following theory-273's prime-power schedule: 2^5, 13, 3^4, 2^6, 7^2, 17, 23, 5^3, 19, 2^7, 29, 31
        ext_O = [2, 13, 3, 2, 7, 17, 5, 2, 23, 19, 3, 29]
        res_O = solve_half("System O", init_pp_O, init_M_O, ext_O, forbidden=reserve_E, n_flat_sweeps=500)
        if res_O is None:
            continue
        tree_O, pruned_O, nc_O, lc_O = res_O
        used_O = {q for q, _ in pruned_O}
        assert used_O.isdisjoint(reserve_E)

        # Solve System E (excluding ONLY used_O!)
        # Note: in System E, q=2 kills 0 mod 2! Start flat at M = 831,600 (or 1,663,200)
        # Wait: at M=831,600, used_O took many divisors, so let's start flat at M=831,600 with reserve_E + unused!
        init_pp_E = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
        init_M_E = 831_600
        ext_E = [2, 13, 3, 2, 7, 17, 5, 2, 23, 19, 3, 29, 31]
        res_E = solve_half("System E", init_pp_E, init_M_E, ext_E, forbidden=used_O, n_flat_sweeps=400)
        if res_E is None:
            continue
        tree_E, pruned_E, nc_E, lc_E = res_E
        used_E = {q for q, _ in pruned_E}
        assert used_O.isdisjoint(used_E)

        print("\n======================================================================", flush=True)
        print("BOOM!! COMPLETE SOLUTION TO ERDŐS PROBLEM #273 FOUND!!", flush=True)
        print(f"System O: {len(pruned_O)} congs ({nc_O:,} tree nodes)", flush=True)
        print(f"System E: {len(pruned_E)} congs ({nc_E:,} tree nodes)", flush=True)
        print(f"TOTAL: {len(pruned_O) + len(pruned_E)} congs ({nc_O + nc_E:,} tree nodes)", flush=True)
        print("======================================================================", flush=True)

        # Build Pratt certificates and export!
        all_primes = [2 * q + 1 for q, _ in pruned_O] + [2 * q + 1 for q, _ in pruned_E]
        base_primes = build_base_primes_and_certs(all_primes)

        def format_congs(clist):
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
                "reserve_E": sorted(reserve_E),
            },
            "base_primes": base_primes,
            "even_congs": format_congs(pruned_E),
            "odd_congs": format_congs(pruned_O),
            "even_tree": tree_E,
            "odd_tree": tree_O,
        }
        out_path = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\solution_273.json"
        with open(out_path, "w") as f:
            json.dump(sol, f)
        print(f"Exported {out_path}!", flush=True)
        print(json.dumps(sol["summary"], indent=2), flush=True)
        verify_solution_json(out_path, stress_count=500_000)
        return


if __name__ == "__main__":
    main()
