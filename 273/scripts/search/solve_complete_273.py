"""Complete solver for Erdős Problem #273:
1. Loads (or solves) System O (no q=2), prunes redundant congruences.
2. Solves System E (with q=2 allowed, strictly disjoint from Q_O), prunes redundant congruences.
3. Optimizes CoverTree split order to minimize total Lean 4 kernel tree nodes.
4. Builds complete Pratt primality certificates (base_primes + per-congruence Lucas witnesses).
5. Exports 273/data/solution_273.json and immediately verifies via verify_273.py!
"""
import json
import math
import time
import numpy as np

from hierarchical_bls import (
    is_prime, get_divisors, solve_flat_stage, solve_sparse_stage
)
from verify_273 import (
    build_base_primes_and_certs, factorize, find_lucas_witness,
    verify_solution_json
)


def solve_system_E(used_O: set[int]):
    """Solve System E with q=2 allowed, avoiding all q in used_O."""
    print("\n================ SOLVING SYSTEM E (q=2 ALLOWED, DISJOINT FROM Q_O) ================", flush=True)
    # Start directly with q=2 covering 0 mod 2! So U = [1] mod M=2!
    assert 2 not in used_O, "q=2 must be available for System E!"
    M = 2
    pp = {2: 1}
    U = [1]  # 0 mod 2 is killed by (2, 0)!
    used_q = set(used_O) | {2}
    congs_E = [(2, 0)]
    schedule_E = [2]

    # Wait: let's see which primes give the cleanest, tiniest System E!
    # Since Q_O used divisors of 2^6 * 3^4 * 5^2 * 7^2 * 11 * 13 * 17 (leaving 237 unused at 17,
    # and ALL of 5^3, 19, 2^7, 3^5, 23, ... unused!), let's test a smart schedule!
    # Wait: first check small primes that STILL have unused divisors, OR jump straight to fresh primes + powers!
    # Actually, let's check how many unused valid moduli each step adds BEFORE lifting!
    # Even better: try a clean schedule!
    # Wait: if we lift U=[1] (mod 2) by 19 (fresh!), ONLY 19*1 = 19 elements, and only d | 2 -> tiny pool.
    # Instead, build up smooth M first (3, 2, 5, 7, 11, 13, 17, 19, 23, ...) OR notice:
    # Even if a prime step has 0 new moduli, wait — if we lift by 3 with 0 new moduli, |U| multiplies by 3!
    # Better: check unused moduli at small M first!
    # Wait: which divisors of 2^6*3^4*5^2*7^2*11*13*17 are STILL UNUSED after System O?
    # Let's check!
    cand_primes = [3, 2, 5, 2, 3, 7, 2, 5, 3, 2, 11, 13, 2, 3, 7, 17, 19, 5, 2, 23, 3, 29, 31]
    for p in cand_primes:
        if not U:
            break
        # Check how many unused valid moduli this step would give
        pp_try = dict(pp)
        pp_try[p] = pp_try.get(p, 0) + 1
        pe = p ** pp_try[p]
        divs = get_divisors(pp_try)
        new_qs = [q for q in divs if q % pe == 0 and q >= 2 and q not in used_q and is_prime(2 * q + 1)]
        if len(U) * p > 500_000:
            print(f"  [Skip *{p}: N={len(U)*p:,} too large]", flush=True)
            break
        if len(new_qs) == 0:
            # Lift without calling C solver
            U = [u + j * M for u in U for j in range(p)]
            M *= p
            pp = pp_try
            schedule_E.append(p)
            print(f"[E Lift *{p:2d}^{pp[p]}] new_Q=   0 | |U|={len(U):6,d} | M={M:,}", flush=True)
            continue
        nw = 16 if len(U) * p <= 150_000 else 8
        sw = 300 if len(U) * p <= 40_000 else (150 if len(U) * p <= 150_000 else 60)
        U, M, pp, new_congs, used_q = solve_sparse_stage(
            U, M, pp, p, used_q, forbid_q2=False, n_workers=nw, max_sweeps=sw
        )
        congs_E.extend(new_congs)
        schedule_E.append(p)

    if U:
        raise RuntimeError(f"System E did not finish! Remaining |U|={len(U)}")
    print(f"*** SYSTEM E SOLVED!! Total congs={len(congs_E)}, max_p={2*max(q for q,_ in congs_E)+1} ***", flush=True)
    return congs_E, schedule_E, M, pp


def build_minimal_cover_tree(congs: list[tuple[int, int]], prime_schedule: list[int]):
    """
    Build a pruned CoverTree by following prime_schedule, AND track which congruences
    are actually used in leaves (automatically pruning any unused congruences!).
    """
    # Precompute M at each stage and bucket congruences by the EARLIEST stage where q | M_stage
    M_stages = [1]
    for p in prime_schedule:
        M_stages.append(M_stages[-1] * p)

    congs_by_stage = [[] for _ in range(len(M_stages))]
    for q, r in congs:
        r_norm = r % q
        placed = False
        for s_idx, M_s in enumerate(M_stages):
            if M_s % q == 0:
                congs_by_stage[s_idx].append((q, r_norm))
                placed = True
                break
        if not placed:
            raise ValueError(f"Modulus q={q} does not divide M_final={M_stages[-1]}")
    # Sort each stage's congruences smallest q first
    for lst in congs_by_stage:
        lst.sort()

    used_congs = set()
    node_count = 0
    leaf_count = 0

    # Iterative tree construction to avoid recursion limits and allow clean counting
    # Actually depth <= 30, recursion is totally fine and super fast!
    def rec(stage: int, M_cur: int, rem: int):
        nonlocal node_count, leaf_count
        node_count += 1
        for q, r in congs_by_stage[stage]:
            if rem % q == r:
                leaf_count += 1
                used_congs.add((q, r))
                return {"leaf": [q, r]}
        if stage >= len(prime_schedule):
            raise RuntimeError(f"Uncovered leaf at stage {stage}: rem={rem} mod M={M_cur}")
        k = prime_schedule[stage]
        children = [rec(stage + 1, M_cur * k, rem + j * M_cur) for j in range(k)]
        return {"split": children}

    tree = rec(0, 1, 0)
    return tree, sorted(used_congs), node_count, leaf_count


def build_adaptive_cover_tree(congs: list[tuple[int, int]]):
    """
    Build a super-compact CoverTree by choosing the best prime split k at EACH node independently!
    At node (M_cur, rem) with compatible congruences C_active = [(q, r, q_eff)]:
    - If any congruence has q_eff == 1: immediately return leaf!
    - Otherwise, score each prime p dividing any q_eff by:
        (number of congruences with q_eff == p) * 1000 + sum_{p | q_eff} (1.0 / q_eff)
      Wait: dividing by p! Actually we want to maximize density unlocked per child, OR prefer small p
      when density unlocked is high: score(p) = (sum_{p | q_eff} (1.0 / q_eff)) / (p ** 0.35),
      with huge bonus for any q_eff == p (immediate leaf kill!).
    """
    # Pre-factor every q into its prime factors
    all_primes_of = {}
    for q, _ in congs:
        if q not in all_primes_of:
            all_primes_of[q] = [p for p, _ in factorize(q)]

    used_congs = set()
    node_count = 0
    leaf_count = 0

    init_active = [(q, r % q, q) for q, r in congs]

    def rec(M_cur: int, rem: int, active: list[tuple[int, int, int]]):
        nonlocal node_count, leaf_count
        node_count += 1
        # Check for immediate leaf (q_eff == 1)
        for q, r, q_eff in active:
            if q_eff == 1:
                leaf_count += 1
                used_congs.add((q, r))
                return {"leaf": [q, r]}

        if not active:
            raise RuntimeError(f"Uncovered leaf at rem={rem} mod M={M_cur}!")

        # Score candidate primes p dividing q_eff of active congruences
        # Also if min(q_eff) is prime, splitting by min(q_eff) is almost always optimal!
        scores = {}
        imm_kills = {}
        for q, r, q_eff in active:
            inv = 1.0 / q_eff
            for p in all_primes_of[q]:
                if q_eff % p == 0:
                    scores[p] = scores.get(p, 0.0) + inv
                    if q_eff == p:
                        imm_kills[p] = imm_kills.get(p, 0) + 1

        # Choose prime p maximizing (imm_kills[p] / p + scores[p]) / (p ** 0.5)
        best_p = max(scores.keys(), key=lambda p: (imm_kills.get(p, 0) / p + scores[p]) / (p ** 0.5))

        children = []
        next_M = M_cur * best_p
        for j in range(best_p):
            child_rem = rem + j * M_cur
            # Filter active congruences compatible with child_rem (mod next_M)
            child_active = []
            for q, r, q_eff in active:
                if q_eff % best_p == 0:
                    # Need child_rem ≡ r (mod gcd(next_M, q))!
                    # Since rem ≡ r (mod gcd(M_cur, q)) already held, gcd(next_M, q) = best_p * gcd(M_cur, q)
                    g_new = q // (q_eff // best_p)
                    if child_rem % g_new == r % g_new:
                        child_active.append((q, r, q_eff // best_p))
                else:
                    # gcd(next_M, q) == gcd(M_cur, q), so still compatible with same q_eff!
                    child_active.append((q, r, q_eff))
            children.append(rec(next_M, child_rem, child_active))
        return {"split": children}

    tree = rec(1, 0, init_active)
    return tree, sorted(used_congs), node_count, leaf_count


def try_greedy_tree_order(congs: list[tuple[int, int]], pp: dict):
    """Compare smooth schedules + adaptive per-node CoverTree and return the smallest tree!"""
    base_order2 = [2, 3, 2, 3, 5, 2, 7, 2, 3, 5, 11, 2, 13, 3, 2, 7, 17, 5, 2, 3, 19, 2, 23, 7, 5, 3, 29, 31]
    base_order3 = [3, 2, 3, 2, 5, 2, 7, 2, 3, 5, 11, 2, 13, 3, 2, 7, 17, 5, 2, 3, 19, 2, 23, 7, 5, 3, 29, 31]

    def make_sched(base_order):
        rem_pp = dict(pp)
        sc = []
        for p in base_order:
            if rem_pp.get(p, 0) > 0:
                sc.append(p)
                rem_pp[p] -= 1
        for p in sorted(rem_pp.keys()):
            while rem_pp[p] > 0:
                sc.append(p)
                rem_pp[p] -= 1
        return sc

    best = None
    for name, sc in [("smooth-2first", make_sched(base_order2)), ("smooth-3first", make_sched(base_order3))]:
        tree, used_c, nc, lc = build_minimal_cover_tree(congs, sc)
        print(f"  Tree order '{name}': nodes={nc:,}, leaves={lc:,}, used_congs={len(used_c)}/{len(congs)}", flush=True)
        if best is None or nc < best[2]:
            best = (tree, used_c, nc, lc, sc)

    t0 = time.time()
    tree_a, used_a, nc_a, lc_a = build_adaptive_cover_tree(congs)
    print(f"  Tree order 'adaptive' ({time.time()-t0:.2f}s): nodes={nc_a:,}, leaves={lc_a:,}, used_congs={len(used_a)}/{len(congs)}", flush=True)
    if nc_a < best[2]:
        best = (tree_a, used_a, nc_a, lc_a, None)
    return best


def main():
    raw_O_path = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_raw.json"
    with open(raw_O_path, "r") as f:
        raw_O = json.load(f)
    congs_O = [(int(q), int(a)) for q, a in raw_O["congs"]]
    pp_O = {int(k): int(v) for k, v in raw_O["pp"].items()}
    print(f"Loaded System O: {len(congs_O)} congs, pp={pp_O}", flush=True)

    print("\nOptimizing CoverTree for System O (also pruning unused congruences)...", flush=True)
    tree_O, pruned_O, nc_O, lc_O, sc_O = try_greedy_tree_order(congs_O, pp_O)
    used_O = {q for q, _ in pruned_O}
    print(f"System O pruned: {len(pruned_O)} congs, {nc_O:,} tree nodes, {lc_O:,} leaves", flush=True)

    # Solve System E avoiding ONLY the actually-used moduli of System O!
    congs_E, sc_E_raw, M_E, pp_E = solve_system_E(used_O)

    print("\nOptimizing CoverTree for System E (also pruning unused congruences)...", flush=True)
    # Also test exact sc_E_raw
    tree_E, pruned_E, nc_E, lc_E, sc_E = try_greedy_tree_order(congs_E, pp_E)
    tree_Er, pruned_Er, nc_Er, lc_Er, _ = (*build_minimal_cover_tree(congs_E, sc_E_raw), sc_E_raw)
    print(f"  Tree order 'raw-E': nodes={nc_Er:,}, leaves={lc_Er:,}, used_congs={len(pruned_Er)}/{len(congs_E)}", flush=True)
    if nc_Er < nc_E:
        tree_E, pruned_E, nc_E, lc_E, sc_E = tree_Er, pruned_Er, nc_Er, lc_Er, sc_E_raw

    print(f"\nBuilding Pratt primality certificates...", flush=True)
    all_primes = [2 * q + 1 for q, _ in pruned_O] + [2 * q + 1 for q, _ in pruned_E]
    base_primes = build_base_primes_and_certs(all_primes)
    print(f"  base_primes count: {len(base_primes)}", flush=True)

    def format_congs(clist):
        out = []
        for q, r in sorted(clist, key=lambda x: x[0]):
            p = 2 * q + 1
            facs = factorize(p - 1)
            a = find_lucas_witness(p, facs)
            out.append({
                "q": q,
                "r": r % q,
                "a": a,
                "factors": [[pr, ex] for pr, ex in facs],
            })
        return out

    even_congs_json = format_congs(pruned_E)
    odd_congs_json = format_congs(pruned_O)

    sol = {
        "problem": "Erdos #273",
        "summary": {
            "total_congruences": len(even_congs_json) + len(odd_congs_json),
            "even_congruences": len(even_congs_json),
            "odd_congruences": len(odd_congs_json),
            "even_tree_nodes": nc_E,
            "odd_tree_nodes": nc_O,
            "max_prime": max(all_primes),
            "min_prime": min(all_primes),
            "base_primes_count": len(base_primes),
        },
        "base_primes": base_primes,
        "even_congs": even_congs_json,
        "odd_congs": odd_congs_json,
        "even_tree": tree_E,
        "odd_tree": tree_O,
    }

    out_path = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\solution_273.json"
    with open(out_path, "w") as f:
        json.dump(sol, f)
    print(f"\nSaved {out_path}!", flush=True)
    print("Summary:", json.dumps(sol["summary"], indent=2), flush=True)

    print("\nRunning independent zero-trust verification...", flush=True)
    verify_solution_json(out_path, stress_count=500_000)


if __name__ == "__main__":
    main()
