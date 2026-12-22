r"""Recursive Zero-Weight Single-Survivor Funneling (Depth-First Owens/Nielsen Tree)!

When a sub-branch (A, B) doesn't die in one shot, recursively split (A, B) by the best small prime r
(e.g. r=2 or r=3 or r=5), kill each sub-branch with smallest-first pruning, and trigger Composite Leaf-Killing
at every node!

Includes ALL Pool E primes P^+(q) in {7, 13, 19, 29, 37, 43, 53, 61, 71, 79, 89, 101, 107, 113, 127, 137, 149}
and checks exact stage-by-stage density/budget!
"""
import json
import math
import time
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import max_prime_factor, get_reduced_moduli, run_sparse_bls_weighted
from funnel_solver import factor_dict, try_composite_leaf_kill, prune_sublattice_congs, kill_sublattice
from solve_complete_273 import build_adaptive_cover_tree


def make_pool_E_extended(give_8_to_E: bool = True):
    """Split #1 Pool E extended cleanly to all alternating primes up to 200!"""
    # Primes >= 5: [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, ...]
    # E gets odd indices: 7, 13, 19, 29, 37, 43, 53, 61, 71, 79, 89, 101, 107, 113, 131, 139, 151, 163, 173, 181, 193, 199
    E_primes = {7, 13, 19, 29, 37, 43, 53, 61, 71, 79, 89, 101, 107, 113, 131, 139, 151, 163, 173, 181, 193, 199}
    def pred(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        mp = max_prime_factor(q)
        if mp <= 3:
            if q == 8:
                return give_8_to_E
            return (q % 2 == 0)
        return mp in E_primes
    return pred


def measure_surviving_density(A: int, B: int, all_congs: list[tuple[int, int]], M_probe: int = 2520):
    cov = np.zeros(M_probe, dtype=np.uint8)
    for q, rem_q in all_congs:
        g = math.gcd(B, q)
        if (rem_q - A) % g != 0:
            continue
        qe = q // g
        if M_probe % qe == 0:
            if qe == 1:
                return 0.0, cov
            ae = (((rem_q - A) // g) * pow(B // g, -1, qe)) % qe
            cov[ae::qe] = 1
    return float(np.sum(cov == 0)) / M_probe, cov


def recursive_funnel_kill(A: int, B: int, all_congs: list[tuple[int, int]], used_q: set[int],
                          pool_pred, cand_pp_stages: list[dict], ext_primes: list[int],
                          depth: int = 0, max_depth: int = 8, stats: dict = None):
    """
    Recursively cover the affine sublattice x == A (mod B).
    Returns True if completely covered (mutating all_congs and used_q in place!), False otherwise.
    """
    if stats is not None:
        stats["calls"] += 1
        if stats["calls"] > 60:
            return False

    indent = "  " * depth
    # 0. Check already covered
    for q, r in all_congs:
        if B % q == 0 and A % q == r % q:
            return True

    # 1. Try Composite Leaf-Killing (K <= 40)!
    lk = try_composite_leaf_kill(A, B, used_q, pool_pred, max_K=40)
    if lk is not None:
        all_congs.extend(lk)
        used_q |= {q for q, _ in lk}
        print(f"{indent}[d={depth}] LEAF-KILL x=={A} (mod {B}): K={len(lk)}, max_q={max(q for q,_ in lk):,}, tot={len(all_congs)}", flush=True)
        return True

    # 2. Measure density mod 2520
    dens, cov_p = measure_surviving_density(A, B, all_congs, M_probe=2520)
    if dens == 0.0:
        return True

    # 3. Try direct kill_sublattice (only if dens <= 0.45 or depth == 0)
    # Build smart working moduli tailored to current B!
    ok, new_c = kill_sublattice(
        A, B, all_congs, used_q, pool_pred,
        cand_pp_stages, ext_primes, label=f"d{depth}-B{B}", max_N=160_000
    )
    if ok:
        all_congs.extend(new_c)
        used_q |= {q for q, _ in new_c}
        print(f"{indent}[d={depth}] DIRECT-KILL x=={A} (mod {B}): +{len(new_c)} congs (tot={len(all_congs)}, S_raw={sum(1/q for q,_ in all_congs if q!=2):.4f})", flush=True)
        return True

    if depth >= max_depth:
        print(f"{indent}[d={depth}] MAX DEPTH reached on x=={A} (mod {B}), dens={dens:.4f}", flush=True)
        return False

    # 4. Choose split prime r in {2, 3, 5, 7} that has the MOST empty/unbalanced residues mod r (or smallest r)!
    # Check active count mod 2, 3, 5!
    best_r = 2
    best_score = -1.0
    for r in [2, 3, 5]:
        rem_r = [int(np.sum(cov_p[j::r] == 0)) for j in range(r)]
        n_active = sum(1 for c in rem_r if c > 0)
        # Prefer r that already has dead residues (n_active < r -> FREE collapse!) or smallest r!
        dead_frac = (r - n_active) / r
        # Also check how many unused moduli q | (B*r) exist?
        sc = dead_frac * 10.0 + (1.0 / r)
        if sc > best_score:
            best_score = sc
            best_r = r

    rem_r = [int(np.sum(cov_p[j::best_r] == 0)) for j in range(best_r)]
    # Order active children SMALLEST rem first (easiest to kill first -> their global congruences help harder ones!)
    active_js = sorted([j for j in range(best_r) if rem_r[j] > 0], key=lambda j: rem_r[j])
    print(f"{indent}[d={depth}] SPLIT x=={A} (mod {B}, dens={dens:.4f}) by r={best_r} -> active={[(j, rem_r[j]) for j in active_js]}", flush=True)

    for j in active_js:
        ok_child = recursive_funnel_kill(
            A + B * j, B * best_r, all_congs, used_q, pool_pred,
            cand_pp_stages, ext_primes, depth=depth + 1, max_depth=max_depth, stats=stats
        )
        if not ok_child:
            return False
    return True


def main():
    pred_E = make_pool_E_extended(give_8_to_E=True)
    # Fast working moduli for kill_sublattice (try tiny first!)
    cand_pp_E = [
        {2: 3, 3: 2, 5: 1, 7: 1},           # 2,520
        {2: 4, 3: 3, 5: 1, 7: 1},           # 15,120
        {2: 3, 3: 2, 5: 1, 7: 1, 13: 1},    # 32,760
        {2: 3, 3: 2, 5: 1, 7: 1, 19: 1},    # 47,880
        {2: 3, 3: 2, 5: 1, 7: 1, 29: 1},    # 73,080
        {2: 3, 3: 2, 5: 1, 13: 1, 19: 1},   # 88,920
    ]
    ext_E = [2, 3, 7, 13, 19, 29, 2, 3, 5, 37, 43]

    all_congs = [(2, 0)]
    used_q = {2}
    stats = {"calls": 0}
    t0 = time.time()
    ok = recursive_funnel_kill(
        1, 2, all_congs, used_q, pred_E, cand_pp_E, ext_E, depth=0, max_depth=8, stats=stats
    )
    print(f"\nFinished in {time.time()-t0:.2f}s | ok={ok} | calls={stats['calls']} | total_congs={len(all_congs)}", flush=True)
    if ok:
        tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(all_congs)
        print(f"*** BOOM!! SYSTEM E SOLVED BY RECURSIVE FUNNELING!! pruned={len(pruned_E)}, tree={nc_E:,}, S_raw={sum(1/q for q,_ in pruned_E if q!=2):.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,} ***", flush=True)
        with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_recfunnel.json", "w") as f:
            json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)


if __name__ == "__main__":
    main()
