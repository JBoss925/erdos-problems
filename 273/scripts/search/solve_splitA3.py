r"""Attack @theory-273's Section A #3 P^+(q) Split AND Pool E-A with optimal *17/*19-FIRST sparse order!

Section A #3:
  Pool E: {2} U {6, 8, 18, 36} U {q : P^+(q) in {7, 11, 17, 23, 31, 41, 47, ...}}  (eta_E = 1.3743, S_E = 1.7739!)
  Pool O: ALL remaining Q \ {2} (even BEFORE recycling unused Pool E moduli, eta_O = 1.0202!)

Also tests Pool E-A (eta_E = 1.6084, S_E = 1.9372) with *19 BEFORE *2^5/*3^4/*7^2!
"""
import json
import math
import time
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import max_prime_factor, get_reduced_moduli, run_sparse_bls_weighted
from test_KE_and_order import solve_flat_custom
from solve_complete_273 import build_adaptive_cover_tree
from solve_E_high_margin import make_pool_EA_pred, prune_smallest_first


def make_pool_A3_pred():
    """E: {6, 8, 18, 36} + P^+(q) in {7, 11, 17, 23, 31, 41, 47, 59}"""
    E_primes = {7, 11, 17, 23, 31, 41, 47, 59}
    def pred(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        if q in (6, 8, 18, 36):
            return True
        mp = max_prime_factor(q)
        return mp in E_primes
    return pred


def try_sparse_schedules(name, U0, M0, pp0, ch0_all, used0, pred, schedules):
    """Try multiple sparse extension schedules starting from the SAME flat BLS result!"""
    for sc_name, ext_list in schedules:
        print(f"\n  --- [{name}] Trying sparse schedule '{sc_name}': {ext_list} ---", flush=True)
        U = list(U0)
        M = M0
        pp = dict(pp0)
        all_ch = list(ch0_all)
        used = set(used0)
        for p in ext_list:
            if not U:
                break
            if len(U) * p > 1_000_000:
                print(f"    Stopping before *{p}: N={len(U)*p:,}", flush=True)
                break
            U_lifted = [u + j * M for u in U for j in range(p)]
            M_new = M * p
            pp_new = dict(pp)
            pp_new[p] = pp_new.get(p, 0) + 1
            new_eff = get_reduced_moduli(2, pp_new, used, pred)
            if not new_eff:
                U, M, pp = U_lifted, M_new, pp_new
                print(f"    [Lift *{p}^{pp[p]}] Q=0 | unc={len(U):,}", flush=True)
                continue
            bw = np.ones(len(U_lifted), dtype=np.uint32)
            U, ch = run_sparse_bls_weighted(U_lifted, new_eff, bw, n_workers=16, max_sweeps=220, tag=f"*{p}^{pp_new[p]}")
            M, pp = M_new, pp_new
            all_ch.extend(ch)
            used |= {oq for _, _, oq in ch}
        if not U:
            print(f"  *** [{name}] SCHEDULE '{sc_name}' HIT EXACT ZERO!! ***", flush=True)
            return all_ch
    return None


def attack_pool(name, pred, pp0, M0, schedules, save_name):
    eff0 = get_reduced_moduli(2, pp0, {2}, pred)
    qs0 = [m for m, _ in eff0]
    print(f"\n======================================================================", flush=True)
    print(f"ATTACKING {name} at M0={M0:,} (|Q|={len(eff0)}, S_eff={sum(1/m for m in qs0):.4f})", flush=True)
    print(f"======================================================================", flush=True)
    U0, ch0_raw = solve_flat_custom(M0, qs0, n_workers=16, max_sweeps=350)
    ch0_all = [(m, a, oq) for (m, oq), (_, a) in zip(eff0, ch0_raw)]
    used0 = {2} | {oq for _, oq in eff0}

    sol_ch = try_sparse_schedules(name, U0, M0, pp0, ch0_all, used0, pred, schedules)
    if sol_ch is None:
        return None
    congs_E = [(2, 0)] + [(oq, (2 * a + 1) % oq) for _, a, oq in sol_ch]
    pruned_E = prune_smallest_first(congs_E, max_test=150)
    tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(pruned_E)
    used_E = {q for q, _ in pruned_E}
    S_raw = sum(1.0 / q for q, _ in pruned_E if q != 2)
    print(f"\n*** {name} SOLVED!! pruned={len(pruned_E)} (from {len(congs_E)}), tree={nc_E:,} nodes, raw_cost_O={S_raw:.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,} ***", flush=True)
    print(f"  Smallest 20 q used by E: {sorted(used_E)[:20]}", flush=True)
    with open(rf"C:\Users\jagge\.t3\projects\erdos-558\273\data\{save_name}", "w") as f:
        json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)
    return pruned_E, tree_E, nc_E


if __name__ == "__main__":
    # 1. Pool E-A (S_eff = 1.6609 at 982,800) with *19 FIRST!
    res_EA = attack_pool(
        "Pool E-A", make_pool_EA_pred(),
        {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}, 982_800,
        [
            ("19-first", [19, 2, 3, 2, 7, 5, 29, 2, 3, 37]),
            ("29-first", [29, 2, 3, 2, 7, 19, 5, 37]),
            ("2-then-19", [2, 19, 3, 2, 7, 5, 29, 37]),
        ],
        "system_E_poolEA.json"
    )
    # 2. Section A #3 (E: {6,8,18,36} + P+ in {7,11,17,23,31})!
    res_A3 = attack_pool(
        "Pool A3", make_pool_A3_pred(),
        {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}, 831_600,
        [
            ("17-first", [17, 2, 3, 2, 7, 5, 23, 2, 3, 31]),
            ("2-then-17", [2, 17, 3, 2, 7, 5, 23, 31]),
            ("13-then-17", [13, 17, 2, 3, 7, 23]),
        ],
        "system_E_poolA3.json"
    )
