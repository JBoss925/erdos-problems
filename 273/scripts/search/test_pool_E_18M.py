"""Test High-Prime Low-Power Flat Base on Pool E (M_z = 2^3*3^2*5*7*13*19*29 = 18,050,760)
followed by TINY-MULTIPLIER power lifts (*2, *3, *5, *2, *7, *3, *2, *11, *17, *37)!
"""
import ctypes
import json
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import make_pool_E_pred, make_pool_O_pred, get_reduced_moduli, run_sparse_bls_weighted
from test_KE_and_order import solve_flat_custom
from solve_complete_273 import build_adaptive_cover_tree


def check_compact_bases():
    for give_8 in [True, False]:
        pred_E = make_pool_E_pred(give_8_to_E=give_8)
        for label, pp in [
            ("2^3*3^2*5*7*13*19*29", {2:3, 3:2, 5:1, 7:1, 13:1, 19:1, 29:1}),
            ("2^3*3^2*7*13*19*29*37", {2:3, 3:2, 7:1, 13:1, 19:1, 29:1, 37:1}),
            ("2^3*3^2*5*7*13*19*29*37", {2:3, 3:2, 5:1, 7:1, 13:1, 19:1, 29:1, 37:1}),
            ("2^4*3^3*5*7*13*19", {2:4, 3:3, 5:1, 7:1, 13:1, 19:1}),
        ]:
            M = 1
            for p, e in pp.items(): M *= p**e
            if M > 100_000_000:
                eff = get_reduced_moduli(2, pp, {2}, pred_E)
                print(f"Pool E (g8={str(give_8):5s}) {label:26s} M={M:12,d} | |Q|={len(eff):4d} | S_eff={sum(1/m for m,_ in eff):.4f}")
            else:
                eff = get_reduced_moduli(2, pp, {2}, pred_E)
                print(f"Pool E (g8={str(give_8):5s}) {label:26s} M={M:12,d} | |Q|={len(eff):4d} | S_eff={sum(1/m for m,_ in eff):.4f}")


def run_pool_E_18M(give_8=True):
    pred_E = make_pool_E_pred(give_8_to_E=give_8)
    pp = {2: 3, 3: 2, 5: 1, 7: 1, 13: 1, 19: 1, 29: 1}
    M = 18_050_760
    eff0 = get_reduced_moduli(2, pp, {2}, pred_E)
    qs0 = [m for m, _ in eff0]
    print(f"\n================ POOL E (give_8={give_8}) at M0={M:,} (|Q|={len(eff0)}, S_eff={sum(1/m for m in qs0):.4f}) ================", flush=True)
    # Run 6 workers x 50 sweeps (~35s with Barrett!)
    U, ch0_raw = solve_flat_custom(M, qs0, n_workers=6, max_sweeps=60)
    # Map ch0_raw back to (eff_m, a, orig_q)
    all_chosen = [(m, a, oq) for (m, oq), (_, a) in zip(eff0, ch0_raw)]
    used_q = {2} | {oq for _, oq in eff0}

    # Now TINY-MULTIPLIER power lifts: *2 (2^4), *3 (3^3), *2 (2^5), *5 (5^2), *3 (3^4), *7 (7^2), *2 (2^6), *11!
    for p in [2, 3, 2, 5, 3, 7, 2, 11, 2, 17, 37]:
        if not U:
            break
        if len(U) * p > 1_200_000:
            print(f"  Stopping before *{p}: N={len(U)*p:,}", flush=True)
            break
        U_lifted = [u + j * M for u in U for j in range(p)]
        M_new = M * p
        pp_new = dict(pp)
        pp_new[p] = pp_new.get(p, 0) + 1
        new_eff = get_reduced_moduli(2, pp_new, used_q, pred_E)
        if not new_eff:
            U, M, pp = U_lifted, M_new, pp_new
            continue
        bw = np.ones(len(U_lifted), dtype=np.uint32)
        U, ch = run_sparse_bls_weighted(U_lifted, new_eff, bw, n_workers=12, max_sweeps=150, tag=f"*{p}^{pp_new[p]}")
        M, pp = M_new, pp_new
        all_chosen.extend(ch)
        used_q |= {oq for _, _, oq in ch}

    if not U:
        congs_E = [(2, 0)]
        for eff_m, a, orig_q in all_chosen:
            r = (2 * a + 1) % orig_q
            congs_E.append((orig_q, r))
        tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(congs_E)
        S_cost = sum(1.0 / q for q, _ in pruned_E if q != 2)
        print(f"\n*** BOOM!! SYSTEM E SOLVED (give_8={give_8})!! pruned={len(pruned_E)} (from {len(congs_E)}), tree={nc_E:,}, cost_to_O={S_cost:.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,} ***", flush=True)
        with open(rf"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_18M_g8_{int(give_8)}.json", "w") as f:
            json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)
        return pruned_E
    return None


if __name__ == "__main__":
    check_compact_bases()
    run_pool_E_18M(give_8=True)
