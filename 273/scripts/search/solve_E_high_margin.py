r"""Solve System E FIRST inside high-margin Pool E-A (eta_E = 1.6084, S_E = 1.9372!),
which touches ZERO odd 5-smooth moduli (3, 5, 9, 15, ...) and ZERO {11, 17, 23, 31}-multiples!
Then prune System E SMALLEST-MODULUS-FIRST to minimize cost to System O,
check exact remaining S_O and eta_O of Q \ Q_E_pruned, and immediately attack System O!
"""
import json
import math
import time
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import max_prime_factor, get_reduced_moduli, run_sparse_bls_weighted
from test_KE_and_order import solve_flat_custom
from solve_complete_273 import build_adaptive_cover_tree


def make_pool_EA_pred():
    """
    Pool E-A from @theory-273's test_pmax_partition.py (eta_E = 1.6084, S_E = 1.9372):
      - All {2, 3, 5, 7, 13, 19, 29}-smooth q >= 3 with 2q+1 prime,
      - EXCEPT on 5-smooth (P^+(q) <= 5), ONLY keep (6 | q) or q in {8, 20} (100% EVEN!
        Leaves ALL odd 5-smooth {3, 5, 9, 15, 45, 75, 81, ...} AND {48, 50, 96, 120, ...} for System O!).
      - Also allows 37, 43 as backup primes if needed (disjoint from O's {11, 17, 23, 31, 41}!).
    """
    allowed_p = {2, 3, 5, 7, 13, 19, 29, 37, 43}
    def pred(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        # Check all prime factors in allowed_p
        tmp = q
        mp = 1
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                if d not in allowed_p:
                    return False
                mp = d
                while tmp % d == 0:
                    tmp //= d
            d += 1 if d == 2 else 2
        if tmp > 1:
            if tmp not in allowed_p:
                return False
            mp = tmp
        if mp <= 5:
            return (q % 6 == 0) or (q in (8, 20))
        return True
    return pred


def prune_smallest_first(congs: list[tuple[int, int]], max_test: int = 200) -> list[tuple[int, int]]:
    """
    Drop redundant congruences from a COMPLETE covering system of Z, testing SMALLEST q FIRST
    (excluding q=2 if present) using fast adaptive CoverTree check!
    """
    # Pre-factor all q
    all_p = {}
    for q, _ in congs:
        if q not in all_p:
            x = q; ps = []; d = 2
            while d * d <= x:
                if x % d == 0:
                    ps.append(d)
                    while x % d == 0: x //= d
                d += 1 if d == 2 else 2
            if x > 1: ps.append(x)
            all_p[q] = ps

    def covers_Z(clist):
        active = [(q, r % q, q) for q, r in clist]
        stack = [(1, 0, active)]
        nodes = 0
        while stack:
            Mc, rem, act = stack.pop()
            nodes += 1
            if nodes > 500_000:
                return False  # safety bailout
            if any(qe == 1 for _, _, qe in act):
                continue
            if not act:
                return False
            # Pick prime maximizing immediate kills / density
            scores = {}
            imm = {}
            for q, _, qe in act:
                inv = 1.0 / qe
                for p in all_p[q]:
                    if qe % p == 0:
                        scores[p] = scores.get(p, 0.0) + inv
                        if qe == p:
                            imm[p] = imm.get(p, 0) + 1
            best_p = max(scores.keys(), key=lambda p: (imm.get(p, 0) / p + scores[p]) / (p ** 0.5))
            next_M = Mc * best_p
            for j in range(best_p):
                crem = rem + j * Mc
                cact = []
                for q, r, qe in act:
                    if qe % best_p == 0:
                        g_new = q // (qe // best_p)
                        if (crem - r) % g_new == 0:
                            cact.append((q, r, qe // best_p))
                    else:
                        cact.append((q, r, qe))
                stack.append((next_M, crem, cact))
        return True

    # First run adaptive tree once to drop any totally unused congruences in 0.05s
    _, cur, _, _ = build_adaptive_cover_tree(congs)
    cur = sorted(cur, key=lambda x: x[0])
    dropped = []
    i = 0
    tested = 0
    while i < len(cur) and tested < max_test:
        q, r = cur[i]
        if q == 2:
            i += 1
            continue
        tested += 1
        trial = cur[:i] + cur[i+1:]
        if covers_Z(trial):
            dropped.append(q)
            cur = trial
        else:
            i += 1
    print(f"  Smallest-first prune dropped {len(dropped)} small moduli: {dropped[:25]}", flush=True)
    return cur


def main():
    pred_EA = make_pool_EA_pred()
    # Start flat at M_z = 2^4 * 3^3 * 5^2 * 7 * 13 = 982,800 (under 1M!)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}
    M = 982_800
    eff0 = get_reduced_moduli(2, pp, {2}, pred_EA)
    qs0 = [m for m, _ in eff0]
    print(f"=== Solving System E in Pool E-A at M0={M:,}: |Q|={len(eff0)}, S_eff={sum(1/m for m in qs0):.4f} ===", flush=True)
    U, ch0_raw = solve_flat_custom(M, qs0, n_workers=16, max_sweeps=400)
    all_chosen = [(m, a, oq) for (m, oq), (_, a) in zip(eff0, ch0_raw)]
    used_q = {2} | {oq for _, oq in eff0}

    # Extend by power lifts + 19, 29!
    for p in [2, 3, 7, 2, 5, 19, 2, 3, 29, 37]:
        if not U:
            break
        if len(U) * p > 900_000:
            print(f"  Stopping before *{p}: N={len(U)*p:,}", flush=True)
            break
        U_lifted = [u + j * M for u in U for j in range(p)]
        M_new = M * p
        pp_new = dict(pp)
        pp_new[p] = pp_new.get(p, 0) + 1
        new_eff = get_reduced_moduli(2, pp_new, used_q, pred_EA)
        if not new_eff:
            U, M, pp = U_lifted, M_new, pp_new
            continue
        bw = np.ones(len(U_lifted), dtype=np.uint32)
        U, ch = run_sparse_bls_weighted(U_lifted, new_eff, bw, n_workers=16, max_sweeps=220, tag=f"*{p}^{pp_new[p]}")
        M, pp = M_new, pp_new
        all_chosen.extend(ch)
        used_q |= {oq for _, _, oq in ch}

    if U:
        print(f"Pool E-A did not finish! Remaining |U|={len(U):,}", flush=True)
        return

    congs_E = [(2, 0)] + [(oq, (2 * a + 1) % oq) for _, a, oq in all_chosen]
    print(f"\n*** BOOM!! SYSTEM E SOLVED IN POOL E-A!! raw={len(congs_E)} congs ***", flush=True)
    pruned_E = prune_smallest_first(congs_E, max_test=150)
    tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(pruned_E)
    used_E = {q for q, _ in pruned_E}
    S_raw_cost = sum(1.0 / q for q, _ in pruned_E if q != 2)
    S_odd_cost = sum(1.0 / q for q, _ in pruned_E if q % 2 == 1)
    S_even_cost = sum(1.0 / q for q, _ in pruned_E if q % 2 == 0 and q != 2)
    print(f"  Pruned System E: {len(pruned_E)} congs, tree={nc_E:,} nodes, max_p={max(2*q+1 for q,_ in pruned_E):,}")
    print(f"  Raw cost to System O: {S_raw_cost:.4f} (odd={S_odd_cost:.4f}, even={S_even_cost:.4f})")
    print(f"  Smallest 20 q used by E: {sorted(used_E)[:20]}", flush=True)
    with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_poolEA.json", "w") as f:
        json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)

    # Check exact remaining S_O for System O in M_O = 2^4*3^3*5^2*7*11 = 831,600 and higher!
    pp_O = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M_O = 831_600
    qs_O0 = sorted([q for q in get_divisors(pp_O) if q >= 3 and q not in used_E and is_prime(2 * q + 1)])
    print(f"\n=== NOW ATTACKING SYSTEM O ON EXACT COMPLEMENT Q \\ Q_E (M0={M_O:,}, |Q|={len(qs_O0)}, S_O={sum(1/q for q in qs_O0):.4f}) ===", flush=True)
    U_O, congs_O = solve_flat_custom(M_O, qs_O0, n_workers=16, max_sweeps=400)
    used_O = set(used_E) | set(qs_O0)
    for p in [2, 13, 3, 2, 7, 17, 5, 23, 2, 19, 3, 29, 31]:
        if not U_O:
            break
        if len(U_O) * p > 900_000:
            print(f"  Stopping O before *{p}: N={len(U_O)*p:,}", flush=True)
            break
        U_lifted = [u + j * M_O for u in U_O for j in range(p)]
        M_new = M_O * p
        pp_new = dict(pp_O)
        pp_new[p] = pp_new.get(p, 0) + 1
        pe = p ** pp_new[p]
        new_qs = sorted([q for q in get_divisors(pp_new) if q % pe == 0 and q >= 3 and q not in used_O and is_prime(2 * q + 1)])
        if not new_qs:
            U_O, M_O, pp_O = U_lifted, M_new, pp_new
            continue
        bw = np.ones(len(U_lifted), dtype=np.uint32)
        U_O, ch = run_sparse_bls_weighted(U_lifted, [(q, q) for q in new_qs], bw, n_workers=16, max_sweeps=220, tag=f"O*{p}^{pp_new[p]}")
        M_O, pp_O = M_new, pp_new
        for _, a, q in ch:
            congs_O.append((q, a))
            used_O.add(q)
    if not U_O:
        tree_O, pruned_O, nc_O, lc_O = build_adaptive_cover_tree(congs_O)
        print(f"\n*** JACKPOT!! FULL ERDŐS #273 SOLVED!! E={len(pruned_E)} ({nc_E:,}), O={len(pruned_O)} ({nc_O:,}) ***", flush=True)


if __name__ == "__main__":
    main()
