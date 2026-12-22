"""Recursive Branch-and-Prune BLS Solver!

Key innovations:
1. Prune every solved branch by testing removal of congruences SMALLEST-MODULUS-FIRST,
   returning every unneeded small modulus back to the global pool!
2. When a branch doesn't close easily at current modulus, split it into sub-branches
   (e.g. mod 2, mod 3, mod 5) and solve each sub-branch with BLS + smallest-first pruning!
3. Track exact S_used and remaining pool!
"""
import time
import numpy as np
from hierarchical_bls import is_prime, get_divisors
from rg_solver import cover_branch_sparse
from solve_complete_273 import build_adaptive_cover_tree


def prune_branch_congs(U_init: list[int], M_init: int, congs: list[tuple[int, int]]) -> list[tuple[int, int]]:
    """
    Prune redundant congruences covering U_init (mod M_init), testing SMALLEST q FIRST
    so valuable small moduli are freed whenever larger moduli already cover U_init!
    Note: works exact if lcm(congs) | M_check. We compute M_check = lcm(M_init, lcm(congs)).
    Actually, if M_check is huge, use CoverTree! Even better: build adaptive CoverTree on U_init!
    """
    import math
    # Build exact coverage check via adaptive CoverTree restricted to U_init!
    # Wait: if we want to check whether `subset` covers ALL of U_init (mod M_init),
    # we can simply run a fast recursive check on each u in U_init — wait: if U_init is a single
    # residue class r0 (mod m0), checking whether `subset` covers r0 (mod m0) takes < 1ms!
    # For general U_init (a list of residues mod M_init), let's first compress U_init or check with
    # a recursive tree starting from the roots U_init (mod M_init)!
    all_primes_of = {}
    for q, _ in congs:
        if q not in all_primes_of:
            # factorize q
            x = q
            ps = []
            d = 2
            while d * d <= x:
                if x % d == 0:
                    ps.append(d)
                    while x % d == 0:
                        x //= d
                d += 1 if d == 2 else 2
            if x > 1:
                ps.append(x)
            all_primes_of[q] = ps

    def covers_all_U(cong_list):
        # Check if every u in U_init (mod M_init) is covered by cong_list
        # Pre-filter per root? Fast if len(U_init) is small (e.g. 1 residue class mod m0!)
        for u0 in U_init:
            active = []
            for q, r in cong_list:
                g = math.gcd(M_init, q)
                if (u0 - r) % g == 0:
                    active.append((q, r, q // g))
            # Check recursively
            stack = [(M_init, u0, active)]
            while stack:
                Mc, rem, act = stack.pop()
                if any(qe == 1 for _, _, qe in act):
                    continue
                if not act:
                    return False
                # Pick smallest prime dividing min(qe)
                min_qe = min(qe for _, _, qe in act)
                p = all_primes_of[next(q for q, _, qe in act if qe == min_qe)][0]
                for q, _, qe in act:
                    if qe == min_qe:
                        for pr in all_primes_of[q]:
                            if qe % pr == 0:
                                p = pr
                                break
                        break
                next_M = Mc * p
                for j in range(p):
                    crem = rem + j * Mc
                    cact = []
                    for q, r, qe in act:
                        if qe % p == 0:
                            g_new = q // (qe // p)
                            if (crem - r) % g_new == 0:
                                cact.append((q, r, qe // p))
                        else:
                            cact.append((q, r, qe))
                    stack.append((next_M, crem, cact))
        return True

    # Sort congs SMALLEST q FIRST so we try to drop the most valuable small moduli first!
    cur = sorted(congs, key=lambda x: x[0])
    i = 0
    while i < len(cur):
        trial = cur[:i] + cur[i+1:]
        if covers_all_U(trial):
            cur = trial
        else:
            i += 1
    return cur


def test_KE_branch_prune():
    print("================ TESTING K_E (4k+1 prime) WITH SMALLEST-FIRST PRUNING ================", flush=True)
    pred = lambda k: is_prime(4 * k + 1)

    # First apply global small moduli that cover ALL branches cleanly:
    # (3, 0) -> kills 0 mod 3!
    # (4, 0) -> kills 0 mod 4!
    # Wait: what about (7, 0), (9, 1), (10, 1), (15, 2), ...?
    # Let's see! First try JUST (3, 0) and (4, 0), leaving 6 branches mod 12:
    #   {2, 10} (0 mod 2), {1, 7} (1 mod 6), {5, 11} (5 mod 6)!
    all_congs = [(3, 0), (4, 0)]
    used_k = {3, 4}

    # Solve each of the 6 mod-12 classes ONE BY ONE, starting from M_work = 75,600 (only 6,300 elements per class!)
    # AND after each class, prune SMALLEST k FIRST so small moduli return to the pool!
    # Even better: also pass `global_congs` (already chosen) to filter each next class!
    branches_mod12 = [2, 10, 1, 7, 5, 11]
    for r12 in branches_mod12:
        # Lift r12 (mod 12) to M_work = 2^4 * 3^3 * 5^2 * 7 = 75,600, filtering by all_congs dividing 75,600!
        pp0 = {2: 4, 3: 3, 5: 2, 7: 1}
        M0 = 75_600
        # Also include any prime already used? Just filter by congs dividing M0 first!
        c_div = [(k, a) for k, a in all_congs if M0 % k == 0]
        U = [x for x in range(r12, M0, 12) if all(x % k != a for k, a in c_div)]
        print(f"\n--- Branch {r12:2d} mod 12: |U|={len(U):,}/{M0:,} (used_k={len(used_k)}, S_used={sum(1/k for k,_ in all_congs):.4f}) ---", flush=True)
        if not U:
            print(f"  Already 100% covered!", flush=True)
            continue
        # Only offer moduli >= 7? No, offer ALL unused moduli, then prune smallest first!
        ok, raw_c, _ = cover_branch_sparse(
            U, M0, pp0, [11, 2, 13, 3, 2, 7, 17, 5, 19, 23, 29],
            pred, used_k, name=f"KE-{r12}m12", n_workers=12, max_sweeps=200
        )
        if not ok:
            print(f"FAILED on branch {r12} mod 12!", flush=True)
            return
        # Prune raw_c smallest-first! Notice we pass all_congs + raw_c? No, prune ONLY raw_c while keeping all_congs fixed!
        # Wait: since raw_c alone covered U (which was filtered by c_div), pruning raw_c on root [r12] mod 12 with c_div fixed!
        t_p = time.time()
        # Keep c_div as fixed background, prune raw_c smallest-first!
        cur_raw = sorted(raw_c, key=lambda x: x[0])
        # Build fast checker for r12 (mod 12) covered by c_div + trial!
        # Actually prune_branch_congs([r12], 12, ...) with c_div fixed:
        # Just run greedy reverse drop on cur_raw against U (at M_final)!
        # Wait: pruning on [r12] mod 12 using tree check is EXACT even if M_final is huge!
        kept = list(cur_raw)
        # Quick pre-prune: use build_adaptive_cover_tree? Let's use our exact tree check on [r12] mod 12!
        # Wait: build a quick helper with c_div fixed!
        import math
        all_p = {}
        for q, _ in c_div + kept:
            if q not in all_p:
                x = q; ps = []; d = 2
                while d * d <= x:
                    if x % d == 0:
                        ps.append(d)
                        while x % d == 0: x //= d
                    d += 1 if d == 2 else 2
                if x > 1: ps.append(x)
                all_p[q] = ps

        def covers_r12(trial_raw):
            active = []
            for q, r in c_div + trial_raw:
                g = math.gcd(12, q)
                if (r12 - r) % g == 0:
                    active.append((q, r, q // g))
            stack = [(12, r12, active)]
            while stack:
                Mc, rem, act = stack.pop()
                if any(qe == 1 for _, _, qe in act):
                    continue
                if not act:
                    return False
                min_qe = min(qe for _, _, qe in act)
                p = 2
                for q, _, qe in act:
                    if qe == min_qe:
                        for pr in all_p[q]:
                            if qe % pr == 0:
                                p = pr; break
                        break
                next_M = Mc * p
                for j in range(p):
                    crem = rem + j * Mc
                    cact = []
                    for q, r, qe in act:
                        if qe % p == 0:
                            g_new = q // (qe // p)
                            if (crem - r) % g_new == 0:
                                cact.append((q, r, qe // p))
                        else:
                            cact.append((q, r, qe))
                    stack.append((next_M, crem, cact))
            return True

        # Only test dropping the smallest 80 congruences (saves time if kept is large, frees all small moduli!)
        i = 0
        dropped = 0
        while i < len(kept) and i < 120:
            trial = kept[:i] + kept[i+1:]
            if covers_r12(trial):
                kept = trial
                dropped += 1
            else:
                i += 1
        print(f"  Pruned {r12}m12 in {time.time()-t_p:.2f}s: {len(raw_c)} -> {len(kept)} congs (dropped {dropped}), S_branch={sum(1/k for k,_ in kept):.4f}", flush=True)
        all_congs.extend(kept)
        used_k |= {k for k, _ in kept}

    tree, pruned, nc, lc = build_adaptive_cover_tree(all_congs)
    S_eff = sum(1.0 / k for k, _ in pruned)
    print(f"\n*** BOOM!! K_E COMPLETELY SOLVED!! pruned={len(pruned)} congs, tree={nc:,} nodes, S_eff={S_eff:.4f}, COST TO O={S_eff/2:.4f} ***", flush=True)


if __name__ == "__main__":
    test_KE_branch_prune()
