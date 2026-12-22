r"""True Affine Change-of-Variables Renormalization-Group BLS Solver v2 for Erdős #273!

Fixes from v1:
1. Dynamically selects `keep_r = argmax count(y % lock_mod)` so we NEVER try to keep an empty class!
2. Introduces fresh Pool-E primes (19, 29, 37, 43) and Pool-O primes (17, 23, 31, 41) directly in
   each RG round so `avail_Q` jumps to 200-1000+ amplified moduli!
3. Tracks `U_y` directly across affine renormalizations (never rebuilds huge dense `cov[M_y]` when
   `M_y` is large; lifts ONLY `keepers` by the new round's extra prime factor!!).
"""
import ctypes
import json
import math
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import is_prime, get_divisors, build_sparse_csr
from cascade_solver import lib_sparse as lib_sparse_w
from solve_complete_273 import build_adaptive_cover_tree
from true_rg_solver import (
    max_prime_factor, make_pool_E_pred, make_pool_O_pred,
    get_reduced_moduli, run_sparse_bls_weighted
)


def solve_affine_rg_v2(name: str, A_init: int, B_init: int, init_congs: list[tuple[int, int]],
                       pool_pred, init_pp_y: dict, rounds: list[dict]):
    """
    Maintain exact surviving set U_y (mod M_y) on affine sublattice x = A + B * y.
    - Starts at M_y = prod init_pp_y, pre-filtered by init_congs.
    - Each round in `rounds`:
        * Optionally lifts U_y by `lift_primes` (e.g. [19] or [11, 19]) BEFORE solving!
        * Collects all unused moduli q in pool_pred whose reduced modulus q' = q // gcd(B, q) divides M_y!
        * If `lock_mod` is set: dynamically picks `keep_r = most_common(y % lock_mod)`!
          Runs weighted BLS putting weight `lock_wt` on (y % lock_mod != keep_r).
          If stragglers remain outside (keep_r mod lock_mod), kills ONLY stragglers via `strag_lifts`!
          Then renormalizes:
            A <- A + B * keep_r
            B <- B * lock_mod
            U_y <- [(y - keep_r) // lock_mod for y in keepers]
            M_y <- M_y // lock_mod  (and decrement pp_y by lock_mod!)
        * If `lock_mod` is None: runs unweighted BLS + `final_ext` until U_y == []!
    """
    print(f"\n======================================================================", flush=True)
    print(f"AFFINE RG v2: {name} (start x = {A_init} + {B_init}*y)", flush=True)
    print(f"======================================================================", flush=True)

    A, B = A_init, B_init
    all_congs = list(init_congs)
    used_q = {q for q, _ in init_congs}

    pp_y = dict(init_pp_y)
    M_y = 1
    for p, e in pp_y.items():
        M_y *= p ** e
    U_y = list(range(M_y))

    def dec_pp(pp_dict, factor):
        tmp = factor
        d = 2
        while d * d <= tmp:
            while tmp % d == 0:
                assert pp_dict.get(d, 0) >= 1, f"M_y not divisible by {d}"
                pp_dict[d] -= 1
                if pp_dict[d] == 0:
                    del pp_dict[d]
                tmp //= d
            d += 1 if d == 2 else 2
        if tmp > 1:
            assert pp_dict.get(tmp, 0) >= 1
            pp_dict[tmp] -= 1
            if pp_dict[tmp] == 0:
                del pp_dict[tmp]

    def lift_U(U_list, M_cur, pp_cur, p_lift):
        new_U = [u + j * M_cur for u in U_list for j in range(p_lift)]
        new_pp = dict(pp_cur)
        new_pp[p_lift] = new_pp.get(p_lift, 0) + 1
        return new_U, M_cur * p_lift, new_pp

    for r_idx, cfg in enumerate(rounds):
        for p_l in cfg.get("lift_primes", []):
            if not U_y:
                break
            U_y, M_y, pp_y = lift_U(U_y, M_y, pp_y, p_l)

        if not U_y:
            print(f"*** {name} ALREADY SOLVED!! ***", flush=True)
            return all_congs

        eff_mods = get_reduced_moduli(B, pp_y, used_q, pool_pred)
        # Instant 1-modulus kill check!
        for q_eff, orig_q in eff_mods:
            if q_eff == 1:
                all_congs.append((orig_q, A % orig_q))
                used_q.add(orig_q)
                print(f"  [Round {r_idx}] INSTANT 1-MODULUS KILL by q={orig_q}!!", flush=True)
                return all_congs

        # Filter out moduli larger than M_y? Already guaranteed q_eff | M_y!
        S_eff = sum(1.0 / m for m, _ in eff_mods)
        lock_mod = cfg.get("lock_mod")
        sweeps = cfg.get("sweeps", 200)

        # Print distribution mod 2, 3, 4, 6
        if len(U_y) > 0:
            c2 = Counter(y % 2 for y in U_y)
            c3 = Counter(y % 3 for y in U_y)
        else:
            c2, c3 = {}, {}
        print(f"\n--- Round {r_idx}: x = {A} + {B}*y | M_y={M_y:,} ({pp_y}) | |U_y|={len(U_y):,} (dens={len(U_y)/M_y:.4f}) | avail_Q={len(eff_mods)} (S_eff={S_eff:.4f}) | m2={dict(c2)} m3={dict(c3)} ---", flush=True)

        N = len(U_y)
        bw = np.ones(N, dtype=np.uint32)
        keep_r = None
        if lock_mod is not None:
            # Ensure lock_mod | M_y
            assert M_y % lock_mod == 0, f"lock_mod={lock_mod} must divide M_y={M_y}"
            cnt_lm = Counter(y % lock_mod for y in U_y)
            if len(cnt_lm) == 1:
                keep_r = next(iter(cnt_lm.keys()))
                print(f"  [Round {r_idx}] Already locked to {keep_r} mod {lock_mod}!", flush=True)
                A = A + B * keep_r
                B = B * lock_mod
                U_y = [(y - keep_r) // lock_mod for y in U_y]
                M_y //= lock_mod
                dec_pp(pp_y, lock_mod)
                continue
            keep_r = cnt_lm.most_common(1)[0][0]
            U_arr = np.array(U_y, dtype=np.int64)
            bw[(U_arr % lock_mod) != keep_r] = cfg.get("lock_wt", 600)
            print(f"  Target: keep {keep_r} mod {lock_mod} ({cnt_lm[keep_r]:,}), kill {N - cnt_lm[keep_r]:,} others", flush=True)

        U_rem, chosen = run_sparse_bls_weighted(
            U_y, eff_mods, bw, n_workers=14, max_sweeps=sweeps,
            tag=f"R{r_idx}-lock({keep_r}%{lock_mod})" if lock_mod else f"R{r_idx}-FINAL"
        )
        for q_eff, a_eff, orig_q in chosen:
            all_congs.append((orig_q, (A + B * a_eff) % orig_q))
            used_q.add(orig_q)

        if not U_rem:
            print(f"*** {name} COMPLETELY SOLVED AT ROUND {r_idx}!! total_congs={len(all_congs)} ***", flush=True)
            return all_congs

        if lock_mod is None:
            U_cur, M_cur, pp_cur = U_rem, M_y, dict(pp_y)
            for p_ext in cfg.get("final_ext", [2, 3, 2, 7, 17, 19, 23, 29, 31, 37]):
                if not U_cur:
                    break
                if len(U_cur) * p_ext > 600_000:
                    print(f"  [Final ext] Stopping before *{p_ext}: N={len(U_cur)*p_ext:,}", flush=True)
                    break
                U_lifted, M_cur, pp_cur = lift_U(U_cur, M_cur, pp_cur, p_ext)
                new_eff = get_reduced_moduli(B, pp_cur, used_q, pool_pred)
                if not new_eff:
                    U_cur = U_lifted
                    continue
                bw_f = np.ones(len(U_lifted), dtype=np.uint32)
                U_cur, ch_f = run_sparse_bls_weighted(
                    U_lifted, new_eff, bw_f, n_workers=14, max_sweeps=220, tag=f"R{r_idx}-ext*{p_ext}^{pp_cur[p_ext]}"
                )
                for q_eff, a_eff, orig_q in ch_f:
                    all_congs.append((orig_q, (A + B * a_eff) % orig_q))
                    used_q.add(orig_q)
            if not U_cur:
                print(f"*** {name} COMPLETELY SOLVED IN FINAL EXT!! total_congs={len(all_congs)} ***", flush=True)
                return all_congs
            print(f"  [{name}] Final round left {len(U_cur):,} uncovered!", flush=True)
            return None

        # Check stragglers outside (keep_r mod lock_mod)!
        stragglers = [y for y in U_rem if y % lock_mod != keep_r]
        keepers = [y for y in U_rem if y % lock_mod == keep_r]
        print(f"  After Round {r_idx}: stragglers = {len(stragglers):,}, keepers = {len(keepers):,}", flush=True)

        if stragglers:
            U_st, M_st, pp_st = stragglers, M_y, dict(pp_y)
            for p_st in cfg.get("strag_lifts", [19, 2, 3, 29, 37]):
                if not U_st:
                    break
                if len(U_st) * p_st > 400_000:
                    print(f"  [Stragglers] Stopping before *{p_st}: N={len(U_st)*p_st:,}", flush=True)
                    break
                U_lifted, M_st, pp_st = lift_U(U_st, M_st, pp_st, p_st)
                new_eff = get_reduced_moduli(B, pp_st, used_q, pool_pred)
                if not new_eff:
                    U_st = U_lifted
                    continue
                bw_s = np.ones(len(U_lifted), dtype=np.uint32)
                U_st, ch_s = run_sparse_bls_weighted(
                    U_lifted, new_eff, bw_s, n_workers=14, max_sweeps=180, tag=f"R{r_idx}-strag*{p_st}^{pp_st[p_st]}"
                )
                for q_eff, a_eff, orig_q in ch_s:
                    all_congs.append((orig_q, (A + B * a_eff) % orig_q))
                    used_q.add(orig_q)
            if U_st:
                print(f"  [{name}] FAILED to kill stragglers in Round {r_idx} ({len(U_st):,} left)!", flush=True)
                return None

        # Also filter `keepers` by any straggler congruences that happened to hit `keepers`!
        # Wait: straggler congruences may have divisors of M_st not dividing M_y, so skip filtering keepers
        # (keeping slightly more keepers is 100% sound — just conservative!).
        A = A + B * keep_r
        B = B * lock_mod
        U_y = [(y - keep_r) // lock_mod for y in keepers]
        M_y //= lock_mod
        dec_pp(pp_y, lock_mod)
        print(f"  >>> LOCKED!! New lattice: x = {A} + {B}*y | M_y={M_y:,} | |U_y|={len(U_y):,} (dens={len(U_y)/M_y:.4f}) | used_q={len(used_q)} <<<", flush=True)

    return None


def main():
    # TEST Pool E with give_8=True FIRST (eta_E = 1.417!), then immediately solve Recycled Pool O!
    for give_8 in [True, False]:
        pred_E = make_pool_E_pred(give_8_to_E=give_8)
        init_pp_E = {2: 4, 3: 3, 5: 1, 7: 1, 13: 1}  # M_y = 196,560
        rounds_E = [
            {
                # Round 0: lock mod 2 -> B=4! (6.2s, 0 stragglers for give_8=True!)
                "lift_primes": [],
                "lock_mod": 2,
                "lock_wt": 600,
                "sweeps": 180,
                "strag_lifts": [19, 2, 3, 29, 37],
            },
            {
                # Round 1 (B=4, M_y=98,280, |U_y|~19,893): LIFT BY 19 -> unlocks ~200+ Pool E moduli!!
                # Lock mod 3 -> B=12!!
                "lift_primes": [19],
                "lock_mod": 3,
                "lock_wt": 600,
                "sweeps": 120,
                "strag_lifts": [2, 3, 5, 29, 37],
            },
            {
                # Round 2 (B=12!): lift by 2 (or 5, 29) -> lock mod 2 -> B=24!! Or FINAL KILL directly!
                "lift_primes": [2],
                "lock_mod": None,
                "sweeps": 200,
                "final_ext": [3, 5, 2, 7, 11, 29, 2, 3, 37, 43],
            },
        ]
        congs_E = solve_affine_rg_v2(
            f"System E (Pool E, give_8={give_8})", 1, 2, [(2, 0)], pred_E, init_pp_E, rounds_E
        )
        if congs_E is None:
            continue

        tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(congs_E)
        used_E = {q for q, _ in pruned_E}
        S_cost = sum(1.0 / q for q, _ in pruned_E if q != 2)
        print(f"\n*** SYSTEM E SOLVED (give_8={give_8})!! pruned={len(pruned_E)} (from {len(congs_E)}), tree={nc_E:,}, cost_to_O={S_cost:.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,} ***", flush=True)
        with open(rf"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_rg_g8_{int(give_8)}.json", "w") as f:
            json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)

        # NOW IMMEDIATELY SOLVE SYSTEM O WITH ALL UNUSED POOL E MODULI RECYCLED!!
        pred_O = make_pool_O_pred(used_E)
        init_pp_O = {2: 4, 3: 3, 5: 1, 7: 1, 11: 1}  # M_y = 166,320
        rounds_O = [
            {
                # Round 0 (B=1): lock mod 2 -> B=2!
                "lift_primes": [],
                "lock_mod": 2,
                "lock_wt": 600,
                "sweeps": 200,
                "strag_lifts": [5, 17, 2, 3, 23, 13],
            },
            {
                # Round 1 (B=2!): lift by 17 (unlocks HUGE Pool O moduli!) -> lock mod 3 -> B=6!
                "lift_primes": [17],
                "lock_mod": 3,
                "lock_wt": 600,
                "sweeps": 100,
                "strag_lifts": [2, 3, 5, 23, 13, 31],
            },
            {
                # Round 2 (B=6!): lift by 2 -> FINAL KILL!
                "lift_primes": [2],
                "lock_mod": None,
                "sweeps": 200,
                "final_ext": [3, 5, 2, 7, 13, 23, 2, 3, 31, 41],
            },
        ]
        congs_O = solve_affine_rg_v2(
            f"System O (Recycled Q \\ Q_E, give_8={give_8})", 0, 1, [], pred_O, init_pp_O, rounds_O
        )
        if congs_O is not None:
            tree_O, pruned_O, nc_O, lc_O = build_adaptive_cover_tree(congs_O)
            print(f"\n======================================================================", flush=True)
            print(f"JACKPOT!! FULL ERDŐS #273 SOLVED!! E={len(pruned_E)} ({nc_E:,} nodes), O={len(pruned_O)} ({nc_O:,} nodes)", flush=True)
            print(f"======================================================================", flush=True)
            with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\full_pair_raw.json", "w") as f:
                json.dump({"even_congs": pruned_E, "odd_congs": pruned_O}, f)
            return


if __name__ == "__main__":
    main()
