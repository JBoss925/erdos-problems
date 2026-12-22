r"""SIEVE-THEN-FUNNEL (Two-Phase Zero-Weight Funneling, #116) Solver for Erdős #273!

Implements @theory-273's Golden Funnel Gain Law (#116):
  1. For Pool E-1b (even 3-sm + P^+ in {7, 13, 19, 29, 37, 43, ...}):
     - Place k = 3 (q = 6) on 0 mod 3!
     - PHASE A (Sieve with 3 ∤ m FIRST!):
       Use ALL 3 ∤ m moduli on M_ndiv (not divisible by 3 -> tiny M_ndiv!) to crush BOTH
       1 mod 3 and 2 mod 3 simultaneously down to epsilon ~ 0.40-0.48!
     - PHASE B (Kill 1 mod 3 using MINIMUM 3 | m moduli, weight 0 on 2 mod 3!):
       Every 3 | m modulus gets a 3x boost on 1 mod 3 (against only epsilon ~ 0.45 -> 4.3x overdensity!).
       Prune smallest-first (or restrict small moduli!) so MAXIMUM 3 | m density is saved for Phase C!
     - PHASE C (Kill 2 mod 3 using ALL remaining unused 3 | m moduli — 3x amplified -> >2.5x overdensity!):
       Should blow straight to EXACT ZERO!!

  2. Recycle ALL unused Pool E moduli back into Conservation-Optimal Pool O (100% odd + remaining even!),
     and run r = 3 (or r = 5) Sieve-Then-Funnel on System O!!
"""
import json
import math
import time
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import max_prime_factor, make_pool_E_pred, make_pool_O_pred, get_reduced_moduli, run_sparse_bls_weighted
from test_KE_and_order import solve_flat_custom
from funnel_solver import factor_dict, prune_sublattice_congs, try_composite_leaf_kill
from recursive_funnel import make_pool_E_extended
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import build_base_primes_and_certs, factorize, find_lucas_witness, verify_solution_json


def solve_sieve_then_funnel_r3(name: str, A_init: int, B_init: int, init_congs: list[tuple[int, int]],
                               q_kill_0mod3: int, pool_pred,
                               pp_ndiv: dict, ndiv_ext: list[int],
                               pp_div_base: dict, div_ext: list[int]):
    """
    Generic r=3 Sieve-Then-Funnel on x = A_init + B_init * z:
      - Places q_kill_0mod3 (which must have q_eff == 3 on z!) on z == 0 (mod 3).
      - Phase A: Sieve z (mod M_ndiv, 3 ∤ M_ndiv) using ONLY moduli with 3 ∤ q_eff!
      - Phase B: Kill z == 1 (mod 3) using ONLY moduli with 3 | q_eff (amplified 3x!),
                 starting from the sieved set U_A! Prune smallest-first to save maximum 3 | q_eff!
      - Phase C: Kill z == 2 (mod 3) using ALL remaining unused 3 | q_eff moduli (amplified 3x!)
                 starting from the SAME sieved set U_A!
    """
    print(f"\n======================================================================", flush=True)
    print(f"SIEVE-THEN-FUNNEL (r=3): {name}", flush=True)
    print(f"======================================================================", flush=True)

    all_congs = list(init_congs)
    used_q = {q for q, _ in init_congs}

    # Place q_kill_0mod3 on z == 0 (mod 3)
    assert q_kill_0mod3 not in used_q
    g0 = math.gcd(B_init, q_kill_0mod3)
    assert q_kill_0mod3 // g0 == 3, f"q={q_kill_0mod3} does not have q_eff=3 on B={B_init}"
    all_congs.append((q_kill_0mod3, (A_init + B_init * 0) % q_kill_0mod3))
    used_q.add(q_kill_0mod3)

    # ---------------- PHASE A: Sieve with 3 ∤ q_eff ----------------
    M_A = 1
    for p, e in pp_ndiv.items():
        assert p != 3
        M_A *= p ** e
    pp_A = dict(pp_ndiv)
    eff_A = [(qe, oq) for qe, oq in get_reduced_moduli(B_init, pp_A, used_q, pool_pred) if qe % 3 != 0]
    qs_A = [qe for qe, _ in eff_A]
    print(f"\n[Phase A: 3 ∤ m] M_A={M_A:,} ({pp_A}), |Q_A|={len(eff_A)}, S_ndiv={sum(1/m for m in qs_A):.4f}", flush=True)
    U_A, chA_raw = solve_flat_custom(M_A, qs_A, n_workers=16, max_sweeps=300)
    for (qe, oq), (_, ae) in zip(eff_A, chA_raw):
        all_congs.append((oq, (A_init + B_init * ae) % oq))
        used_q.add(oq)

    # Optional sparse extensions for Phase A (still 3 ∤ m!)
    for p in ndiv_ext:
        assert p != 3
        if not U_A or len(U_A) * p > 600_000:
            break
        U_lifted = [u + j * M_A for u in U_A for j in range(p)]
        M_A_new = M_A * p
        pp_A_new = dict(pp_A)
        pp_A_new[p] = pp_A_new.get(p, 0) + 1
        new_eff = [(qe, oq) for qe, oq in get_reduced_moduli(B_init, pp_A_new, used_q, pool_pred) if qe % 3 != 0]
        if not new_eff:
            U_A, M_A, pp_A = U_lifted, M_A_new, pp_A_new
            continue
        bw = np.ones(len(U_lifted), dtype=np.uint32)
        U_A, ch_e = run_sparse_bls_weighted(U_lifted, new_eff, bw, n_workers=16, max_sweeps=150, tag=f"PhA*{p}^{pp_A_new[p]}")
        M_A, pp_A = M_A_new, pp_A_new
        for _, ae, oq in ch_e:
            all_congs.append((oq, (A_init + B_init * ae) % oq))
            used_q.add(oq)

    eps = len(U_A) / M_A
    print(f"[Phase A DONE] |U_A|={len(U_A):,}/{M_A:,} -> epsilon = {eps:.4f} (identical on 1 mod 3 and 2 mod 3!!)", flush=True)

    # Helper to lift U_A (mod M_A, 3 ∤ M_A) into the sublattice z = rem3 + 3 * w!
    # Since gcd(3, M_A) == 1:
    #   z == rem3 + 3*w (mod 3*M_A) AND z in U_A (mod M_A)
    #   <=> w == (u - rem3) * 3^{-1} (mod M_A) for u in U_A!!
    # EXACT BIJECTION: |U_w| == |U_A| (ZERO size blowup!!) mod M_A!
    inv3_MA = pow(3, -1, M_A)

    def solve_mod3_branch(rem3: int, branch_name: str, hold_out_small_k: int = 0):
        A_b = A_init + B_init * rem3
        B_b = B_init * 3
        U_w = sorted([((u - rem3) * inv3_MA) % M_A for u in U_A])
        M_w = M_A
        pp_w = dict(pp_A)
        # First lift U_w by any powers in pp_div_base (e.g. 3^2 -> 3^2 on w!)
        for p_b, e_b in pp_div_base.items():
            cur_e = pp_w.get(p_b, 0)
            while cur_e < e_b:
                U_w = [u + j * M_w for u in U_w for j in range(p_b)]
                M_w *= p_b
                cur_e += 1
                pp_w[p_b] = cur_e

        # Gather ALL unused moduli q with 3 | q_eff_on_z (which automatically divide B_b * M_w!)
        # Note: since all 3 ∤ q_eff up to M_A are already used, get_reduced_moduli(B_b, pp_w, used_q, pool_pred)
        # gives ONLY unused moduli (mostly 3 | q_eff, amplified 3x!!)!
        eff_b = get_reduced_moduli(B_b, pp_w, used_q, pool_pred)
        # Optional: for Phase B (rem3=1), skip the `hold_out_small_k` smallest moduli so Phase C gets them!
        if hold_out_small_k > 0 and len(eff_b) > hold_out_small_k:
            held = eff_b[:hold_out_small_k]
            eff_b = eff_b[hold_out_small_k:]
            print(f"  [{branch_name}] Holding back {hold_out_small_k} smallest moduli for Phase C: {[m for m,_ in held]}", flush=True)

        S_b = sum(1.0 / qe for qe, _ in eff_b)
        print(f"\n[{branch_name}] x = {A_b} + {B_b}*w | M_w={M_w:,} ({pp_w}) | |U_w|={len(U_w):,} (eps={len(U_w)/M_w:.4f}) | |Q_b|={len(eff_b)} (S_amp={S_b:.4f}, overdensity={S_b/(len(U_w)/M_w):.2f}x!)", flush=True)

        bw_b = np.ones(len(U_w), dtype=np.uint32)
        U_cur, ch_b = run_sparse_bls_weighted(U_w, eff_b, bw_b, n_workers=16, max_sweeps=250, tag=f"{branch_name}-init")
        local_congs = [(oq, (A_b + B_b * ae) % oq) for _, ae, oq in ch_b]
        local_used = set(used_q) | {oq for _, _, oq in ch_b}

        for p_ext in div_ext:
            if not U_cur:
                break
            if len(U_cur) * p_ext > 600_000:
                print(f"  [{branch_name}] Stopping before *{p_ext}: N={len(U_cur)*p_ext:,}", flush=True)
                break
            U_lifted = [u + j * M_w for u in U_cur for j in range(p_ext)]
            M_w *= p_ext
            pp_w[p_ext] = pp_w.get(p_ext, 0) + 1
            new_eff = get_reduced_moduli(B_b, pp_w, local_used, pool_pred)
            if not new_eff:
                U_cur = U_lifted
                continue
            bw_e = np.ones(len(U_lifted), dtype=np.uint32)
            U_cur, ch_e = run_sparse_bls_weighted(U_lifted, new_eff, bw_e, n_workers=16, max_sweeps=220, tag=f"{branch_name}*{p_ext}^{pp_w[p_ext]}")
            for _, ae, oq in ch_e:
                local_congs.append((oq, (A_b + B_b * ae) % oq))
                local_used.add(oq)

        if U_cur:
            print(f"  [{branch_name}] FAILED with {len(U_cur):,} uncovered!", flush=True)
            return False, []

        # Prune smallest-first (crucial for Phase B so Phase C gets max remaining 3 | m!)
        pruned = prune_sublattice_congs(A_b, B_b, all_congs, local_congs, max_test=150)
        S_raw_b = sum(1.0 / q for q, _ in pruned)
        print(f"  *** [{branch_name}] KILLED!! raw={len(local_congs)} -> pruned={len(pruned)} (S_raw={S_raw_b:.4f}, smallest={sorted(q for q,_ in pruned)[:8]}) ***", flush=True)
        return True, pruned

    # ---------------- PHASE B: Kill 1 mod 3 ----------------
    # Try holding out 0, 1, or 2 smallest 3|m moduli for Phase C (start with hold_out=1 so C gets e.g. q=18!)
    ok_B, congs_B = solve_mod3_branch(1, "Phase B (1 mod 3)", hold_out_small_k=1)
    if not ok_B:
        ok_B, congs_B = solve_mod3_branch(1, "Phase B (1 mod 3, hold=0)", hold_out_small_k=0)
    if not ok_B:
        return None
    all_congs.extend(congs_B)
    used_q |= {q for q, _ in congs_B}

    # ---------------- PHASE C: Kill 2 mod 3 ----------------
    ok_C, congs_C = solve_mod3_branch(2, "Phase C (2 mod 3)", hold_out_small_k=0)
    if not ok_C:
        return None
    all_congs.extend(congs_C)
    used_q |= {q for q, _ in congs_C}

    print(f"\n*** BOOM!! {name} 100% SOLVED BY SIEVE-THEN-FUNNEL (r=3)!! total_congs={len(all_congs)} ***", flush=True)
    return all_congs


def main():
    # 1. Attack System E inside Pool E-1b (give_8=True: S=1.7605, 2.88x overdensity!)
    #    Phase A: M_ndiv = 2^4 * 5^2 * 7 * 13 = 36,400 (NO 3! Takes 0.3s!), then *2^5, *7^2, *19!
    #    Phase B & C: lift by 3^2 (so w has 3^2 -> 3^3 in z!), then *3^3, *2^5, *7^2, *19, *11, *29, *37!
    for give_8 in [True, False]:
        pred_E = make_pool_E_extended(give_8_to_E=give_8)
        congs_E = solve_sieve_then_funnel_r3(
            f"System E (Pool E-1b, give_8={give_8})",
            A_init=1, B_init=2, init_congs=[(2, 0)],
            q_kill_0mod3=6, pool_pred=pred_E,
            pp_ndiv={2: 4, 5: 2, 7: 1, 13: 1},        # 36,400
            ndiv_ext=[2, 7, 19],
            pp_div_base={3: 2},                        # lifts w by 9 (3^3 on z!)
            div_ext=[3, 2, 7, 11, 19, 5, 29, 37, 43],
        )
        if congs_E is None:
            continue
        tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(congs_E)
        used_E = {q for q, _ in pruned_E}
        S_cost = sum(1.0 / q for q, _ in pruned_E if q != 2)
        print(f"\n*** SYSTEM E SOLVED!! pruned={len(pruned_E)} congs, tree={nc_E:,} nodes, cost_to_O={S_cost:.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,} ***", flush=True)
        with open(rf"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_stf_g8_{int(give_8)}.json", "w") as f:
            json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)

        # 2. IMMEDIATELY ATTACK SYSTEM O ON RECYCLED Q \ Q_E USING r=3 SIEVE-THEN-FUNNEL!!
        pred_O = make_pool_O_pred(used_E)
        congs_O = solve_sieve_then_funnel_r3(
            f"System O (Recycled Q \\ Q_E, give_8={give_8})",
            A_init=0, B_init=1, init_congs=[],
            q_kill_0mod3=3, pool_pred=pred_O,
            pp_ndiv={2: 4, 5: 2, 7: 1, 11: 1},        # 30,800 (NO 3!)
            ndiv_ext=[2, 13, 17],
            pp_div_base={3: 2},                        # lifts w by 9 (3^3 on x!)
            div_ext=[3, 2, 7, 13, 17, 5, 23, 19, 29, 31],
        )
        if congs_O is not None:
            tree_O, pruned_O, nc_O, lc_O = build_adaptive_cover_tree(congs_O)
            used_O = {q for q, _ in pruned_O}
            assert used_E.isdisjoint(used_O)
            print(f"\n======================================================================", flush=True)
            print(f"OH MY GOD!! COMPLETE SOLUTION TO ERDŐS PROBLEM #273 FOUND!!", flush=True)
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
