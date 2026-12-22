"""Test PRUNED Zero-Weight Target-Locking & Cascaded Locking on Pool E-A!
Key insight: K=2 (0.22s), K=3 (0.34s), K=6 (13.86s) hit unc_OUT=0 at M0=982,800!
When we PRUNE redundant moduli (SAVING the highest-value K-divisible moduli first!!),
how much ACTUAL amplified density S_eff(remaining_all) survives on y = K*z?!
Wait: compare against our EXACT Conservation Law:
  Does pruning K=2, K=3, K=6 give S_eff_after_prune > 1.72?! LET'S MEASURE EXACTLY!"""
import math
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from test_zero_wt_lock import run_lock_bls, get_eff_moduli
from test_lock_EA import make_pool_EA_pred


def prune_lock_solution(M: int, eff_mods: list[tuple[int, int]], choice: np.ndarray,
                        active_mask: np.ndarray, K: int):
    """
    Given a cover of active_mask == 1 (all unc_OUT == 0), greedily prune redundant moduli
    in order of HIGHEST AMPLIFICATION VALUE FIRST (largest gcd(m, K) / m, i.e., smallest m / gcd(m, K)!)
    so we SAVE the moduli that will get the BIGGEST boost after y = K*z!
    """
    nq = len(eff_mods)
    cov = np.zeros(M, dtype=np.int32)
    for (m, oq), r in zip(eff_mods, choice):
        cov[int(r)::int(m)] += 1
    assert np.all(cov[active_mask == 1] >= 1), "Not a valid cover of active_mask==1!"

    # Sort indices by descending future value: 1 / (m // gcd(m, K)) = gcd(m, K) / m
    # Tie-break: prefer saving moduli with gcd(m, K) > 1 (which get K-amplified!)
    order = sorted(
        range(nq),
        key=lambda i: (math.gcd(eff_mods[i][0], K) / eff_mods[i][0], math.gcd(eff_mods[i][0], K)),
        reverse=True,
    )

    kept = [True] * nq
    for i in order:
        m, oq = eff_mods[i]
        r = int(choice[i])
        sl = slice(r, M, m)
        # Can we remove modulus i without uncovering any active_mask==1 element?
        if np.all(cov[sl][active_mask[sl] == 1] >= 2):
            cov[sl] -= 1
            kept[i] = False

    used_mods = [(eff_mods[i][0], int(choice[i]), eff_mods[i][1]) for i in range(nq) if kept[i]]
    saved_mods = [(eff_mods[i][0], eff_mods[i][1]) for i in range(nq) if not kept[i]]
    unc_in = int(np.sum((cov == 0) & (active_mask == 0)))
    return used_mods, saved_mods, unc_in


def main():
    pred_EA = make_pool_EA_pred()
    pp_E = {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}
    M_E = 982_800
    eff_E = get_eff_moduli(2, pp_E, pred_EA)
    qs_E = [m for m, _ in eff_E]

    # Full Pool E-A universe up to P <= 43:
    pp_univ = {2: 6, 3: 4, 5: 3, 7: 2, 13: 1, 19: 1, 29: 1, 37: 1, 43: 1}
    all_univ = [q for q in get_divisors(pp_univ) if q > 2 and pred_EA(q)]
    S_init_univ = sum(1.0 / (q // math.gcd(2, q)) for q in all_univ)
    print(f"Pool E-A full universe ({len(all_univ)} mods): S_init = {S_init_univ:.4f}", flush=True)

    idx_E = np.arange(M_E, dtype=np.uint32)
    for K in [2, 3, 4, 6]:
        mask = (idx_E % K != 0).astype(np.uint8)
        unc_out, unc_in_raw, ch, dt = run_lock_bls(M_E, qs_E, mask, n_workers=12, max_sweeps=80)
        if unc_out > 0:
            print(f"  K={K:2d}: unc_OUT={unc_out:,} (did not close) [{dt:.2f}s]", flush=True)
            continue
        used_mods, saved_mods, unc_in = prune_lock_solution(M_E, eff_E, ch, mask, K)
        used_q_set = {2} | {oq for _, _, oq in used_mods}
        B_new = 2 * K
        rem_univ = [q for q in all_univ if q not in used_q_set]
        S_rem_univ = sum(1.0 / (q // math.gcd(B_new, q)) for q in rem_univ)
        S_saved_M0 = sum(1.0 / (m // math.gcd(K, m)) for m, _ in saved_mods)
        S_spent_raw = sum(1.0 / m for m, _, _ in used_mods)
        # Also compute exact surviving density inside y % K == 0!
        in_tot = M_E // K
        dens_in = unc_in / in_tot
        # Also check how many moduli in used_mods hit y % K == 0 (i.e. r % gcd(m, K) == 0)!
        hits_in = sum(1 for m, r, _ in used_mods if r % math.gcd(m, K) == 0)
        print(
            f"  K={K:2d} (B={B_new:2d}): used={len(used_mods):3d}/108 (S_spent={S_spent_raw:.4f}, {hits_in} hit IN) | "
            f"saved_M0={len(saved_mods):2d} (S_amp={S_saved_M0:.4f}) | "
            f"unc_IN={unc_in:7,d}/{in_tot:7,d} ({dens_in:6.2%}) | "
            f"TOTAL S_rem_univ={S_rem_univ:.4f} (vs init {S_init_univ:.4f}, delta={S_rem_univ - S_init_univ:+.4f}) [{dt:.2f}s]",
            flush=True
        )


if __name__ == "__main__":
    main()
