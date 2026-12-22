"""WILD BREAKTHROUGH TEST: Zero-Weight Target-Locking on Pool E-A (M0 = 982,800, S = 1.6609)!
1. Sweep K in [2, 3, 4, 6, 7, 9, 12, 14, 15, 18, 21, 30, 36, 42, 60, 63, 72].
2. For EVERY K that drives unc_OUT == 0 (or <= 200 stragglers!), compute exact remaining
   amplified S_rem_eff after y = K*z renormalization AND check how many primes survive!
3. Also test 2-STAGE CASCADED LOCKING: e.g., lock K1=6 -> B=12, then lock K2=6 -> B=72!"""
import math
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from test_zero_wt_lock import run_lock_bls, get_eff_moduli


def make_pool_EA_pred():
    allowed_p = {2, 3, 5, 7, 13, 19, 29, 37, 43, 53, 61}
    def pred(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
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


def main():
    pred_EA = make_pool_EA_pred()
    pp_E = {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}
    M_E = 982_800
    eff_E = get_eff_moduli(2, pp_E, pred_EA)
    qs_E = [m for m, _ in eff_E]
    used_M0 = {2} | {oq for _, oq in eff_E}
    print(f"=== Pool E-A: M0={M_E:,}, nq={len(qs_E)}, S={sum(1/m for m in qs_E):.4f} ===", flush=True)

    # Precompute unused pool in universe {2:5, 3:4, 5:3, 7:2, 13:1, 19:1, 29:1, 37:1}
    pp_univ = {2: 6, 3: 4, 5: 2, 7: 2, 13: 1, 19: 1, 29: 1, 37: 1}
    unused_univ = [q for q in get_divisors(pp_univ) if q > 2 and q not in used_M0 and pred_EA(q)]
    print(f"  Unused moduli in {pp_univ} universe: {len(unused_univ)}", flush=True)

    idx_E = np.arange(M_E, dtype=np.uint32)
    for K in [1, 2, 3, 6, 7, 9, 12, 14, 18, 21, 30, 36, 42, 60, 63, 72]:
        mask = np.ones(M_E, dtype=np.uint8) if K == 1 else (idx_E % K != 0).astype(np.uint8)
        unc_out, unc_in, ch, dt = run_lock_bls(M_E, qs_E, mask, n_workers=12, max_sweeps=80)
        in_tot = 0 if K == 1 else M_E // K
        in_dens = (unc_in / in_tot) if in_tot > 0 else 0.0
        # Check how many moduli in ch were redundant on active_mask==1 (only if unc_out==0)
        extra_str = ""
        if K > 1:
            B_new = 2 * K
            s_rem = sum(1.0 / (q // math.gcd(B_new, q)) for q in unused_univ)
            extra_str = f" | B={B_new:3d} S_rem_univ={s_rem:.3f}"
        print(f"  K={K:3d} (in={in_tot:7,d}): unc_OUT={unc_out:6,d} | unc_IN={unc_in:7,d} ({in_dens:6.2%}){extra_str} | {dt:5.2f}s", flush=True)


if __name__ == "__main__":
    main()
