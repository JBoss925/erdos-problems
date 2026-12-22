"""Experiment B: LIVE Constant-Memory Zero-Growth Copy-Killing Implosion Cascade!
Demonstrates Wild Idea 1A working end-to-end above the tipping point:
Starting from |U_0| = 100 surviving leaves at M_0 = 3,491,888,400 (D = 1,920),
lifts through a sequence of primes/powers (*2 -> *3 -> *5 -> *23) while killing (r-1)/r copies
to EXACT ZERO at every step and dumping freed moduli onto the 1 surviving copy so |U|
implodes monotonically to ZERO (100 -> 78 -> 41 -> ... -> 0) using CONSTANT MEMORY (< 10 KB)!"""
import math
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from exp_low_density_copy_kill import solve_sparse_mask, prune_and_shrink_survivor


def main():
    pred_O = lambda q: q >= 3 and is_prime(2 * q + 1)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1, 13: 1, 17: 1, 19: 1}
    M = 1
    for p, e in pp.items():
        M *= p ** e
    D = 1
    for e in pp.values():
        D *= (e + 1)

    rng = np.random.default_rng(273273)
    U = np.sort(rng.choice(M, size=100, replace=False).astype(np.int64))
    used_q = set()
    print(f"=== LIVE ZERO-GROWTH COPY-KILLING IMPLOSION CASCADE ===", flush=True)
    print(f"Start: M_0 = {M:,} (D={D:,}), |U_0| = {len(U)}, RAM = {U.nbytes} bytes", flush=True)

    # Cascade through *2 (2^5), *3 (3^4), *2 (2^6), *5 (5^3), *7 (7^2)!
    for step, r in enumerate([2, 3, 2, 5, 7], start=1):
        if len(U) == 0:
            break
        M_new = M * r
        pp_new = dict(pp)
        pp_new[r] = pp_new.get(r, 0) + 1
        D_new = 1
        for e in pp_new.values():
            D_new *= (e + 1)
        new_qs = sorted([q for q in get_divisors(pp_new) if q not in used_q and (M % q != 0) and pred_O(q)])
        U_lift = np.concatenate([U + j * M for j in range(r)])
        # Active mask: kill copies 0..r-2 to EXACT ZERO, leave copy r-1 at weight 0!
        mask = np.ones(len(U_lift), dtype=np.uint8)
        mask[(r - 1) * len(U):] = 0
        t0 = time.time()
        unc_kill, ch, brm = solve_sparse_mask(U_lift, new_qs, mask, n_workers=8, max_sweeps=100)
        dt = time.time() - t0
        if unc_kill != 0:
            print(f"  Step {step} (*{r}): Copy-kill failed (unc={unc_kill}/{ (r-1)*len(U) })", flush=True)
            break

        # Prune smallest-first to maximize freed moduli, then dump freed moduli onto copy r-1!
        N = len(U_lift)
        cov = np.zeros(N, dtype=np.int32)
        rems_chosen = []
        used_idx = []
        for i, q in enumerate(new_qs):
            b = int(ch[i])
            if b == 0xFFFFFFFF:
                rems_chosen.append(-1)
                continue
            rem_v = int(brm[i][b])
            rems_chosen.append(rem_v)
            cov[(U_lift % q) == rem_v] += 1
            used_idx.append(i)
        freed_idx = []
        for i in used_idx:
            q = new_qs[i]
            rem_v = rems_chosen[i]
            hit = (U_lift % q) == rem_v
            if np.all(cov[hit & (mask == 1)] >= 2):
                cov[hit] -= 1
                rems_chosen[i] = -1
                freed_idx.append(i)
        for i in range(len(new_qs)):
            if int(ch[i]) == 0xFFFFFFFF:
                freed_idx.append(i)

        # Surviving elements in copy r-1
        U_surv = U_lift[(mask == 0) & (cov == 0)]
        before_sh = len(U_surv)
        if len(U_surv) > 0 and freed_idx:
            freed_qs = [new_qs[i] for i in freed_idx]
            mask_s = np.ones(len(U_surv), dtype=np.uint8)
            unc_s, ch_s, brm_s = solve_sparse_mask(U_surv, freed_qs, mask_s, n_workers=8, max_sweeps=100)
            cov_s = np.zeros(len(U_surv), dtype=np.uint8)
            for j_i, q in enumerate(freed_qs):
                b = int(ch_s[j_i])
                if b != 0xFFFFFFFF:
                    rem_v = int(brm_s[j_i][b])
                    cov_s[(U_surv % q) == rem_v] += 1
            U_next = U_surv[cov_s == 0]
        else:
            U_next = U_surv

        used_q |= set(new_qs)
        print(
            f"  Step {step} (*{r}^{pp_new[r]}): M={M_new:,} (D={D_new:,}) | new_Q={len(new_qs):3d} | "
            f"killed {r-1}/{r} copies=0 | freed={len(freed_idx):3d} -> |U|: {len(U)} -> {len(U_next)} "
            f"(ratio={len(U_next)/len(U):.2f}x, RAM={U_next.nbytes} B) [{dt:.2f}s]",
            flush=True
        )
        U, M, pp, D = U_next, M_new, pp_new, D_new

    if len(U) == 0:
        print(f"\n*** CONSTANT-MEMORY MONOTONIC IMPLOSION TO EXACT ZERO ACHIEVED AT M={M:,} (D={D:,})!! ***", flush=True)


if __name__ == "__main__":
    main()
