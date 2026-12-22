"""Measure exact Copy-Killing power on U_0 (11,503 elements mod 37,800 from Round 0 of Pool E)!"""
import math
import time
from collections import Counter
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import make_pool_E_pred, get_reduced_moduli, run_sparse_bls_weighted


def count_disjoint_covers_of_U0(U0: list[int], M0: int, pool_d_list: list[tuple[int, int]], max_copies: int):
    """
    Given U0 (mod M0) and a list of available divisors [(d, orig_q)] (all dividing M0,
    representing moduli p * d for a fresh prime p), greedily find how many COMPLETE DISJOINT
    coverings of U0 we can pack into copies j = 0, 1, ..., max_copies - 1!
    Each copy j tries to cover U0 using the smallest-weight/most-efficient remaining divisors!
    """
    avail = list(pool_d_list)  # sorted by d ascending
    # Precompute residues mod d? Even faster: U0_arr numpy!
    U0_arr = np.array(U0, dtype=np.int64)
    killed = 0
    used_all = []

    for j in range(max_copies):
        rem = U0_arr.copy()
        chosen = []
        # First check if d == 1 is in avail -> instant 1-modulus kill!
        if avail and avail[0][0] == 1:
            d, oq = avail.pop(0)
            killed += 1
            used_all.append((j, [(d, 0, oq)]))
            continue
        # Otherwise greedily cover rem using smallest available d (Wait: check if 2 copies of d=3 exist!)
        # Actually try covering rem with a temporary copy of avail; only commit if rem hits 0!
        temp_avail = list(avail)
        while len(rem) > 0 and temp_avail:
            # Check if any d in temp_avail covers 100% of rem (largest d first!)
            full_idx = -1
            full_a = 0
            for idx in range(len(temp_avail) - 1, -1, -1):
                d = temp_avail[idx][0]
                r0 = int(rem[0] % d)
                if np.all((rem % d) == r0):
                    full_idx = idx
                    full_a = r0
                    break
            if full_idx >= 0:
                d, oq = temp_avail.pop(full_idx)
                chosen.append((d, full_a, oq))
                rem = rem[:0]
                break

            # Otherwise pick d from the first 15 smallest in temp_avail that covers the MOST of rem!
            best_score = (-1, -1, -1, -1)
            for idx in range(min(20, len(temp_avail))):
                d = temp_avail[idx][0]
                rems = rem % d
                uniq, cnts = np.unique(rems, return_counts=True)
                bi = int(np.argmax(cnts))
                c = int(cnts[bi])
                a = int(uniq[bi])
                # Prefer high coverage, tie-break larger d
                sc = (c, d, idx, a)
                if sc > best_score:
                    best_score = sc
            c, d, idx, a = best_score
            if c <= 0:
                break
            d, oq = temp_avail.pop(idx)
            chosen.append((d, a, oq))
            rem = rem[(rem % d) != a]

        if len(rem) == 0:
            killed += 1
            avail = temp_avail
            used_all.append((j, chosen))
            print(f"    Copy {j:2d} KILLED with {len(chosen):3d} moduli (d={[c[0] for c in chosen[:8]]}...)", flush=True)
        else:
            print(f"    Copy {j:2d} FAILED ({len(rem):,} left after using {len(chosen)} moduli)", flush=True)
            break
    return killed, used_all, avail


def main():
    pred_E = make_pool_E_pred(give_8_to_E=True)
    # Reproduce Round 0 of Pool E (B=2 -> B=4, M0=37,800, 11,503 keepers!)
    pp0 = {2: 4, 3: 3, 5: 2, 7: 1}
    M0_full = 75_600
    eff0 = get_reduced_moduli(2, pp0, {2}, pred_E)
    U_full = list(range(M0_full))
    bw = np.ones(M0_full, dtype=np.uint32)
    bw[np.arange(M0_full) % 2 != 0] = 500
    U_rem, ch0 = run_sparse_bls_weighted(U_full, eff0, bw, n_workers=14, max_sweeps=250, tag="R0")
    used_q = {2} | {oq for _, _, oq in ch0}
    assert all(y % 2 == 0 for y in U_rem), f"Stragglers: {sum(y%2 for y in U_rem)}"
    U0 = [y // 2 for y in U_rem]
    M0 = M0_full // 2
    pp_B4 = {2: 3, 3: 3, 5: 2, 7: 1}
    print(f"U0 ready: |U0|={len(U0):,}/{M0:,} (dens={len(U0)/M0:.4f})", flush=True)

    # Check copy-killing at p = 13, 19, 29 (using d | M0, plus also check with higher powers 2^5, 3^4, 7^2)!
    for p in [13, 19, 29]:
        pp_p = dict(pp_B4)
        pp_p[p] = 1
        eff_p = get_reduced_moduli(4, pp_p, used_q, pred_E)
        # Filter to those with p | q_eff (all of them!) and divide q_eff by p to get d | M0!
        pool_d = sorted([(qe // p, oq) for qe, oq in eff_p if qe % p == 0])
        print(f"\n=== Testing Copy-Killing at p={p}: |pool_d|={len(pool_d)}, sum(1/d)={sum(1/d for d,_ in pool_d):.4f} ===", flush=True)
        print(f"  smallest d: {[d for d,_ in pool_d[:20]]}", flush=True)
        killed, _, _ = count_disjoint_covers_of_U0(U0, M0, pool_d, p)
        print(f"  => p={p} killed {killed}/{p} copies of U0!", flush=True)


if __name__ == "__main__":
    main()
