"""Wild Idea 1C (Bonus Priority #2): Construct a VERIFIED covering system of Z
with distinct moduli q = (p - 1)/2 where p >= 11 is PRIME (strictly avoiding p = 3, 5, 7, i.e., q >= 5)!
Together with 0 mod 2 (p=3), this gives a covering system with distinct p-1 avoiding BOTH p=5 AND p=7!
Uses our fast Barrett flat BLS + CSR sparse BLS + Multi-Depth Fiber Collapse / Composite Leaf-Killing!"""
import json
import math
import os
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from test_zero_wt_lock import run_lock_bls
from exp_low_density_copy_kill import solve_sparse_mask


def pred_no_p5_p7(q: int) -> bool:
    """q >= 5 and 2*q + 1 is prime (avoids q=1(p=3), q=2(p=5), q=3(p=7))!"""
    return q >= 5 and is_prime(2 * q + 1)


def solve_no_p5_p7():
    # Check smooth base densities for Q \ {2, 3}:
    # Base: 2^4 * 3^3 * 5^2 * 7 * 11 * 13 = 10,810,800? Wait: start at 2^3 * 3^2 * 5 * 7 * 11 * 13 = 360,360
    # or 2^4 * 3^3 * 5^2 * 7 * 11 = 831,600, or 2^4 * 3^2 * 5^2 * 7 * 11 * 13 = 3,603,600!
    for label, pp in [
        ("360,360 (2^3*3^2*5*7*11*13)", {2:3, 3:2, 5:1, 7:1, 11:1, 13:1}),
        ("831,600 (2^4*3^3*5^2*7*11)",  {2:4, 3:3, 5:2, 7:1, 11:1}),
        ("2,162,160 (2^4*3^3*5*7*11*13)", {2:4, 3:3, 5:1, 7:1, 11:1, 13:1}),
        ("3,603,600 (2^4*3^2*5^2*7*11*13)", {2:4, 3:2, 5:2, 7:1, 11:1, 13:1}),
    ]:
        M = 1
        for p, e in pp.items(): M *= p**e
        qs = sorted([q for q in get_divisors(pp) if pred_no_p5_p7(q)])
        print(f"Base {label:32s}: |Q|={len(qs):3d}, S={sum(1/q for q in qs):.4f}", flush=True)

    # Start at M0 = 3,603,600 (or 2,162,160) -> let's use M0 = 3,603,600 (3.6M, super fast in Barrett C!)
    # Wait: 3,603,600 has S ~ 1.48? Let's check exact S above first, then pick M0 = 2,162,160 or 3,603,600!
    pp = {2: 4, 3: 2, 5: 2, 7: 1, 11: 1, 13: 1}
    M = 1
    for p, e in pp.items(): M *= p**e
    qs = sorted([q for q in get_divisors(pp) if pred_no_p5_p7(q)])
    print(f"\n=== Stage 0 Flat BLS on Q\\{{2,3}}: M0={M:,}, |Q|={len(qs)}, S={sum(1/q for q in qs):.4f} ===", flush=True)
    mask = np.ones(M, dtype=np.uint8)
    unc, _, ch0, dt = run_lock_bls(M, qs, mask, n_workers=12, max_sweeps=80)
    print(f"  Stage 0 done: unc={unc:,}/{M:,} ({unc/M:.4%}) in {dt:.2f}s", flush=True)

    # Extract surviving U0
    cov = np.zeros(M, dtype=np.uint8)
    all_congs = []
    used_q = set()
    for q, r in zip(qs, ch0):
        cov[int(r)::int(q)] += 1
        all_congs.append((int(q), int(r)))
        used_q.add(int(q))
    U = np.nonzero(cov == 0)[0].astype(np.int64)
    assert len(U) == unc

    # Sparse lifts: *3 (3^3), *2 (2^5), *7 (7^2), *3 (3^4), *2 (2^6), *17, *23, *19, *29, *5 (5^3), *2 (2^7), *11 (11^2)
    for p in [3, 2, 7, 3, 2, 17, 23, 19, 29, 5, 2, 11, 31, 37]:
        if len(U) == 0:
            break
        if len(U) * p > 1_200_000:
            print(f"  Skipping *{p} (would be {len(U)*p:,} > 1.2M), trying smaller primes!", flush=True)
            continue
        M_new = M * p
        pp_new = dict(pp)
        pp_new[p] = pp_new.get(p, 0) + 1
        new_qs = sorted([q for q in get_divisors(pp_new) if q not in used_q and pred_no_p5_p7(q)])
        if not new_qs:
            continue
        U_lift = np.concatenate([U + j * M for j in range(p)])
        mask_s = np.ones(len(U_lift), dtype=np.uint8)
        t0 = time.time()
        unc_s, ch_s, brm_s = solve_sparse_mask(U_lift, new_qs, mask_s, n_workers=12, max_sweeps=150)
        dt = time.time() - t0
        # Compute remaining U
        cov_s = np.zeros(len(U_lift), dtype=np.uint8)
        for i, q in enumerate(new_qs):
            b = int(ch_s[i])
            if b == 0xFFFFFFFF:
                continue
            r = int(brm_s[i][b])
            cov_s[(U_lift % q) == r] += 1
            all_congs.append((int(q), int(r)))
            used_q.add(int(q))
        U = U_lift[cov_s == 0]
        M, pp = M_new, pp_new
        print(f"  [Lift *{p}^{pp[p]}] M={M:,} | new_Q={len(new_qs):3d} (+S={sum(1/q for q in new_qs):.4f}) | unc={len(U):,} ({len(U)/M:.6%}) [{dt:.2f}s]", flush=True)

    if len(U) == 0:
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "wild_copy_kill", "system_O_no_p5_p7_raw.json")
        with open(out_path, "w") as f:
            json.dump({"M": M, "pp": pp, "congs": all_congs}, f)
        print(f"\n*** BOOM!! SOLVED SYSTEM O AVOIDING BOTH p=5 AND p=7 (min q >= 5, min p >= 11)!! ***", flush=True)
        print(f"  Raw congs: {len(all_congs)}, max_q={max(q for q,_ in all_congs):,}, max_p={max(2*q+1 for q,_ in all_congs):,}", flush=True)
        print(f"  Saved to {out_path}", flush=True)
    else:
        print(f"\nFinished lifts with {len(U):,} uncovered points at M={M:,} ({pp}).", flush=True)


if __name__ == "__main__":
    solve_no_p5_p7()
