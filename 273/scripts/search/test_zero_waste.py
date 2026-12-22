"""Zero-Waste Branch-and-Prune Solver for K_E (4k+1 prime)!

Key rule:
1. Apply small ODD moduli (3, 7, 9, 15, ...) GLOBALLY so they cover all branches with 0 waste!
2. Apply small EVEN moduli (4, 10, 18, 22, ...) to kill 0 mod 4 and shrink 2 mod 4 & 1 mod 2!
3. When solving a branch r (mod B), ONLY offer moduli with gcd(k, B) >= 2 (or B | k first!),
   sorted by (gcd(k, B) DESC, k DESC) so BLS uses large high-efficiency moduli first!
4. Prune each solved branch smallest-k-first!
"""
import math
import time
import numpy as np
from hierarchical_bls import is_prime, get_divisors
from rg_solver import cover_branch_sparse
from solve_complete_273 import build_adaptive_cover_tree


def solve_KE_zero_waste():
    pred = lambda k: is_prime(4 * k + 1)
    # Inspect small moduli in K_E:
    small_K = [k for k in range(2, 120) if pred(k)]
    print("Small K_E (<120):", small_K, flush=True)

    # Global top-level congruences with ZERO or tiny overlap!
    # 3: 0 mod 3 (covers 1/3)
    # 4: 0 mod 4 (covers 1/4 of remaining = 1/6; total 1/2!)
    # 7: 0 mod 7 (covers 1/7 of ALL remaining 6 mod-12 classes!)
    # 9: 1 mod 9 (covers 1/3 of {1, 7, 10} mod 12 -> ZERO overlap with 0 mod 3!)
    # 15: 2 mod 15 (covers 1/5 of {2, 5, 11} mod 12 -> ZERO overlap with 0 mod 3!)
    # Wait: let's NOT guess global small moduli — let flat BLS on ONLY ODD moduli dividing 75,600
    # cover all branches globally? No, even simpler:
    # Let's see how much S_raw is inside K_E for:
    #   (a) odd k | M
    #   (b) k == 2 mod 4
    #   (c) k == 0 mod 4
    pp_test = {2: 5, 3: 4, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1}
    divs = get_divisors(pp_test)
    ks = [k for k in divs if k >= 2 and pred(k)]
    for rem4 in [0, 1, 2, 3]:
        sub = [k for k in ks if k % 4 == rem4]
        print(f"  K_E (17-smooth) k == {rem4} mod 4: count={len(sub):4d}, sum(1/k)={sum(1/k for k in sub):.4f}", flush=True)
    for g12 in [1, 2, 3, 4, 6, 12]:
        sub = [k for k in ks if math.gcd(k, 12) == g12]
        print(f"  K_E (17-smooth) gcd(k,12)=={g12:2d}: count={len(sub):4d}, sum(1/k)={sum(1/k for k in sub):.4f}, sum(g/k)={sum(g12/k for k in sub):.4f}", flush=True)

    # WHOA!! Look at the numbers we'll print for gcd(k, 12) == 12, 6, 4, 3, 2, 1!
    # Wait: let's ALSO check solving K_E globally using ONLY 2-stage BLS:
    #   Stage 1: Flat BLS at M = 75,600? No, wait: why did flat BLS at M = 831,600 get unc = 31,538 (3.79%)?
    #   Because S(K_E, 831,600) = 1.501!
    #   Now suppose we ONLY kill (0 mod 2) using ONLY k with (2 | k)!!
    #   Let's test killing Branch 0 mod 2 (= {2, 10} mod 12 after (3,0),(4,0)) using ONLY EVEN k!!
    all_congs = [(3, 0), (4, 0)]
    used_k = {3, 4}

    pp0 = {2: 4, 3: 3, 5: 2, 7: 1}
    M0 = 75_600
    U_even = [x for x in range(M0) if (x % 12) in (2, 10)]
    print(f"\n--- Solving 0 mod 2 ({len(U_even):,}/{M0:,}) using ONLY EVEN k (zero odd k touched!) ---", flush=True)
    ok_e, raw_e, _ = cover_branch_sparse(
        U_even, M0, pp0, [11, 2, 13, 3, 2, 7, 17],
        lambda k: (k % 2 == 0) and pred(k), used_k, name="KE-0m2-EVENONLY", n_workers=12, max_sweeps=250
    )
    if ok_e:
        print(f"  0 mod 2 solved with ONLY EVEN k: {len(raw_e)} congs, S_even_raw={sum(1/k for k,_ in raw_e):.4f}", flush=True)
        # Now ALL odd k are 100% untouched! And 1 mod 2 is ALL that remains!
        # Change variables z = 2*w + 1!
        # Every remaining EVEN k = 2*k' becomes k' on w (2x boost!!)!
        # Every remaining ODD k stays k on w!
        used_k |= {k for k, _ in raw_e}
        all_congs.extend(raw_e)

        # Now compute the remaining problem on w (where z = 2*w + 1, z != 0 mod 3 -> w != 1 mod 3!)
        # Moduli available on w:
        #   - odd k not in used_k: modulus k on w
        #   - even k = 2*k' not in used_k: modulus k' on w!
        # Let's check S_on_w at M_w = 831,600!!
        pp_w = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
        M_w = 831_600
        # Available moduli on w:
        # Wait: an integer m_w | M_w can come from EITHER k = m_w (odd, not used) OR k = 2*m_w (even, not used)!
        # Note: if BOTH m_w and 2*m_w are available, BOTH give modulus m_w on w (two distinct residues mod m_w!!)!
        w_mods = []
        for d in get_divisors(pp_w):
            if d >= 2:
                if d % 2 == 1 and d not in used_k and pred(d):
                    w_mods.append((d, d))       # (mod_on_w, original_k)
                if (2 * d) not in used_k and pred(2 * d):
                    w_mods.append((d, 2 * d))   # (mod_on_w, original_k)
        # Remember (3, 0) on z ALREADY killed z == 0 mod 3 -> w == 1 mod 3!
        # Wait: what about 0 mod 2 on z? Already killed!
        S_w_831k = sum(1.0 / mw for mw, _ in w_mods)
        print(f"  After killing 0 mod 2: remaining on w (z=2w+1, w!=1 mod 3): {len(w_mods)} moduli at M_w=831,600, S_w={S_w_831k:.4f} (PLUS 1/3 already killed by k=3 -> effective S_w = {S_w_831k + 1/3:.4f}!!)", flush=True)


if __name__ == "__main__":
    solve_KE_zero_waste()
