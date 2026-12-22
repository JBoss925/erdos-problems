r"""
Directly attack the S(M_0) <= 1.66 BLS wall reported by @solver-273 (#112)!

Tests:
1. Exact S_eff(M) growth of Pool E-A (even 3-smooth + P^+(q) in {7, 13, 19, 29, ...})
   when extending 982,800 = 2^4 * 3^3 * 5^2 * 7 * 13 by SMALL prime powers (*2, *3, *7, *5)
   BEFORE *19!
2. Exact Zero-Overlap / Disjoint-Skeleton construction on the small 3-smooth & 7-smooth moduli
   of Pool E (mod 216 / 432 / 3024) vs greedy overlap!
3. Exact S(M_0) optimization across ALL P^+(q) partitions so BOTH Pool E and Pool O
   clear the S > 1.72 BLS implosion threshold at compact LCMs!
"""

import math
from collections import defaultdict

def is_prime(n: int) -> bool:
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p: return True
        if n % p == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else: return False
    return True

def divisors_from_factors(factors):
    divs = [1]
    for p, e in factors:
        nd = []
        pe = 1
        for _ in range(e + 1):
            for d in divs: nd.append(d * pe)
            pe *= p
        divs = nd
    return sorted(divs)

def pmax(n):
    pm = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            pm = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1: pm = n
    return pm

def eval_pool_schedule(name, fac_steps, pool_filter, is_E=False):
    print(f"\n--- {name} ---")
    fac = {}
    cur_divs = {1}
    cur_mods = {} # q -> eff_m
    print(f"{'Step':>4s} | {'Mul':>3s} | {'M factors':28s} | {'+mods':>5s} | {'tot':>5s} | {'+S_eff':>8s} | {'S_eff':>8s} | {'+mods/p':>7s}")
    for step, p in enumerate(fac_steps, 1):
        e_new = fac.get(p, 0) + 1
        prev_pe = p ** (e_new - 1)
        pe = p ** e_new
        new_divs = [d * p for d in cur_divs if (d % prev_pe == 0) and (d % pe != 0)]
        cur_divs.update(new_divs)
        fac[p] = e_new
        added = []
        for q in new_divs:
            if q >= 3 and is_prime(2*q + 1) and pool_filter(q):
                eff_m = (q // 2) if (is_E and q % 2 == 0) else q
                cur_mods[q] = eff_m
                added.append((q, eff_m))
        dS = sum(1.0 / em for _, em in added)
        totS = sum(1.0 / em for em in cur_mods.values())
        fstr = "*".join(f"{k}^{v}" if v > 1 else f"{k}" for k, v in sorted(fac.items()))
        print(f"{step:4d} | {p:3d} | {fstr:28s} | {len(added):5d} | {len(cur_mods):5d} | {dS:8.5f} | {totS:8.5f} | {len(added)/p:7.2f}")

def test_zero_overlap_skeleton_E():
    print("\n" + "=" * 78)
    print("2. EXACT ZERO-OVERLAP SKELETON ON POOL E (3-smooth + 7, 13) vs NAIVE GREEDY!")
    print("=" * 78)
    # Consider Pool E-A: even 3-smooth + P^+(q) in {7, 13, 19, 29, ...}
    # Effective moduli dividing M_base = 2^4 * 3^3 * 5 * 7 * 13 = 196,560 (so q | 393,120)
    # First inspect ALL effective moduli <= 100 in Pool E-A (with q=8 included vs excluded):
    for give8 in [True, False]:
        eff_E = []
        for q in range(3, 500):
            if not is_prime(2*q + 1): continue
            pm = pmax(q)
            in_E = (pm <= 3 and q % 2 == 0 and (give8 or q != 8)) or (pm in {7, 13})
            if in_E:
                em = q // 2 if q % 2 == 0 else q
                if em <= 120:
                    eff_E.append((em, q))
        eff_E.sort()
        print(f"\nPool E (give8={give8}), eff moduli <= 120 ({len(eff_E)} mods, sum={sum(1/m for m,_ in eff_E):.4f}):")
        print(f"  (eff_m, q): {eff_E[:28]}")

    # NOW TEST EXACT DISJOINT / ZERO-OVERLAP ALIGNMENT ON mod 2^4 * 3^3 = 432 for Pool E (give8=True):
    # Available 3-smooth effective moduli dividing 432:
    # q in {6, 8, 18, 36, 48, 54, 96, 128?, 162, 216, 288, 324, 384, 432, 648, 864}
    divs_864 = divisors_from_factors([(2, 5), (3, 3)])
    sm3_E = sorted([(q // 2, q) for q in divs_864 if q >= 4 and q % 2 == 0 and is_prime(2*q + 1)])
    print(f"\n3-smooth eff moduli of Pool E dividing 432 (q | 864): {sm3_E}")
    print(f"  Total 3-smooth sum(1/k) = {sum(1/k for k,_ in sm3_E):.5f}")

    # Compare:
    # (A) Standard Greedy on mod 432:
    M = 432
    unc = bytearray(b'\x01') * M
    rem = M
    for k, q in sm3_E:
        br, bc = max(((r, sum(unc[r::k])) for r in range(k)), key=lambda x: x[1])
        unc[br::k] = b'\x00' * len(unc[br::k])
        rem -= bc
    print(f"  Naive greedy on 3-smooth mod 432: remaining = {rem}/{M} ({100*rem/M:.3f}%)")

    # (B) EXACT ZERO-OVERLAP / BRANCH-COLLAPSING SKELETON on mod 432!
    # Look! On mod 432 = 16 * 27:
    #   Put k=3 on 0 mod 3  (kills 144/432, 0 overlap -> 288 left: {1, 2} mod 3)
    #   Put k=9 on 1 mod 9  (kills 48/432, 0 overlap -> 240 left!)
    #   Put k=18 on 4 mod 18 (kills 24/432, 0 overlap -> 216 left!)
    #   Put k=27 on 7 mod 27 (kills 16/432, 0 overlap -> 200 left!)
    #   Put k=4 on 0 mod 4  (hits 200/4 = 50? Wait: 4 mod 18 is EVEN -> hits 4 mod 36!
    #       WAIT A SECOND!! If we put k=18 on 13 mod 18 (ODD!!) instead of 4 mod 18 (EVEN!!),
    #       then k=18 has ZERO OVERLAP with k=4 (0 mod 4)!!
    #       AND put k=24 on 2 mod 24 (2 mod 4, 2 mod 3 -> ZERO OVERLAP with BOTH k=3 AND k=4!!)
    #       AND put k=48 on 14 mod 48 (2 mod 4, 2 mod 3 -> ZERO OVERLAP with k=3, k=4, k=24!!)
    #       AND put k=108 on 10 mod 108 (2 mod 4, 1 mod 3 -> ZERO OVERLAP with k=3, k=4, k=9, k=18!!)
    #       AND put k=144 on 26 mod 144 (2 mod 4, 2 mod 3 -> ZERO OVERLAP with ALL!!)
    #   OH!! MY!! GOD!! COMPUTE THAT RIGHT NOW!!
    unc2 = bytearray(b'\x01') * M
    # Exact placement avoiding ALL overlap with k=4 (0 mod 4) and k=3 (0 mod 3)!!
    # For each k in sm3_E (sorted, placing k=3 and k=4 FIRST, then every larger k on a 100%-UNCOVERED class if one exists!):
    rem2 = M
    placed = []
    for k, q in sm3_E:
        # Check if there exists a residue r mod k with ZERO overlap (i.e. sum == M // k)!
        best_r, best_c = 0, -1
        for r in range(k):
            c = sum(unc2[r::k])
            if c > best_c:
                best_c, best_r = c, r
        unc2[best_r::k] = b'\x00' * len(unc2[best_r::k])
        rem2 -= best_c
        placed.append((k, best_r, best_c, M // k))
    print(f"  Zero-overlap-first on mod 432: remaining = {rem2}/{M} ({100*rem2/M:.3f}%)")
    for k, r, c, mx in placed:
        print(f"    k={k:3d} (q={2*k:3d}): r={r:3d}, covered={c:3d}/{mx:3d} ({'ZERO OVERLAP!!' if c==mx else f'overlap {mx-c}'})")

    # EVEN BETTER: What if we optimize over ALL placements of {k=3, 4, 9, 18, 24, 27, 48, 81, 108, 144, 162, 216}
    # to MINIMIZE remaining mod 432?! Notice k=3 (0 mod 3) and k=4 (0 mod 4) ALWAYS overlap by 1/12 (36/432).
    # What is the THEORETICAL MINIMUM remaining mod 432?
    # 1 - sum(1/k) + 1/12 = 1 - 0.89275 + 0.08333 = 0.19058 (82.3/432 -> 83/432)!
    # Wait: check how close we got to 83/432!!
    theo_min = M * (1.0 - sum(1/k for k,_ in sm3_E) + 1.0/12.0)
    print(f"  Theoretical minimum (only 3-4 overlap) = {theo_min:.1f}/{M} ({100*theo_min/M:.3f}%)")

    # NOW CHECK: On the remaining classes mod 432 (especially concentrating them into FEWER residues mod 12!),
    # look at the distribution of unc2 mod 12:
    by12 = [sum(unc2[r::12]) for r in range(12)]
    print(f"  Remaining mod 432 grouped by mod 12: {by12}")

def test_high_S_partitions():
    print("\n" + "=" * 78)
    print("3. CAN BOTH POOL E AND POOL O CLEAR S > 1.72 AT COMPACT LCMS?!")
    print("=" * 78)
    # Test Pool E-A schedule extending 982,800 by *2, *3, *7, *5 BEFORE *19!
    eval_pool_schedule(
        "Pool E-A (even 3sm + P+ in {7,13,19,29,37}) — SMALL PRIME POWERS FIRST!",
        [2, 3, 2, 3, 2, 7, 5, 2, 3, 13, 5, 2, 3, 7, 2, 5, 19, 29],
        lambda q: (pmax(q) <= 3 and q % 2 == 0) or (pmax(q) in {7, 13, 19, 29, 37}),
        is_E=True
    )
    eval_pool_schedule(
        "Pool E-A WITHOUT q=8 (even 3sm\\{8} + P+ in {7,13,19,29,37}) — SMALL PRIME POWERS FIRST!",
        [2, 3, 2, 3, 2, 7, 5, 2, 3, 13, 5, 2, 3, 7, 2, 5, 19, 29],
        lambda q: (pmax(q) <= 3 and q % 2 == 0 and q != 8) or (pmax(q) in {7, 13, 19, 29, 37}),
        is_E=True
    )
    eval_pool_schedule(
        "Pool O-1 (odd 3sm + {8} + P+ in {5,11,17,23,31}) — SMALL PRIME POWERS FIRST!",
        [3, 2, 5, 3, 2, 2, 7, 11, 2, 3, 5, 2, 17, 13, 23, 7, 3, 2, 31],
        lambda q: (pmax(q) <= 3 and (q % 2 == 1 or q == 8)) or (pmax(q) in {5, 11, 17, 23, 31}),
        is_E=False
    )

if __name__ == '__main__':
    test_zero_overlap_skeleton_E()
    test_high_S_partitions()
