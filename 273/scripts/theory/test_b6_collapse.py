r"""
TEST THE B=6 ('5 mod 6') AFFINE BRANCH-COLLAPSE ON POOL E (Split #1: even 3-smooth + P^+ in {7, 13, 19, 29})
AND ON POOL O (odd 3-smooth + P^+ in {5, 11, 17, 23, 31})!

Watch what happens when you sequentially extinguish:
  Stage 1: '0 mod 3' (via k=3, q=6) and '0 mod 4' (via k=4, q=8)
  Stage 2: '2 mod 4' (only {2, 10} mod 12 — 29/432 = 6.7%!) -> LOCKS B=2 (ONLY odd residues left!)
  Stage 3: '1 mod 6' (only {1, 7} mod 12 — already half-killed by k=9, 27!) -> LOCKS B=6 (ONLY '5 mod 6' left!)
  Stage 4: Measure S_eff and BBMST eta of remaining UNUSED Pool E moduli on the single surviving class '5 mod 6'!!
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

def test_target_kill(M, target_residues_mod12, pool_eff_mods, already_covered, used_q, label):
    """
    Greedily place moduli from pool_eff_mods (prioritizing moduli that hit ONLY target_residues_mod12!)
    to completely extinguish ALL uncovered residues in target_residues_mod12!
    """
    # Build target mask mod M
    target_set = set(target_residues_mod12)
    unc_target = bytearray(M)
    t_cnt = 0
    for x in range(M):
        if already_covered[x] == 0 and (x % 12) in target_set:
            unc_target[x] = 1
            t_cnt += 1
    print(f"\n[{label}] Initial uncovered in {sorted(target_set)} mod 12: {t_cnt}/{M} ({100*t_cnt/M:.3f}%)")

    # Sort candidate moduli: prefer moduli divisible by gcd that restricts them to target_set, then by eff_m!
    # Specifically, score a placement (m, r) by: target_covered / (1.0 + 0.01 * m)
    # Better: ONLY allow placements whose residue r mod gcd(m, 12) lies inside target_set (when possible),
    # or maximize target_covered!
    avail = [(em, q) for em, q in pool_eff_mods if q not in used_q and M % em == 0]
    placed = []
    for em, q in avail:
        if t_cnt == 0:
            break
        # Find residue r mod em maximizing target hits; tie-break by total hits on non-target too?
        # NO! Tie-break by MINIMAL non-target waste? Actually hitting non-target is FREE bonus coverage!
        # Wait: only use a modulus if it covers a GOOD fraction of its own capacity on target!
        # Check best residue r mod em
        best_r, best_c = -1, 0
        # Fast scan: if gcd(em, 12) > 1, only scan r whose r % gcd(em, 12) can match target_set!
        g12 = math.gcd(em, 12)
        valid_r12 = {x % g12 for x in target_set}
        for r in range(em):
            if (r % g12) not in valid_r12:
                continue
            c = sum(unc_target[r::em])
            if c > best_c:
                best_c, best_r = c, r
        if best_c > 0:
            # Place it!
            unc_target[best_r::em] = b'\x00' * len(unc_target[best_r::em])
            already_covered[best_r::em] = b'\x01' * len(already_covered[best_r::em])
            t_cnt -= best_c
            used_q.add(q)
            placed.append((em, q, best_r, best_c))
    print(f"  Placed {len(placed)} moduli -> remaining in target = {t_cnt}/{M} ({100*t_cnt/M:.5f}%)")
    if placed:
        print(f"  First 15 placed (eff_m, q, r, target_hits): {placed[:15]}")
    return t_cnt, placed

def main():
    # Pool E (Split #1b with q=8): even 3-smooth + P^+(q) in {7, 13, 19, 29}
    # Let's test on M_eff = 2^4 * 3^3 * 5 * 7 * 13 = 196,560 (so q divides 2^5 * 3^3 * 5 * 7 * 13 = 393,120!)
    # Wait: even better, M_eff = 2^4 * 3^3 * 5^2 * 7 * 13 = 982,800? Let's test 196,560 first (super fast!)
    M = 2**4 * 3**3 * 5 * 7 * 13 # 196,560
    divs_2M = divisors_from_factors([(2, 5), (3, 3), (5, 1), (7, 1), (13, 1)])
    pool_E_mods = []
    for q in divs_2M:
        if q >= 3 and is_prime(2*q + 1):
            pm = pmax(q)
            if (pm <= 3 and q % 2 == 0) or (pm in {7, 13}):
                em = q // 2 if q % 2 == 0 else q
                if M % em == 0:
                    pool_E_mods.append((em, q))
    pool_E_mods.sort()
    print(f"Pool E on M_eff = {M} (2^4*3^3*5*7*13): {len(pool_E_mods)} moduli, S_eff = {sum(1/m for m,_ in pool_E_mods):.5f}")

    # CHECK EXACT EFFECTIVE DENSITY OF POOL E *INSIDE* '2 mod 4' ({2, 10} mod 12)!
    # Inside '2 mod 4' (which is ONLY 2/12 = 1/6 of Z after 0 mod 3 is killed!):
    # Wait: EVERY modulus em with 4 | em can be placed ENTIRELY inside '2 mod 4'!
    # Let's compute sum of 1/em for ALL 4|em in pool_E_mods (excl k=4):
    s_4div = sum(1.0/em for em, q in pool_E_mods if em % 4 == 0 and em > 4)
    s_12div = sum(1.0/em for em, q in pool_E_mods if em % 12 == 0)
    print(f"  4 | em (em > 4): sum(1/em) = {s_4div:.4f} -> inside '2 mod 4' (density 1/6), effective density = {6*s_4div:.4f}!!")
    print(f" 12 | em         : sum(1/em) = {s_12div:.4f} -> inside a SINGLE class mod 12 (density 1/12), effective density = {12*s_12div:.4f}!!")

    # Now simulate Stage 1 -> Stage 2 -> Stage 3!
    covered = bytearray(M)
    used_q = set()
    # Stage 1: k=3 (q=6) on 0 mod 3, k=4 (q=8) on 0 mod 4
    for em, q, r in [(3, 6, 0), (4, 8, 0)]:
        covered[r::em] = b'\x01' * len(covered[r::em])
        used_q.add(q)

    # Stage 2: Extinguish '2 mod 4' ({2, 10} mod 12) using ONLY moduli with 2 | em (so we don't waste odd moduli on it!)
    even_only = [(em, q) for em, q in pool_E_mods if em % 2 == 0]
    t2, p2 = test_target_kill(M, [2, 10], even_only, covered, used_q, "STAGE 2: Kill {2, 10} mod 12 using ONLY even eff_m")

    # Stage 3: Check remaining uncovered per mod 12 AND compute S_eff of ALL UNUSED Pool E moduli on the surviving classes!
    by12 = [sum(1 for x in range(r, M, 12) if covered[x] == 0) for r in range(12)]
    print(f"\nAfter Stage 2, uncovered grouped by mod 12: {by12}")
    print(f"  Total uncovered = {sum(by12)}/{M} ({100*sum(by12)/M:.3f}%), used {len(used_q)}/{len(pool_E_mods)} moduli")

    # Stage 3b: Extinguish '1 mod 6' ({1, 7} mod 12) using ONLY moduli with 3 | em!
    div3_only = [(em, q) for em, q in pool_E_mods if em % 3 == 0]
    t3, p3 = test_target_kill(M, [1, 7], div3_only, covered, used_q, "STAGE 3: Kill {1, 7} mod 12 using ONLY 3|em")

    by12 = [sum(1 for x in range(r, M, 12) if covered[x] == 0) for r in range(12)]
    print(f"\nAfter Stage 3, uncovered grouped by mod 12: {by12}")
    print(f"  Total uncovered = {sum(by12)}/{M} ({100*sum(by12)/M:.3f}%), used {len(used_q)}/{len(pool_E_mods)} moduli")

    # NOW COMPUTE EFFECTIVE DENSITY ON '5 mod 6' ({5, 11} mod 12) OF ALL UNUSED MODULI IN POOL E (up to 29-smooth, q <= 500,000)!
    # Wait: even just on M_big = 2^6 * 3^4 * 5^2 * 7^2 * 13 * 19 * 29!
    divs_big = divisors_from_factors([(2, 6), (3, 4), (5, 2), (7, 2), (13, 1), (19, 1), (29, 1)])
    unused_on_5mod6 = []
    for q in divs_big:
        if q >= 3 and q not in used_q and is_prime(2*q + 1):
            pm = pmax(q)
            if (pm <= 3 and q % 2 == 0) or (pm in {7, 13, 19, 29}):
                em = q // 2 if q % 2 == 0 else q
                # On '5 mod 6', effective modulus is em // gcd(em, 6)!!
                eff_5mod6 = em // math.gcd(em, 6)
                unused_on_5mod6.append((eff_5mod6, em, q))
    unused_on_5mod6.sort()
    S_5mod6 = sum(1.0 / m for m, _, _ in unused_on_5mod6)
    print(f"\n!!! RESULT ON SURVIVING CLASS '5 mod 6' (B=6 RENORMALIZATION!!) !!!")
    print(f"  Unused Pool E moduli (2^6*3^4*5^2*7^2*13*19*29): {len(unused_on_5mod6)} moduli")
    print(f"  EFFECTIVE S_eff ON '5 mod 6' = {S_5mod6:.5f}  (vs 1.72 BLS IMPLOSION THRESHOLD!!)")
    print(f"  Smallest 25 eff moduli (eff_5mod6, em, q): {unused_on_5mod6[:25]}")

if __name__ == '__main__':
    main()
