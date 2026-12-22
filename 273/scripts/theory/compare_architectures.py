"""
Compare Global Tree Architectures for Erdős Problem #273:
- Architecture A: Asymmetric Mod-3 Collapse in System O (kill 0 mod 3 with q=3, kill 1 mod 3 with 13 moduli from 3*K_3)
- Architecture B: Pre-solve System E cheaply with minimal footprint on Q_O (e.g. giving q=2 + small even moduli to E!)
- Architecture C: Balanced System O (keep q=3, 6, 9, 15, ... working together across 1,2 mod 3) + System E with q=2, 8, 14, 20, ...

Evaluates exact BBMST eta (modified for multiset / effective moduli!) and reciprocal density for every residual branch!
"""

import math
from collections import defaultdict

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True

def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def lcm(a, b):
    return a // math.gcd(a, b) * b

def bbmst_multiset(moduli_list, delta_map=None):
    """
    BBMST distortion sieve on a MULTISET of effective moduli (each entry is one congruence of modulus d).
    (Note: in BBMST, multiple congruences of the same modulus d simply appear as multiple terms in N_i!)
    """
    groups = defaultdict(list)
    all_primes = set()
    for d in moduli_list:
        fac = factorize(d)
        p_max = max(fac.keys())
        all_primes.update(fac.keys())
        j = fac[p_max]
        m_d = d // (p_max ** j)
        groups[p_max].append((d, m_d, j, frozenset(p for p in fac if p != p_max)))
    primes = sorted(all_primes)
    if delta_map is None:
        # Simple fast heuristic delta: 0 for 2,3; 0.4 for 5; 0.5 for >= 7
        delta_map = {}
        for p in primes:
            if p <= 3: delta_map[p] = 0.0
            elif p == 5: delta_map[p] = 0.4
            else: delta_map[p] = 0.5
    def nu(pset):
        v = 1.0
        for p in pset:
            v /= (1.0 - delta_map.get(p, 0.0))
        return v
    total = 0.0
    for p in primes:
        items = groups[p]
        if not items: continue
        m1 = sum(nu(ps) / d for d, m_d, j, ps in items)
        delta = delta_map.get(p, 0.0)
        if delta > 0:
            by_m = defaultdict(lambda: [0.0, None])
            for d, m_d, j, ps in items:
                by_m[m_d][0] += 1.0 / (p ** j)
                by_m[m_d][1] = ps
            m_list = list(by_m.items())
            m2 = 0.0
            for i1, (mv1, (s1, ps1)) in enumerate(m_list):
                m2 += (s1 * s1) * nu(ps1) / mv1
                for i2 in range(i1 + 1, len(m_list)):
                    mv2, (s2, ps2) = m_list[i2]
                    m2 += 2.0 * s1 * s2 * nu(ps1 | ps2) / lcm(mv1, mv2)
            t2 = m2 / (4.0 * delta * (1.0 - delta))
        else:
            t2 = float('inf')
        total += min(m1, t2)
    return total

def optimize_delta_small(moduli_list):
    all_primes = sorted({p for d in moduli_list for p in factorize(d)})
    dmap = {p: (0.0 if p <= 3 else 0.5) for p in all_primes}
    best = bbmst_multiset(moduli_list, dmap)
    for p in all_primes[:12]:
        best_g = dmap[p]
        for g in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5]:
            dmap[p] = g
            v = bbmst_multiset(moduli_list, dmap)
            if v < best - 1e-9:
                best = v
                best_g = g
        dmap[p] = best_g
    return best, dmap

def main():
    Q_O = [q for q in range(3, 1501) if is_prime(2*q + 1)]
    S1_360 = {3, 6, 9, 15, 18, 30, 36, 54, 90, 120, 135, 216, 270, 1080}

    print("=" * 78)
    print("ARCHITECTURE A: System O kills '0 mod 3' (q=3) and '1 mod 3' (13 moduli in S1_360)")
    print("=" * 78)
    rem_A = [q for q in Q_O if q not in S1_360]
    # Suppose we split rem_A between System O's '2 mod 3' and System E's '1 mod 2'!
    # Wait: first check EACH branch if it got ALL of rem_A:
    eff_O_2mod3_all = [q // 3 if q % 3 == 0 else q for q in rem_A]
    eff_E_1mod2_all = [q // 2 if q % 2 == 0 else q for q in rem_A]
    eta_O_all, _ = optimize_delta_small(eff_O_2mod3_all)
    eta_E_all, _ = optimize_delta_small(eff_E_1mod2_all)
    print(f"If given ALL of rem_A (q <= 1500):")
    print(f"  System O ('2 mod 3') : sum(1/m)={sum(1/m for m in eff_O_2mod3_all):.4f}, BBMST eta={eta_O_all:.4f}")
    print(f"  System E ('1 mod 2') : sum(1/m)={sum(1/m for m in eff_E_1mod2_all):.4f}, BBMST eta={eta_E_all:.4f}")

    # NOW SPLIT rem_A DISJOINTLY between System O ('2 mod 3') and System E ('1 mod 2')!!
    # SMARTEST DISJOINT RULE:
    # - Moduli with 3 | q and 2 !| q (i.e. q = 3 mod 6): 3x boost on '2 mod 3', only 1x on '1 mod 2' -> GIVE TO SYSTEM O!
    # - Moduli with 2 | q and 3 !| q (i.e. q = 2, 4 mod 6): 2x boost on '1 mod 2', only 1x on '2 mod 3' -> GIVE TO SYSTEM E!
    # - Moduli with 6 | q: 3x boost on '2 mod 3', 2x boost on '1 mod 2' -> GIVE TO SYSTEM O (or split)!
    # - Moduli coprime to 6 (q = 5 mod 6): 1x on both -> split or give to whichever needs it!
    for split_name, rule in [
        ("Rule 1: O gets (3|q) + half(coprime 6); E gets (2|q, 3!|q) + half(coprime 6)",
         lambda q: 'O' if (q % 3 == 0) else ('E' if q % 2 == 0 else ('O' if (q % 12 == 5) else 'E'))),
        ("Rule 2: O gets (3|q, 2!|q) + (coprime 6); E gets ALL (2|q)!",
         lambda q: 'E' if (q % 2 == 0) else 'O'),
        ("Rule 3: O gets (3|q) + ALL (coprime 6); E gets (2|q, 3!|q)",
         lambda q: 'E' if (q % 2 == 0 and q % 3 != 0) else 'O'),
        ("Rule 4: O gets (3|q, 2!|q) + half(6|q) + half(cop6); E gets (2|q, 3!|q) + half(6|q) + half(cop6)",
         lambda q: ('O' if (q // 6) % 2 == 1 else 'E') if (q % 6 == 0) else ('O' if q % 3 == 0 else ('E' if q % 2 == 0 else ('O' if (q // 6) % 2 == 0 else 'E')))),
    ]:
        pool_O = [q // 3 if q % 3 == 0 else q for q in rem_A if rule(q) == 'O']
        pool_E = [q // 2 if q % 2 == 0 else q for q in rem_A if rule(q) == 'E']
        eta_O, _ = optimize_delta_small(pool_O)
        eta_E, _ = optimize_delta_small(pool_E)
        print(f"\n  [{split_name}]")
        print(f"    System O ('2 mod 3'): |M|={len(pool_O):3d}, min={min(pool_O):2d}, sum={sum(1/m for m in pool_O):.4f}, BBMST eta={eta_O:.4f}")
        print(f"    System E ('1 mod 2'): |M|={len(pool_E):3d}, min={min(pool_E):2d}, sum={sum(1/m for m in pool_E):.4f}, BBMST eta={eta_E:.4f}")

    print("\n" + "=" * 78)
    print("ARCHITECTURE B: CLEAN PARITY-MOD-3 PARTITION BEFORE TOUCHING ANYTHING!")
    print("Give ALL even q (except maybe q=6?) to System E, and ALL odd q to System O? Wait:")
    print("=" * 78)
    # Wait: check what happens if System E gets ONLY q=2 + EVEN q (i.e. K_E = {k >= 2 : 4k+1 prime})!
    # Wait: if System E gets q=2 + ALL even q, then System O only has ODD q -> Erdős-Selfridge odd covering! IMPOSSIBLE/OPEN!
    # AHA!! System O MUST have EVEN q!! (Otherwise System O would be an ODD covering system!)
    print("CRITICAL INSIGHT: System O CANNOT use only odd q (that would solve the Erdős-Selfridge odd covering conjecture!).")
    print("So System O MUST use even moduli q (powers of 2)! Specifically, q=6, 8, 14, 18, 20, 30, 36... MUST be shared!")

    # NOW TEST ARCHITECTURE C: What if System E ALSO uses Mod-3 collapse (via q=6 -> k=3 on '1 mod 2'!)
    # Wait: on '1 mod 2', BOTH q=3 AND q=6 act as k=3!
    # Wait: if System O gets q=3 (covers '0 mod 3' of O) and System E gets q=6 (covers '0 mod 3' of E's '1 mod 2')!
    print("\n" + "=" * 78)
    print("ARCHITECTURE C: SYMMETRIC SPLIT — O gets q=3 (kills 0 mod 3), E gets q=2, 6 (kills 0 mod 2 and 1 mod 6)!")
    print("=" * 78)
    # After O uses q=3 -> O has {1, 2} mod 3 remaining (effective factor 1.5x on 3|q, 1x on 3!|q)
    # After E uses q=2, 6 -> E has {3, 5} mod 6 remaining (density 1/3 of Z! Effective factor 3x on 6|q, 2x on 2|q 3!|q, 1.5x on 3|q 2!|q, 1x on coprime 6!)
    # WHOA!! CHECK THAT!!
    # Look at the effective density multipliers after JUST THREE MODULI {q=2, q=3, q=6} (i.e. p=5, 7, 13):
    # - System E uses q=2 (kills 0 mod 2) and q=6 (kills 1 mod 6): ONLY {3, 5} mod 6 left (density 1/3 of Z)!
    # - System O uses q=3 (kills 0 mod 3): ONLY {1, 2} mod 3 left (density 2/3 of Z)!
    # Wait: in System E, if we ALSO kill '3 mod 6' using q=18 (k=3 inside '3 mod 6'?) No, 18/6 = 3!
    # WAIT A SECOND!! CHECK '3 mod 6' IN SYSTEM E!!
    # Every q = 6*k (with 12k + 1 prime!) acts as MODULUS k inside '3 mod 6' of System E!!
    # Wait: 6*k in System E means p = 12k + 1 prime!
    # What is K_6 = {k >= 2 : 12k + 1 prime}?
    K6 = [k for k in range(2, 100) if is_prime(12*k + 1)]
    print(f"K_6 = {{k >= 2 : 12k + 1 prime}} <= 100: {K6[:25]}")
    # Look! K_6 has k = 3 (q=18, p=37), 5 (q=30, p=61), 6 (q=36, p=73), 8 (q=48, p=97), 9 (q=54, p=109), 13 (q=78, p=157), 15 (q=90, p=181)...
    # Notice k=2 (q=12, p=25) is MISSING from K_6, whereas k=2 (q=6, p=13) IS IN K_3!!
    # THAT'S WHY giving q=6 to System O (inside K_3) gave a 13-congruence collapse of '1 mod 3'!

    # Let's check System E's '1 mod 2' if System E gets q=2 + q=8 (covers 1 mod 8 -> 1/4 of '1 mod 2'!)
    # AND check Rule 2 above: look at Rule 2's BBMST numbers!!
    # Wait: in Rule 2, System O got NO even q! That's why we MUST check a rule where BOTH O and E get even q!
    print("\n--- BEST DISJOINT SPLIT UNDER ARCHITECTURE A (BOTH O and E get even q + small moduli!) ---")
    # In Architecture A:
    # System O already killed 0 mod 3 (q=3) and 1 mod 3 (13 moduli in S1_360).
    # Remaining for System O is ONLY '2 mod 3' (where 3|q gives 3x boost!).
    # Remaining for System E is ONLY '1 mod 2' (where 2|q gives 2x boost!).
    # Wait: in '2 mod 3', we STILL NEED EVEN MODULI (i.e. 6|q OR 2|q, 3!|q) so '2 mod 3' isn't all-odd!
    # Look at Rule 4 above AND test giving O: all (3|q) [which INCLUDES 6|q: 48, 78, 96, 114, 138, 156, 168, 198, ...] + half of coprime-6!
    # Wait: in Rule 1 above, O ALREADY GOT ALL (6|q) -> EVEN effective moduli on '2 mod 3'!!
    # Let's check what EVEN effective moduli O gets in Rule 1 (q = 6k -> eff mod 2k, which IS EVEN!!):
    O_rule1_eff = sorted([q // 3 if q % 3 == 0 else q for q in rem_A if (q % 3 == 0) or (q % 2 == 1 and q % 12 == 5)])
    E_rule1_eff = sorted([q // 2 if q % 2 == 0 else q for q in rem_A if not ((q % 3 == 0) or (q % 2 == 1 and q % 12 == 5))])
    print(f"Rule 1 smallest 20 eff moduli for O ('2 mod 3'): {O_rule1_eff[:20]}")
    print(f"Rule 1 smallest 20 eff moduli for E ('1 mod 2'): {E_rule1_eff[:20]}")

    # WAIT A SECOND!! What if in Rule 1 we ALSO give q=8 (eff 4 for E) to E, q=5 (eff 5 for O) to O,
    # q=14 (eff 7 for E) to E, q=21 (eff 7 for O) to O, q=20 (eff 10 for E) to E, q=11 (eff 11 for E) to E,
    # q=33 (eff 11 for O) to O, q=26 (eff 13 for E) to E, q=39 (eff 13 for O) to O, q=48 (eff 16 for O) to O!!
    # WAIT A SECOND!! CHECK EVEN MODULI IN O_rule1_eff!!
    even_in_O = [m for m in O_rule1_eff if m % 2 == 0]
    print(f"EVEN eff moduli in O_rule1 (q <= 1500): count={len(even_in_O)}, smallest 15 = {even_in_O[:15]}")
    # Notice: 16, 26, 32, 38, 46, 52, 56, 62, 66, 70, 74, 76, 86, 88, 92... -> min even is 16!
    # If we also give q=8 or q=14 or q=20 to O? Check!
    # Actually: let's check giving E ONLY {2} + {all q = 2, 4 mod 6 EXCEPT q=8} vs giving q=8 to E!
    for give_to_O in [[], [8], [8, 14], [8, 14, 20]]:
        gset = set(give_to_O)
        pO = [q // 3 if q % 3 == 0 else q for q in rem_A if (q % 3 == 0) or (q in gset) or (q % 2 == 1 and q % 12 == 5)]
        pE = [q // 2 if q % 2 == 0 else q for q in rem_A if not ((q % 3 == 0) or (q in gset) or (q % 2 == 1 and q % 12 == 5))]
        eO, _ = optimize_delta_small(pO)
        eE, _ = optimize_delta_small(pE)
        print(f"  Move {str(give_to_O):12s} to O -> O: sum={sum(1/m for m in pO):.4f}, eta={eO:.4f} (min even={min(m for m in pO if m%2==0):2d}) | E: sum={sum(1/m for m in pE):.4f}, eta={eE:.4f} (min={min(pE):2d})")

if __name__ == '__main__':
    main()
