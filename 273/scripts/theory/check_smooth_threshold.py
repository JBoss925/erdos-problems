"""
Find the EXACT smoothness threshold and optimal small-modulus allocation between
System O and System E so BOTH have BBMST eta > 1.0 (and > 1.2)!

Also checks:
- What if System O uses the FULL pool first (without reserving for E), vs reserving a minimal seed for E?
- Specifically: if System O uses ONLY a realistic subset (e.g., 200-500 moduli), how easy is System E?
- What is the EXACT optimal assignment of the top 15 small moduli {3,5,6,8,9,11,14,15,18,20,21,23,26,30,36}?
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

def bbmst_eval(moduli_list, delta_map):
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

def fast_opt_bbmst(moduli_list):
    all_primes = sorted({p for d in moduli_list for p in factorize(d)})
    dmap = {p: (0.0 if p <= 3 else 0.5) for p in all_primes}
    best = bbmst_eval(moduli_list, dmap)
    for p in all_primes[:5]:
        bg = dmap[p]
        for g in [0.0, 0.15, 0.3, 0.4, 0.5]:
            dmap[p] = g
            v = bbmst_eval(moduli_list, dmap)
            if v < best - 1e-9:
                best = v
                bg = g
        dmap[p] = bg
    return best

def gen_smooth_Q(primes, limit):
    smooth = [1]
    for p in primes:
        new_s = []
        for x in smooth:
            v = x * p
            while v <= limit:
                new_s.append(v)
                v *= p
        smooth.extend(new_s)
    return sorted([q for q in smooth if q >= 3 and is_prime(2*q + 1)])

def main():
    print("=" * 78)
    print("1. SYSTEM O ALONE vs JOINT (O + E) ON B-SMOOTH POOLS (q <= 100,000)")
    print("=" * 78)
    all_ps = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for k in range(4, len(all_ps) + 1):
        ps = all_ps[:k]
        B = ps[-1]
        limit = 50000 if B <= 23 else 20000
        Q = gen_smooth_Q(ps, limit)
        # System O alone (entire Q):
        eta_O_alone = fast_opt_bbmst(Q)
        # Smart balanced split:
        # Give E: {6, 8, 14, 18, 20, 26, 30, 36, ...} -> NO, test 3 balanced splits!
        # Split 1: E gets (2|q, 3|q) = 6|q EXCEPT {18, 36, 54, 90} + {8, 20}?
        # Wait: let's optimize the split of ALL moduli by greedy marginal value? Too slow for 1000 items.
        # Better: test 2 clean modular rules:
        #   Rule A: E gets all 6|q + {8, 20} (gives E eff 3,4,9,10,15,18,24,27...)
        #   Rule B: E gets {6, 8, 20, 30, 48, 54, 90, ...} (half of 6|q + half of 4|q) + half of large moduli
        #   Rule C: E gets q=6,8,14,20 + every OTHER modulus q > 30!
        QO_A = [q for q in Q if not (q % 6 == 0 or q in {8, 20})]
        QE_A = [q // 2 if q % 2 == 0 else q for q in Q if (q % 6 == 0 or q in {8, 20})]
        eOA = fast_opt_bbmst(QO_A)
        eEA = fast_opt_bbmst(QE_A)

        # Rule C: O gets {3,5,9,11,15,18,21,23,26,29,33,35,36} + odd indices > 36; E gets {6,8,14,20,30} + even indices > 36
        E_seed = {6, 8, 14, 20, 30}
        O_seed = {3, 5, 9, 11, 15, 18, 21, 23, 26, 29, 33, 35, 36}
        QO_C, QE_C = [], []
        idx = 0
        for q in Q:
            if q in O_seed:
                QO_C.append(q)
            elif q in E_seed:
                QE_C.append(q // 2 if q % 2 == 0 else q)
            else:
                # Assign even q preferentially to E (2:1) or 1:1?
                if q % 2 == 0 and (idx % 3 != 0):
                    QE_C.append(q // 2)
                else:
                    QO_C.append(q)
                idx += 1
        eOC = fast_opt_bbmst(QO_C)
        eEC = fast_opt_bbmst(QE_C)

        print(f"B={B:2d}-smooth (q<={limit:5d}, |Q|={len(Q):4d}): O_alone={eta_O_alone:.4f} | RuleA: O={eOA:.4f} E={eEA:.4f} (min={min(eOA,eEA):.4f}) | RuleC: O={eOC:.4f} E={eEC:.4f} (min={min(eOC,eEC):.4f})")

    print("\n" + "=" * 78)
    print("2. WHAT IF SYSTEM O ONLY TAKES A SPARSE SUBSET (e.g. 15% of Q) AND LEAVES 85% FOR E?!")
    print("   Test on 23-smooth (q <= 100,000) when O leaves {6, 8, 14, 20, 30} vs when O takes {6, 8, 18, 30, 36}!")
    print("=" * 78)
    Q23 = gen_smooth_Q([2,3,5,7,11,13,17,19,23], 100000)
    print(f"23-smooth (q <= 100,000): |Q| = {len(Q23)}, sum(1/q) = {sum(1/q for q in Q23):.4f}, eta(O_alone) = {fast_opt_bbmst(Q23):.4f}")
    # Suppose System O uses ALL q in S_small_O (say 150 small/medium moduli), leaving the rest for System E!
    for name, used_by_O in [
        ("O uses ALL q <= 30 (15 moduli)", {q for q in Q23 if q <= 30}),
        ("O uses ALL q <= 50 (24 moduli)", {q for q in Q23 if q <= 50}),
        ("O uses ALL q <= 100 (43 moduli)", {q for q in Q23 if q <= 100}),
        ("O uses ALL q <= 30 EXCEPT {6, 8}", {q for q in Q23 if q <= 30 and q not in {6, 8}}),
        ("O uses ALL q <= 50 EXCEPT {6, 8, 20}", {q for q in Q23 if q <= 50 and q not in {6, 8, 20}}),
        ("O uses ALL q <= 100 EXCEPT {6, 8, 14, 20, 30}", {q for q in Q23 if q <= 100 and q not in {6, 8, 14, 20, 30}}),
    ]:
        rem_E = [q // 2 if q % 2 == 0 else q for q in Q23 if q not in used_by_O]
        eta_E = fast_opt_bbmst(rem_E)
        # Also check O with remaining pool if O avoids those reserved seeds!
        reserved = {q for q in Q23 if q <= 100 and q not in used_by_O} if "EXCEPT" in name else set()
        if reserved:
            O_pool = [q for q in Q23 if q not in reserved]
            eta_O_res = fast_opt_bbmst(O_pool)
        else:
            eta_O_res = fast_opt_bbmst(Q23)
        print(f"  {name:46s} -> E_rem: sum={sum(1/m for m in rem_E):.3f}, eta_E={eta_E:.4f} | O_avail eta_O={eta_O_res:.4f}")

if __name__ == '__main__':
    main()
