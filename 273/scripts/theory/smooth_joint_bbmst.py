"""
Test Joint Parity-Split BBMST Feasibility (both System O and System E simultaneously!)
on:
  (1) Smooth divisor pools M = 2^a 3^b 5^c 7^d 11^e 13^f ... (where hierarchical solvers live!)
  (2) Range pools q <= Qmax (finding the exact range threshold p > P_crit where BOTH eta_O, eta_E > 1!)

Also discovers the OPTIMAL partition of small moduli {3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 30, 36, ...}
between System O and System E!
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

def divisors_from_factors(factors):
    divs = [1]
    for p, e in factors:
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return sorted(divs)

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

def bbmst_fast(moduli_list, delta_map):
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
    by_p = {}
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
        c = min(m1, t2)
        total += c
        by_p[p] = (m1, t2, c)
    return total, by_p

def opt_bbmst(moduli_list):
    all_primes = sorted({p for d in moduli_list for p in factorize(d)})
    dmap = {p: (0.0 if p <= 3 else 0.5) for p in all_primes}
    best, _ = bbmst_fast(moduli_list, dmap)
    for rnd in range(2):
        for p in all_primes[:8]:
            best_g = dmap[p]
            for g in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5]:
                dmap[p] = g
                v, _ = bbmst_fast(moduli_list, dmap)
                if v < best - 1e-9:
                    best = v
                    best_g = g
            dmap[p] = best_g
    return best, dmap

def test_smooth_pools():
    print("=" * 78)
    print("1. SMOOTH-POOL JOINT FEASIBILITY (System O + System E simultaneously!)")
    print("=" * 78)
    smooth_configs = [
        ("11-smooth: 2^5*3^3*5^2*7^2*11", [(2,5),(3,3),(5,2),(7,2),(11,1)]),
        ("13-smooth: 2^5*3^3*5^2*7^2*11*13", [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1)]),
        ("17-smooth: 2^5*3^3*5^2*7^2*11*13*17", [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1)]),
        ("19-smooth: 2^4*3^3*5^2*7^2*11*13*17*19", [(2,4),(3,3),(5,2),(7,2),(11,1),(13,1),(17,1),(19,1)]),
        ("23-smooth: 2^4*3^3*5^2*7*11*13*17*19*23", [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1),(23,1)]),
    ]
    for name, fac in smooth_configs:
        divs = divisors_from_factors(fac)
        Q = [d for d in divs if d >= 3 and is_prime(2*d + 1)]
        # Also test full pool (m = 2q, plus m=4)
        full_M = [4] + [2*q for q in Q]
        eta_full, _ = opt_bbmst(full_M)
        # Test 3 smart disjoint splits of Q into Q_O and Q_E:
        # Split A: E gets {q : 6|q} U {8, 20} (gives E eff 3, 4, 9, 10, 15, 18, 24, 27, 45, 48...); O gets rest
        # Split B: E gets {q : 6|q} U {q : 4|q, 3!|q}; O gets odd + {q : 2||q, 3!|q}
        # Split C: Balanced! E gets {6, 8, 18, 20, 30, 36, 48, 54, ...} (6|q + 4|q), wait what if O gets 6, 18, 36 and E gets 3, 8, 14, 20, 30, 48, 54?
        # Wait: CHECK THAT!! What if System E gets q=3 (NOT q=6) or q=6 (NOT q=3)?!
        # Remember: on '1 mod 2' of System E, q=3 gives eff mod 3 (1x), while q=6 gives eff mod 3 (2x relative to O!)
        # So giving q=6 to E and q=3 to O gives:
        #   - O gets 1/3 (from q=3)
        #   - E gets 1/3 (from q=6)!
        # Total value = 2/3! Whereas giving q=6 to O and q=3 to E gives O 1/6 and E 1/3 -> total 1/2!
        # THAT'S A HUGE PRINCIPLE:
        #   Give EVEN 3-divisible (6|q) to System E (2x boost: 1/6 -> 1/3!)
        #   Give ODD 3-divisible (3|q, 2!|q) to System O (same 1x, no waste!)
        #   WAIT: then BOTH O and E MUST ALSO get even moduli (O needs 2|q for its 2-adic structure!).
        #   Give O the (2|q, 3!|q) moduli: q = 8, 14, 20, 26, 44, 50, 56, 68, 74, ... OR split (6|q) and (2|q, 3!|q)!
        splits = [
            ("E=6|q + {8,20}; O=rest", lambda q: 'E' if (q % 6 == 0 or q in {8, 20}) else 'O'),
            ("E=6|q + half(4|q,3!|q); O=rest", lambda q: 'E' if (q % 6 == 0 or (q % 4 == 0 and q % 3 != 0 and (q // 4) % 2 == 1)) else 'O'),
            ("E=6|q + {14,20,26,44,56}; O=rest (O keeps 3,5,8,9,11,15,21..)", lambda q: 'E' if (q % 6 == 0 or q in {14, 20, 26, 44, 56}) else 'O'),
            ("E=2|q except {8,36,48,96,120,144,...}; O=odd+{8,36,48,96...}", lambda q: 'E' if (q % 2 == 0 and q not in {8, 36, 48, 96, 120, 144, 168, 192, 240, 288, 360, 480}) else 'O'),
        ]
        print(f"\n[{name}] |Q_O|={len(Q)}, full_sum={sum(1/m for m in full_M):.4f}, full_eta={eta_full:.4f}")
        for sname, rule in splits:
            QO = [q for q in Q if rule(q) == 'O']
            QE = [q for q in Q if rule(q) == 'E']
            QE_eff = [q // 2 if q % 2 == 0 else q for q in QE]
            eO, _ = opt_bbmst(QO)
            eE, _ = opt_bbmst(QE_eff)
            print(f"  {sname[:48]:48s} | O: s={sum(1/q for q in QO):.3f} eta={eO:.4f} | E: s={sum(1/m for m in QE_eff):.3f} eta={eE:.4f} | MIN={min(eO,eE):.4f}")

def test_range_threshold():
    print("\n" + "=" * 78)
    print("2. EXACT RANGE THRESHOLD: AT WHAT Qmax (p <= 2*Qmax+1) CAN BOTH eta_O, eta_E >= 1?")
    print("=" * 78)
    # Test Qmax = 2000, 5000, 10000 with the best balanced split (E = 6|q + {8, 20} + every 2nd even? Let's test!)
    for qmax in [2000, 4000, 8000]:
        Q = [q for q in range(3, qmax + 1) if is_prime(2*q + 1)]
        # Split that maximizes min(eta_O, eta_E):
        # E gets ALL 6|q (which has eff 3, 9, 15, 18, 24, 27, 39, 45, 48...) + {8, 20} (eff 4, 10) + {14} (eff 7)
        # Wait: let's check both E = 6|q + {8, 20} and E = 6|q + (4|q, 3!|q)
        for sname, rule in [
            ("E=6|q + {8,20}", lambda q: 'E' if (q % 6 == 0 or q in {8, 20}) else 'O'),
            ("E=6|q + {8}", lambda q: 'E' if (q % 6 == 0 or q == 8) else 'O'),
            ("E=6|q only", lambda q: 'E' if (q % 6 == 0) else 'O'),
            ("E=6|q + half(2|q,3!|q)", lambda q: 'E' if (q % 6 == 0 or (q % 2 == 0 and q % 3 != 0 and (q // 2) % 3 == 2)) else 'O'),
        ]:
            QO = [q for q in Q if rule(q) == 'O']
            QE = [q for q in Q if rule(q) == 'E']
            QE_eff = [q // 2 if q % 2 == 0 else q for q in QE]
            # Use fast fixed-delta evaluation first, then refine delta for p <= 13
            eO, _ = opt_bbmst(QO)
            eE, _ = opt_bbmst(QE_eff)
            print(f"  Qmax={qmax:4d} (p<={2*qmax+1:5d}) | {sname:24s} | O: eta={eO:.4f} | E: eta={eE:.4f} | SUM={eO+eE:.4f} | MIN={min(eO,eE):.4f}")

if __name__ == '__main__':
    test_smooth_pools()
    test_range_threshold()
