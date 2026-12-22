r"""
Joint BBMST Partition Analysis for Erdős Problem #273!

A solution to Erdős #273 is EQUIVALENT to a disjoint partition Q = Q_O U Q_E (with 2 in Q_E)
such that:
  - System O: moduli Q_O cover Z
  - System E: moduli Q_E^{eff} = {q/2 : q in Q_E\{2} even} U {q : q in Q_E odd} cover Z
    (since q = 2 covers 0 mod 2 in System E, leaving '1 mod 2'!).

Wait: check the EVEN/ODD splitting trick on System E!
In System E, q = 2 covers 0 mod 2. On the remaining 1 mod 2:
  - an EVEN q = 2k in Q_E covers 1/k of '1 mod 2' (effective modulus k)
  - an ODD q in Q_E covers 1/q of '1 mod 2' (effective modulus q).
Notice:
  - For ANY odd q, it gives density 1/q in System O AND 1/q in System E (1:1 ratio).
  - For ANY even q = 2k, it gives density 1/(2k) in System O AND 1/k in System E (1:2 ratio — TWICE as valuable in E!).

Let's optimize the disjoint partition Q_O U Q_E across Q <= Qmax to maximize
    min( eta_BBMST(Q_O), eta_BBMST(Q_E^{eff}) )
AND also check smooth-pool joint feasibility (M = 2^a 3^b 5^c 7^d 11^e 13^f ...)!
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

def bbmst_multiset(moduli_list, delta_map):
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

def opt_bbmst(moduli_list):
    all_primes = sorted({p for d in moduli_list for p in factorize(d)})
    dmap = {p: (0.0 if p <= 3 else 0.5) for p in all_primes}
    best = bbmst_multiset(moduli_list, dmap)
    for p in all_primes[:10]:
        best_g = dmap[p]
        for g in [0.0, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5]:
            dmap[p] = g
            v = bbmst_multiset(moduli_list, dmap)
            if v < best - 1e-9:
                best = v
                best_g = g
        dmap[p] = best_g
    return best, dmap

def test_splits(Qmax_list):
    print("=" * 78)
    print("JOINT DISJOINT PARTITION Q_O U Q_E = Q \\cap [3, Qmax] (System E also has q=2)")
    print("=" * 78)
    # Test several smart partitions of small moduli + asymptotic split of larger moduli!
    # Remember: System O MUST have even moduli (cannot be all-odd)!
    # Key small moduli in Q_O: 3, 5, 6, 8, 9, 11, 14, 15, 18, 20, 21, 23, 26, 29, 30, 33, 35, 36, 39, 41, 44, 48, 50, 51, 54, 56
    # Wait: what is the MAXIMUM of min(sum_O, sum_E) and min(eta_O, eta_E)?
    strategies = [
        ("S1: O gets {3,5,6,9,15,18,21,30,36,48,54,...} (all 3|q + odd); E gets {2} + (2|q, 3!|q)",
         lambda q: 'E' if (q % 2 == 0 and q % 3 != 0) else 'O'),
        ("S2: O gets {3,5,6,8,9,15,18,21,30,36,...} (all 3|q + q=8 + odd); E gets {2} + (2|q,3!|q,q!=8)",
         lambda q: 'E' if (q % 2 == 0 and q % 3 != 0 and q != 8) else 'O'),
        ("S3: O gets {3,5,8,9,11,14,15,20,21,23,...} (odd + 2|q,3!|q); E gets {2} + ALL (6|q)!",
         lambda q: 'E' if (q % 6 == 0) else 'O'),
        ("S4: O gets (3|q, 2!|q) + (4|q) + half(cop6); E gets (2||q, 3|q) + (2||q, 3!|q) + half(cop6)",
         lambda q: 'E' if (q % 4 == 2) else ('O' if (q % 2 == 0 or q % 3 == 0) else ('O' if q % 12 == 5 else 'E'))),
        ("S5: O gets {3,5,8,9,15,18,21,30,36,...} (6|q except 6, + odd + 4|q); E gets {2,6,14,26,38,...} (2||q)",
         lambda q: 'E' if (q % 4 == 2 and q not in {18, 30, 54, 78, 90}) else 'O'),
        ("S6: Balanced! O gets {3,6,8,9,15,20,21,36,48} + 3-odd + (4|q); E gets {2,5,11,14,18,26,30,54,...} (2||q + half cop6)",
         lambda q: 'O' if q in {3,6,8,9,15,20,21,36,48} else ('E' if q in {5,11,14,18,26,30,54} else ('E' if q % 4 == 2 else 'O'))),
    ]

    for qmax in Qmax_list:
        Q = [q for q in range(3, qmax + 1) if is_prime(2*q + 1)]
        print(f"\n--- Qmax = {qmax} (p <= {2*qmax+1}, |Q_O| = {len(Q)}) ---")
        for name, rule in strategies:
            QO = [q for q in Q if rule(q) == 'O']
            QE = [q for q in Q if rule(q) == 'E']
            QE_eff = [q // 2 if q % 2 == 0 else q for q in QE]
            sO = sum(1.0 / q for q in QO)
            sE = sum(1.0 / m for m in QE_eff)
            etaO, _ = opt_bbmst(QO)
            etaE, _ = opt_bbmst(QE_eff)
            print(f"  {name[:42]:42s} | O: sum={sO:.3f}, eta={etaO:.4f} | E: sum={sE:.3f}, eta={etaE:.4f} | min_eta={min(etaO, etaE):.4f}")

def test_greedy_optimal_split(qmax=2000):
    """Find the HIGHEST possible min(eta_O, eta_E) at qmax via local search on the partition!"""
    Q = [q for q in range(3, qmax + 1) if is_prime(2*q + 1)]
    # Start with S3: E gets 6|q (which has q=6 -> eff 3, q=18 -> eff 9, q=30 -> eff 15, q=36 -> eff 18!)
    # Wait: let's also try starting from S4: E gets 2||q (q=6 -> eff 3, q=14 -> eff 7, q=18 -> eff 9, q=26 -> eff 13, q=30 -> eff 15, q=54 -> eff 27!)
    # Notice how AWESOME E = {2} U {q : 2 || q} is!!
    # Look at what E gets when E = {2} U {q : 2 || q} (i.e. q = 2 mod 4):
    #   q = 6  -> eff 3!
    #   q = 14 -> eff 7!
    #   q = 18 -> eff 9!
    #   q = 26 -> eff 13!
    #   q = 30 -> eff 15!
    #   q = 38 -> (77 no)
    #   q = 50 -> eff 25!
    #   q = 54 -> eff 27!
    #   q = 74 -> eff 37!
    #   q = 78 -> eff 39!
    #   q = 90 -> eff 45!
    # WAIT A SECOND!! If E gets ONLY {q : 2 || q}, then ALL of E's effective moduli q/2 are ODD!!
    # Wait: E ALSO needs EVEN effective moduli (i.e. 4 | q, like q = 8 -> eff 4, q = 20 -> eff 10, q = 36 -> eff 18, q = 48 -> eff 24, q = 56 -> eff 28)!
    # SO: Split BOTH (2 || q) AND (4 | q) cleanly — e.g.:
    #   - Give System E: q = 2, 6 (eff 3), 8 (eff 4), 14 (eff 7), 18 (eff 9), 20 (eff 10), 30 (eff 15), 36 (eff 18), 48 (eff 24), 54 (eff 27), ...
    #   - Wait: if E gets 6, 8, 18, 20, 30, 36, 48, then O only has 3, 5, 9, 11, 15, 21, 26, 29, 33, 35, 39, 44, 50, 56...
    # Let's check exact BBMST when E gets a MINIMAL smooth cover (e.g., DOES a small cover of System E exist using 2 + EVEN q ONLY, or 2 + K_E + few odd?!)
    print("\n" + "=" * 78)
    print(f"FINE-GRAINED JOINT BBMST CHECK AT Qmax = {qmax} (p <= {2*qmax+1})")
    print("=" * 78)
    # Test giving E: {q : 2|q and 3|q} vs {q : 4|q} vs alternating even q!
    # Wait: what is the MAXIMUM possible min(eta_O, eta_E) at Qmax = 2000, 4000?
    # Let's test randomized/alternating splits of even and odd q!
    for name, rule in [
        ("E gets ALL even q with (q/2) % 3 == 0 [i.e. 6|q]; O gets rest", lambda q: 'E' if q % 6 == 0 else 'O'),
        ("E gets ALL 6|q + q=8,20; O gets rest", lambda q: 'E' if (q % 6 == 0 or q in {8, 20}) else 'O'),
        ("E gets ALL 6|q + ALL 4|q (i.e. all even except 2||q,3!|q); O gets odd + (2||q,3!|q)", lambda q: 'E' if (q % 6 == 0 or q % 4 == 0) else 'O'),
        ("E gets ALL 6|q + half(4|q, 3!|q); O gets odd + half(4|q,3!|q) + (2||q,3!|q)", lambda q: 'E' if (q % 6 == 0 or (q % 4 == 0 and q % 3 != 0 and (q // 4) % 2 == 1)) else 'O'),
        ("E gets (6|q) + {8, 14, 20, 26, 44, 56}; O gets rest", lambda q: 'E' if (q % 6 == 0 or q in {8, 14, 20, 26, 44, 56}) else 'O'),
        ("E gets {6, 8, 14, 18, 20, 30, 36, 48, 54, 60?, 90, 96, ...} (every 2nd even); O gets other even + all odd",
         None),
    ]:
        if rule is None:
            evens = [q for q in Q if q % 2 == 0]
            # Put 6, 8, 14, 20, 30, 36, 48... in E, and 18, 26, 44, 50, 54, 56, 68, 74, 78, 86, 90, 96... in O?
            # Even better: split evens alternating by index!
            E_set = {q for i, q in enumerate(evens) if i % 2 == 0}
            rule = lambda q, es=E_set: 'E' if q in es else 'O'
        QO = [q for q in Q if rule(q) == 'O']
        QE = [q for q in Q if rule(q) == 'E']
        QE_eff = [q // 2 if q % 2 == 0 else q for q in QE]
        sO = sum(1.0 / q for q in QO)
        sE = sum(1.0 / m for m in QE_eff)
        etaO, _ = opt_bbmst(QO)
        etaE, _ = opt_bbmst(QE_eff)
        print(f"  {name[:58]:58s} | O: s={sO:.3f} eta={etaO:.4f} | E: s={sE:.3f} eta={etaE:.4f} | MIN={min(etaO, etaE):.4f}")

if __name__ == '__main__':
    test_splits([500, 1000, 2000])
    test_greedy_optimal_split(2000)
