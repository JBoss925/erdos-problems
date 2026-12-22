r"""
TEST THE P^+(q) (LARGEST PRIME FACTOR) DISJOINT PARTITION BREAKTHROUGH!

Why 50/50 splits of each prime lose 50% of BBMST second-moment power:
    a^2 + b^2 = 0.5 * (a + b)^2   when a = b = 0.5!
Why partitioning primes p >= 5 WHOLLY by largest prime factor P^+(q) loses ZERO cross-terms:
    a^2 + b^2 = 1.0 * (a + b)^2   when (a, b) = (1, 0) or (0, 1)!

Even better: BOTH System O and System E STILL get ALL small prime factors in their LCM
(e.g., if E gets P^+(q) in {7, 13, 19, 29}, E STILL gets multiples of 2, 3, 5 * 7, 11 * 13, etc.!!)!
WAIT: ALSO check a practical solver-friendly partition where System O and System E use
DISJOINT PRIMES >= 7 (e.g., O uses {2,3,5,7,13,19,29}, E uses {2,3,5,11,17,23,31}) so their
LCMs stay TINY AND their smooth pools are 100% disjoint on all p >= 7!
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

def opt_bbmst(moduli_list):
    all_primes = sorted({p for d in moduli_list for p in factorize(d)})
    dmap = {p: (0.0 if p <= 3 else 0.5) for p in all_primes}
    best = bbmst_eval(moduli_list, dmap)
    for p in all_primes[:6]:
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

def pmax(n):
    return max(factorize(n).keys())

def main():
    ps = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    Q = gen_smooth_Q(ps, 100000)
    print(f"31-smooth Q (q <= 100,000): |Q| = {len(Q)}, sum(1/q) = {sum(1/q for q in Q):.4f}")

    # Precompute pmax for each q
    q_pm = {q: pmax(q) for q in Q}

    print("\n" + "=" * 78)
    print("A. PARTITION BY LARGEST PRIME FACTOR P^+(q)  (ZERO CROSS-TERM LOSS IN M_p^(2)!)")
    print("=" * 78)
    # 3-smooth moduli (P^+(q) <= 3):
    # q in {3, 6, 8, 9, 18, 36, 48, 54, 81, 96, 128, 162, 216, 288, 324, 384, ...}
    # Give E: even 3-smooth {6, 8, 18, 36, 54, ...} (or subset!) and O: odd 3-smooth {3, 9, 81, ...} + some even!
    # For P^+(q) >= 5, assign EACH prime WHOLLY to O or E!
    configs = [
        ("E: even-3sm + P+ in {7,13,19,29}; O: odd-3sm + P+ in {5,11,17,23,31}",
         lambda q: 'E' if (q_pm[q] <= 3 and q%2==0) or (q_pm[q] in {7,13,19,29}) else 'O'),
        ("E: even-3sm\\{8} + P+ in {7,13,19,29}; O: odd-3sm+{8} + P+ in {5,11,17,23,31}",
         lambda q: 'E' if (q_pm[q] <= 3 and q%2==0 and q!=8) or (q_pm[q] in {7,13,19,29}) else 'O'),
        ("E: {6,8,18,36} + P+ in {7,11,17,23,31}; O: rest of 3sm + P+ in {5,13,19,29}",
         lambda q: 'E' if (q in {6,8,18,36}) or (q_pm[q] in {7,11,17,23,31}) else 'O'),
        ("E: {6,8,18,36,54} + P+ in {5,13,19,29}; O: rest of 3sm + P+ in {7,11,17,23,31}",
         lambda q: 'E' if (q in {6,8,18,36,54}) or (q_pm[q] in {5,13,19,29}) else 'O'),
        ("E: {6,18,36,54} + P+ in {7,11,17,23,31}; O: {3,8,9,48,81,96..} + P+ in {5,13,19,29}",
         lambda q: 'E' if (q_pm[q] <= 3 and q%6==0) or (q_pm[q] in {7,11,17,23,31}) else 'O'),
        ("E: {6,8,18,54} + P+ in {7,13,17,23,31}; O: rest of 3sm + P+ in {5,11,19,29}",
         lambda q: 'E' if (q in {6,8,18,54}) or (q_pm[q] in {7,13,17,23,31}) else 'O'),
    ]
    for name, rule in configs:
        QO = [q for q in Q if rule(q) == 'O']
        QE = [q // 2 if q % 2 == 0 else q for q in Q if rule(q) == 'E']
        eO = opt_bbmst(QO)
        eE = opt_bbmst(QE)
        print(f"  {name}")
        print(f"      O ({len(QO):4d}): sum={sum(1/q for q in QO):.4f}, eta_O={eO:.4f} | E ({len(QE):4d}): sum={sum(1/m for m in QE):.4f}, eta_E={eE:.4f} | SUM={eO+eE:.4f} | MIN={min(eO,eE):.4f}")

    print("\n" + "=" * 78)
    print("B. SOLVER-FRIENDLY COMPACT LCM SPLIT (DISJOINT PRIME SETS >= 7!)")
    print("   O lives inside M_O = 2^a 3^b 5^c * P_O;  E lives inside M_E = 2^a 3^b 5^c * P_E!")
    print("   (On shared 5-smooth {2,3,5}: O gets odd + {8,36,48,96..}, E gets {2,6,18,20,30,54,90..}!)")
    print("=" * 78)
    # Test compact disjoint prime sets P_O and P_E!
    compact_splits = [
        ("O: {2,3,5} + {7,13,19,29}; E: {2,3,5} + {11,17,23,31} (5sm: E=even\\{8})",
         [2,3,5,7,13,19,29], [2,3,5,11,17,23,31], lambda q: 'E' if (q%2==0 and q!=8) else 'O'),
        ("O: {2,3,5} + {7,11,19,29}; E: {2,3,5} + {13,17,23,31} (5sm: E=even\\{8})",
         [2,3,5,7,11,19,29], [2,3,5,13,17,23,31], lambda q: 'E' if (q%2==0 and q!=8) else 'O'),
        ("O: {2,3,5} + {11,17,23,31}; E: {2,3,5} + {7,13,19,29} (5sm: E=6|q + {8,20})",
         [2,3,5,11,17,23,31], [2,3,5,7,13,19,29], lambda q: 'E' if (q%6==0 or q in {8,20}) else 'O'),
        ("O: {2,3,5} + {7,11,17,29}; E: {2,3,5} + {13,19,23,31} (5sm: E=even)",
         [2,3,5,7,11,17,29], [2,3,5,13,19,23,31], lambda q: 'E' if (q%2==0) else 'O'),
        ("O: {2,3,5} + {7,11,13,17}; E: {2,3,5} + {19,23,29,31,37,41} (5sm: E=even\\{8,36,48})",
         [2,3,5,7,11,13,17], [2,3,5,19,23,29,31,37,41], lambda q: 'E' if (q%2==0 and q not in {8,36,48}) else 'O'),
    ]
    for name, pO, pE, rule5 in compact_splits:
        Q_O_raw = gen_smooth_Q(pO, 100000)
        Q_E_raw = gen_smooth_Q(pE, 100000)
        # Filter shared 5-smooth by rule5!
        QO = [q for q in Q_O_raw if (pmax(q) > 5) or (rule5(q) == 'O')]
        QE = [q // 2 if q % 2 == 0 else q for q in Q_E_raw if (pmax(q) > 5) or (rule5(q) == 'E')]
        # Verify 100% disjoint!
        sO_raw = set(QO)
        sE_raw = {q for q in Q_E_raw if (pmax(q) > 5) or (rule5(q) == 'E')}
        assert len(sO_raw & sE_raw) == 0
        eO = opt_bbmst(QO)
        eE = opt_bbmst(QE)
        print(f"  {name}")
        print(f"      O ({len(QO):4d}): sum={sum(1/q for q in QO):.4f}, eta_O={eO:.4f} | E ({len(QE):4d}): sum={sum(1/m for m in QE):.4f}, eta_E={eE:.4f} | SUM={eO+eE:.4f} | MIN={min(eO,eE):.4f}")

if __name__ == '__main__':
    main()
