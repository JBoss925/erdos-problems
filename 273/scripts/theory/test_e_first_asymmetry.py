r"""
Test Strategy 1 (E -> O Asymmetry Win!):
Solve System E FIRST on EVEN-ONLY moduli K_E = {k >= 2 : 4k+1 prime} (reserving q=8 for O, or keeping q=8 for E!),
AND test a fast Python greedy/hierarchical prototype on System E (K_E \ {4}, i.e., q=2 + even q != 8)
to measure how tiny a footprint System E needs and what exact BBMST eta_O remains for System O!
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
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def lcm(a, b):
    return a // math.gcd(a, b) * b

def bbmst_fast(moduli_list):
    all_primes = sorted({p for d in moduli_list for p in factorize(d)})
    dmap = {p: (0.0 if p <= 3 else 0.5) for p in all_primes}
    def eval_once(dm):
        groups = defaultdict(list)
        for d in moduli_list:
            fac = factorize(d)
            pm = max(fac.keys())
            j = fac[pm]
            md = d // (pm ** j)
            groups[pm].append((d, md, j, frozenset(p for p in fac if p != pm)))
        def nu(ps):
            v = 1.0
            for p in ps: v /= (1.0 - dm.get(p, 0.0))
            return v
        tot = 0.0
        for p in all_primes:
            items = groups[p]
            if not items: continue
            m1 = sum(nu(ps) / d for d, md, j, ps in items)
            dl = dm.get(p, 0.0)
            if dl > 0:
                by_m = defaultdict(lambda: [0.0, None])
                for d, md, j, ps in items:
                    by_m[md][0] += 1.0 / (p ** j)
                    by_m[md][1] = ps
                ml = list(by_m.items())
                m2 = 0.0
                for i1, (mv1, (s1, ps1)) in enumerate(ml):
                    m2 += (s1 * s1) * nu(ps1) / mv1
                    for i2 in range(i1 + 1, len(ml)):
                        mv2, (s2, ps2) = ml[i2]
                        m2 += 2.0 * s1 * s2 * nu(ps1 | ps2) / lcm(mv1, mv2)
                t2 = m2 / (4.0 * dl * (1.0 - dl))
            else:
                t2 = float('inf')
            tot += min(m1, t2)
        return tot
    best = eval_once(dmap)
    for p in all_primes[:5]:
        bg = dmap[p]
        for g in [0.0, 0.15, 0.3, 0.4, 0.5]:
            dmap[p] = g
            v = eval_once(dmap)
            if v < best - 1e-9: best, bg = v, g
        dmap[p] = bg
    return best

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

def gen_smooth_Q(primes, limit):
    smooth = [1]
    for p in primes:
        ns = []
        for x in smooth:
            v = x * p
            while v <= limit:
                ns.append(v)
                v *= p
        smooth.extend(ns)
    return sorted([q for q in smooth if q >= 3 and is_prime(2*q + 1)])

def main():
    print("=" * 78)
    print("STRATEGY 1 (E -> O ASYMMETRY): SOLVE SYSTEM E FIRST ON EVEN MODULI K_E!")
    print("=" * 78)
    Q23 = gen_smooth_Q([2,3,5,7,11,13,17,19,23], 100000)

    # Check exact BBMST of System E on K_E (13-smooth) WITH and WITHOUT q=8 (k=4),
    # AND exact BBMST of System O on Q23 \ E_pool!
    E_bases = [
        ("E = ALL even dividing 2^4*3^3*5^2*7*11*13", [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1)], set()),
        ("E = ALL even dividing 2^4*3^3*5^2*7*11*13 EXCEPT {8}", [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1)], {8}),
        ("E = ALL even dividing 2^5*3^3*5^2*7^2*11*13 EXCEPT {8}", [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1)], {8}),
        ("E = ALL even dividing 2^5*3^3*5^2*7^2*11*13 EXCEPT {8,20,36}", [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1)], {8,20,36}),
        ("E = ALL even dividing 2^5*3^3*5^2*7*11 EXCEPT {8}", [(2,5),(3,3),(5,2),(7,1),(11,1)], {8}),
    ]
    for name, fac, excl in E_bases:
        divs = divisors_from_factors(fac)
        E_q = {d for d in divs if d >= 4 and d % 2 == 0 and d not in excl and is_prime(2*d + 1)}
        E_eff = sorted([q // 2 for q in E_q])
        O_q = [q for q in Q23 if q not in E_q]
        eE = bbmst_fast(E_eff)
        eO = bbmst_fast(O_q)
        print(f"  {name}")
        print(f"      E ({len(E_q):3d} mods): sum_E={sum(1/m for m in E_eff):.4f}, eta_E={eE:.4f} | O ({len(O_q):4d} mods): sum_O={sum(1/q for q in O_q):.4f}, eta_O={eO:.4f} | MIN={min(eE,eO):.4f}")

    # ALSO TEST: Fast greedy simulation of System E on M_E = 2^4 * 3^3 * 5^2 * 7 * 11 (moduli k = q/2 dividing 2^3*3^3*5^2*7*11 = 415,800)!
    # How low does uncovered density of System E drop on K_E (WITHOUT k=4, i.e., without q=8!) at M_k = 415,800?!
    print("\n" + "=" * 78)
    print("FAST GREEDY PROBE OF SYSTEM E ON K_E (WITH vs WITHOUT q=8) AT M_k = 2^3*3^3*5^2*7*11 = 415,800")
    print("=" * 78)
    M_k = 2**3 * 3**3 * 5**2 * 7 * 11 # 415,800
    divs_k = divisors_from_factors([(2,3),(3,3),(5,2),(7,1),(11,1)])
    KE_all = [k for k in divs_k if k >= 2 and is_prime(4*k + 1)]
    for label, excl_k in [("K_E WITH q=8 (k=4)", set()), ("K_E WITHOUT q=8 (k=4)", {4})]:
        mods = [k for k in KE_all if k not in excl_k]
        # Track uncovered residues mod M_k using bytearray
        uncov = bytearray(b'\x01') * M_k
        rem = M_k
        used = []
        for k in mods:
            if rem == 0: break
            # Find best residue r mod k
            best_r, best_c = 0, -1
            for r in range(k):
                c = sum(uncov[r::k])
                if c > best_c:
                    best_c, best_r = c, r
            if best_c > 0:
                uncov[best_r::k] = b'\x00' * len(uncov[best_r::k])
                rem -= best_c
                used.append((k, best_r, best_c))
        print(f"  {label:24s}: |mods|={len(mods):3d}, sum(1/k)={sum(1/k for k in mods):.4f}, used={len(used):3d}, remaining={rem}/{M_k} ({100*rem/M_k:.4f}%)")

if __name__ == '__main__':
    main()
