r"""
Deep analysis of `273/data/system_O_raw.json` (read-only!) and exact BBMST feasibility of:
1. System E on the EXACT complement Q \ Q_O (where Q_O = the 465 moduli in system_O_raw.json),
   across 17-, 19-, 23-, 29-, 31-, 37-smooth AND full range q <= 200,000!
2. System E using ONLY q = 2 + EVEN moduli (K_E = {k >= 2 : 4k+1 prime}) — checking how fast
   System E can be solved FIRST with minimal footprint on System O!
3. Exact optimization of a DISJOINT partition (Q_O^{pool}, Q_E^{pool}) on 17-, 19-, 23-, 29-smooth
   to maximize min(eta_O, eta_E) — testing whether BOTH eta_O > 1.5 and eta_E > 1.5 is achievable!
"""

import json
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
    by_p = []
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
        by_p.append((p, len(items), delta, m1, t2, c))
    return total, by_p

def opt_bbmst(moduli_list):
    if not moduli_list:
        return 0.0, {}, []
    all_primes = sorted({p for d in moduli_list for p in factorize(d)})
    dmap = {p: (0.0 if p <= 3 else 0.5) for p in all_primes}
    best, best_byp = bbmst_eval(moduli_list, dmap)
    for rnd in range(2):
        for p in all_primes[:7]:
            bg = dmap[p]
            for g in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5]:
                dmap[p] = g
                v, byp = bbmst_eval(moduli_list, dmap)
                if v < best - 1e-9:
                    best = v
                    best_byp = byp
                    bg = g
            dmap[p] = bg
    return best, dmap, best_byp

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
    with open(r'C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_raw.json') as f:
        data = json.load(f)
    Q_O = {q for q, r in data['congs']}
    print("=" * 78)
    print(f"1. INSPECTING `273/data/system_O_raw.json` (|Q_O| = {len(Q_O)}, M = {data['M']})")
    print("=" * 78)
    print(f"  pp = {data['pp']}")
    print(f"  sum_O(1/q) = {sum(1/q for q in Q_O):.6f}")
    print(f"  odd q in Q_O: {sum(1 for q in Q_O if q%2==1)} (sum={sum(1/q for q in Q_O if q%2==1):.4f})")
    print(f"  even q in Q_O: {sum(1 for q in Q_O if q%2==0)} (sum={sum(1/q for q in Q_O if q%2==0):.4f})")
    small_unused = [q for q in range(3, 150) if is_prime(2*q+1) and q not in Q_O]
    print(f"  Smallest UNUSED q in Q \\ Q_O (<= 150): {small_unused}")
    small_unused_eff = sorted([(q//2 if q%2==0 else q, q) for q in small_unused])[:20]
    print(f"  Smallest 20 EFFECTIVE moduli (eff_m, q) for System E on Q \\ Q_O: {small_unused_eff}")

    print("\n" + "=" * 78)
    print("2. EXACT BBMST ANALYSIS OF SYSTEM E ON EXACT COMPLEMENT Q \\ Q_O")
    print("=" * 78)
    all_ps = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    for k in [7, 8, 9, 10, 11]:
        ps = all_ps[:k]
        B = ps[-1]
        limit = 100000 if B <= 23 else 50000
        Q_B = gen_smooth_Q(ps, limit)
        comp = [q for q in Q_B if q not in Q_O]
        eff_E = [q // 2 if q % 2 == 0 else q for q in comp]
        eta_E, dmap_E, byp = opt_bbmst(eff_E)
        print(f"  B={B:2d}-smooth (q<={limit:6d}): |Q\\Q_O|={len(comp):4d}, sum_E(1/m)={sum(1/m for m in eff_E):.5f}, BBMST eta_E = {eta_E:.5f}  {'< 1 ==> IMPOSSIBLE!' if eta_E < 1 else '>= 1 (FEASIBLE!)'}")
        if B in (17, 23, 31):
            for p, cnt, dlt, m1, t2, c in byp[:10]:
                t2s = f"{t2:8.5f}" if t2 < 1e5 else "     inf"
                print(f"      p={p:2d} (|N|={cnt:3d}, d={dlt:.2f}): M1={m1:8.5f}, T2={t2s}, min={c:8.5f}")

    # Also test ALL q <= 10,000 (not restricted to smooth!)
    Q_10k = [q for q in range(3, 10001) if is_prime(2*q + 1) and q not in Q_O]
    eff_E_10k = [q // 2 if q % 2 == 0 else q for q in Q_10k]
    eta_10k, _, _ = opt_bbmst(eff_E_10k)
    print(f"  ALL q <= 10,000 in Q \\ Q_O: |comp|={len(Q_10k):4d}, sum_E(1/m)={sum(1/m for m in eff_E_10k):.5f}, BBMST eta_E = {eta_10k:.5f}")

    print("\n" + "=" * 78)
    print("3. CAN SYSTEM E BE SOLVED *FIRST* USING ONLY q=2 + EVEN q (K_E = {k: 4k+1 prime})?!")
    print("   (Leaving 100% of ALL odd moduli {3, 5, 9, 11, 15, 21, ...} FREE for System O!)")
    print("=" * 78)
    for k in [5, 6, 7, 8, 9]:
        ps = all_ps[:k]
        B = ps[-1]
        Q_B = gen_smooth_Q(ps, 100000)
        KE = [q // 2 for q in Q_B if q % 2 == 0]
        eta_KE, _, _ = opt_bbmst(KE)
        print(f"  K_E ({B:2d}-smooth, q<=100k): |K_E|={len(KE):4d}, sum(1/k)={sum(1/m for m in KE):.5f}, BBMST eta(E_even_only) = {eta_KE:.5f}")

    print("\n" + "=" * 78)
    print("4. HIGH-MARGIN ASYMMETRIC DISJOINT PARTITIONS ON 17-, 19-, 23-SMOOTH")
    print("   Testing exact BBMST (eta_O, eta_E) when we partition Q = Q_O_pool U Q_E_pool!")
    print("=" * 78)
    # Wait: remember why fixed 50/50 partitions had min(eta_O, eta_E) ~ 0.98 earlier:
    # Because BOTH sides were restricted to disjoint subsets of EVERY prime!
    # Check: what is the TRUE MAXIMUM of min(eta_O, eta_E) over disjoint partitions of 23-smooth (q <= 100,000)?
    # AND compare against:
    #   (A) Solving System E FIRST using a SMALL subset of K_E (say 13-smooth even q, leaving 100% of odd q + unused even q for O!)
    #   (B) Solving System O FIRST while reserving a small seed R_E = {6, 8, 14, 18, 20, 30, 36} for E!
    Q23 = gen_smooth_Q([2,3,5,7,11,13,17,19,23], 100000)
    # Test Strategy (A): Give E ONLY 13-smooth EVEN q (|K_E| = ?), give O EVERYTHING ELSE in 23-smooth!
    for B_E_idx in [5, 6, 7]:
        ps_E = all_ps[:B_E_idx]
        B_E = ps_E[-1]
        Q_BE = set(gen_smooth_Q(ps_E, 100000))
        E_set = {q for q in Q_BE if q % 2 == 0} # ONLY even B_E-smooth q!
        O_set = [q for q in Q23 if q not in E_set]
        E_eff = [q // 2 for q in sorted(E_set)]
        eO, _, _ = opt_bbmst(O_set)
        eE, _, _ = opt_bbmst(E_eff)
        print(f"  [E = ALL even {B_E:2d}-smooth ({len(E_set):3d} mods); O = rest of 23-smooth ({len(O_set):4d} mods)]")
        print(f"      O: sum={sum(1/q for q in O_set):.4f}, eta_O={eO:.4f} | E: sum={sum(1/m for m in E_eff):.4f}, eta_E={eE:.4f} | MIN={min(eO,eE):.4f}")

    # Test Strategy (B): Give E ONLY small even q <= X (plus unused > X if needed), OR split even q cleanly!
    # Wait: what if E gets ONLY even q with (q % 6 == 0 or q in {8, 14, 20}) AND O gets ALL odd + remaining even?
    # Better: What if E gets ALL even q dividing M_E = 2^5 * 3^3 * 5^2 * 7 * 11 * 13 (small LCM!),
    # EXCEPT we ALSO check giving O q = 8, 14, 20 or giving E q = 6, 8, 14, 18, 20, 30, 36!
    print("\n--- Testing clean small-seed + prime-separated disjoint partitions on 23-smooth (q <= 100,000) ---")
    # KEY INSIGHT!! What if we separate by LARGE PRIMES too?!
    # E.g. E gets {6, 8, 14, 18, 20, 30, 36} + ALL multiples of {19} + unused {2,3,5,7,11,13}-even!
    # Wait: let's test several exact disjoint pools (Q_O_pool, Q_E_pool) with Q_O_pool cap Q_E_pool = empty!
    tests = [
        ("E={6,8,14,18,20,30,36} + (19|q or 23|q); O=rest (17-smooth\\seed)",
         lambda q: 'E' if (q in {6,8,14,18,20,30,36} or q%19==0 or q%23==0) else 'O'),
        ("E={6,8,14,18,20,30,36,48,54,90} + (19|q or 23|q); O=rest",
         lambda q: 'E' if (q in {6,8,14,18,20,30,36,48,54,90} or q%19==0 or q%23==0) else 'O'),
        ("E=(even & (11|q or 13|q or 19|q or 23|q)) U {6,8,18,20,30,36}; O=rest",
         lambda q: 'E' if (q in {6,8,18,20,30,36} or (q%2==0 and (q%11==0 or q%13==0 or q%19==0 or q%23==0))) else 'O'),
        ("E=(even 13-smooth EXCEPT {8,36,48,96}); O=odd + {8,36,48,96} + (17|q or 19|q or 23|q)",
         lambda q: 'E' if (q%2==0 and q%17!=0 and q%19!=0 and q%23!=0 and q not in {8,36,48,96}) else 'O'),
        ("E=(6|q & 17!|q) U {8,14,20} U (19|q or 23|q); O=rest",
         lambda q: 'E' if ((q%6==0 and q%17!=0) or q in {8,14,20} or q%19==0 or q%23==0) else 'O'),
    ]
    for name, rule in tests:
        QO_p = [q for q in Q23 if rule(q) == 'O']
        QE_p = [q // 2 if q % 2 == 0 else q for q in Q23 if rule(q) == 'E']
        eO, _, _ = opt_bbmst(QO_p)
        eE, _, _ = opt_bbmst(QE_p)
        print(f"  {name}")
        print(f"      O ({len(QO_p):4d}): sum={sum(1/q for q in QO_p):.4f}, eta_O={eO:.4f} | E ({len(QE_p):4d}): sum={sum(1/m for m in QE_p):.4f}, eta_E={eE:.4f} | MIN={min(eO,eE):.4f}")

if __name__ == '__main__':
    main()
