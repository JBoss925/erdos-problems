r"""
Verify the Exact Joint Conservation Law:
    2 * S_O + S_E <= 2 * sum_{q in Q_pool \ {2}} (1/q),
with EQUALITY iff System E uses ONLY EVEN moduli (q = 2k, 4k+1 prime) and
System O gets 100% of ALL ODD moduli + the remaining even moduli!

Computes:
1. Exact sum_{q} 1/q (split into odd vs even) on B-smooth pools for B = 17..101 (with full smooth limits!).
2. Exact (S_O, S_E) and (eta_O, eta_E) for the CONSERVATION-OPTIMAL split:
   - System E gets ONLY EVEN moduli (q = 2k) with P^+(q) in P_E_primes (zero cross-terms!) + even 3-smooth!
   - System O gets 100% OF ALL ODD MODULI + EVEN moduli with P^+(q) in P_O_primes!
3. Check the EXACT prime smoothness B where BOTH S_O >= 1.72 AND S_E >= 1.72 simultaneously!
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

def get_primes(limit):
    return [n for n in range(2, limit + 1) if is_prime(n)]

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
    groups = defaultdict(list)
    for d in moduli_list:
        fac = factorize(d)
        pm = max(fac.keys())
        j = fac[pm]
        md = d // (pm ** j)
        groups[pm].append((d, md, j, frozenset(p for p in fac if p != pm)))
    def eval_once(dm):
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
    for p in all_primes[:4]:
        bg = dmap[p]
        for g in [0.0, 0.2, 0.35, 0.5]:
            dmap[p] = g
            v = eval_once(dmap)
            if v < best - 1e-9: best, bg = v, g
        dmap[p] = bg
    return best

def main():
    print("=" * 78)
    print("1. EXACT CONSERVATION LAW CEILING: 2*S_O + S_E = 2 * (A_odd + B_even)")
    print("   Across ALL q <= Qmax (no smoothness cap) and B-smooth pools!")
    print("=" * 78)
    # First check ALL q <= Qmax (up to 100,000)!
    A_odd, B_even = 0.0, 0.0
    milestones = {100, 300, 500, 1000, 2000, 5000, 10000, 20000, 50000, 100000}
    for q in range(3, 100001):
        if is_prime(2*q + 1):
            if q % 2 == 1: A_odd += 1.0 / q
            else: B_even += 1.0 / q
        if q in milestones:
            tot = A_odd + B_even
            # Max possible min(S_O, S_E) when E gets ONLY even and O gets ALL odd + rest of even:
            # S_O = A_odd + alpha * B_even = 2*(1 - alpha)*B_even = S_E
            # => (2 + alpha)*B_even... wait: A_odd + alpha*B_even = 2*B_even - 2*alpha*B_even
            # => 3*alpha*B_even = 2*B_even - A_odd => S_bal = (2*A_odd + 2*B_even) / 3 = 2*tot/3 (provided 2*B_even >= A_odd)!
            s_bal = 2.0 * tot / 3.0 if 2.0 * B_even >= A_odd else min(A_odd, 2.0 * B_even)
            print(f"  ALL q <= {q:6d} (p <= {2*q+1:6d}): A_odd={A_odd:.4f}, B_even={B_even:.4f}, tot={tot:.4f} | MAX balanced S_O=S_E = {s_bal:.4f}")

    print("\n--- B-smooth pools (q <= 500,000) ---")
    all_ps = get_primes(101)
    # Generate B-smooth up to 500,000 incrementally!
    smooth = [1]
    A_s, B_s = 0.0, 0.0
    for idx, p in enumerate(all_ps):
        new_s = []
        for x in smooth:
            v = x * p
            while v <= 500000:
                new_s.append(v)
                v *= p
        smooth.extend(new_s)
        for q in new_s:
            if q >= 3 and is_prime(2*q + 1):
                if q % 2 == 1: A_s += 1.0 / q
                else: B_s += 1.0 / q
        if p in (13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59, 67, 79, 89, 101):
            tot = A_s + B_s
            s_bal = 2.0 * tot / 3.0
            print(f"  B={p:3d}-smooth (q<=500k): A_odd={A_s:.4f}, B_even={B_s:.4f}, tot={tot:.4f} | MAX balanced S_O=S_E = {s_bal:.4f}")

    print("\n" + "=" * 78)
    print("2. TEST CONSERVATION-OPTIMAL SPLIT (E = EVEN ONLY! O = 100% ODD + REST OF EVEN!)")
    print("   On 31-smooth and 47-smooth (q <= 100,000)!")
    print("=" * 78)
    for B in [23, 31, 47]:
        ps = [p for p in all_ps if p <= B]
        sm = [1]
        for p in ps:
            ns = []
            for x in sm:
                v = x * p
                while v <= 100000:
                    ns.append(v)
                    v *= p
            sm.extend(ns)
        Q = sorted([q for q in sm if q >= 3 and is_prime(2*q + 1)])
        # Conservation-optimal:
        #   - 100% of ODD q go to O!
        #   - EVEN q: split by P^+(q) or give E the richest even primes!
        #     Try: E gets ALL even q EXCEPT {q=8} and {even q with P^+(q) in {5, 11, 17, 23, 31, 41}}?
        #     Wait: check BOTH:
        #       (a) E = ALL even q (0% even to O? No, O needs even!)
        #       (b) E = even q with P^+(q) in {2, 3, 7, 13, 19, 29, 37, 43} (excl q=8) + {30, 90}?
        #       (c) E = even q with P^+(q) NOT in {11, 17, 23, 31, 41} AND q != 8! (E gets even 3sm\{8}, even P+=5,7,13,19,29,37,43,47!)
        #       (d) E = even q with P^+(q) NOT in {5, 11, 17, 23, 31, 41} (KEEP q=8 in E!) -> O gets ALL odd + ALL even with P+ in {5,11,17,23,31,41}!
        q_pm = {q: max(factorize(q).keys()) for q in Q}
        for label, is_E_fn in [
            ("E = even & P+ in {2,3,5,7,13,19,29,37,43} \\ {8}; O = 100% odd + rest even",
             lambda q: q%2==0 and q!=8 and q_pm[q] in {2,3,5,7,13,19,29,37,43}),
            ("E = even & P+ in {2,3,7,13,19,29,37,43,47}; O = 100% odd + even P+ in {5,11,17,23,31,41}",
             lambda q: q%2==0 and q_pm[q] in {2,3,7,13,19,29,37,43,47}),
            ("E = even & P+ in {2,3,5,13,19,29,37,43,47} \\ {8}; O = 100% odd + even P+ in {7,11,17,23,31,41} + {8}",
             lambda q: q%2==0 and q!=8 and q_pm[q] in {2,3,5,13,19,29,37,43,47}),
            ("E = ALL even EXCEPT (P+ in {11,17,23,31,41} or q=8); O = 100% odd + {8} + even P+ in {11,17,23,31,41}",
             lambda q: q%2==0 and q!=8 and q_pm[q] not in {11,17,23,31,41}),
        ]:
            QE = [q // 2 for q in Q if is_E_fn(q)]
            QO = [q for q in Q if not is_E_fn(q)]
            sO = sum(1.0 / q for q in QO)
            sE = sum(1.0 / m for m in QE)
            if B <= 31:
                eO = bbmst_fast(QO)
                eE = bbmst_fast(QE)
                print(f"  B={B:2d} | {label[:56]:56s} | O: S={sO:.4f} eta={eO:.4f} | E: S={sE:.4f} eta={eE:.4f} | minS={min(sO,sE):.4f} minE={min(eO,eE):.4f}")
            else:
                print(f"  B={B:2d} | {label[:56]:56s} | O: S={sO:.4f} | E: S={sE:.4f} | minS={min(sO,sE):.4f} (2S_O+S_E={2*sO+sE:.4f})")

if __name__ == '__main__':
    main()
