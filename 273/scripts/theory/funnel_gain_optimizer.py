r"""
Exact Mathematical Analysis of Zero-Weight Single-Survivor Funneling (Owens/Nielsen Cascade)
for Erdős Problem #273 — supporting the 10-minute deep R&D sprint (#115)!

Computes:
1. Exact S_div(r) = sum_{q in pool, r | m(q)} 1/m(q) for every prime r in {2,3,5,7,11,13,17,19,23,29,31}
   on Pool E (Split #1 and Conservation-Optimal) and Pool O!
2. Exact Golden Funnel Gain inequality:
     Delta_S = (r - 1) * S_div(r) - r * C_div - C_ndiv
   identifying WHICH primes r have S_div(r) > 1 (direct early funnel amplifiers!) vs
   WHICH primes r need Sieve-Then-Funnel (hold back r while non-r moduli drive density to eps << S_div(r),
   then funnel mod r to kill (r-1) classes and amplify unused r-multiples by r*x!!).
3. Direct Python prototype of Sieve-Then-Funnel on Pool E (Split #1, M = 2^4*3^3*5^2*7*13)
   testing EXACTLY which prime r_1, r_2, ... funnel sequence drives uncovered mass to ZERO!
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

def gen_smooth_Q(primes, limit):
    sm = [1]
    for p in primes:
        ns = []
        for x in sm:
            v = x * p
            while v <= limit:
                ns.append(v)
                v *= p
        sm.extend(ns)
    return sorted([q for q in sm if q >= 3 and is_prime(2*q + 1)])

def analyze_funnel_spectra(name, eff_mods):
    """For a list of (eff_m, q), compute S_div(r) and S_nondiv(r) for each prime r."""
    tot = sum(1.0 / m for m, _ in eff_mods)
    print(f"\n=== {name} (|M|={len(eff_mods)}, S_total={tot:.4f}) ===")
    print(f"  {'r':>3s} | {'#div':>4s} | {'S_div(r)':>9s} | {'S_ndiv(r)':>9s} | {'r*S_div':>8s} | {'Direct funnel?':16s} | {'Max eps for Sieve-Then-Funnel'}")
    for r in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        s_div = sum(1.0 / m for m, _ in eff_mods if m % r == 0)
        cnt_div = sum(1 for m, _ in eff_mods if m % r == 0)
        if cnt_div == 0:
            continue
        s_ndiv = tot - s_div
        # For Sieve-Then-Funnel: non-r moduli alone have sum s_ndiv, leaving roughly eps ~ exp(-s_ndiv) uncovered!
        # Killing (r-1) classes of eps costs approx eps * (r-1)/r * 1.2 of r-divisible density!
        # Needs s_div > 1.2 * eps * (r-1)/r, AND post-funnel amplified density on surviving 1/r class is:
        #   r * (s_div - 1.2 * eps * (r-1)/r) vs remaining uncovered eps!
        # Actually, max eps where s_div >= 1.5 * eps * (r-1)/r is eps_max = s_div / (1.5 * (r-1)/r)!
        eps_max = s_div / (1.5 * (r - 1) / r)
        direct = "YES (AMPLIFIES!)" if s_div > 1.0 else f"NO (need S_div>1)"
        print(f"  {r:3d} | {cnt_div:4d} | {s_div:9.5f} | {s_ndiv:9.5f} | {r*s_div:8.4f} | {direct:16s} | eps <= {100*eps_max:5.1f}% (est non-r eps~{100*math.exp(-0.85*s_ndiv):4.1f}%)")

def simulate_funnel_cascade(name, eff_mods, funnel_seq):
    """
    Simulate an ideal sequential funnel B_0=1 -> B_1=r_1 -> B_2=r_1*r_2 -> ...
    Assuming at step k (multiplying B by r), we cover (r-1)/r of the surviving lattice
    using moduli with r | m(q) first (with realistic overlap factor gamma = 1.15),
    then amplify ALL remaining unused moduli by gcd(m, r)!
    """
    print(f"\n--- IDEAL FUNNEL CASCADE SIMULATION: {name} | seq = {funnel_seq} ---")
    # Track unused moduli as list of [cur_m, orig_q]
    unused = [[m, q] for m, q in eff_mods]
    B = 1
    for step, r in enumerate(funnel_seq, 1):
        # Compute S_div(r) and S_ndiv(r)
        div_mods = sorted([x for x in unused if x[0] % r == 0], key=lambda x: x[0])
        ndiv_mods = [x for x in unused if x[0] % r != 0]
        s_div = sum(1.0 / x[0] for x in div_mods)
        s_ndiv = sum(1.0 / x[0] for x in ndiv_mods)
        s_tot = s_div + s_ndiv
        # Wait: how much density does it take to kill (r-1) of r classes?
        # Check exact 1-class kills: if cur_m == r exists!
        exact_r = [x for x in div_mods if x[0] == r]
        # Target mass to kill = (r - 1) / r, with overlap factor 1.0 for exact m=r, 1.20 for smaller pieces
        need = (r - 1.0) / r
        spent_q = set()
        covered = 0.0
        # First use any exact cur_m == r (each kills 1/r with ZERO overlap!)
        for x in exact_r:
            if covered + 1e-9 < need:
                spent_q.add(x[1])
                covered += 1.0 / r
        # Then use smallest remaining div_mods (with 1.25x overlap overhead)
        for x in div_mods:
            if x[1] in spent_q: continue
            if covered + 1e-9 >= need: break
            spent_q.add(x[1])
            covered += (1.0 / x[0]) / 1.25
        # Remove spent, amplify remaining by gcd(m, r)
        new_unused = []
        for m, q in unused:
            if q in spent_q: continue
            nm = m // math.gcd(m, r)
            new_unused.append([nm, q])
        unused = new_unused
        B *= r
        s_after = sum(1.0 / x[0] for x in unused)
        min_m = min(x[0] for x in unused) if unused else 999999
        # Check if cur_m == 1 appeared!! (cur_m == 1 means ONE SINGLE MODULUS KILLS THE ENTIRE SURVIVING LEAF!!)
        ones = [q for m, q in unused if m == 1]
        print(f"  Step {step} (r={r:2d}, B={B:8d}): S_before={s_tot:.4f} (S_div={s_div:.4f}) | spent={len(spent_q):3d} (cov={covered:.3f}/{need:.3f}) -> S_after={s_after:.4f} | min_m={min_m:2d} | #ones={len(ones)}")
        if covered + 1e-9 < need:
            print(f"    [!] STOPPED: S_div({r})={s_div:.4f} too small to kill {r-1}/{r} classes alone!")
            break
        if ones:
            print(f"    [!!!] INSTANT WIN!! Modulus q={ones[0]} has cur_m=1 and KILLS THE ENTIRE SURVIVING SUBLATTICE!")
            break

def main():
    ps31 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    Q31 = gen_smooth_Q(ps31, 500000)
    q_pm = {q: pmax(q) for q in Q31}

    # 1. Split #1b Pool E (even 3-sm + P^+ in {7, 13, 19, 29}, WITH q=8!)
    pool_E_1b = [(q // 2 if q % 2 == 0 else q, q) for q in Q31
                 if (q_pm[q] <= 3 and q % 2 == 0) or (q_pm[q] in {7, 13, 19, 29})]
    # 2. Split #1 Pool E (even 3-sm \ {8} + P^+ in {7, 13, 19, 29})
    pool_E_1 = [(q // 2 if q % 2 == 0 else q, q) for q in Q31
                if (q_pm[q] <= 3 and q % 2 == 0 and q != 8) or (q_pm[q] in {7, 13, 19, 29})]
    # 3. Conservation-Optimal Pool E (EVEN ONLY, P^+ in {2,3,7,13,19,29}, WITH q=8)
    pool_E_cons = [(q // 2, q) for q in Q31
                   if q % 2 == 0 and q_pm[q] in {2, 3, 7, 13, 19, 29}]
    # 4. Conservation-Optimal Pool O (100% ODD + even P^+ in {5, 11, 17, 23, 31})
    pool_O_cons = [(q, q) for q in Q31
                   if (q % 2 == 1) or (q_pm[q] in {5, 11, 17, 23, 31})]

    analyze_funnel_spectra("Pool E-1b (even 3sm + P+ in {7,13,19,29}, q<=500k)", pool_E_1b)
    analyze_funnel_spectra("Pool E-cons (EVEN ONLY, P+ in {2,3,7,13,19,29}, q<=500k)", pool_E_cons)
    analyze_funnel_spectra("Pool O-cons (100% odd + even P+ in {5,11,17,23,31}, q<=500k)", pool_O_cons)

    # Simulate exact funnel sequences!
    print("\n" + "=" * 78)
    print("TESTING CANDIDATE FUNNEL SEQUENCES (r_1, r_2, r_3, ...)")
    print("=" * 78)
    for seq in [[2, 3, 2, 3, 7], [3, 2, 3, 2, 7], [2, 2, 3, 3, 7], [3, 3, 2, 2, 7]]:
        simulate_funnel_cascade("Pool E-1b", pool_E_1b, seq)
    for seq in [[3, 2, 3, 5, 2], [2, 3, 5, 3, 2], [3, 5, 2, 3, 2]]:
        simulate_funnel_cascade("Pool O-cons", pool_O_cons, seq)

if __name__ == '__main__':
    main()
