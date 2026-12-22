"""
Quantitative analysis for Erdős Problem #273:
1. CRT Leaf-Killing Capacity T_1(M) and 1-Survivor Amplification Capacity for System O.
2. Optimal prime-power schedule M_k and branch-normalized densities for System O.
3. Exact System E / System O joint budget & reservation analysis (so System O does NOT starve System E!).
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

def get_primes(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            sieve[i*i:limit+1:i] = b'\x00' * len(sieve[i*i:limit+1:i])
    return [i for i in range(2, limit + 1) if sieve[i]]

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

def test_leaf_killing():
    print("=" * 78)
    print("1. CRT LEAF-KILLING CAPACITY T_1(M) AND AMPLIFICATION CAPACITY")
    print("=" * 78)
    primes = get_primes(2000)

    bases = [
        ("2^3 * 3^2 * 5 * 7 = 2520", [(2,3),(3,2),(5,1),(7,1)]),
        ("2^4 * 3^2 * 5 * 7 = 5040", [(2,4),(3,2),(5,1),(7,1)]),
        ("2^3 * 3^2 * 5 * 7 * 11 = 27720", [(2,3),(3,2),(5,1),(7,1),(11,1)]),
        ("2^4 * 3^3 * 5^2 * 7 = 75600", [(2,4),(3,3),(5,2),(7,1)]),
        ("2^4 * 3^3 * 5^2 * 7 * 11 = 831600", [(2,4),(3,3),(5,2),(7,1),(11,1)]),
        ("2^5 * 3^3 * 5^2 * 7 * 11 * 13 = 21.6M", [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1)]),
        ("2^5 * 3^4 * 5^2 * 7^2 * 11 * 13 = 454M", [(2,5),(3,4),(5,2),(7,2),(11,1),(13,1)]),
        ("2^5 * 3^4 * 5^3 * 7^2 * 11 * 13 * 17", [(2,5),(3,4),(5,3),(7,2),(11,1),(13,1),(17,1)]),
    ]
    for name, fac in bases:
        M = 1
        for p, e in fac:
            M *= p ** e
        M_primes = {p for p, _ in fac}
        divs = divisors_from_factors(fac)
        D_M = len(divs)
        fresh = [r for r in primes if r not in M_primes]
        total_kills = 0
        total_amps = 0 # primes with k >= r - 1 (even if k < r)
        best_r_info = []
        for r in fresh:
            if r > D_M:
                break
            cnt = sum(1 for d in divs if is_prime(2 * r * d + 1))
            kills = cnt // r
            total_kills += kills
            if cnt >= r - 1 and kills == 0:
                total_amps += 1
            if len(best_r_info) < 12:
                best_r_info.append((r, cnt, kills))
        print(f"\nM = {name} (D(M) = {D_M})")
        print(f"  Total depth-1 kills T_1(M) = {total_kills}, extra amp-only primes = {total_amps}")
        print(f"  First fresh primes (r, #valid_d, kills): {best_r_info[:10]}")

def test_prime_power_marginal_gain():
    print("\n" + "=" * 78)
    print("2. OPTIMAL PRIME-POWER SCHEDULE: MARGINAL DENSITY GAIN PER STAGE (SYSTEM O)")
    print("=" * 78)
    # Start from M = 1, greedily evaluate multiplying M by p (for p in {2,3,5,7,11,13,17,19,23,29,31})
    # Metric: delta_density = sum_{new d | p*M, d in Q_O} 1/d
    # AND effective survival ratio: when multiplying M -> p*M, the average uncovered density multiplies by
    # roughly exp(-delta_density / remaining_uncovered?) Wait: in uniform splitting, new moduli of form p^e * m
    # have sum of 1/d = delta_density, while the residue space expands by factor p!
    # Also compute: gain per log(p), i.e., delta_density / log(p), AND new valid divisor count / p!
    fac = {}
    cand_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    cur_divs = {1}
    cur_q = set()
    print(f"{'Step':>4s} | {'Mul p':>5s} | {'New M factors':28s} | {'D(M)':>5s} | {'+Q_O':>4s} | {'+sum(1/q)':>9s} | {'tot sum':>8s} | {'+sum/ln(p)':>10s} | {'+Q_O/p':>6s}")
    for step in range(1, 22):
        best = None
        for p in cand_primes:
            e_new = fac.get(p, 0) + 1
            pe = p ** e_new
            # New divisors are d * p where p^{e_new - 1} || d
            prev_pe = p ** (e_new - 1)
            new_divs = [d * p for d in cur_divs if (d % prev_pe == 0) and (d % pe != 0)]
            new_q = [d for d in new_divs if d >= 3 and is_prime(2 * d + 1)]
            gain_sum = sum(1.0 / q for q in new_q)
            score = gain_sum / math.log(p) # density per bit of LCM expansion!
            if best is None or score > best[0]:
                best = (score, p, new_divs, new_q, gain_sum)
        score, p, new_divs, new_q, gain_sum = best
        fac[p] = fac.get(p, 0) + 1
        cur_divs.update(new_divs)
        cur_q.update(new_q)
        tot_sum = sum(1.0 / q for q in cur_q)
        f_str = "*".join(f"{k}^{v}" if v > 1 else f"{k}" for k, v in sorted(fac.items()))
        print(f"{step:4d} | {p:5d} | {f_str:28s} | {len(cur_divs):5d} | {len(new_q):4d} | {gain_sum:9.5f} | {tot_sum:8.5f} | {score:10.5f} | {len(new_q)/p:6.2f}")

def test_system_e_and_o_split():
    print("\n" + "=" * 78)
    print("3. SYSTEM E vs SYSTEM O JOINT DISJOINTNESS & RESERVATION ANALYSIS")
    print("=" * 78)
    # Suppose System E uses q = 2 (kills 0 mod 2), leaving 1 mod 2.
    # On 1 mod 2, any EVEN q = 2k in Q \ Q_O acts as modulus k (effective density 1/k = 2/q)!
    # Any ODD q in Q \ Q_O acts as modulus q (effective density 1/q)!
    # Question: What is the SMALLEST smooth covering of System E (using ONLY even q = 2k, i.e., 4k+1 prime)
    # that leaves ALL of {3, 5, 6, 9, 11, 15, 21, ...} FREE for System O?!
    # Wait: what if System E uses ONLY a small disjoint subset, OR what if System E uses 2 + ONLY 4k+1 primes?
    # Let's inspect K_E = {k >= 2 : 4k + 1 is prime} dividing smooth M!
    fac = [(2, 4), (3, 3), (5, 2), (7, 2), (11, 1), (13, 1)]
    divs = divisors_from_factors(fac)
    k_E = [k for k in divs if k >= 2 and is_prime(4*k + 1)]
    q_O_odd = [q for q in divs if q >= 3 and q % 2 == 1 and is_prime(2*q + 1)]
    q_O_even = [q for q in divs if q >= 3 and q % 2 == 0 and is_prime(2*q + 1)]
    print(f"For M = 2^4 * 3^3 * 5^2 * 7^2 * 11 * 13:")
    print(f"  All Q_O = {len(q_O_odd) + len(q_O_even)} moduli (odd: {len(q_O_odd)}, sum={sum(1/q for q in q_O_odd):.4f}; even: {len(q_O_even)}, sum={sum(1/q for q in q_O_even):.4f})")
    print(f"  System E effective density on '1 mod 2' from EVEN q=2k alone: |K_E|={len(k_E)}, sum(1/k)={sum(1/k for k in k_E):.4f}")
    print(f"  Smallest 25 values of k in K_E (corresp q=2k): {[(k, 2*k) for k in k_E[:25]]}")

    # WAIT A SECOND!! CHECK THIS DISJOINT PARTITION IDEA!!
    # What if System E uses ONLY moduli divisible by some prime? NO, System E needs small k!
    # Check: what if System O does NOT use q in S_E, where S_E is a tiny explicit covering for System E?!
    # WAIT: CAN WE FIND A TINY EXPLICIT COVERING FOR SYSTEM E RIGHT NOW?!
    # Remember Selfridge's 360!!
    # Selfridge's 360 covers Z using:
    #   m = 2 (q = 1, FORBIDDEN)
    #   AND on odd n, m in {4, 6, 10, 12, 18, 30, 36, 40, 60, 72, 180}!
    # In System E, we ALREADY HAVE q = 2 (covering 0 mod 2)!
    # So System E ONLY needs to cover '1 mod 2' using q in Q \ {2}!
    # Dividing by 2 (just like Selfridge did for m=2!), covering '1 mod 2' with EVEN q=2k is IDENTICAL to
    # covering Z with k in K_E = {k >= 2 : 4k + 1 prime} = {3, 4, 7, 9, 10, 13, 15, 18, 22, 24, 25, 27, 28, ...}
    # PLUS odd q in Q = {3, 5, 9, 11, 15, 21, 23, 29, 33, 35, 39, ...}!!
    # WAIT A SECOND!! Notice that in K_E, we HAVE k = 3 (q=6), k = 4 (q=8), k = 7 (q=14), k = 9 (q=18), k = 10 (q=20)!!
    # We have BOTH k=3 AND k=4 (from q=6 and q=8), AND ALSO k=5 (from ODD q=5? No, odd q=5 gives density 1/5 on 1 mod 2 too!)!
    # Wait: what if we DO NOT give q=3, 5, 6 to System E?
    # Let's check System E effective density on '1 mod 2' if System O takes ALL q <= X (for X = 10, 20, 30, 50, 100)!
    all_q = [q for q in range(3, 5001) if is_prime(2*q + 1)]
    print("\nSystem E residual density on '1 mod 2' if System O eats ALL q <= X (and E gets q > X up to 5000):")
    for X in [0, 10, 20, 30, 50, 100, 200]:
        rem_even = [q for q in all_q if q > X and q % 2 == 0]
        rem_odd  = [q for q in all_q if q > X and q % 2 == 1]
        eff_dens = sum(2.0 / q for q in rem_even) + sum(1.0 / q for q in rem_odd)
        print(f"  X={X:3d}: remaining eff density on '1 mod 2' (q <= 5000) = {eff_dens:.4f} (from even: {sum(2.0/q for q in rem_even):.4f}, odd: {sum(1.0/q for q in rem_odd):.4f})")

    # EVEN BETTER: What if System O ONLY uses ~200-1000 moduli from a sparse tree (e.g. NOT all q <= 5000!),
    # OR reserves a specific small set for System E?!
    # Check what happens if System E gets {2} + {all q with 4 | q}?? Wait: 4 | q means k = q/2 is EVEN!
    # Wait: in K_E, k = 4, 10, 18, 22, 24, 28, ... (EVEN k -> 4 | q)!
    # Check if {q : 4 | q} has high density in System E vs low cost in System O!
    q_4div = [q for q in divs if q >= 3 and q % 4 == 0 and is_prime(2*q + 1)]
    q_no4  = [q for q in divs if q >= 3 and q % 4 != 0 and is_prime(2*q + 1)]
    print(f"\nDisjoint split test at M = 2^4*3^3*5^2*7^2*11*13:")
    print(f"  If System O avoids 4|q: sum_O(1/q) = {sum(1/q for q in q_no4):.4f} (loses {sum(1/q for q in q_4div):.4f}, incl q=8,20,36,48,56)")
    print(f"  If System E gets 2 + 4|q: eff sum on '1 mod 2' = {sum(2/q for q in q_4div):.4f}")

    # Better: What if System O uses 3, 5, 6, 8, 9, ... and ONLY leaves System E a clean small prime factor
    # OR we check the exact MINIMUM reserve System E needs!
    # WAIT A SECOND!! Suppose System E gets q = 2 AND q = 4? No, 4 is NOT in Q (2*4+1=9)!
    # In System E, q = 2 covers 0 mod 2. To cover 1 mod 2, System E can cover Z with:
    #   moduli k = q/2 (for even q) and q (for odd q)!
    # Look at the density of k = 2, 3, 4, 5, 6, ... available to System E:
    #   k = 2: NOT available (would need q = 4, not in Q!)
    #   k = 3: available via q = 6 (even) OR q = 3 (odd)!  <-- BOTH q=3 AND q=6 act as mod 3 on '1 mod 2'!!
    #   WAIT A SECOND!! STOP EVERYTHING!!
    #   DID YOU JUST SEE THAT?!
    #   On '1 mod 2', BOTH q = 3 (covering 1 mod 6, which is 0 mod 3 inside '1 mod 2'!)
    #   AND q = 6 (covering 3 mod 6, which is 1 mod 3 inside '1 mod 2'!)
    #   ACT AS MODULUS 3 ON '1 mod 2'!!
    #   AND IN GENERAL, for EVERY odd k, BOTH q = k (if 2k+1 prime) AND q = 2k (if 4k+1 prime)
    #   ACT AS THE *SAME* MODULUS k ON '1 mod 2' (giving TWO copies of modulus k in System E!!)!!
    print("\n!!! DOUBLE-MODULUS SUPERPOWER FOR SYSTEM E ON '1 mod 2' !!!")
    print("For any odd k, BOTH q=k (2k+1 prime) and q=2k (4k+1 prime) act as modulus k on '1 mod 2'!")
    doubles = [(k, is_prime(2*k+1), is_prime(4*k+1)) for k in range(3, 60, 2)]
    for k, p1, p2 in doubles[:20]:
        if p1 or p2:
            print(f"  eff mod k={k:2d} on '1 mod 2': q={k:2d} ({'OK' if p1 else '--'}), q={2*k:3d} ({'OK' if p2 else '--'})  {'<-- DOUBLE!!' if (p1 and p2) else ''}")

if __name__ == '__main__':
    test_leaf_killing()
    test_prime_power_marginal_gain()
    test_system_e_and_o_split()
