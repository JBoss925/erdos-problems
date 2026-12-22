"""
Test the Generalized Composite Leaf-Killing Theorem (K = q / gcd(q, M) >= 2)
and compare total kill capacity T_comp(M) against realistic uncovered leaf counts t(M)
for System O (q >= 3, 2q+1 prime) and System E (with q = 2)!
"""

import math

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
    return divs

def composite_kill_capacity(factors, K_max=600):
    """
    Given M = prod p^e, compute exact T_comp(M) for 2 <= K <= K_max.
    For each K, M_K = prod_{p|K} p^{v_p(M)}, M'_K = M / M_K, L_K = K * M_K.
    Count d | M'_K with 2 * L_K * d + 1 prime.
    """
    fac_dict = dict(factors)
    total_kills = 0
    top_K = []
    # Cache divisors of subsets of M_primes? Since len(factors) <= 10, just factor K by M_primes!
    M_primes = [p for p, _ in factors]
    div_cache = {}
    for K in range(2, K_max + 1):
        # Find which primes of M divide K
        mask = 0
        L_K = K
        for i, (p, e) in enumerate(factors):
            if K % p == 0:
                mask |= (1 << i)
                L_K *= (p ** e)
        if mask not in div_cache:
            rem_fac = [(p, e) for i, (p, e) in enumerate(factors) if not (mask & (1 << i))]
            div_cache[mask] = divisors_from_factors(rem_fac)
        divs_prime = div_cache[mask]
        if len(divs_prime) < K:
            continue
        cnt = 0
        for d in divs_prime:
            if is_prime(2 * L_K * d + 1):
                cnt += 1
        kills = cnt // K
        if kills > 0:
            total_kills += kills
            if len(top_K) < 15:
                top_K.append((K, cnt, kills))
    return total_kills, top_K

def main():
    print("=" * 78)
    print("GENERALIZED COMPOSITE LEAF-KILLING CAPACITY T_comp(M) (K = q / gcd(q, M))")
    print("=" * 78)
    bases = [
        ("2^3 * 3^2 * 5 * 7 = 2,520", [(2,3),(3,2),(5,1),(7,1)], 100),
        ("2^3 * 3^2 * 5 * 7 * 11 = 27,720", [(2,3),(3,2),(5,1),(7,1),(11,1)], 150),
        ("2^4 * 3^3 * 5^2 * 7 = 75,600", [(2,4),(3,3),(5,2),(7,1)], 200),
        ("2^4 * 3^3 * 5^2 * 7 * 11 = 831,600", [(2,4),(3,3),(5,2),(7,1),(11,1)], 300),
        ("2^4 * 3^3 * 5^2 * 7 * 11 * 13 = 10.8M", [(2,4),(3,3),(5,2),(7,1),(11,1),(13,1)], 500),
        ("2^5 * 3^3 * 5^2 * 7^2 * 11 * 13 = 151.3M", [(2,5),(3,3),(5,2),(7,2),(11,1),(13,1)], 600),
        ("2^5 * 3^4 * 5^2 * 7^2 * 11 * 13 * 17 = 7.7B", [(2,5),(3,4),(5,2),(7,2),(11,1),(13,1),(17,1)], 600),
    ]
    for name, fac, kmax in bases:
        M = 1
        D = 1
        for p, e in fac:
            M *= p ** e
            D *= (e + 1)
        tk, topk = composite_kill_capacity(fac, K_max=kmax)
        # Also report what fraction of M is T_comp(M) / M
        print(f"\nM = {name} | D(M) = {D}")
        print(f"  T_comp(M) (K <= {kmax}) = {tk} leaves!! (equiv density = {tk/M:.3e})")
        print(f"  Top K contributors (K, #primes, kills): {topk[:12]}")

    print("\n" + "=" * 78)
    print("COMPARISON: FRESH-PRIME ONLY T_1(M) vs COMPOSITE T_comp(M)")
    print("=" * 78)
    print("Notice: K=2,3,4,5,6,7,8,9,10,12,14,15... unlock MASSIVE kill capacity using")
    print("small K (needing only 2..15 primes per leaf instead of large primes)!")
    print("AND: what is the MAXIMUM ratio T_comp(M) / M? Notice D(M)/M decreases as M grows,")
    print("so T_comp(M) can ONLY close the gap when the uncovered density eps(M) drops FASTER")
    print("than D(M)/M! Let's check the EXACT exponent comparison:")
    print("  When multiplying M -> p*M (new prime p):")
    print("    - D(M)/M multiplies by 2/p")
    print("    - Uncovered density eps(M) multiplies by approx exp(-sum_{new q} 1/q / eps_local)")
    print("  HOLD ON! For large p, 2/p decreases while exp(-delta) -> 1, UNLESS you use")
    print("  HIERARCHICAL BRANCHING (where surviving leaves are concentrated in a FEW branches)!")

if __name__ == '__main__':
    main()
