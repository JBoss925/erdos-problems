import math
import time
from collections import Counter

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small_primes:
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True

def get_divisors(prime_powers):
    divs = [1]
    for p, e in prime_powers.items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return sorted(divs)

def primes_up_to(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i*i::i] = [False] * len(sieve[i*i::i])
    return [i for i, v in enumerate(sieve) if v]

def check_capacity(prime_powers, max_r=200):
    divs = get_divisors(prime_powers)
    M = 1
    for p, e in prime_powers.items():
        M *= p**e
    used_primes = set(prime_powers.keys())
    total_kills = 0
    details = []
    for r in primes_up_to(max_r):
        if r in used_primes:
            continue
        cnt = sum(1 for d in divs if is_prime(2 * r * d + 1))
        kills = cnt // r
        if kills > 0:
            total_kills += kills
            details.append((r, cnt, kills))
    print(f"M = {M} ({prime_powers}), D(M) = {len(divs)}, total single-shot leaf kills (r<={max_r}) = {total_kills}")
    print("  top primes:", details[:15])
    return total_kills

def run_hierarchical_greedy(schedule, forbid_q2=True):
    M = 1
    pp = {}
    uncovered = [0]
    used_q = set()
    congruences = []

    for step, p in enumerate(schedule):
        # lift uncovered mod M to mod M*p
        new_uncovered = []
        for u in uncovered:
            for j in range(p):
                new_uncovered.append(u + j * M)
        M *= p
        pp[p] = pp.get(p, 0) + 1
        uncovered = new_uncovered

        # find new divisors q | M with q not in used_q, 2q+1 prime
        # specifically divisors divisible by p^(pp[p])
        divs = get_divisors(pp)
        pe = p ** pp[p]
        new_qs = [q for q in divs if q % pe == 0 and q >= 2 and (not forbid_q2 or q != 2) and is_prime(2 * q + 1)]
        # sort smallest first (or try different orders)
        new_qs.sort()

        for q in new_qs:
            if not uncovered:
                break
            # find residue mod q covering max uncovered
            counts = Counter(u % q for u in uncovered)
            best_a, best_c = counts.most_common(1)[0]
            if best_c > 0:
                congruences.append((q, best_a))
                used_q.add(q)
                uncovered = [u for u in uncovered if u % q != best_a]

        density = len(uncovered) / M
        print(f"Step {step:2d} (*{p:2d}): M={M:12d}, new_Q={len(new_qs):3d}, unc={len(uncovered):7d}, dens={density:.6f}")
        if not uncovered:
            print("COMPLETELY COVERED!")
            break
    return M, pp, uncovered, congruences

if __name__ == "__main__":
    print("=== Testing Leaf-Killing Capacity ===")
    check_capacity({2: 4, 3: 3, 5: 2, 7: 1}, 200)
    check_capacity({2: 5, 3: 3, 5: 2, 7: 2}, 200)
    check_capacity({2: 5, 3: 3, 5: 2, 7: 2, 11: 1}, 300)
    check_capacity({2: 6, 3: 4, 5: 3, 7: 2, 11: 1}, 300)

    print("\n=== Testing Hierarchical Greedy (System O: forbid q=2) ===")
    sched = [2, 3, 2, 3, 5, 2, 7, 2, 3, 5, 11, 2, 13]
    M, pp, unc, congs = run_hierarchical_greedy(sched, forbid_q2=True)
    if unc:
        check_capacity(pp, 500)
