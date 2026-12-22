import math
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

def get_divisors(pp: dict) -> list[int]:
    divs = [1]
    for p, e in pp.items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return divs

def analyze_M(pp: dict, forbid_q2: bool = True):
    divs = get_divisors(pp)
    qs = [d for d in divs if d >= 2 and (not forbid_q2 or d != 2) and is_prime(2 * d + 1)]
    S = sum(1.0 / q for q in qs)
    prod = 1.0
    for q in qs:
        prod *= (1.0 - 1.0 / q)
    # Also breakdown by prime power!
    print(f"pp={pp}, D={len(divs):6d}, |Q_M|={len(qs):5d}, S(M)={S:.6f}, prod(1-1/q)={prod:.6e}")
    return S, prod, qs

if __name__ == "__main__":
    print("=== Reciprocal Sum S(M) for System O (no q=2) ===")
    pp = {}
    for p in [2, 3, 2, 3, 5, 2, 7, 2, 3, 5, 11, 2, 13, 3, 7, 17, 19, 2, 5, 23, 29, 31]:
        pp[p] = pp.get(p, 0) + 1
        analyze_M(pp, forbid_q2=True)
