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

# Let's inspect the EXACT Selfridge odd-killer inside System O!
# Moduli used: 3, 6, 9, 18, 36, 5, 15, 20, 30, 90 (all in Q \ {2}!)
# Verify every single one has 2q+1 prime:
init_congs = [
    (3, 0),    # kills 0 mod 3 (p=7)
    (6, 1),    # kills 1 mod 6 (p=13) -> odd left: 5 mod 6
    (9, 5),    # kills 5 mod 9 (p=19) -> odd left: 11, 17 mod 18
    (18, 11),  # kills 11 mod 18 (p=37) -> odd left: 17 mod 18
    (36, 17),  # kills 17 mod 36 (p=73) -> odd left: 35 mod 36
    # Now 35 mod 36 lifts mod 180 to: 35, 71, 107, 143, 179 (mod 5: 0, 1, 2, 3, 4)
    # Wait! Can we choose WHICH lift gets 5, 15, 20, 30, 90 to MAXIMIZE bonus kills on EVEN numbers?!
]

M = 180
base_unc = [x for x in range(M) if all(x % q != a for q, a in init_congs)]
print(f"After 3,6,9,18,36: {len(base_unc)}/{M} uncovered; odd = {[x for x in base_unc if x%2==1]}")

# Try all 5! = 120 assignments of {5, 15, 20, 30, 90} to the 5 odd lifts [35, 71, 107, 143, 179]!
import itertools
odd_lifts = [35, 71, 107, 143, 179]
qs5 = [5, 15, 20, 30, 90]
best_rem = 10**9
best_assign = None
for perm in itertools.permutations(qs5):
    extra = [(q, u % q) for q, u in zip(perm, odd_lifts)]
    rem = [x for x in base_unc if all(x % q != a for q, a in extra)]
    assert all(x % 2 == 0 for x in rem)
    if len(rem) < best_rem:
        best_rem = len(rem)
        best_assign = (extra, rem)

extra, rem = best_assign
print(f"Best assignment of {{5,15,20,30,90}} leaves ONLY {len(rem)}/180 = {len(rem)/180:.4f} uncovered (ALL EVEN!)")
print("  extra congs:", extra)
# Inspect structure of rem mod 6, 12, 18, 36, 20, 30!
for m in [2, 3, 4, 6, 9, 12, 18, 36, 5, 10, 15, 30]:
    c = Counter(x % m for x in rem)
    print(f"  mod {m:2d}: {dict(sorted(c.items()))}")
