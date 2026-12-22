"""Compute exact S_all(P-smooth) and max possible min(S_O, S_E) = (2/3)*S_all as P grows!
Also check the EXACT minimum S_O we can achieve on System O alone (can System O close at S_O = 1.60 or 1.70?).
"""
import math
from hierarchical_bls import is_prime

# Generate primes up to 2000
def primes_up_to(n):
    s = [True]*(n+1)
    s[0]=s[1]=False
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = [False]*len(s[i*i::i])
    return [i for i, v in enumerate(s) if v]

# For q <= 500,000, group all valid q in Q \ {2} by P^+(q)!
LIMIT = 300_000
# Factorize all integers up to LIMIT using SPF sieve
spf = list(range(LIMIT + 1))
for i in range(2, int(LIMIT**0.5) + 1):
    if spf[i] == i:
        for j in range(i*i, LIMIT + 1, i):
            if spf[j] == j:
                spf[j] = i

def pmax(n):
    m = 1
    while n > 1:
        p = spf[n]
        if p > m: m = p
        while n % p == 0:
            n //= p
    return m

by_pmax = {}
for q in range(3, LIMIT + 1):
    if is_prime(2 * q + 1):
        pm = pmax(q)
        by_pmax[pm] = by_pmax.get(pm, 0.0) + 1.0 / q

cum = 0.0
print(f"Exact S_all(P-smooth, q <= {LIMIT:,}) and Equalized S* = (2/3)*S_all:")
for p in primes_up_to(300):
    cum += by_pmax.get(p, 0.0)
    if p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59, 67, 73, 83, 89, 101, 127, 151, 199, 251, 293):
        print(f"  P <= {p:3d}: S_all={cum:.4f} | S* = (2/3)*S_all = {2*cum/3:.4f}")

# Also total over ALL q <= LIMIT (regardless of smoothness):
tot_all = sum(by_pmax.values())
print(f"\nALL q <= {LIMIT:,} (unrestricted smoothness): S_all={tot_all:.4f} | S* = (2/3)*S_all = {2*tot_all/3:.4f}")
