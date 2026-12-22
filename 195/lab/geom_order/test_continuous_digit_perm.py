import math
import random
from itertools import permutations

def apply_digit_perm_int(x, base, perm, n_digits):
    """Apply digit permutation perm to integer x in [0, base^n_digits)."""
    out = 0
    mult = 1
    for _ in range(n_digits):
        d = x % base
        x //= base
        out += perm[d] * mult
        mult *= base
    return out

def max_monotone_ap_exact(vals):
    """Find the longest monotone AP in vals[0..N-1] with exact integer indices."""
    N = len(vals)
    best_len = 0
    best_ap = None
    # Check increasing and decreasing
    for a in range(N):
        va = vals[a]
        for d in range(1, (N - 1 - a) // max(1, best_len - 1) + 1):
            b = a + d
            if b >= N:
                break
            vb = vals[b]
            if vb > va:
                # increasing
                k = 2
                prev = vb
                cur = b + d
                while cur < N and vals[cur] > prev:
                    prev = vals[cur]
                    cur += d
                    k += 1
                if k > best_len:
                    best_len = k
                    best_ap = (a, d, 'inc', [a + i*d for i in range(k)], [vals[a + i*d] for i in range(k)])
            elif vb < va:
                # decreasing
                k = 2
                prev = vb
                cur = b + d
                while cur < N and vals[cur] < prev:
                    prev = vals[cur]
                    cur += d
                    k += 1
                if k > best_len:
                    best_len = k
                    best_ap = (a, d, 'dec', [a + i*d for i in range(k)], [vals[a + i*d] for i in range(k)])
    return best_len, best_ap

print("=== Testing base-4 digit permutations on [0, 4^k) ===")
for perm in [(1, 3, 0, 2), (2, 0, 3, 1), (0, 2, 1, 3), (1, 0, 3, 2)]:
    print(f"\nperm = {perm}:")
    for n_digits in [3, 4, 5, 6]:
        N = 4 ** n_digits
        vals = [apply_digit_perm_int(x, 4, perm, n_digits) for x in range(N)]
        best_len, best_ap = max_monotone_ap_exact(vals)
        print(f"  n_digits={n_digits} (N={N}): max monotone AP len = {best_len}, example = {best_ap}")
