import random
import math
from itertools import permutations

def apply_alternating_perm_int(x, base, perm0, perm1, n_digits):
    """Apply perm0 to even-indexed digits (from MSB) and perm1 to odd-indexed digits."""
    digits = []
    for _ in range(n_digits):
        digits.append(x % base)
        x //= base
    digits.reverse()  # MSB first
    out = 0
    for idx, d in enumerate(digits):
        p = perm0 if (idx % 2 == 0) else perm1
        out = out * base + p[d]
    return out

def max_monotone_ap_exact(vals):
    N = len(vals)
    best_len = 0
    best_ap = None
    for a in range(N):
        va = vals[a]
        max_d = (N - 1 - a) // max(1, best_len - 1) if best_len > 1 else N - 1 - a
        for d in range(1, max_d + 1):
            b = a + d
            vb = vals[b]
            if vb > va:
                k = 2; prev = vb; cur = b + d
                while cur < N and vals[cur] > prev:
                    prev = vals[cur]; cur += d; k += 1
                if k > best_len:
                    best_len = k; best_ap = (a, d, 'inc')
            elif vb < va:
                k = 2; prev = vb; cur = b + d
                while cur < N and vals[cur] < prev:
                    prev = vals[cur]; cur += d; k += 1
                if k > best_len:
                    best_len = k; best_ap = (a, d, 'dec')
    return best_len, best_ap

print("=== 1. Test ALL pairs (perm0, perm1) in S_4 (2-level alternating base-4 maps on [0,1)) ===")
s4 = list(permutations(range(4)))
best_ml = 999
best_pairs = []
# Fix n_digits=4 (N=256)
for p0 in s4:
    if p0[0] > 1:
        continue  # symmetry: reversing values swaps inc/dec
    for p1 in s4:
        vals = [apply_alternating_perm_int(x, 4, p0, p1, 4) for x in range(256)]
        ml, ap = max_monotone_ap_exact(vals)
        if ml < best_ml:
            best_ml = ml
            best_pairs = [(p0, p1, ap)]
        elif ml == best_ml and len(best_pairs) < 8:
            best_pairs.append((p0, p1, ap))
print(f"  Base 4 alternating (N=256): min max-AP = {best_ml}")
for p0, p1, ap in best_pairs:
    print(f"    p0={p0}, p1={p1}, witness={ap}")

print("\n=== 2. Test ALL pairs (perm0, perm1) in S_3 (2-level alternating base-3 maps on [0,1)) ===")
s3 = list(permutations(range(3)))
best_ml = 999
best_pairs = []
for p0 in s3:
    for p1 in s3:
        vals = [apply_alternating_perm_int(x, 3, p0, p1, 5) for x in range(243)]
        ml, ap = max_monotone_ap_exact(vals)
        if ml < best_ml:
            best_ml = ml
            best_pairs = [(p0, p1, ap)]
        elif ml == best_ml and len(best_pairs) < 8:
            best_pairs.append((p0, p1, ap))
print(f"  Base 3 alternating (N=243): min max-AP = {best_ml}")
for p0, p1, ap in best_pairs:
    print(f"    p0={p0}, p1={p1}, witness={ap}")

print("\n=== 3. Test 2-adic / 3-AP-free base-8 digit permutations on [0, 8^3 = 512) ===")
# Generate random and structured 3-AP-free permutations of {0..7}
def is_3ap_free(p):
    pos = {v: i for i, v in enumerate(p)}
    n = len(p)
    for a in range(n):
        for d in range(1, n):
            if a + 2 * d >= n: break
            if (pos[a] < pos[a+d] < pos[a+2*d]) or (pos[a] > pos[a+d] > pos[a+2*d]):
                return False
    return True

# Build structured 3-AP-free perms of {0..7} (value perms: p[d] = image of digit d)
# Wait: digit perm p maps digit d -> p[d]; 3-AP-free in d means no d0<d1<d2 with p[d0]<p[d1]<p[d2]
cands_8 = [
    (0, 4, 2, 6, 1, 5, 3, 7),
    (1, 5, 3, 7, 0, 4, 2, 6),
    (3, 1, 7, 5, 2, 0, 6, 4),
    (2, 0, 6, 4, 3, 1, 7, 5),
    (1, 0, 3, 2, 5, 4, 7, 6), # XOR 001
    (2, 3, 0, 1, 6, 7, 4, 5), # XOR 010
    (5, 4, 7, 6, 1, 0, 3, 2), # XOR 101
    (3, 2, 1, 0, 7, 6, 5, 4), # XOR 011
    (6, 7, 4, 5, 2, 3, 0, 1), # XOR 110
]
for p in cands_8:
    vals = [apply_alternating_perm_int(x, 8, p, p, 3) for x in range(512)]
    ml, ap = max_monotone_ap_exact(vals)
    print(f"  base=8 perm={p}: N=512 max-AP = {ml}, witness={ap}")

# Also test ALL 8-element XORs in base 8, and ALL 16-element XORs in base 16 (periodic binary XOR masks!)
print("\n=== 4. Test ALL periodic binary XOR masks of period 2, 3, 4, 5, 6 on [0, 2^11 = 2048) ===")
for period in [2, 3, 4, 5, 6]:
    best_m = 999
    best_masks = []
    for mask_pat in range(1, (1 << period) - 1):
        # Build 11-bit mask by repeating mask_pat (MSB-aligned)
        mask = 0
        for bit_pos in range(11):
            b = (mask_pat >> (period - 1 - (bit_pos % period))) & 1
            mask = (mask << 1) | b
        vals = [x ^ mask for x in range(2048)]
        ml, ap = max_monotone_ap_exact(vals)
        if ml < best_m:
            best_m = ml
            best_masks = [(bin(mask_pat)[2:].zfill(period), ap)]
        elif ml == best_m and len(best_masks) < 4:
            best_masks.append((bin(mask_pat)[2:].zfill(period), ap))
    print(f"  XOR period={period} (N=2048): min max-AP = {best_m}, best={best_masks}")
