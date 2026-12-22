import random
from itertools import permutations

def apply_digit_perm_float(x, base, perm, depth=24):
    """Apply digit permutation perm to real x in [0, 1) up to `depth` base-`base` digits."""
    out = 0.0
    inv = 1.0 / base
    w = inv
    rem = x
    for _ in range(depth):
        rem *= base
        d = int(rem)
        if d >= base:
            d = base - 1
        rem -= d
        out += perm[d] * w
        w *= inv
    return out

def apply_digit_perm_int(x, base, perm, n_digits):
    out = 0
    mult = 1
    for _ in range(n_digits):
        d = x % base
        x //= base
        out += perm[d] * mult
        mult *= base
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
                k = 2
                prev = vb
                cur = b + d
                while cur < N and vals[cur] > prev:
                    prev = vals[cur]
                    cur += d
                    k += 1
                if k > best_len:
                    best_len = k
                    best_ap = (a, d, 'inc', [a + i*d for i in range(k)])
            elif vb < va:
                k = 2
                prev = vb
                cur = b + d
                while cur < N and vals[cur] < prev:
                    prev = vals[cur]
                    cur += d
                    k += 1
                if k > best_len:
                    best_len = k
                    best_ap = (a, d, 'dec', [a + i*d for i in range(k)])
    return best_len, best_ap

print("=== Exhaustive check of ALL permutations in S_3, S_4, S_5 ===")
for base, n_digits in [(3, 5), (4, 4), (5, 3)]:
    N = base ** n_digits
    best_overall = 999
    best_perms = []
    for perm in permutations(range(base)):
        if perm[0] > perm[-1] and base >= 5:
            continue  # symmetry reduction for S_5
        vals = [apply_digit_perm_int(x, base, perm, n_digits) for x in range(N)]
        ml, ap = max_monotone_ap_exact(vals)
        if ml < best_overall:
            best_overall = ml
            best_perms = [(perm, ap)]
        elif ml == best_overall and len(best_perms) < 8:
            best_perms.append((perm, ap))
    print(f"base={base}, n_digits={n_digits} (N={N}): min max-monotone-AP = {best_overall}")
    for p, ap in best_perms:
        print(f"  perm={p}, witness={ap}")

print("\n=== Stress test perm=(1, 0, 3, 2) with 1,000,000 random real/irrational APs in [0,1) ===")
perm = (1, 0, 3, 2)
rng = random.Random(42)
max_k_found = 0
best_ex = None
for _ in range(1000000):
    x0 = rng.random() * 0.8
    # bias d across many scales
    scale = 4.0 ** (-rng.uniform(0, 8))
    d = rng.random() * scale
    if x0 + 4 * d >= 1.0:
        continue
    v0 = apply_digit_perm_float(x0, 4, perm)
    v1 = apply_digit_perm_float(x0 + d, 4, perm)
    if v1 == v0:
        continue
    inc = v1 > v0
    k = 2
    prev = v1
    cur = x0 + 2 * d
    while cur < 1.0:
        vc = apply_digit_perm_float(cur, 4, perm)
        if (inc and vc > prev) or ((not inc) and vc < prev):
            prev = vc
            cur += d
            k += 1
        else:
            break
    if k > max_k_found:
        max_k_found = k
        best_ex = (x0, d, 'inc' if inc else 'dec')
print(f"Random stress test (1M trials): max monotone AP len = {max_k_found}, example = {best_ex}")
