import random
from itertools import permutations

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
    return best_len

print("=== Testing digit permutations FIXING (b-1) (literal bijections on [0,1)!) ===")
for base, n_digits in [(4, 4), (5, 3), (6, 3)]:
    N = base ** n_digits
    best_ml = 999
    best_ps = []
    for p_init in permutations(range(base - 1)):
        perm = p_init + (base - 1,)
        vals = [apply_digit_perm_int(x, base, perm, n_digits) for x in range(N)]
        ml = max_monotone_ap_exact(vals)
        if ml < best_ml:
            best_ml = ml
            best_ps = [perm]
        elif ml == best_ml and len(best_ps) < 5:
            best_ps.append(perm)
    print(f"base={base} (fixing {base-1}), n_digits={n_digits} (N={N}): min max-AP = {best_ml}, best = {best_ps}")

# Test if the best base=5 or base=6 fixing (b-1) stays bounded as n_digits grows!
print("\n=== Checking growth with n_digits for best (b-1)-fixing perms ===")
for base, perm, depths in [
    (4, (1, 0, 2, 3), [3, 4, 5]),
    (5, (1, 0, 3, 2, 4), [2, 3, 4]),
    (6, (1, 0, 3, 2, 4, 5), [2, 3, 4]),
]:
    print(f"base={base}, perm={perm}:")
    for nd in depths:
        N = base ** nd
        vals = [apply_digit_perm_int(x, base, perm, nd) for x in range(N)]
        print(f"  nd={nd} (N={N}): max_AP = {max_monotone_ap_exact(vals)}")
