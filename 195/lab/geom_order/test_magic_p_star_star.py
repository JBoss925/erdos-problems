import math
import random

def h_bitflip(u, depth=30):
    out = 0.0; w = 0.5; rem = u
    for k in range(1, depth + 1):
        rem *= 2.0
        b = 1 if rem >= 1.0 else 0
        if b: rem -= 1.0
        if k % 2 == 0: b ^= 1
        if b: out += w
        w *= 0.5
    return out

def p_star_star(x):
    """
    MAGIC STAGGERED (R=4, s=2) Continuous Bijection p** : R -> [0, inf) (a.e.):
      I_0 = [-1, 2)             (len 3)         -> [0, 3) via h
      N_n = [-4^n, -4^(n-1))    (len 3*4^(n-1)) -> via h
      P_n = [2*4^(n-1), 2*4^n)  (len 6*4^(n-1)) -> via (1 - h)
    Order: I_0 < N_1 < P_1 < N_2 < P_2 < N_3 < P_3 < ...
    Offsets:
      I_0: [0, 3)
      Before N_n: 3 + sum_{j=1}^{n-1} 9*4^(j-1) = 3 + 3*(4^(n-1) - 1) = 3 * 4^(n-1)
      Before P_n: 3 * 4^(n-1) + 3 * 4^(n-1) = 6 * 4^(n-1)
    CANDIDATE THEOREM: ZERO MONOTONE 5-APs ON ALL OF R (k_cont^ae <= 4)!!
    """
    if -1.0 <= x < 2.0:
        return 3.0 * h_bitflip((x + 1.0) / 3.0)
    if x >= 2.0:
        # 2*4^(n-1) <= x < 2*4^n
        n = int(math.floor(math.log(x / 2.0, 4.0))) + 1
        if n < 1: n = 1
        while x < 2.0 * (4.0 ** (n - 1)): n -= 1
        while x >= 2.0 * (4.0 ** n): n += 1
        lo = 2.0 * (4.0 ** (n - 1))
        length = 6.0 * (4.0 ** (n - 1))
        offset = 6.0 * (4.0 ** (n - 1))
        return offset + length * (1.0 - h_bitflip((x - lo) / length))
    else:
        # x < -1.0: -4^n <= x < -4^(n-1)
        n = int(math.floor(math.log(-x, 4.0))) + 1
        if n < 1: n = 1
        while x >= -(4.0 ** (n - 1)): n -= 1
        while x < -(4.0 ** n): n += 1
        lo = -(4.0 ** n)
        length = 3.0 * (4.0 ** (n - 1))
        offset = 3.0 * (4.0 ** (n - 1))
        return offset + length * h_bitflip((x - lo) / length)

rng = random.Random(20261222)
print("=== Testing MAGIC Staggered (R=4, s=2) Continuous Bijection p** ===")

# 1. 600,000 uniform-scale random APs
max_k = 0; best_ex = None; hist = {}
for _ in range(600000):
    exp_x = rng.uniform(-3, 5)
    x0 = rng.choice([-1.0, 1.0]) * (4.0 ** exp_x) * rng.random()
    exp_d = rng.uniform(-4, 5)
    d = (4.0 ** exp_d) * rng.uniform(0.05, 1.5)
    v0 = p_star_star(x0); v1 = p_star_star(x0 + d)
    if v1 == v0: continue
    inc = v1 > v0
    k = 2; prev = v1; cur = x0 + 2 * d
    while k < 15:
        vc = p_star_star(cur)
        if (inc and vc > prev) or ((not inc) and vc < prev):
            prev = vc; cur += d; k += 1
        else:
            break
    hist[k] = hist.get(k, 0) + 1
    if k > max_k:
        max_k = k
        best_ex = (round(x0, 5), round(d, 5), 'inc' if inc else 'dec')
print(f"  Uniform-scale random (600k trials): max = {max_k}, witness = {best_ex}, hist(>3) = { {k:v for k,v in sorted(hist.items()) if k >= 4} }")

# 2. 600,000 adversarial boundary-targeted APs (specifically attacking I_0, N_q, P_q seams!)
max_k2 = 0; best_ex2 = None; hist2 = {}
for _ in range(600000):
    mode = rng.randint(0, 3)
    if mode == 0:
        # Attack dec: N_2 -> N_1 -> I_0
        d = rng.uniform(1.4, 3.2)
        x0 = rng.uniform(-16.0, -4.0)
    elif mode == 1:
        # Attack inc: I_0 -> P_1 -> P_2
        d = rng.uniform(1.4, 6.5)
        x0 = rng.uniform(-1.0, 2.0)
    elif mode == 2:
        # Attack inc: N_n -> P_n -> P_{n+1}
        q = rng.choice([1, 2, 3])
        d = (4.0 ** (q - 1)) * rng.uniform(2.5, 6.5)
        x0 = rng.uniform(-(4.0 ** q), -(4.0 ** (q - 1)))
    else:
        # Attack dec: N_q -> N_{q-1} -> P_{q-2}
        q = rng.choice([2, 3, 4])
        d = (4.0 ** (q - 2)) * rng.uniform(1.4, 6.2)
        x0 = rng.uniform(-(4.0 ** q), -(4.0 ** (q - 1)))
    v0 = p_star_star(x0); v1 = p_star_star(x0 + d)
    if v1 == v0: continue
    inc = v1 > v0
    k = 2; prev = v1; cur = x0 + 2 * d
    while k < 15:
        vc = p_star_star(cur)
        if (inc and vc > prev) or ((not inc) and vc < prev):
            prev = vc; cur += d; k += 1
        else:
            break
    hist2[k] = hist2.get(k, 0) + 1
    if k > max_k2:
        max_k2 = k
        best_ex2 = (round(x0, 5), round(d, 5), 'inc' if inc else 'dec', mode)
print(f"  Adversarial seam-targeted (600k trials): max = {max_k2}, witness = {best_ex2}, hist(>3) = { {k:v for k,v in sorted(hist2.items()) if k >= 4} }")
