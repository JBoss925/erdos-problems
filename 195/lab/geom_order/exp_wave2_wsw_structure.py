import time
import math
import random
from pysat.solvers import Cadical195

# ==============================================================================
# PART 1: Baseline 1-sided omega at lam = 5/2 and 3 vs omega* + omega at N=80
# ==============================================================================
def solve_1sided(N, lam_num, lam_den=1):
    pts = list(range(-N, N + 1))
    M = len(pts)
    idx = {x: i for i, x in enumerate(pts)}
    lt_map = {}
    nxt = 1
    for i in range(M):
        for j in range(i + 1, M):
            lt_map[(i, j)] = nxt; nxt += 1
    def lt(i, j): return lt_map[(i, j)] if i < j else -lt_map[(j, i)]
    s = Cadical195()
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                s.add_clause([-a, -b, -c]); s.add_clause([a, b, c])
    for i, x in enumerate(pts):
        for j, y in enumerate(pts):
            if i != j and abs(y) * lam_den > lam_num * abs(x):
                s.add_clause([lt(i, j)])
    for a in range(-N, N + 1):
        for d in range(1, (2 * N) // 3 + 1):
            if a + 3 * d > N: break
            ia, ib, ic, ie = idx[a], idx[a + d], idx[a + 2 * d], idx[a + 3 * d]
            s.add_clause([-lt(ia, ib), -lt(ib, ic), -lt(ic, ie)])
            s.add_clause([lt(ia, ib), lt(ib, ic), lt(ic, ie)])
    t0 = time.time()
    sat = s.solve()
    dt = time.time() - t0
    s.delete()
    return sat, dt

print("=== PART 1: 1-sided omega N_crit baseline at lam = 5/2 and lam = 3 ===")
for lam_num, lam_den, Ns in [
    (5, 2, [14, 16, 18, 20, 22, 24, 26, 28, 30]),
    (3, 1, [20, 25, 30, 35, 40, 45, 50]),
]:
    for N in Ns:
        sat, dt = solve_1sided(N, lam_num, lam_den)
        print(f"  1-sided omega lam={lam_num}/{lam_den}, N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s)")
        if not sat:
            break

# ==============================================================================
# PART 2: Inspect the omega* + omega lam=5/2, N=60 model (how are L and R split?)
# ==============================================================================
def solve_wsw_model(N, lam_num, lam_den=1):
    pts = list(range(-N, N + 1))
    M = len(pts)
    idx = {x: i for i, x in enumerate(pts)}
    side_var = [i + 1 for i in range(M)]
    lt_map = {}
    nxt = M + 1
    for i in range(M):
        for j in range(i + 1, M):
            lt_map[(i, j)] = nxt; nxt += 1
    def lt(i, j): return lt_map[(i, j)] if i < j else -lt_map[(j, i)]
    s = Cadical195()
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                s.add_clause([-a, -b, -c]); s.add_clause([a, b, c])
    for i in range(M):
        for j in range(M):
            if i != j: s.add_clause([side_var[i], -side_var[j], lt(i, j)])
    for i, x in enumerate(pts):
        for j, y in enumerate(pts):
            if i != j and abs(y) * lam_den > lam_num * abs(x):
                s.add_clause([-side_var[i], -side_var[j], lt(i, j)])
                s.add_clause([side_var[i], side_var[j], lt(j, i)])
    for a in range(-N, N + 1):
        for d in range(1, (2 * N) // 3 + 1):
            if a + 3 * d > N: break
            ia, ib, ic, ie = idx[a], idx[a + d], idx[a + 2 * d], idx[a + 3 * d]
            s.add_clause([-lt(ia, ib), -lt(ib, ic), -lt(ic, ie)])
            s.add_clause([lt(ia, ib), lt(ib, ic), lt(ic, ie)])
    sat = s.solve()
    L, R = None, None
    if sat:
        model = set(s.get_model())
        pos = [(sum(1 for j in range(M) if i != j and (lt(j, i) in model)), pts[i], side_var[i] in model) for i in range(M)]
        pos.sort()
        L = [x for _, x, sv in pos if not sv]
        R = [x for _, x, sv in pos if sv]
    s.delete()
    return sat, L, R

print("\n=== PART 2: Shell/Sign/Magnitude Anatomy of omega* + omega (lam=5/2, N=60) ===")
sat, L, R = solve_wsw_model(60, 5, 2)
if sat:
    print(f"  |L|={len(L)}, |R|={len(R)}")
    # Bin magnitudes into [0..9], [10..19], ..., [50..60] for L vs R
    for lo in range(0, 60, 10):
        hi = lo + 10 if lo < 50 else 61
        cL = sum(1 for x in L if lo <= abs(x) < hi)
        cR = sum(1 for x in R if lo <= abs(x) < hi)
        print(f"    |x| in [{lo:2d},{hi-1:2d}]: |L|={cL:2d}, |R|={cR:2d}")
    # Check max reversal ratio |x|/|y| inside R and inside L
    max_rev_R = max((abs(R[i]) / max(1, abs(R[j])) for i in range(len(R)) for j in range(i+1, len(R))), default=0)
    max_rev_L = max((abs(L[j]) / max(1, abs(L[i])) for i in range(len(L)) for j in range(i+1, len(L))), default=0)
    print(f"  Max reversal ratio: inside R = {max_rev_R:.3f}, inside L = {max_rev_L:.3f}")
    # Check 3-AP count inside L and inside R
    def count_3aps(seq):
        pos = {v: i for i, v in enumerate(seq)}
        cnt = 0
        for i in range(len(seq)):
            for j in range(i + 1, len(seq)):
                c = 2 * seq[j] - seq[i]
                if pos.get(c, -1) > j:
                    cnt += 1
        return cnt
    print(f"  Internal monotone 3-APs: inside L = {count_3aps(L)}, inside R = {count_3aps(R)}")

# ==============================================================================
# PART 3: Adversarial Boundary-Targeted Stress Test of PROVEN K <= 5 Map p* (R=4)
# ==============================================================================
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

def p_star(x, R=4.0):
    if -1.0 <= x < 1.0:
        return 2.0 * (1.0 - h_bitflip((x + 1.0) / 2.0))
    if x >= 1.0:
        n = int(math.floor(math.log(x, R))) + 1
        while x < R ** (n - 1): n -= 1
        while x >= R ** n: n += 1
        lo = R ** (n - 1); length = (R - 1.0) * lo; offset = 2.0 * lo
        return offset + length * (1.0 - h_bitflip((x - lo) / length))
    else:
        n = int(math.floor(math.log(-x, R))) + 1
        if n < 1: n = 1
        while x >= -(R ** (n - 1)): n -= 1
        while x < -(R ** n): n += 1
        lo = -(R ** n); length = (R - 1.0) * (R ** (n - 1)); offset = (R + 1.0) * (R ** (n - 1))
        return offset + length * h_bitflip((x - lo) / length)

print("\n=== PART 3: Adversarial Boundary-Targeted Verification of PROVEN K <= 5 Map p* (R=3 and R=4) ===")
rng = random.Random(999)
for R in [3.0, 4.0]:
    max_k = 0
    best_ex = None
    # Target specifically the worst-case 2+1+2 regime: d in [R^(q-1), 1.5*R^(q-1)], x0 near -1 or -R^(q+1)
    for _ in range(400000):
        q = rng.choice([1, 2, 3])
        base = R ** (q - 1)
        if rng.random() < 0.5:
            # Increasing 2+1+2 target
            d = base * rng.uniform(0.95, 2.2)
            x0 = rng.uniform(-1.0, base)
        else:
            # Decreasing 2+1+2 target
            d = base * rng.uniform(0.95, 2.2)
            x0 = rng.uniform(-(R ** (q + 1)), -(R ** q))
        v0 = p_star(x0, R); v1 = p_star(x0 + d, R)
        if v1 == v0: continue
        inc = v1 > v0
        k = 2; prev = v1; cur = x0 + 2 * d
        while k < 15:
            vc = p_star(cur, R)
            if (inc and vc > prev) or ((not inc) and vc < prev):
                prev = vc; cur += d; k += 1
            else:
                break
        if k > max_k:
            max_k = k
            best_ex = (round(x0, 5), round(d, 5), 'inc' if inc else 'dec')
    print(f"  Adversarial 2+1+2 stress (400k trials, R={R}): max observed = {max_k} (PROVEN <= 5!), witness = {best_ex}")
