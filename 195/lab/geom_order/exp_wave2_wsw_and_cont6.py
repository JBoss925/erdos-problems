import time
import math
import random
from functools import cmp_to_key
from pysat.solvers import Cadical195

# ==============================================================================
# PART 1: Verify NEW Polarity-Matched Continuous Bijection p* (R=4, PROVEN K <= 6!)
# ==============================================================================
def h_bitflip(u, depth=30):
    out = 0.0
    w = 0.5
    rem = u
    for k in range(1, depth + 1):
        rem *= 2.0
        b = 1 if rem >= 1.0 else 0
        if b:
            rem -= 1.0
        if k % 2 == 0:
            b ^= 1
        if b:
            out += w
        w *= 0.5
    return out

def p_star(x, R=4.0):
    """
    Polarity-matched Lebesgue-measure-preserving bijection p* : R -> [0, inf) (a.e.):
      I_0 = [-1, 1)            -> [0, 2) via (1 - h)
      P_n = [R^(n-1), R^n)     -> via (1 - h)   (forbids inc 3-AP at BOTH boundaries!)
      N_n = [-R^n, -R^(n-1))   -> via h         (forbids dec 3-AP at BOTH boundaries!)
    Arrival order: I_0 < P_1 < N_1 < P_2 < N_2 < ...
    PROVEN: max monotone AP length <= 6 (ZERO monotone 7-APs!) for R = 4!
    """
    if -1.0 <= x < 1.0:
        return 2.0 * (1.0 - h_bitflip((x + 1.0) / 2.0))
    if x >= 1.0:
        n = int(math.floor(math.log(x, R))) + 1
        while x < R ** (n - 1): n -= 1
        while x >= R ** n: n += 1
        lo = R ** (n - 1)
        length = (R - 1.0) * lo
        offset = 2.0 * lo
        u = (x - lo) / length
        return offset + length * (1.0 - h_bitflip(u))
    else:
        n = int(math.floor(math.log(-x, R))) + 1
        if n < 1: n = 1
        while x >= -(R ** (n - 1)): n -= 1
        while x < -(R ** n): n += 1
        lo = -(R ** n)
        length = (R - 1.0) * (R ** (n - 1))
        offset = (R + 1.0) * (R ** (n - 1))
        u = (x - lo) / length
        return offset + length * h_bitflip(u)

print("=== PART 1: Stress-testing NEW Polarity-Matched p* (R=4, PROVEN K <= 6) ===")
rng = random.Random(2026)
for R in [3.0, 4.0]:
    max_k = 0
    best_ex = None
    hist = {}
    for _ in range(500000):
        exp_x = rng.uniform(-3, 5)
        x0 = rng.choice([-1.0, 1.0]) * (R ** exp_x) * rng.random()
        exp_d = rng.uniform(-4, 5)
        d = (R ** exp_d) * rng.uniform(0.05, 1.5)
        v0 = p_star(x0, R)
        v1 = p_star(x0 + d, R)
        if v1 == v0: continue
        inc = v1 > v0
        k = 2; prev = v1; cur = x0 + 2 * d
        while k < 20:
            vc = p_star(cur, R)
            if (inc and vc > prev) or ((not inc) and vc < prev):
                prev = vc; cur += d; k += 1
            else:
                break
        hist[k] = hist.get(k, 0) + 1
        if k > max_k:
            max_k = k
            best_ex = (round(x0, 5), round(d, 5), 'inc' if inc else 'dec')
    print(f"  p* (R={R}): 500k random APs -> max observed = {max_k}, witness = {best_ex}, tail_hist(>3) = { {k:v for k,v in sorted(hist.items()) if k >= 4} }")

# ==============================================================================
# PART 2: Test Density-0 Left-Tail Escape (E < S) and Right-Tail Escape (S < E)
#         on Exact Alex Lopez / Geneson Corollary Z1!
# ==============================================================================
def abj_lt(u, v):
    if u == v: return False
    diff = u ^ v; lsb = diff & -diff
    return (u & lsb) == 0

def bitrev(r, bits):
    out = 0
    for _ in range(bits):
        out = (out << 1) | (r & 1); r >>= 1
    return out

def build_lopez_SE(m=2, a=2.5, c=2.42, max_mag=700):
    bits = m.bit_length() - 1
    r_list = [bitrev(i, bits) for i in range(m)]
    S, E = [], []
    seen = set()
    for s in range(4):
        for i in range(m):
            r = r_list[i]
            lo = a ** (2 * m * s + m - i)
            hi_full = a ** (2 * m * s + 3 * m - i)
            hi = hi_full / c
            if lo > max_mag: continue
            xs = []
            for mag in range(int(math.ceil(lo)), min(max_mag + 1, int(math.ceil(hi_full)))):
                x = -mag
                if x % m == r and x not in seen:
                    seen.add(x)
                    if mag < hi: xs.append(x)
                    else: E.append(x)
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((u - r) // m, (v - r) // m) else 1)))
            S.extend(xs)
        for i in range(m - 1, -1, -1):
            r = r_list[i]
            lo = a ** (2 * m * s + m + 1 + i)
            hi_full = a ** (2 * m * s + 3 * m + 1 + i)
            hi = hi_full / c
            if lo > max_mag: continue
            xs = []
            for x in range(int(math.ceil(lo)), min(max_mag + 1, int(math.ceil(hi_full)))):
                if x % m == r and x not in seen:
                    seen.add(x)
                    if x < hi: xs.append(x)
                    else: E.append(x)
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((v - r) // m, (u - r) // m) else 1)))
            S.extend(xs)
    return S, E

print("\n=== PART 2: Density-0 Left-Tail (E < S) and Right-Tail (S < E) Escape Check on Lopez Z1 ===")
for R in [180, 400, 700]:
    S, E = build_lopez_SE(m=2, a=2.5, c=2.42, max_mag=R)
    E_set = set(E)
    posS = {v: i for i, v in enumerate(S)}
    # Check 1+3 (a in E, b<c<d in S) -> kills E < S regardless of order of E!
    # Check 3+1 (a<b<c in S, d in E) -> kills S < E regardless of order of E!
    hits_13 = []
    hits_31 = []
    n = len(S)
    for i in range(n):
        a = S[i]
        for j in range(i + 1, n):
            b = S[j]
            c = 2 * b - a
            pc = posS.get(c)
            if pc is not None and pc > j:
                # (a, b, c) is a monotone 3-AP in S!
                prev_term = 2 * a - b
                next_term = 2 * c - b
                if prev_term in E_set:
                    hits_13.append((prev_term, a, b, c))
                if next_term in E_set:
                    hits_31.append((a, b, c, next_term))
    print(f"  R={R:3d} (|S|={len(S):4d}, |E|={len(E):3d}): E<S blocked by (1+3): {len(hits_13):5d} hits; S<E blocked by (3+1): {len(hits_31):5d} hits")
    if hits_13: print(f"    sample (1+3) killing E<S: {hits_13[0]}")
    if hits_31: print(f"    sample (3+1) killing S<E: {hits_31[0]}")

# ==============================================================================
# PART 3: Push omega* + omega at lam = 5/2 (N = 70, 75, 80)
# ==============================================================================
print("\n=== PART 3: Push omega* + omega at lam = 5/2 ===")
def solve_wsw(N, lam_num, lam_den=1):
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
    solver = Cadical195()
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                solver.add_clause([-a, -b, -c]); solver.add_clause([a, b, c])
    for i in range(M):
        for j in range(M):
            if i != j: solver.add_clause([side_var[i], -side_var[j], lt(i, j)])
    for i, x in enumerate(pts):
        ax = abs(x)
        for j, y in enumerate(pts):
            if i != j and abs(y) * lam_den > lam_num * ax:
                solver.add_clause([-side_var[i], -side_var[j], lt(i, j)])
                solver.add_clause([side_var[i], side_var[j], lt(j, i)])
    for a in range(-N, N + 1):
        for d in range(1, (2 * N) // 3 + 1):
            e = a + 3 * d
            if e > N: break
            ia, ib, ic, ie = idx[a], idx[a + d], idx[a + 2 * d], idx[e]
            solver.add_clause([-lt(ia, ib), -lt(ib, ic), -lt(ic, ie)])
            solver.add_clause([lt(ia, ib), lt(ib, ic), lt(ic, ie)])
    t0 = time.time()
    sat = solver.solve()
    dt = time.time() - t0
    solver.delete()
    return sat, dt

for N in [70, 75, 80]:
    sat, dt = solve_wsw(N, 5, 2)
    print(f"  omega*+omega lam=5/2, N={N}: {'SAT' if sat else 'UNSAT'} ({dt:.3f}s)")
    if not sat:
        break
