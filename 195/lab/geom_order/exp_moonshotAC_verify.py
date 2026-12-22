import time
import math
import random
from pysat.solvers import Cadical195

# ==============================================================================
# PART 1: Verify Exponential-Shell + Alternating-Bit-Flip Continuous Bijection
#         p : R -> [0, inf) on 500,000 random APs across all scales!
# ==============================================================================
def h_bitflip(u, depth=30):
    """Alternating-bit-flip involution h(u) = u XOR (1/3) on [0, 1)."""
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

def p_continuous(x, R=6.0):
    """
    Lebesgue-measure-preserving bijection p : R -> [0, inf) (a.e.):
    Shells in arrival order:
      I_0 = [-1, 1)            -> [0, 2)
      P_n = [R^(n-1), R^n)     (len (R-1)*R^(n-1))
      N_n = [-R^n, -R^(n-1))   (len (R-1)*R^(n-1))
    Order: I_0, P_1, N_1, P_2, N_2, ...
    Inside each shell [a, b) of length L -> [offset, offset + L) via affine-scaled h_bitflip.
    """
    if -1.0 <= x < 1.0:
        return 2.0 * h_bitflip((x + 1.0) / 2.0)
    ax = abs(x)
    # Find n >= 1 such that R^(n-1) <= ax < R^n
    # Note for negative x in [-R^n, -R^(n-1)): handle boundary carefully
    if x >= 1.0:
        n = int(math.floor(math.log(x, R))) + 1
        while x < R ** (n - 1):
            n -= 1
        while x >= R ** n:
            n += 1
        lo = R ** (n - 1)
        length = (R - 1.0) * lo
        # offset before P_n: len(I_0) + sum_{j=1}^{n-1} 2*(R-1)*R^(j-1) = 2 + 2*(R^(n-1) - 1) = 2 * R^(n-1)
        offset = 2.0 * lo
        u = (x - lo) / length
        return offset + length * h_bitflip(u)
    else:
        # x < -1.0; find n >= 1 with -R^n <= x < -R^(n-1)
        n = int(math.floor(math.log(-x, R))) + 1
        if n < 1:
            n = 1
        while x >= -(R ** (n - 1)):
            n -= 1
        while x < -(R ** n):
            n += 1
        lo = -(R ** n)
        length = (R - 1.0) * (R ** (n - 1))
        # offset before N_n: 2*R^(n-1) + (R-1)*R^(n-1) = (R+1)*R^(n-1)
        offset = (R + 1.0) * (R ** (n - 1))
        u = (x - lo) / length
        return offset + length * h_bitflip(u)

print("=== PART 1: Stress-testing continuous measure-preserving p : R -> [0, inf) ===")
rng = random.Random(12345)
for R in [4.0, 5.0, 6.0]:
    max_k = 0
    best_ex = None
    for trial in range(300000):
        # Sample x0 and d across wide exponential scales
        exp_x = rng.uniform(-3, 5)
        x0 = rng.choice([-1.0, 1.0]) * (R ** exp_x) * rng.random()
        exp_d = rng.uniform(-4, 5)
        d = (R ** exp_d) * rng.uniform(0.05, 1.5)
        v0 = p_continuous(x0, R)
        v1 = p_continuous(x0 + d, R)
        if v1 == v0:
            continue
        inc = v1 > v0
        k = 2
        prev = v1
        cur = x0 + 2 * d
        while k < 40:
            vc = p_continuous(cur, R)
            if (inc and vc > prev) or ((not inc) and vc < prev):
                prev = vc
                cur += d
                k += 1
            else:
                break
        if k > max_k:
            max_k = k
            best_ex = (round(x0, 5), round(d, 5), 'inc' if inc else 'dec')
    print(f"  Shell ratio R={R}: 300k random APs -> max observed monotone AP len = {max_k}, witness = {best_ex}")

# ==============================================================================
# PART 2: Push omega* + omega lag ratios lambda = 5/2, 3 & omega + omega* lam=2
# ==============================================================================
def solve_order(N, lam_num, lam_den=1, mode='omega_star_omega'):
    pts = list(range(-N, N + 1))
    M = len(pts)
    idx = {x: i for i, x in enumerate(pts)}
    side_var = [i + 1 for i in range(M)]
    lt_map = {}
    nxt = M + 1
    for i in range(M):
        for j in range(i + 1, M):
            lt_map[(i, j)] = nxt
            nxt += 1

    def lt(i, j):
        return lt_map[(i, j)] if i < j else -lt_map[(j, i)]

    solver = Cadical195()
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                solver.add_clause([-a, -b, -c])
                solver.add_clause([a, b, c])
    for i in range(M):
        for j in range(M):
            if i != j:
                solver.add_clause([side_var[i], -side_var[j], lt(i, j)])
    for i, x in enumerate(pts):
        ax = abs(x)
        for j, y in enumerate(pts):
            if i != j and abs(y) * lam_den > lam_num * ax:
                if mode == 'omega_star_omega':
                    solver.add_clause([-side_var[i], -side_var[j], lt(i, j)])
                    solver.add_clause([side_var[i], side_var[j], lt(j, i)])
                else:
                    solver.add_clause([side_var[i], side_var[j], lt(i, j)])
                    solver.add_clause([-side_var[i], -side_var[j], lt(j, i)])
    for a in range(-N, N + 1):
        for d in range(1, (2 * N) // 3 + 1):
            e = a + 3 * d
            if e > N:
                break
            ia, ib, ic, ie = idx[a], idx[a + d], idx[a + 2 * d], idx[e]
            solver.add_clause([-lt(ia, ib), -lt(ib, ic), -lt(ic, ie)])
            solver.add_clause([lt(ia, ib), lt(ib, ic), lt(ic, ie)])
    t0 = time.time()
    sat = solver.solve()
    dt = time.time() - t0
    solver.delete()
    return sat, dt

print("\n=== PART 2: omega + omega* at lam=2, and omega* + omega at lam=5/2 ===")
for N in [45, 50, 55, 60]:
    sat, dt = solve_order(N, 2, 1, mode='omega_plus_omega_star')
    print(f"  omega+omega* lam=2, N={N}: {'SAT' if sat else 'UNSAT'} ({dt:.3f}s)")
    if not sat:
        break
for N in [45, 55, 65]:
    sat, dt = solve_order(N, 5, 2, mode='omega_star_omega')
    print(f"  omega*+omega lam=5/2, N={N}: {'SAT' if sat else 'UNSAT'} ({dt:.3f}s)")
    if not sat:
        break
