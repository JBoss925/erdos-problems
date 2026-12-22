import time
from pysat.solvers import Cadical195

def solve_omega_star_omega_exact(N, lam_num=None, lam_den=1, odd_sym=False, scale2=False, scale2_dir=None, mode='omega_star_omega', require_both_nonempty=False):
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

    # Transitivity
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                solver.add_clause([-a, -b, -c])
                solver.add_clause([a, b, c])

    # Cut L < R
    for i in range(M):
        for j in range(M):
            if i != j:
                solver.add_clause([side_var[i], -side_var[j], lt(i, j)])

    if lam_num is not None:
        for i, x in enumerate(pts):
            ax = abs(x)
            for j, y in enumerate(pts):
                if i == j:
                    continue
                if abs(y) * lam_den > lam_num * ax:
                    if mode == 'omega_star_omega':
                        solver.add_clause([-side_var[i], -side_var[j], lt(i, j)])
                        solver.add_clause([side_var[i], side_var[j], lt(j, i)])
                    elif mode == 'omega_plus_omega_star':
                        solver.add_clause([side_var[i], side_var[j], lt(i, j)])
                        solver.add_clause([-side_var[i], -side_var[j], lt(j, i)])

    # 4-AP-free
    for a in range(-N, N + 1):
        for d in range(1, (2 * N) // 3 + 1):
            e = a + 3 * d
            if e > N:
                break
            ia, ib, ic, ie = idx[a], idx[a + d], idx[a + 2 * d], idx[e]
            solver.add_clause([-lt(ia, ib), -lt(ib, ic), -lt(ic, ie)])
            solver.add_clause([lt(ia, ib), lt(ib, ic), lt(ic, ie)])

    if odd_sym:
        for i, x in enumerate(pts):
            if x > 0:
                ni = idx[-x]
                solver.add_clause([side_var[i], side_var[ni]])
                solver.add_clause([-side_var[i], -side_var[ni]])
        for i in range(M):
            for j in range(i + 1, M):
                ni, nj = idx[-pts[i]], idx[-pts[j]]
                v1, v2 = lt(i, j), lt(nj, ni)
                solver.add_clause([-v1, v2])
                solver.add_clause([v1, -v2])

    if scale2:
        for i, x in enumerate(pts):
            if x != 0 and -N <= 2 * x <= N:
                i2 = idx[2 * x]
                solver.add_clause([-side_var[i], side_var[i2]])
                solver.add_clause([side_var[i], -side_var[i2]])
                if scale2_dir == 'omega_star_omega':
                    solver.add_clause([-side_var[i], lt(i, i2)])
                    solver.add_clause([side_var[i], lt(i2, i)])
                elif scale2_dir == 'omega_plus_omega_star':
                    solver.add_clause([side_var[i], lt(i, i2)])
                    solver.add_clause([-side_var[i], lt(i2, i)])
        for i, x in enumerate(pts):
            if -N <= 2 * x <= N:
                i2 = idx[2 * x]
                for j in range(i + 1, M):
                    y = pts[j]
                    if -N <= 2 * y <= N:
                        j2 = idx[2 * y]
                        v1, v2 = lt(i, j), lt(i2, j2)
                        solver.add_clause([-v1, v2])
                        solver.add_clause([v1, -v2])

    t0 = time.time()
    sat = solver.solve()
    dt = time.time() - t0
    solver.delete()
    return sat, dt

def solve_twin_ray_leads(N, lam_num=None, lam_den=1):
    """
    Test Marquez's Twin-Ray Specialization (A = B):
    Find a total order < on {0, 1, ..., N} such that:
      1. Clean(A): no monotone 4-AP in {0, ..., N}
      2. Leads(A, A): for all x, y in {0, ..., N} with h = x + y + 1:
         - (1+3): if x+2h <= N: (x < x+h < x+2h) => x < y   (and for x=y: ~(x < x+h < x+2h))
         - (2+2): if max(x+h, y+h) <= N: (x < x+h & y+h < y) => x < y
         - (3+1): if y+2h <= N: (y+2h < y+h < y) => x < y   (and for x=y: ~(y+2h < y+h < y))
      (Plus optional lag ratio y > lam * x => x < y)
    """
    M = N + 1
    lt_map = {}
    nxt = 1
    for i in range(M):
        for j in range(i + 1, M):
            lt_map[(i, j)] = nxt
            nxt += 1

    def lt(i, j):
        return lt_map[(i, j)] if i < j else -lt_map[(j, i)]

    solver = Cadical195()

    # Transitivity
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                solver.add_clause([-a, -b, -c])
                solver.add_clause([a, b, c])

    # Clean(A): 4-AP-free on {0..N}
    for a in range(M):
        for d in range(1, (N - a) // 3 + 1):
            solver.add_clause([-lt(a, a+d), -lt(a+d, a+2*d), -lt(a+2*d, a+3*d)])
            solver.add_clause([lt(a, a+d), lt(a+d, a+2*d), lt(a+2*d, a+3*d)])

    # Leads(A, A)
    for x in range(M):
        for y in range(M):
            h = x + y + 1
            if x == y:
                # x < y is FALSE
                if x + 2 * h <= N:
                    solver.add_clause([-lt(x, x+h), -lt(x+h, x+2*h)])
                    solver.add_clause([lt(x, x+h), lt(x+h, x+2*h)])
            else:
                if x + 2 * h <= N:
                    solver.add_clause([-lt(x, x+h), -lt(x+h, x+2*h), lt(x, y)])
                if x + h <= N and y + h <= N:
                    solver.add_clause([-lt(x, x+h), -lt(y+h, y), lt(x, y)])
                if y + 2 * h <= N:
                    solver.add_clause([-lt(y+2*h, y+h), -lt(y+h, y), lt(x, y)])

    if lam_num is not None:
        for x in range(M):
            for y in range(M):
                if y * lam_den > lam_num * x:
                    solver.add_clause([lt(x, y)])

    t0 = time.time()
    sat = solver.solve()
    dt = time.time() - t0
    order = None
    if sat:
        model = set(solver.get_model())
        pos = [(sum(1 for j in range(M) if i != j and (lt(j, i) in model)), i) for i in range(M)]
        pos.sort()
        order = [x for _, x in pos]
    solver.delete()
    return sat, dt, order

print("=== 1. Exact threshold for odd_sym + scale2 (omega* + omega) ===")
for N in range(2, 11):
    sat, dt = solve_omega_star_omega_exact(N, None, 1, odd_sym=True, scale2=True, scale2_dir='omega_star_omega')
    print(f"  N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.4f}s)")
    if not sat:
        break

print("\n=== 2. Exact UNSAT threshold for omega* + omega with lag ratio lambda = 2 ===")
for N in [51, 52, 53, 54, 55, 56, 57, 58]:
    sat, dt = solve_omega_star_omega_exact(N, 2, 1, mode='omega_star_omega')
    print(f"  lam=2, N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s)")
    if not sat:
        break

print("\n=== 3. Marquez Twin-Ray Leads(A, A) on [0..N] ===")
for N in [10, 20, 30, 40, 50, 60, 70]:
    sat, dt, order = solve_twin_ray_leads(N)
    print(f"  Leads(A,A) free, N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s)")
    if sat and N == 20:
        print("    A(N=20) =", order)
    if not sat:
        break

print("\n=== 4. Marquez Twin-Ray Leads(A, A) with lag ratio lambda = 2, 3, 4, 5 ===")
for lam in [2, 3, 4, 5]:
    for N in [10, 15, 20, 30, 40, 50, 60]:
        sat, dt, _ = solve_twin_ray_leads(N, lam, 1)
        print(f"  Leads(A,A) lam={lam}, N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s)")
        if not sat:
            break
