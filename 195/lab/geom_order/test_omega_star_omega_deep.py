import time
from pysat.solvers import Cadical195

def solve_order(N, lam_num=None, lam_den=1, odd_sym=False, scale2=False, scale2_dir=None, mode='omega_star_omega'):
    """
    mode = 'omega_star_omega': L < R, on R larger |x| goes right, on L larger |x| goes left
    mode = 'omega_plus_omega_star': L < R, on L larger |x| goes right, on R larger |x| goes left
    """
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

    # Lag ratio
    if lam_num is not None:
        for i, x in enumerate(pts):
            ax = abs(x)
            for j, y in enumerate(pts):
                if i == j:
                    continue
                if abs(y) * lam_den > lam_num * ax:
                    if mode == 'omega_star_omega':
                        # R: x < y; L: y < x
                        solver.add_clause([-side_var[i], -side_var[j], lt(i, j)])
                        solver.add_clause([side_var[i], side_var[j], lt(j, i)])
                    elif mode == 'omega_plus_omega_star':
                        # L: x < y; R: y < x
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
                    # R: x < 2x; L: 2x < x
                    solver.add_clause([-side_var[i], lt(i, i2)])
                    solver.add_clause([side_var[i], lt(i2, i)])
                elif scale2_dir == 'omega_plus_omega_star':
                    # L: x < 2x; R: 2x < x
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
    L_part, R_part = None, None
    if sat:
        model = set(solver.get_model())
        pos = []
        for i in range(M):
            cnt = sum(1 for j in range(M) if i != j and (lt(j, i) in model))
            pos.append((cnt, pts[i], side_var[i] in model))
        pos.sort()
        L_part = [x for _, x, s in pos if not s]
        R_part = [x for _, x, s in pos if s]
    solver.delete()
    return sat, dt, L_part, R_part

print("=== 1. Push omega* + omega with lag ratio lambda = 2 ===")
for N in [20, 30, 40, 50, 60]:
    sat, dt, L, R = solve_order(N, 2, 1, mode='omega_star_omega')
    print(f"  lam=2, N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s)" + (f" |L|={len(L)}, |R|={len(R)}" if sat else ""))
    if sat and N == 20:
        print("    L =", L)
        print("    R =", R)
    if not sat:
        break

print("\n=== 2. TRUE omega* + omega with 2-scale-invariance (R: x < 2x, L: 2x < x) ===")
for odd_sym in [False, True]:
    print(f"--- odd_sym={odd_sym} ---")
    for N in [10, 16, 20, 26, 32, 40, 50]:
        sat, dt, L, R = solve_order(N, None, 1, odd_sym=odd_sym, scale2=True, scale2_dir='omega_star_omega')
        print(f"  N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s)" + (f" |L|={len(L)}, |R|={len(R)}" if sat else ""))
        if sat and N == 16:
            print("    L =", L)
            print("    R =", R)
        if not sat:
            break

print("\n=== 3. omega + omega* with lag ratio lambda = 2 ===")
for N in [10, 16, 20, 26, 32, 40]:
    sat, dt, L, R = solve_order(N, 2, 1, mode='omega_plus_omega_star')
    print(f"  lam=2 (w+w*), N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s)" + (f" |L|={len(L)}, |R|={len(R)}" if sat else ""))
    if sat and N == 20:
        print("    L =", L)
        print("    R =", R)
    if not sat:
        break
