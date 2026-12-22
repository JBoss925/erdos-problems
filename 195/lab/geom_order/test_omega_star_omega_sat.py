import time
from pysat.solvers import Cadical195, Glucose4

def solve_omega_star_omega_lag(N, lam_num, lam_den=1, odd_sym=False, scale2=False, free_sides=True, timeout_print=True):
    """
    Test if [-N, N] admits a 4-AP-free total order (Z, <) with an omega* + omega cut L < R:
      - side(x) = True means x in R (right/omega side), False means x in L (left/omega* side)
      - x in L, y in R => x < y
      - Two-sided lag ratio lam = lam_num / lam_den:
          If |y| * lam_den > lam_num * |x|:
            (x in R and y in R) => x < y
            (x in L and y in L) => y < x
    """
    pts = list(range(-N, N + 1))
    M = len(pts)
    idx = {x: i for i, x in enumerate(pts)}

    # Variable allocation:
    # side[i] : 1..M
    # lt(i, j) for i < j : M+1 .. M + M*(M-1)//2
    side_var = [i + 1 for i in range(M)]
    lt_map = {}
    nxt = M + 1
    for i in range(M):
        for j in range(i + 1, M):
            lt_map[(i, j)] = nxt
            nxt += 1

    def lt(i, j):
        if i < j:
            return lt_map[(i, j)]
        else:
            return -lt_map[(j, i)]

    solver = Cadical195()

    # 1. Transitivity (3-cycles forbidden)
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                # ~(i<j & j<k & k<i) and ~(j<i & k<j & i<k)
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                solver.add_clause([-a, -b, -c])
                solver.add_clause([a, b, c])

    # 2. Cut L < R: (~side[i] & side[j]) => lt(i, j)
    for i in range(M):
        for j in range(M):
            if i == j:
                continue
            # ~(~side[i] & side[j]) v lt(i, j)  ===  side[i] v ~side[j] v lt(i, j)
            solver.add_clause([side_var[i], -side_var[j], lt(i, j)])

    # 3. Two-sided lag ratio:
    # If |y| * lam_den > lam_num * |x|:
    #   (side[x] & side[y]) => lt(x, y)
    #   (~side[x] & ~side[y]) => lt(y, x)
    if lam_num is not None:
        for i, x in enumerate(pts):
            ax = abs(x)
            for j, y in enumerate(pts):
                if i == j:
                    continue
                if abs(y) * lam_den > lam_num * ax:
                    solver.add_clause([-side_var[i], -side_var[j], lt(i, j)])
                    solver.add_clause([side_var[i], side_var[j], lt(j, i)])

    # 4. 4-AP-freeness on [-N, N]
    for a in range(-N, N + 1):
        for d in range(1, (2 * N) // 3 + 1):
            b = a + d
            c = a + 2 * d
            e = a + 3 * d
            if e > N:
                break
            ia, ib, ic, ie = idx[a], idx[b], idx[c], idx[e]
            # forbid ia < ib < ic < ie and ie < ic < ib < ia
            solver.add_clause([-lt(ia, ib), -lt(ib, ic), -lt(ic, ie)])
            solver.add_clause([lt(ia, ib), lt(ib, ic), lt(ic, ie)])

    # 5. Optional symmetries
    if odd_sym:
        # x < y <=> -y < -x, and side(-x) = ~side(x) for x != 0
        for i, x in enumerate(pts):
            if x > 0:
                ni = idx[-x]
                solver.add_clause([side_var[i], side_var[ni]])
                solver.add_clause([-side_var[i], -side_var[ni]])
        for i in range(M):
            for j in range(i + 1, M):
                ni, nj = idx[-pts[i]], idx[-pts[j]]
                # lt(i, j) <=> lt(nj, ni)
                v1, v2 = lt(i, j), lt(nj, ni)
                solver.add_clause([-v1, v2])
                solver.add_clause([v1, -v2])

    if scale2:
        # x < y <=> 2x < 2y whenever 2x, 2y in [-N, N], and side(x) = side(2x)
        for i, x in enumerate(pts):
            if x != 0 and -N <= 2 * x <= N:
                i2 = idx[2 * x]
                solver.add_clause([-side_var[i], side_var[i2]])
                solver.add_clause([side_var[i], -side_var[i2]])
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
    order = None
    L_part, R_part = None, None
    if sat:
        model = set(solver.get_model())
        # sort pts by lt
        # compute out-degree = number of elements greater than i -> position = number of elements less than i
        pos = []
        for i in range(M):
            cnt = 0
            for j in range(M):
                if i != j and (lt(j, i) in model):
                    cnt += 1
            pos.append((cnt, pts[i], side_var[i] in model))
        pos.sort()
        L_part = [x for _, x, s in pos if not s]
        R_part = [x for _, x, s in pos if s]
    solver.delete()
    return sat, dt, L_part, R_part

print("=== Experiment A1: Two-sided lag ratio lambda for omega* + omega ===")
for lam_num, lam_den in [(1, 1), (3, 2), (2, 1), (5, 2), (3, 1), (4, 1)]:
    print(f"\n--- lag ratio lambda = {lam_num}/{lam_den} ---")
    for N in [8, 12, 16, 20, 26, 32, 40]:
        sat, dt, L, R = solve_omega_star_omega_lag(N, lam_num, lam_den)
        print(f"  N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s)" + (f" |L|={len(L)}, |R|={len(R)}" if sat else ""))
        if not sat:
            break

print("\n=== Experiment A2: Odd-symmetric + 2-scale-invariant omega* + omega ===")
for N in [10, 16, 24, 32, 40]:
    sat, dt, L, R = solve_omega_star_omega_lag(N, None, 1, odd_sym=True, scale2=True)
    print(f"  odd_sym + scale2, N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s)")
    if sat and N <= 16:
        print(f"    L={L}")
        print(f"    R={R}")
    if not sat:
        break
