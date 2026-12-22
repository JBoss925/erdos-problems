import time
from pysat.solvers import Cadical195

def solve_wsw_fast(N, lam_num, lam_den=1):
    pts = list(range(-N, N + 1))
    M = len(pts)
    idx = {x: i for i, x in enumerate(pts)}
    # Fast 2D array for lt(i, j)
    side = [i + 1 for i in range(M)]
    lt = [[0] * M for _ in range(M)]
    nxt = M + 1
    for i in range(M):
        row = lt[i]
        for j in range(i + 1, M):
            row[j] = nxt
            lt[j][i] = -nxt
            nxt += 1

    clauses = []
    # Transitivity
    for i in range(M):
        lt_i = lt[i]
        for j in range(i + 1, M):
            a = lt_i[j]
            lt_j = lt[j]
            for k in range(j + 1, M):
                b = lt_j[k]
                c = -lt_i[k]  # lt(k, i)
                clauses.append((-a, -b, -c))
                clauses.append((a, b, c))

    # Cut L < R
    for i in range(M):
        si = side[i]
        lt_i = lt[i]
        for j in range(M):
            if i != j:
                clauses.append((si, -side[j], lt_i[j]))

    # Two-sided lag ratio
    for i, x in enumerate(pts):
        ax = abs(x) * lam_num
        si = side[i]
        lt_i = lt[i]
        for j, y in enumerate(pts):
            if i != j and abs(y) * lam_den > ax:
                sj = side[j]
                clauses.append((-si, -sj, lt_i[j]))
                clauses.append((si, sj, -lt_i[j]))

    # 4-AP-free
    for a in range(-N, N + 1):
        ia = idx[a]
        for d in range(1, (2 * N) // 3 + 1):
            e = a + 3 * d
            if e > N:
                break
            ib, ic, ie = idx[a + d], idx[a + 2 * d], idx[e]
            v1, v2, v3 = lt[ia][ib], lt[ib][ic], lt[ic][ie]
            clauses.append((-v1, -v2, -v3))
            clauses.append((v1, v2, v3))

    t0 = time.time()
    solver = Cadical195(bootstrap_with=clauses)
    sat = solver.solve()
    dt = time.time() - t0
    L_cnt = R_cnt = None
    if sat:
        model = set(solver.get_model())
        R_cnt = sum(1 for v in side if v in model)
        L_cnt = M - R_cnt
    solver.delete()
    return sat, dt, L_cnt, R_cnt

print("=== Wave 3: Pushing omega* + omega at lam = 5/2 (Testing 4th-Annulus A_3 Extinction!) ===")
for N in [85, 92, 100]:
    sat, dt, lc, rc = solve_wsw_fast(N, 5, 2)
    print(f"  omega*+omega lam=5/2, N={N:3d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.2f}s)" + (f" |L|={lc}, |R|={rc}" if sat else ""))
    if not sat:
        break
