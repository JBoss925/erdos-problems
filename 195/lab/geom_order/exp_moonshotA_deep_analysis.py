import time
from pysat.solvers import Cadical195

def solve_wsw(N, lam_num, lam_den=1, return_model=False, with_proof=False):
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

    solver = Cadical195(with_proof=with_proof)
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
                solver.add_clause([-side_var[i], -side_var[j], lt(i, j)])
                solver.add_clause([side_var[i], side_var[j], lt(j, i)])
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
    res = None
    proof_len = None
    if sat and return_model:
        model = set(solver.get_model())
        pos = [(sum(1 for j in range(M) if i != j and (lt(j, i) in model)), pts[i], side_var[i] in model) for i in range(M)]
        pos.sort()
        L = [x for _, x, s in pos if not s]
        R = [x for _, x, s in pos if s]
        res = (L, R)
    elif (not sat) and with_proof:
        proof = solver.get_proof()
        proof_len = len(proof) if proof else 0
    solver.delete()
    return sat, dt, res, proof_len

print("=== 1. Exact critical radius N_crit for omega* + omega at lam = 1, 3/2, 2 ===")
for lam_num, lam_den, Ns in [
    (1, 1, [4, 5, 6, 7, 8]),
    (3, 2, [8, 9, 10, 11, 12]),
]:
    for N in Ns:
        sat, dt, _, plen = solve_wsw(N, lam_num, lam_den, with_proof=True)
        print(f"  lam={lam_num}/{lam_den}, N={N:2d}: {'SAT' if sat else 'UNSAT':5s} ({dt:.4f}s)" + (f" DRAT_lines={plen}" if not sat else ""))
        if not sat:
            break

# Also get DRAT proof size for lam=2, N=51!
sat, dt, _, plen = solve_wsw(51, 2, 1, with_proof=True)
print(f"  lam=2/1, N=51: {'SAT' if sat else 'UNSAT':5s} ({dt:.3f}s) DRAT_lines={plen}")

print("\n=== 2. Structural anatomy of surviving omega* + omega model at lam=5/2, N=50 ===")
sat, dt, res, _ = solve_wsw(50, 5, 2, return_model=True)
if sat:
    L, R = res
    print(f"  lam=5/2, N=50 SAT ({dt:.3f}s): |L|={len(L)}, |R|={len(R)}")
    for q in [2, 3, 4]:
        cntL = [sum(1 for x in L if x % q == r) for r in range(q)]
        cntR = [sum(1 for x in R if x % q == r) for r in range(q)]
        print(f"    mod {q}: L={cntL}, R={cntR}")
    posL = sum(1 for x in L if x > 0)
    negL = sum(1 for x in L if x < 0)
    posR = sum(1 for x in R if x > 0)
    negR = sum(1 for x in R if x < 0)
    print(f"    signs: L(+/-)={posL}/{negL}, R(+/-)={posR}/{negR}")
    print(f"    L[-15:] (near cut) = {L[-15:]}")
    print(f"    R[:15]  (near cut) = {R[:15]}")
    # Check 1-sided omega lam=2 exact N_crit for comparison
print("\n=== 3. Exact critical radius N_crit for 1-sided omega at lam = 2 (Roma-Shem Thm C baseline) ===")
for N in range(7, 15):
    # Force all side_var = True (pure omega)
    pts = list(range(-N, N + 1))
    M = len(pts)
    idx = {x: i for i, x in enumerate(pts)}
    lt_map = {}
    nxt = 1
    for i in range(M):
        for j in range(i + 1, M):
            lt_map[(i, j)] = nxt
            nxt += 1
    def lt(i, j): return lt_map[(i, j)] if i < j else -lt_map[(j, i)]
    s = Cadical195(with_proof=True)
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                s.add_clause([-a, -b, -c]); s.add_clause([a, b, c])
    for i, x in enumerate(pts):
        for j, y in enumerate(pts):
            if i != j and abs(y) > 2 * abs(x):
                s.add_clause([lt(i, j)])
    for a in range(-N, N + 1):
        for d in range(1, (2 * N) // 3 + 1):
            if a + 3 * d > N: break
            ia, ib, ic, ie = idx[a], idx[a + d], idx[a + 2 * d], idx[a + 3 * d]
            s.add_clause([-lt(ia, ib), -lt(ib, ic), -lt(ic, ie)])
            s.add_clause([lt(ia, ib), lt(ib, ic), lt(ic, ie)])
    sat = s.solve()
    plen = len(s.get_proof()) if not sat else None
    s.delete()
    print(f"  1-sided omega lam=2, N={N:2d}: {'SAT' if sat else 'UNSAT':5s}" + (f" DRAT_lines={plen}" if not sat else ""))
    if not sat:
        break
