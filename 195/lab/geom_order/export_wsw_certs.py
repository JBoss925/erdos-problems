from pysat.solvers import Cadical195
from pysat.formula import CNF

def export_wsw_cert(N, lam_num, lam_den, prefix):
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
    def lt(i, j): return lt_map[(i, j)] if i < j else -lt_map[(j, i)]

    cnf = CNF()
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                cnf.append([-a, -b, -c]); cnf.append([a, b, c])
    for i in range(M):
        for j in range(M):
            if i != j:
                cnf.append([side_var[i], -side_var[j], lt(i, j)])
    for i, x in enumerate(pts):
        ax = abs(x)
        for j, y in enumerate(pts):
            if i != j and abs(y) * lam_den > lam_num * ax:
                cnf.append([-side_var[i], -side_var[j], lt(i, j)])
                cnf.append([side_var[i], side_var[j], lt(j, i)])
    for a in range(-N, N + 1):
        for d in range(1, (2 * N) // 3 + 1):
            e = a + 3 * d
            if e > N: break
            ia, ib, ic, ie = idx[a], idx[a + d], idx[a + 2 * d], idx[e]
            cnf.append([-lt(ia, ib), -lt(ib, ic), -lt(ic, ie)])
            cnf.append([lt(ia, ib), lt(ib, ic), lt(ic, ie)])

    solver = Cadical195(bootstrap_with=cnf.clauses, with_proof=True)
    sat = solver.solve()
    assert not sat, f"Expected UNSAT for {prefix}"
    proof = solver.get_proof()
    solver.delete()

    cnf.to_file(f"195/lab/geom_order/{prefix}.cnf")
    with open(f"195/lab/geom_order/{prefix}.drat", "w") as f:
        for line in proof:
            f.write(line + "\n")
    print(f"Exported {prefix}: {len(cnf.clauses)} clauses, {len(proof)} DRAT lines")

export_wsw_cert(8, 1, 1, "cert_wsw_lam1_N8")
export_wsw_cert(12, 3, 2, "cert_wsw_lam3_2_N12")
export_wsw_cert(51, 2, 1, "cert_wsw_lam2_N51")
