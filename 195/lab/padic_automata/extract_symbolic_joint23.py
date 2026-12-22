"""
Extract the EXACT symbolic pattern of the Universal No Joint (2,3)-Scale Theorem on Z!
Tests M = 28, 35, 42, 46 with ONLY 3|y edges (2,-2) < 3*z, prints the minimal edge core
AND tests if a SINGLE value or tiny parametric set of multiples of 3 kills Joint (2,3) for ALL M!
Also verifies the 10-element [-1, 0, 1, 3, 4, 5, 7, 10, 11, 15] proof of Roma-Shem Thm C (C=2 on Z)!
"""
import time
from fractions import Fraction
from pysat.solvers import Solver
from probe_a_b_deep import analyze_scale_assumptions
from crack_theorems import solve_scale_with_edges
from attack_b_bounded_ratio import solve_bounded_ratio


def analyze_3div_cores():
    print("=== 1. Exact Minimal 3|y Edge Cores for Joint(2,3) at M = 28, 35, 42, 46 ===", flush=True)
    for M, N in [(28, 53), (35, 60), (42, 72), (46, 80)]:
        elts = list(range(-N, N + 1))
        # Build solver with ONLY (2, -2) < 3*z (|3z| > M) as assumptions!
        n = len(elts)
        idx = {x: i for i, x in enumerate(elts)}
        var_id = {}
        vid = 1
        for i in range(n):
            for j in range(i + 1, n):
                var_id[(i, j)] = vid
                vid += 1
        def lt(i, j): return var_id[(i, j)] if i < j else -var_id[(j, i)]
        clauses = []
        for i in range(n):
            for j in range(i + 1, n):
                vij = var_id[(i, j)]
                for k in range(j + 1, n):
                    vjk, vik = var_id[(j, k)], var_id[(i, k)]
                    clauses.append([-vij, -vjk, vik])
                    clauses.append([vij, vjk, -vik])
        i0 = idx[0]
        for x in elts:
            if x != 0:
                clauses.append([lt(i0, idx[x])])
                for m in (2, 3):
                    if (m * x) in idx:
                        clauses.append([lt(idx[x], idx[m * x])])
        for m in (2, 3):
            for i in range(n):
                mxi = m * elts[i]
                if mxi not in idx: continue
                imxi = idx[mxi]
                for j in range(i + 1, n):
                    mxj = m * elts[j]
                    if mxj not in idx: continue
                    l1, l2 = lt(i, j), lt(imxi, idx[mxj])
                    clauses.append([-l1, l2])
                    clauses.append([l1, -l2])
        es = set(elts)
        for i in range(n):
            a = elts[i]
            for j in range(i + 1, n):
                b = elts[j]
                d = b - a
                c, e = b + d, b + 2 * d
                if c in es and e in es:
                    lab, lbc, lce = lt(i, j), lt(j, idx[c]), lt(idx[c], idx[e])
                    clauses.append([-lab, -lbc, -lce])
                    clauses.append([lab, lbc, lce])

        assumps = []
        lit_map = {}
        for a in (2, -2):
            for y in elts:
                if abs(y) > M and y % 3 == 0:
                    lit = lt(idx[a], idx[y])
                    assumps.append(lit)
                    lit_map[lit] = (a, y)

        t0 = time.time()
        with Solver(name='cadical195', bootstrap_with=clauses) as s:
            sat = s.solve(assumptions=assumps)
            if sat:
                print(f"  M={M}, N={N}: SAT!", flush=True)
                continue
            core = list(s.get_core())
            for lit in list(core):
                trial = [l for l in core if l != lit]
                if not s.solve(assumptions=trial):
                    core = trial
            pairs = sorted([lit_map[l] for l in core])
            print(f"  M={M}, N={N} ({time.time()-t0:.2f}s): ONLY {len(pairs)} edges -> {pairs}", flush=True)
            # Also check if WITHOUT ANY assumptions at all, is it SAT?
            sat0 = s.solve()
            print(f"    (Check: without M-edges at N={N}: {'SAT' if sat0 else 'UNSAT!!'})", flush=True)


def check_10elt_br_c2():
    print("\n=== 2. Verify 10-Element Proof of Roma-Shem Thm C (C=2 on Z) ===", flush=True)
    S10 = [-1, 0, 1, 3, 4, 5, 7, 10, 11, 15]
    sat, _, st = solve_bounded_ratio(S10, Fraction(2, 1))
    print(f"  S10 = {S10} at C=2: {'SAT' if sat else 'UNSAT (VERIFIED!)'} (4APs={st['aps']})", flush=True)
    # Check if we can even drop 1 element or get DRAT!
    for x in S10:
        tr = [y for y in S10 if y != x]
        s2, _, _ = solve_bounded_ratio(tr, Fraction(2, 1))
        if not s2:
            print(f"    Can even drop {x}!", flush=True)


if __name__ == '__main__':
    check_10elt_br_c2()
    analyze_3div_cores()
