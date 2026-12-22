"""
Ultra-fast intra-shell-only SAT solver for Skip-1 Twin-Ray Shell Grammars (K = 5, 7, 9 shells, N up to 600!):
Because inter-shell order is fixed by the shell order S_0 < S_2 < S_1 < S_4 < S_3 < ...,
variables and transitivity are ONLY needed for pairs (i, j) INSIDE THE SAME SHELL!
"""

import time
from pysat.solvers import Solver


def solve_fixed_shells_fast(used_shells):
    """
    used_shells: list of (lo, hi) intervals in time order: shell 0 < shell 1 < ... < shell K-1.
    Returns (sat, nvars, nclauses, dt).
    """
    N = max(hi for _, hi in used_shells)
    block_of = [0] * (N + 1)
    for b_idx, (lo, hi) in enumerate(used_shells):
        for x in range(lo, hi + 1):
            block_of[x] = b_idx

    # Only create variables for pairs INSIDE the same shell!
    var = {}
    nxt = 1
    for lo, hi in used_shells:
        for i in range(lo, hi + 1):
            for j in range(i + 1, hi + 1):
                var[(i, j)] = nxt
                nxt += 1

    # Return literal, True (always true), or False (always false) for A(i) < A(j)
    def lt_val(i, j):
        if i == j:
            return False
        bi, bj = block_of[i], block_of[j]
        if bi < bj:
            return True
        if bi > bj:
            return False
        return var[(i, j)] if i < j else -var[(j, i)]

    clauses = []

    def add_clause_eval(lits_or_bools):
        """Given a list of literals or bools (meaning OR of all entries), simplify & add."""
        cl = []
        for x in lits_or_bools:
            if x is True:
                return  # tautology
            if x is False:
                continue
            cl.append(x)
        clauses.append(cl)  # empty list => immediate UNSAT

    def neg(x):
        if isinstance(x, bool):
            return not x
        return -x

    # Intra-shell transitivity ONLY!
    for lo, hi in used_shells:
        for i in range(lo, hi + 1):
            for j in range(i + 1, hi + 1):
                vij = var[(i, j)]
                for k in range(j + 1, hi + 1):
                    vjk = var[(j, k)]
                    vik = var[(i, k)]
                    clauses.append([-vij, -vjk, vik])
                    clauses.append([vij, vjk, -vik])

    # Clean(A)
    for a in range(N + 1):
        for d in range(1, (N - a) // 3 + 1):
            l1 = lt_val(a, a + d)
            l2 = lt_val(a + d, a + 2 * d)
            l3 = lt_val(a + 2 * d, a + 3 * d)
            add_clause_eval([neg(l1), neg(l2), neg(l3)])
            add_clause_eval([l1, l2, l3])

    # Leads(A, A) <-> NoCross(A, A)
    for x in range(N + 1):
        for y in range(N + 1):
            h = x + y + 1
            if x + 2 * h <= N:
                l1 = lt_val(x, x + h)
                l2 = lt_val(x + h, x + 2 * h)
                if x == y:
                    add_clause_eval([neg(l1), neg(l2)])
                else:
                    add_clause_eval([neg(l1), neg(l2), lt_val(x, y)])
            if x + h <= N and y + h <= N and x != y:
                add_clause_eval([neg(lt_val(y + h, y)), neg(lt_val(x, x + h)), lt_val(x, y)])
            if y + 2 * h <= N:
                l1 = lt_val(y + 2 * h, y + h)
                l2 = lt_val(y + h, y)
                if x == y:
                    add_clause_eval([neg(l1), neg(l2)])
                else:
                    add_clause_eval([neg(l1), neg(l2), lt_val(x, y)])

    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        sat = s.solve()
    return sat, nxt - 1, len(clauses), time.time() - t0


if __name__ == "__main__":
    print("=== 1. Equal-Pair Skip-1 Shell Grammar Sweep through K=7 (and K=9!) ===")
    for ratio_pair in [2.5, 2.7, 2.8, 2.9, 3.0, 3.1, 3.2, 3.3, 3.4, 3.5]:
        shells = [(0, 3)]
        L = 7
        cur = 3
        for _ in range(4):
            s_odd = (cur + 1, cur + L)
            cur += L
            s_even = (cur + 1, cur + L)
            cur += L
            shells.append(s_odd)
            shells.append(s_even)
            L = int(round(L * ratio_pair))
        res = []
        for K in [3, 5, 7]:
            order_idx = [0]
            for j in range(1, K, 2):
                order_idx.append(j + 1)
                order_idx.append(j)
            used = [shells[i] for i in order_idx]
            N = max(hi for _, hi in used)
            sat, nv, nc, dt = solve_fixed_shells_fast(used)
            res.append((f"K={K}(N={N})", "SAT" if sat else "UNSAT", f"{dt:.2f}s"))
            if not sat:
                break
        print(f"  pair_ratio={ratio_pair:.1f}: {res}", flush=True)

    print("\n=== 2. Pure Geometric Skip-1 Shell Grammar Sweep through K=5, K=7 (rho = 2.6 .. 3.8) ===")
    for rho in [2.6, 2.8, 3.0, 3.2, 3.4, 3.6, 3.8]:
        for s0_end in [1, 2, 3]:
            shells = [(0, s0_end)]
            cur = s0_end
            for _ in range(6):
                nxt = max(cur + 2, int(round((cur + 1) * rho)) - 1)
                shells.append((cur + 1, nxt))
                cur = nxt
            res = []
            for K in [3, 5]:
                order_idx = [0]
                for j in range(1, K, 2):
                    order_idx.append(j + 1)
                    order_idx.append(j)
                used = [shells[i] for i in order_idx]
                N = max(hi for _, hi in used)
                if N > 450:
                    break
                sat, nv, nc, dt = solve_fixed_shells_fast(used)
                res.append((f"K={K}(N={N})", "SAT" if sat else "UNSAT", f"{dt:.2f}s"))
                if not sat:
                    break
            print(f"  rho={rho:.1f}, S0=[0..{s0_end}]: {res}", flush=True)
