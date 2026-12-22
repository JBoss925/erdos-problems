"""
Attack A Deep Probe:
  1. Does reverse-colex 2-adic order (<_2) satisfy Clean(A) /\ NoCross(A, A) on [0..200]?
  2. Does bare Clean(A) /\ NoCross(A, A) stay SAT up to N=100 (lazy transitivity)?
  3. CRITICAL OMEGA-ORDER TEST:
     Every injective A : N -> N has a global minimum x_0 (and 2nd min x_1, ...),
     and finite cover time T_A(r) = max_{x <= r} A(x).
     Test:
       (a) Clean(A) /\ NoCross(A, A) /\ (A(x_0) is minimum on [0..N]) for x_0 = 0, 1, 2, 3!
       (b) Clean(A) /\ NoCross(A, A) /\ (first k elements cover {0..r}) -> multi-scale rank bound T_A(r) <= c*r!
       (c) Compare Twin-Ray extinction radius R*_twin(c) against general Z extinction radius R*(c)!
"""

import math
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def lt2(m: int, n: int) -> bool:
    if m == n:
        return False
    diff = m ^ n
    lsb = diff & -diff
    return bool(m & lsb)


def test_order_on_nocross(N, cmp_lt, name):
    """Test whether a given strict order cmp_lt(x, y) satisfies Clean /\ Leads(A, A) on [0..N]."""
    clean_fail = None
    for a in range(N + 1):
        for d in range(1, (N - a) // 3 + 1):
            if cmp_lt(a, a + d) and cmp_lt(a + d, a + 2 * d) and cmp_lt(a + 2 * d, a + 3 * d):
                clean_fail = (a, a + d, a + 2 * d, a + 3 * d)
                break
            if cmp_lt(a + 3 * d, a + 2 * d) and cmp_lt(a + 2 * d, a + d) and cmp_lt(a + d, a):
                clean_fail = (a + 3 * d, a + 2 * d, a + d, a)
                break
        if clean_fail:
            break

    ahead_fail = None
    for x in range(N + 1):
        for y in range(N + 1):
            h = x + y + 1
            if x + 2 * h <= N and cmp_lt(x, x + h) and cmp_lt(x + h, x + 2 * h):
                if not cmp_lt(x, y):
                    ahead_fail = ("1+3", x, y, h)
                    break
            if x + h <= N and y + h <= N and cmp_lt(y + h, y) and cmp_lt(x, x + h):
                if not cmp_lt(x, y):
                    ahead_fail = ("2+2", x, y, h)
                    break
            if y + 2 * h <= N and cmp_lt(y + 2 * h, y + h) and cmp_lt(y + h, y):
                if not cmp_lt(x, y):
                    ahead_fail = ("3+1", x, y, h)
                    break
        if ahead_fail:
            break
    print(f"  Order '{name}' on [0..{N}]: Clean={'OK' if not clean_fail else clean_fail}, NoCross(A,A)={'OK' if not ahead_fail else ahead_fail}")


def solve_twin_lazy(N, fixed_min=None, g_func=None, scales=None):
    """
    Solve Clean(A) /\ NoCross(A, A) on [0..N] using lazy transitivity (CEGAR)
    plus optional fixed_min (A(fixed_min) < A(z) for all z != fixed_min)
    and optional multi-scale cut bound T_A(r) <= g_func(r).
    """
    var = {}
    nxt = 1
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            var[(i, j)] = nxt
            nxt += 1

    def lt(i, j):
        return var[(i, j)] if i < j else -var[(j, i)]

    clauses = []

    # Clean(A)
    for a in range(N + 1):
        for d in range(1, (N - a) // 3 + 1):
            l1, l2, l3 = lt(a, a + d), lt(a + d, a + 2 * d), lt(a + 2 * d, a + 3 * d)
            clauses.append([-l1, -l2, -l3])
            clauses.append([l1, l2, l3])

    # Leads(A, A) <-> NoCross(A, A)
    for x in range(N + 1):
        for y in range(N + 1):
            h = x + y + 1
            if x + 2 * h <= N:
                if x == y:
                    clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h)])
                else:
                    clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h), lt(x, y)])
            if x + h <= N and y + h <= N and x != y:
                clauses.append([-lt(y + h, y), -lt(x, x + h), lt(x, y)])
            if y + 2 * h <= N:
                if x == y:
                    clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y)])
                else:
                    clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y), lt(x, y)])

    if fixed_min is not None:
        for z in range(N + 1):
            if z != fixed_min:
                clauses.append([lt(fixed_min, z)])

    top_id = nxt - 1
    if g_func is not None:
        # Multi-scale cuts on ray A: T_A(r) = max_{x <= r} A(x) <= g_func(r)
        # Note: {0..r} has r+1 elements, so at most g(r) + 1 - (r + 1) = g(r) - r elements from {r+1..N}
        # can lie in the cut C^{(r)}.
        if scales is None:
            scales = [r for r in range(0, N) if g_func(r) < N]
        cut_var = {}
        for r in scales:
            for y in range(r + 1, N + 1):
                top_id += 1
                cut_var[(r, y)] = top_id
        for r in scales:
            for u in range(r + 1, N + 1):
                cu = cut_var[(r, u)]
                for v in range(0, r + 1):
                    clauses.append([-lt(u, v), cu])
            for u in range(r + 1, N + 1):
                cu = cut_var[(r, u)]
                for v in range(u + 1, N + 1):
                    cv = cut_var[(r, v)]
                    puv = lt(u, v)
                    clauses.append([-cv, -puv, cu])
                    clauses.append([-cu, puv, cv])
        for idx in range(len(scales) - 1):
            r1, r2 = scales[idx], scales[idx + 1]
            for y in range(r2 + 1, N + 1):
                clauses.append([-cut_var[(r1, y)], cut_var[(r2, y)]])
        for r in scales:
            bound = g_func(r) - r
            outer_lits = [cut_var[(r, y)] for y in range(r + 1, N + 1)]
            if bound < 0:
                return False, None, 0, 0.0
            if bound == 0:
                for l in outer_lits:
                    clauses.append([-l])
            elif bound < len(outer_lits):
                enc = CardEnc.atmost(lits=outer_lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
                clauses.extend(enc.clauses)
                top_id = enc.nv

    # Full transitivity for N <= 60, lazy for N > 60
    use_full = (N <= 60)
    if use_full:
        for i in range(N + 1):
            for j in range(i + 1, N + 1):
                vij = var[(i, j)]
                for k in range(j + 1, N + 1):
                    clauses.append([-vij, -var[(j, k)], var[(i, k)]])
                    clauses.append([vij, var[(j, k)], -var[(i, k)]])

    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        if use_full:
            sat = s.solve()
            model = s.get_model() if sat else None
            return sat, model, 1, time.time() - t0
        else:
            iters = 0
            while True:
                iters += 1
                sat = s.solve()
                if not sat:
                    return False, None, iters, time.time() - t0
                mset = set(s.get_model())
                added = 0
                for i in range(N + 1):
                    for j in range(i + 1, N + 1):
                        ij = var[(i, j)] in mset
                        for k in range(j + 1, N + 1):
                            jk = var[(j, k)] in mset
                            ik = var[(i, k)] in mset
                            if ij and jk and not ik:
                                s.add_clause([-var[(i, j)], -var[(j, k)], var[(i, k)]])
                                added += 1
                            elif (not ij) and (not jk) and ik:
                                s.add_clause([var[(i, j)], var[(j, k)], -var[(i, k)]])
                                added += 1
                if added == 0:
                    return True, s.get_model(), iters, time.time() - t0


if __name__ == "__main__":
    print("=== 1. Testing Known 3-AP-Free Orders on Clean(A) /\\ NoCross(A, A) ===")
    test_order_on_nocross(100, lt2, "reverse-colex <_2 (Ho's tail order)")
    test_order_on_nocross(100, lambda x, y: lt2(y, x), "dual colex >_2 (0 is FIRST!)")
    # Also test ordinary 2-adic bit-reversed / parity orders:
    test_order_on_nocross(100, lambda x, y: lt2(2 * x + 1, 2 * y + 1), "2x+1 in <_2")
    # Wait: what about 2-adic order on 2x+1 vs standard? Wait: 2x+1 and 2y+1 have same <_2 as x,y!
    # What about natural order x < y? (Obviously fails Clean at 0,1,2,3)
    # What about reverse natural order x > y? (Fails Clean)
    # What about Szekeres / 3-AP-free greedy? Let's test!

    print("\n=== 2. Fixed-Minimum Test: Clean(A) /\\ NoCross(A, A) /\\ (A(x0) is minimal on [0..N]) ===")
    for x0 in [0, 1, 2, 3]:
        print(f"  x0 = {x0}:", end=" ", flush=True)
        hit = None
        for N in [10, 15, 20, 25, 30, 35, 40, 50, 60]:
            sat, _, _, dt = solve_twin_lazy(N, fixed_min=x0)
            if not sat:
                print(f"UNSAT at N={N} ({dt:.2f}s)!", flush=True)
                hit = N
                break
        if hit is None:
            print("SAT through N=60!", flush=True)

    print("\n=== 4. Twin-Ray Rank-Growth Sweep: T_A(r) <= floor(c * r) (equiv to T_Z(r) <= ~2*c*r) ===")
    for c in [1.5, 1.75, 2.0, 2.25, 2.5, 3.0, 3.5, 4.0]:
        g = lambda r, c=c: int(math.floor(c * r)) if r >= 1 else 0
        # Wait: for r=0, g(0)=0 forces A(0)=0! Let's NOT force A(0)=0; use scales r >= 1!
        g_free0 = lambda r, c=c: int(math.floor(c * r))
        print(f"  Twin c = {c:.2f} (T_A(r) <= floor({c}*r), r>=1):", end=" ", flush=True)
        found = None
        for N in [10, 15, 20, 25, 30, 35, 40, 45, 50]:
            scales = [r for r in range(1, N) if g_free0(r) < N]
            sat, _, _, dt = solve_twin_lazy(N, g_func=g_free0, scales=scales)
            if not sat:
                # Exact binary/linear search for N*
                lo = max(2, N - 4)
                exact = N
                for n_t in range(lo, N):
                    sc_t = [r for r in range(1, n_t) if g_free0(r) < n_t]
                    s2, _, _, _ = solve_twin_lazy(n_t, g_func=g_free0, scales=sc_t)
                    if not s2:
                        exact = n_t
                        break
                print(f"UNSAT! exact N*={exact} ({dt:.2f}s)", flush=True)
                found = exact
                break
            if dt > 15.0:
                print(f"SAT at N={N} (stopping, {dt:.2f}s)", flush=True)
                break
        if found is None:
            print("(remained SAT in range)", flush=True)
