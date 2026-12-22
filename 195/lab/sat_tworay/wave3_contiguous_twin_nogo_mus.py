"""
Test & Extract Exact Minimal UNSAT Core for the Contiguous 3-Band Twin-Ray Obstruction:
  B_0 = [0..a] < B_1 = [a+1..b] < B_2 = [b+1..N] under Clean(A) /\ Leads(A, A)!
Does B_0 = [0..2] < [3..b] < [b+1..N] die for EVERY b >= 4 (no matter how huge b/a is!)?
"""

import time
from pysat.solvers import Solver
from wave3_interleaved_shells import solve_partial_order_twin


def test_b_sweep(a=2):
    print(f"=== Testing Contiguous 3-Band Twin Ray: [0..{a}] < [{a+1}..b] < [b+1..N] ===")
    for b in [5, 6, 7, 8, 9, 10, 12, 15, 20, 30]:
        # What is minimal N >= b+1 where UNSAT hits?
        hit_N = None
        for N in [2 * b + 1, 3 * b, 3 * b + 2, 3 * b + 5, 4 * b]:
            forced = []
            for u in range(0, a + 1):
                for v in range(a + 1, N + 1):
                    forced.append((u, v))
            for u in range(a + 1, b + 1):
                for v in range(b + 1, N + 1):
                    forced.append((u, v))
            sat, nv, nc, dt = solve_partial_order_twin(N, forced)
            if not sat:
                hit_N = N
                break
        print(f"  a={a}, b={b:2d} (ratio={(b+1)/(a+1):.2f}): {'UNSAT at N<=' + str(hit_N) if hit_N else 'SAT through 4b'}", flush=True)


def extract_mus_3band(a=2, b=7, N=25):
    """Find minimal subset S of [0..N] that makes [0..a] < [a+1..b] < [b+1..N] UNSAT under Clean /\ Leads!"""
    print(f"\n=== Extracting Minimal Core for a={a}, b={b}, N={N} ===")
    def check_S(S):
        S = sorted(S)
        S_set = set(S)
        def band(x):
            return 0 if x <= a else (1 if x <= b else 2)
        var = {}
        nxt = 1
        for i_idx, i in enumerate(S):
            for j in S[i_idx + 1:]:
                if band(i) == band(j):
                    var[(i, j)] = nxt
                    nxt += 1
        def lt(i, j):
            if i == j:
                return False
            bi, bj = band(i), band(j)
            if bi < bj:
                return True
            if bi > bj:
                return False
            return var[(i, j)] if i < j else -var[(j, i)]
        neg = lambda x: (not x) if isinstance(x, bool) else -x
        clauses = []
        def add_cl(lits):
            cl = []
            for x in lits:
                if x is True:
                    return
                if x is False:
                    continue
                cl.append(x)
            clauses.append(cl)
        for i_idx, i in enumerate(S):
            for j_idx in range(i_idx + 1, len(S)):
                j = S[j_idx]
                lij = lt(i, j)
                for k_idx in range(j_idx + 1, len(S)):
                    k = S[k_idx]
                    ljk, lik = lt(j, k), lt(i, k)
                    if not (isinstance(lij, bool) and isinstance(ljk, bool) and isinstance(lik, bool)):
                        add_cl([neg(lij), neg(ljk), lik])
                        add_cl([lij, ljk, neg(lik)])
        for x in S:
            for y in S:
                if y > x:
                    d = y - x
                    if x + 2 * d in S_set and x + 3 * d in S_set:
                        l1, l2, l3 = lt(x, x + d), lt(x + d, x + 2 * d), lt(x + 2 * d, x + 3 * d)
                        add_cl([neg(l1), neg(l2), neg(l3)])
                        add_cl([l1, l2, l3])
        for x in S:
            for y in S:
                h = x + y + 1
                if x + h in S_set and x + 2 * h in S_set:
                    l1, l2 = lt(x, x + h), lt(x + h, x + 2 * h)
                    add_cl([neg(l1), neg(l2)] if x == y else [neg(l1), neg(l2), lt(x, y)])
                if x + h in S_set and y + h in S_set and x != y:
                    add_cl([neg(lt(y + h, y)), neg(lt(x, x + h)), lt(x, y)])
                if y + h in S_set and y + 2 * h in S_set:
                    l1, l2 = lt(y + 2 * h, y + h), lt(y + h, y)
                    add_cl([neg(l1), neg(l2)] if x == y else [neg(l1), neg(l2), lt(x, y)])
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            return s.solve()

    assert not check_S(list(range(N + 1)))
    S = list(range(N + 1))
    # Delete largest first
    for v in reversed(list(S)):
        cand = [x for x in S if x != v]
        if not check_S(cand):
            S = cand
    print(f"  Minimal vertex subset S (size {len(S)}): {S}")
    print(f"  By band: B0={[x for x in S if x<=a]}, B1={[x for x in S if a<x<=b]}, B2={[x for x in S if x>b]}")

    # Also extract minimal clauses on S!
    S_set = set(S)
    def band(x):
        return 0 if x <= a else (1 if x <= b else 2)
    var = {}
    nxt = 1
    for i_idx, i in enumerate(S):
        for j in S[i_idx + 1:]:
            if band(i) == band(j):
                var[(i, j)] = nxt
                nxt += 1
    def lt(i, j):
        if i == j:
            return False
        bi, bj = band(i), band(j)
        if bi < bj:
            return True
        if bi > bj:
            return False
        return var[(i, j)] if i < j else -var[(j, i)]
    neg = lambda x: (not x) if isinstance(x, bool) else -x
    base = []
    def eval_cl(lits):
        cl = []
        for x in lits:
            if x is True:
                return None
            if x is False:
                continue
            cl.append(x)
        return cl
    for i_idx, i in enumerate(S):
        for j_idx in range(i_idx + 1, len(S)):
            j = S[j_idx]
            lij = lt(i, j)
            for k_idx in range(j_idx + 1, len(S)):
                k = S[k_idx]
                ljk, lik = lt(j, k), lt(i, k)
                for raw in ([neg(lij), neg(ljk), lik], [lij, ljk, neg(lik)]):
                    cl = eval_cl(raw)
                    if cl is not None:
                        base.append(cl)
    named = []
    for x in S:
        for y in S:
            if y > x:
                d = y - x
                if x + 2 * d in S_set and x + 3 * d in S_set:
                    l1, l2, l3 = lt(x, x + d), lt(x + d, x + 2 * d), lt(x + 2 * d, x + 3 * d)
                    for nm, raw in [
                        (f"Clean_inc({x},{x+d},{x+2*d},{x+3*d})", [neg(l1), neg(l2), neg(l3)]),
                        (f"Clean_dec({x+3*d},{x+2*d},{x+d},{x})", [l1, l2, l3]),
                    ]:
                        cl = eval_cl(raw)
                        if cl is not None:
                            named.append((nm, cl))
    for x in S:
        for y in S:
            h = x + y + 1
            if x + h in S_set and x + 2 * h in S_set:
                l1, l2 = lt(x, x + h), lt(x + h, x + 2 * h)
                raw = [neg(l1), neg(l2)] if x == y else [neg(l1), neg(l2), lt(x, y)]
                cl = eval_cl(raw)
                if cl is not None:
                    named.append((f"Ahead13(x={x},y={y},h={h})", cl))
            if x + h in S_set and y + h in S_set and x != y:
                cl = eval_cl([neg(lt(y + h, y)), neg(lt(x, x + h)), lt(x, y)])
                if cl is not None:
                    named.append((f"Ahead22(x={x},y={y},h={h})", cl))
            if y + h in S_set and y + 2 * h in S_set:
                l1, l2 = lt(y + 2 * h, y + h), lt(y + h, y)
                raw = [neg(l1), neg(l2)] if x == y else [neg(l1), neg(l2), lt(x, y)]
                cl = eval_cl(raw)
                if cl is not None:
                    named.append((f"Ahead31(x={x},y={y},h={h})", cl))
    active = list(range(len(named)))
    for idx in list(active):
        cand = [k for k in active if k != idx]
        with Solver(name="cadical195", bootstrap_with=base + [named[k][1] for k in cand]) as s:
            if not s.solve():
                active = cand
    print(f"  Minimal UNSAT Core ({len(active)} constraints):")
    for k in active:
        print(f"    - {named[k][0]}")


if __name__ == "__main__":
    test_b_sweep(a=2)
    extract_mus_3band(a=2, b=7, N=25)
    extract_mus_3band(a=2, b=12, N=40)
