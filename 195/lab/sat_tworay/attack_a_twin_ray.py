"""
Attack A: Marquez Twin-Ray Moonshot (Clean A /\ NoCross A A) & Shifted Twin Rays.

Exact definitions matching 195/Erdos195/Basic.lean:
  Clean(A): no monotone 4-AP (a, a+d, a+2d, a+3d) in N (d >= 1).
  Ahead(A, B, x, y) with h = x + y + 1:
    (1+3): A(x) < A(x+h) < A(x+2h)
    (2+2): B(y+h) < B(y) /\ A(x) < A(x+h)
    (3+1): B(y+2h) < B(y+h) < B(y)
  NoCross(A, B): forall x x' y y',
    A(x) <= A(x') /\ B(y) <= B(y') /\ Ahead(A, B, x', y) /\ Ahead(B, A, y', x) -> False.

Diagonal Lemma (exact):
  NoCross(A, A) <-> forall x y, Ahead(A, A, x, y) -> A(x) < A(y).
  Proof: (<=) immediate by transitivity.
         (=>) if Ahead(A, A, x, y) and A(y) <= A(x), instantiate NoCross(A, A)
              at (x0, x0', y0, y0') = (y, x, y, x): A(y)<=A(x), A(y)<=A(x),
              Ahead(A, A, x, y), Ahead(A, A, x, y) -> False.
"""

import time
from pysat.solvers import Solver


def build_twin_ray_cnf(N, clauses_mask=(True, True, True), use_clean=True, use_full_nocross_check=False):
    """
    Build CNF for a strict total order on {0, ..., N} satisfying:
      - Clean(A) (if use_clean)
      - forall x, y in {0..N}, Ahead_masked(A, A, x, y) -> A(x) < A(y)
    Returns (clauses, var_map, tagged_clauses) where tagged_clauses maps assumption_lit -> (desc, clause).
    """
    var = {}
    nxt = 1
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            var[(i, j)] = nxt
            nxt += 1

    def lt(i, j):
        assert i != j
        return var[(i, j)] if i < j else -var[(j, i)]

    clauses = []
    # Strict total order (transitivity)
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            vij = var[(i, j)]
            for k in range(j + 1, N + 1):
                vjk = var[(j, k)]
                vik = var[(i, k)]
                clauses.append([-vij, -vjk, vik])
                clauses.append([vij, vjk, -vik])

    # Clean(A)
    if use_clean:
        for a in range(N + 1):
            for d in range(1, (N - a) // 3 + 1):
                l1 = lt(a, a + d)
                l2 = lt(a + d, a + 2 * d)
                l3 = lt(a + 2 * d, a + 3 * d)
                clauses.append([-l1, -l2, -l3])
                clauses.append([l1, l2, l3])

    c13, c22, c31 = clauses_mask
    # Ahead(A, A, x, y) -> A(x) < A(y)
    for x in range(N + 1):
        for y in range(N + 1):
            h = x + y + 1
            if c13 and x + 2 * h <= N:
                if x == y:
                    clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h)])
                else:
                    clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h), lt(x, y)])
            if c22 and x + h <= N and y + h <= N:
                if x != y:
                    clauses.append([-lt(y + h, y), -lt(x, x + h), lt(x, y)])
            if c31 and y + 2 * h <= N:
                if x == y:
                    clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y)])
                else:
                    clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y), lt(x, y)])

    return clauses, var, nxt - 1


def solve_twin_ray_sweep(max_N=40, clauses_mask=(True, True, True), use_clean=True, label="Full"):
    print(f"\n=== Twin-Ray Sweep: {label} (mask={clauses_mask}, clean={use_clean}) ===")
    first_unsat = None
    for N in range(2, max_N + 1):
        t0 = time.time()
        clauses, var, nvars = build_twin_ray_cnf(N, clauses_mask=clauses_mask, use_clean=use_clean)
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            sat = s.solve()
            dt = time.time() - t0
            if not sat:
                print(f"  N={N:3d}: UNSAT! (vars={nvars}, clauses={len(clauses)}, {dt:.3f}s)")
                first_unsat = N
                break
            else:
                if N <= 15 or N % 5 == 0 or N == max_N:
                    model = set(s.get_model())
                    # Extract rank order
                    ranks = []
                    for i in range(N + 1):
                        r = sum(1 for j in range(N + 1) if j != i and ((var[(j, i)] in model) if j < i else (-var[(i, j)] in model)))
                        ranks.append((r, i))
                    ranks.sort()
                    seq = [x for _, x in ranks]
                    print(f"  N={N:3d}: SAT   (vars={nvars}, clauses={len(clauses)}, {dt:.3f}s) sample={seq[:14]}")
    return first_unsat


def extract_minimal_unsat_core_twin(N, clauses_mask=(True, True, True), use_clean=True):
    """
    Find a minimal subset of elements S subseteq {0..N} (and minimal set of Ahead/Clean clauses)
    that is already UNSAT!
    """
    print(f"\n=== Extracting Minimal UNSAT Core at N={N} (mask={clauses_mask}, clean={use_clean}) ===")
    # First shrink the vertex set S subseteq {0..N} greedily!
    def check_subset(S):
        S_sorted = sorted(S)
        S_set = set(S_sorted)
        var = {}
        nxt = 1
        for idx_i, i in enumerate(S_sorted):
            for j in S_sorted[idx_i + 1:]:
                var[(i, j)] = nxt
                nxt += 1

        def lt(i, j):
            return var[(i, j)] if i < j else -var[(j, i)]

        clauses = []
        for idx_i, i in enumerate(S_sorted):
            for idx_j in range(idx_i + 1, len(S_sorted)):
                j = S_sorted[idx_j]
                vij = var[(i, j)]
                for idx_k in range(idx_j + 1, len(S_sorted)):
                    k = S_sorted[idx_k]
                    clauses.append([-vij, -var[(j, k)], var[(i, k)]])
                    clauses.append([vij, var[(j, k)], -var[(i, k)]])

        if use_clean:
            for a in S_sorted:
                for b in S_sorted:
                    if b <= a:
                        continue
                    d = b - a
                    if a + 2 * d in S_set and a + 3 * d in S_set:
                        l1 = lt(a, a + d)
                        l2 = lt(a + d, a + 2 * d)
                        l3 = lt(a + 2 * d, a + 3 * d)
                        clauses.append([-l1, -l2, -l3])
                        clauses.append([l1, l2, l3])

        c13, c22, c31 = clauses_mask
        for x in S_sorted:
            for y in S_sorted:
                h = x + y + 1
                if c13 and (x + h in S_set) and (x + 2 * h in S_set):
                    if x == y:
                        clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h)])
                    else:
                        clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h), lt(x, y)])
                if c22 and (x + h in S_set) and (y + h in S_set):
                    if x != y:
                        clauses.append([-lt(y + h, y), -lt(x, x + h), lt(x, y)])
                if c31 and (y + h in S_set) and (y + 2 * h in S_set):
                    if x == y:
                        clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y)])
                    else:
                        clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y), lt(x, y)])

        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            return s.solve()

    assert not check_subset(list(range(N + 1))), "Not UNSAT!"
    S = list(range(N + 1))
    # Try deleting largest elements first, then smallest
    changed = True
    while changed:
        changed = False
        for v in reversed(list(S)):
            cand = [u for u in S if u != v]
            if not check_subset(cand):
                S = cand
                changed = True
    print(f"  Minimal vertex subset S (size {len(S)}): {S}")

    # Now extract MUS over Clean + Ahead constraints on S!
    S_sorted = sorted(S)
    S_set = set(S_sorted)
    var = {}
    nxt = 1
    for idx_i, i in enumerate(S_sorted):
        for j in S_sorted[idx_i + 1:]:
            var[(i, j)] = nxt
            nxt += 1

    def lt(i, j):
        return var[(i, j)] if i < j else -var[(j, i)]

    base_clauses = []
    for idx_i, i in enumerate(S_sorted):
        for idx_j in range(idx_i + 1, len(S_sorted)):
            j = S_sorted[idx_j]
            vij = var[(i, j)]
            for idx_k in range(idx_j + 1, len(S_sorted)):
                k = S_sorted[idx_k]
                base_clauses.append([-vij, -var[(j, k)], var[(i, k)]])
                base_clauses.append([vij, var[(j, k)], -var[(i, k)]])

    named = []
    if use_clean:
        for a in S_sorted:
            for b in S_sorted:
                if b <= a:
                    continue
                d = b - a
                if a + 2 * d in S_set and a + 3 * d in S_set:
                    l1 = lt(a, a + d)
                    l2 = lt(a + d, a + 2 * d)
                    l3 = lt(a + 2 * d, a + 3 * d)
                    named.append((f"Clean_inc({a},{a+d},{a+2*d},{a+3*d})", [-l1, -l2, -l3]))
                    named.append((f"Clean_dec({a+3*d},{a+2*d},{a+d},{a})", [l1, l2, l3]))

    c13, c22, c31 = clauses_mask
    for x in S_sorted:
        for y in S_sorted:
            h = x + y + 1
            if c13 and (x + h in S_set) and (x + 2 * h in S_set):
                if x == y:
                    named.append((f"Ahead13(x={x},y={y},h={h}): ¬({x}<{x+h}<{x+2*h})", [-lt(x, x + h), -lt(x + h, x + 2 * h)]))
                else:
                    named.append((f"Ahead13(x={x},y={y},h={h}): ({x}<{x+h}<{x+2*h})->{x}<{y}", [-lt(x, x + h), -lt(x + h, x + 2 * h), lt(x, y)]))
            if c22 and (x + h in S_set) and (y + h in S_set):
                if x != y:
                    named.append((f"Ahead22(x={x},y={y},h={h}): ({y+h}<{y} & {x}<{x+h})->{x}<{y}", [-lt(y + h, y), -lt(x, x + h), lt(x, y)]))
            if c31 and (y + h in S_set) and (y + 2 * h in S_set):
                if x == y:
                    named.append((f"Ahead31(x={x},y={y},h={h}): ¬({y+2*h}<{y+h}<{y})", [-lt(y + 2 * h, y + h), -lt(y + h, y)]))
                else:
                    named.append((f"Ahead31(x={x},y={y},h={h}): ({y+2*h}<{y+h}<{y})->{x}<{y}", [-lt(y + 2 * h, y + h), -lt(y + h, y), lt(x, y)]))

    # Greedy deletion MUS
    active = list(range(len(named)))
    for idx in list(active):
        test_active = [k for k in active if k != idx]
        with Solver(name="cadical195", bootstrap_with=base_clauses + [named[k][1] for k in test_active]) as s:
            if not s.solve():
                active = test_active

    print(f"  Minimal UNSAT Core has {len(active)} constraints:")
    for k in active:
        print(f"    - {named[k][0]}")
    return S, [named[k][0] for k in active]


def solve_shifted_symmetry_sweep(shift_s, max_N=30):
    """
    Test reflection-order symmetry on Z:
      FourFree on [-N-1, N] AND forall 0 <= x < y <= N - shift_s:
        p(x + shift_s) < p(y + shift_s)  <->  p(-1 - x) < p(-1 - y)
    Note:
      shift_s = 0: reflection around -1/2 (exact Marquez Twin Ray A = B)
      shift_s = 1: reflection around 0   (p(x) < p(y) <-> p(-x) < p(-y) for x,y >= 1)
      shift_s = 2: reflection around +1/2
    Also test anti-symmetry / reversed reflection? Wait: on finite sets we can check,
    on infinite omega-orders reversal is impossible.
    """
    print(f"\n=== Shifted Reflection Symmetry Sweep (shift s={shift_s}, center={(shift_s-1)/2}) ===")
    for N in range(3, max_N + 1):
        elems = list(range(-N - 1, N + 1))
        var = {}
        nxt = 1
        for i_idx, u in enumerate(elems):
            for v in elems[i_idx + 1:]:
                var[(u, v)] = nxt
                nxt += 1

        def lt(u, v):
            return var[(u, v)] if u < v else -var[(v, u)]

        clauses = []
        # Transitivity
        m = len(elems)
        for i in range(m):
            u = elems[i]
            for j in range(i + 1, m):
                v = elems[j]
                vuv = var[(u, v)]
                for k in range(j + 1, m):
                    w = elems[k]
                    clauses.append([-vuv, -var[(v, w)], var[(u, w)]])
                    clauses.append([vuv, var[(v, w)], -var[(u, w)]])

        # 4-AP free on [-N-1, N]
        lo, hi = -N - 1, N
        for a in range(lo, hi + 1):
            for d in range(1, (hi - a) // 3 + 1):
                l1 = lt(a, a + d)
                l2 = lt(a + d, a + 2 * d)
                l3 = lt(a + 2 * d, a + 3 * d)
                clauses.append([-l1, -l2, -l3])
                clauses.append([l1, l2, l3])

        # Shifted twin symmetry: pos(x + s) < pos(y + s) <-> neg(x) < neg(y), where neg(x) = -1 - x
        max_xy = min(N - shift_s, N)
        for x in range(max_xy + 1):
            for y in range(x + 1, max_xy + 1):
                lp = lt(x + shift_s, y + shift_s)
                ln = lt(-1 - x, -1 - y)
                clauses.append([-lp, ln])
                clauses.append([lp, -ln])

        t0 = time.time()
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            sat = s.solve()
            dt = time.time() - t0
            if not sat:
                print(f"  N={N:2d} (domain [{lo},{hi}]): UNSAT! ({dt:.3f}s)")
                return N
            else:
                if N <= 10 or N % 5 == 0 or N == max_N:
                    print(f"  N={N:2d} (domain [{lo},{hi}]): SAT   ({dt:.3f}s)")
    return None


if __name__ == "__main__":
    # 1. Full Twin Ray: Clean A /\ NoCross A A
    n_full = solve_twin_ray_sweep(max_N=45, clauses_mask=(True, True, True), use_clean=True, label="Full Clean + NoCross(A,A)")
    if n_full is not None:
        extract_minimal_unsat_core_twin(n_full, clauses_mask=(True, True, True), use_clean=True)

    # 2. Without Clean(A)! Does NoCross(A,A) ALONE contradict strict total order?!
    n_noclean = solve_twin_ray_sweep(max_N=45, clauses_mask=(True, True, True), use_clean=False, label="NoCross(A,A) ONLY (no Clean!)")
    if n_noclean is not None:
        extract_minimal_unsat_core_twin(n_noclean, clauses_mask=(True, True, True), use_clean=False)

    # 3. ONLY 2+2 clause of Ahead (+ Clean)!
    n_22 = solve_twin_ray_sweep(max_N=45, clauses_mask=(False, True, False), use_clean=True, label="Clean + Ahead22 ONLY")
    if n_22 is not None:
        extract_minimal_unsat_core_twin(n_22, clauses_mask=(False, True, False), use_clean=True)

    # 4. ONLY 1+3 and 3+1 clauses (no 2+2) + Clean
    n_13_31 = solve_twin_ray_sweep(max_N=45, clauses_mask=(True, False, True), use_clean=True, label="Clean + Ahead13 & Ahead31 ONLY")
    if n_13_31 is not None:
        extract_minimal_unsat_core_twin(n_13_31, clauses_mask=(True, False, True), use_clean=True)

    # 5. Shifted reflection symmetries s = 0, 1, 2, 3, 4 on Z!
    for s in [0, 1, 2, 3, 4]:
        solve_shifted_symmetry_sweep(s, max_N=30)
