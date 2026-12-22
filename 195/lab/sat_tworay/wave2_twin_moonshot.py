"""
Wave 2 Attack 1: Twin-Ray Moonshot (Clean A /\ NoCross A A) —
  (1) Push Twin-Ray extinction curve for c = 3.50, 3.75, 4.00 and superlinear 2*r*log2(r+2), r^2
      up to N = 85-95 (plus Halo Closed-3-AP pre-defusal test!).
  (2) Test the Skip-1 Jump-Ahead/Backfill Shell Grammar S_0 < S_2 < S_1 < S_4 < S_3 < S_6 < S_5 ...
      directly for K = 4, 5, 6, 7, 8 shells across geometric shell ratios!
  (3) Inspect internal shell structure & 3-AP statistics of surviving Twin-Ray models!
"""

import math
import time
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def build_twin_cnf(N, g_func=None, scales=None, halo_mult=1, shell_blocks=None):
    """
    Build CNF for Clean(A) /\ Leads(A, A) on [0..N].
    Optional:
      - g_func: multi-scale cuts T_A(r) <= g_func(r)
      - halo_mult > 1: also add sound Halo Closed-3-AP variables on (N, halo_mult*N]
        (if a < a+d < a+2d in C^{(r)} and a+3d in halo, then a+3d in C^{(r)}!
         AND for Ahead(A, A) with x, y <= N: if x < x+h < x+2h? Wait: we only know order on [0..N].)
      - shell_blocks: list of intervals [(L_0, R_0), (L_1, R_1), ...] ordered in time:
        every element of block i precedes every element of block j for i < j!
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

    # If shell_blocks given, fix inter-block order FIRST (unit clauses!)
    if shell_blocks is not None:
        block_of = {}
        for b_idx, (lo, hi) in enumerate(shell_blocks):
            for x in range(lo, hi + 1):
                if x <= N:
                    block_of[x] = b_idx
        for i in range(N + 1):
            bi = block_of[i]
            for j in range(i + 1, N + 1):
                bj = block_of[j]
                if bi < bj:
                    clauses.append([lt(i, j)])
                elif bi > bj:
                    clauses.append([-lt(i, j)])

    # Transitivity
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            vij = var[(i, j)]
            for k in range(j + 1, N + 1):
                clauses.append([-vij, -var[(j, k)], var[(i, k)]])
                clauses.append([vij, var[(j, k)], -var[(i, k)]])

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
                clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h)] if x == y else [-lt(x, x + h), -lt(x + h, x + 2 * h), lt(x, y)])
            if x + h <= N and y + h <= N and x != y:
                clauses.append([-lt(y + h, y), -lt(x, x + h), lt(x, y)])
            if y + 2 * h <= N:
                clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y)] if x == y else [-lt(y + 2 * h, y + h), -lt(y + h, y), lt(x, y)])

    top_id = nxt - 1
    if g_func is not None:
        if scales is None:
            scales = [r for r in range(1, N) if g_func(r) < N]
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

        # Optional sound Halo Closed-3-AP Pre-Defusal on (N, halo_mult * N]!
        halo_vars = {r: {} for r in scales}
        if halo_mult > 1:
            max_z = halo_mult * N
            for a in range(N + 1):
                for d in range(1, (N - a) // 2 + 1):
                    b, c, e = a + d, a + 2 * d, a + 3 * d
                    if N < e <= max_z:
                        # If a < b < c and c in C^{(r)}, then e MUST precede c, hence e in C^{(r)}!
                        l1, l2 = lt(a, b), lt(b, c)
                        for r in scales:
                            if e not in halo_vars[r]:
                                top_id += 1
                                halo_vars[r][e] = top_id
                            he = halo_vars[r][e]
                            if c <= r:
                                clauses.append([-l1, -l2, he])
                            else:
                                clauses.append([-cut_var[(r, c)], -l1, -l2, he])
            # Also Ahead13 halo? If x < x+h < x+2h? No, that requires x+2h <= N.
            # What about Ahead(A, A) forcing: if y in C^{(r)} and Ahead(A, A, x, y), then x < y => x in C^{(r)}!
            # (Already covered by Leads(A, A) + downward closure inside [0..N]!)
            # Halo scale monotonicity
            for idx in range(len(scales) - 1):
                r1, r2 = scales[idx], scales[idx + 1]
                for z, v1 in halo_vars[r1].items():
                    if z in halo_vars[r2]:
                        clauses.append([-v1, halo_vars[r2][z]])

        for r in scales:
            bound = g_func(r) - r
            outer_lits = [cut_var[(r, y)] for y in range(r + 1, N + 1)] + list(halo_vars[r].values())
            if bound < 0:
                return [[1], [-1]], var, top_id
            if bound == 0:
                for l in outer_lits:
                    clauses.append([-l])
            elif bound < len(outer_lits):
                enc = CardEnc.atmost(lits=outer_lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
                clauses.extend(enc.clauses)
                top_id = enc.nv

    return clauses, var, top_id


def test_halo_speedup_and_linear_push():
    print("=== 1. Twin-Ray Linear Push (with Halo Closed-3-AP Pre-Defusal!) ===")
    # First check how much Halo Closed-3-AP sharpens N*(3.00) and N*(3.25)!
    for c in [3.00, 3.25]:
        g = lambda r, c=c: int(math.floor(c * r))
        print(f"  Halo-3x test for c={c:.2f}:", end=" ", flush=True)
        for N in [30, 36, 42, 48, 55, 62]:
            clauses, _, nv = build_twin_cnf(N, g_func=g, halo_mult=3)
            t0 = time.time()
            with Solver(name="cadical195", bootstrap_with=clauses) as s:
                sat = s.solve()
            dt = time.time() - t0
            if not sat:
                print(f"UNSAT at N={N} (vars={nv}, cl={len(clauses)}, {dt:.2f}s)!", flush=True)
                break
            if dt > 15.0:
                print(f"SAT at N={N} ({dt:.2f}s, stop)", flush=True)
                break

    # Now push c = 3.50 and c = 3.75 and c = 4.00 with Halo-3x!
    for c in [3.50, 3.75, 4.00]:
        g = lambda r, c=c: int(math.floor(c * r))
        print(f"\n--- Twin-Ray c={c:.2f} (Halo-3x, equiv T_Z <= {2*c:.2f}*r) ---")
        for N in [55, 65, 75, 85, 95]:
            clauses, _, nv = build_twin_cnf(N, g_func=g, halo_mult=3)
            t0 = time.time()
            with Solver(name="cadical195", bootstrap_with=clauses) as s:
                sat = s.solve()
            dt = time.time() - t0
            print(f"  N={N:2d}: {'SAT  ' if sat else 'UNSAT'} (vars={nv:6d}, cl={len(clauses):7d}, {dt:.2f}s)", flush=True)
            if not sat:
                # refine exact N*
                for n_t in range(max(10, N - 9), N):
                    cl2, _, _ = build_twin_cnf(n_t, g_func=g, halo_mult=3)
                    with Solver(name="cadical195", bootstrap_with=cl2) as s2:
                        if not s2.solve():
                            print(f"  >>> EXACT Halo-3x Twin-Ray N*({c:.2f}) = {n_t} <<<", flush=True)
                            break
                break
            if dt > 25.0:
                print("  (stopping due to time > 25s)", flush=True)
                break


def test_skip1_shell_grammar():
    print("\n=== 2. Skip-1 Jump-Ahead / Backfill Shell Grammar (S_0 < S_2 < S_1 < S_4 < S_3 < ...) ===")
    # Partition [0..N] into geometric shells S_0, S_1, S_2, ..., S_{K-1} with ratio rho,
    # ordered as S_0, S_2, S_1, S_4, S_3, S_6, S_5, ...
    for rho in [2.0, 2.5, 3.0, 3.3, 3.5, 4.0]:
        for s0_end in [2, 3]:
            # Build shell intervals
            shells = [(0, s0_end)]
            cur = s0_end
            for k in range(1, 8):
                nxt = max(cur + 2, int(round((cur + 1) * rho)) - 1)
                shells.append((cur + 1, nxt))
                cur = nxt
                if cur > 140:
                    break
            # Order shells in skip-1 order: 0, 2, 1, 4, 3, 6, 5, ...
            # Test prefixes of K = 3, 4, 5, 6 shells!
            res = []
            for K in range(3, len(shells) + 1):
                if K % 2 == 1:
                    # shells 0..K-1, e.g. K=3: [0, 2, 1]; K=5: [0, 2, 1, 4, 3]; K=7: [0, 2, 1, 4, 3, 6, 5]
                    order_idx = [0]
                    for j in range(1, K, 2):
                        order_idx.append(j + 1)
                        order_idx.append(j)
                else:
                    # e.g. K=4: [0, 2, 1, 3] or [0, 2, 1, 4]? Skip even K, test odd K = 3, 5, 7!
                    continue
                used_shells = [shells[i] for i in order_idx]
                N = max(hi for _, hi in used_shells)
                if N > 125:
                    break
                t0 = time.time()
                clauses, var, nv = build_twin_cnf(N, shell_blocks=used_shells)
                with Solver(name="cadical195", bootstrap_with=clauses) as s:
                    sat = s.solve()
                dt = time.time() - t0
                res.append((K, N, "SAT" if sat else "UNSAT", f"{dt:.2f}s"))
                if not sat:
                    break
            print(f"  rho={rho:.1f}, S0=[0..{s0_end}], bounds={shells[:6]}: {res}", flush=True)


def test_superlinear_twin():
    print("\n=== 3. Superlinear Twin-Ray Growth (Halo-3x): 1.5*r*log2(r+2), 2*r*log2(r+2), r^2 ===")
    for name, g in [
        ("1.5 * r * log2(r+2)", lambda r: int(math.floor(1.5 * r * math.log2(r + 2)))),
        ("2.0 * r * log2(r+2)", lambda r: int(math.floor(2.0 * r * math.log2(r + 2)))),
        ("r^2", lambda r: r * r),
    ]:
        print(f"  {name}:", flush=True)
        for N in [30, 45, 60, 75, 90]:
            clauses, _, nv = build_twin_cnf(N, g_func=g, halo_mult=3)
            t0 = time.time()
            with Solver(name="cadical195", bootstrap_with=clauses) as s:
                sat = s.solve()
            dt = time.time() - t0
            print(f"    N={N:2d}: {'SAT  ' if sat else 'UNSAT'} (vars={nv:6d}, cl={len(clauses):7d}, {dt:.2f}s)", flush=True)
            if not sat or dt > 25.0:
                break


if __name__ == "__main__":
    test_halo_speedup_and_linear_push()
    test_skip1_shell_grammar()
    test_superlinear_twin()
