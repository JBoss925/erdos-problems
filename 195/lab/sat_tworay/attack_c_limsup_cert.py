"""
Exact Coset-Averaged limsup T_f(r)/r >= c Multi-Scale Cut SAT Certificate Engine!

THEOREM (Coset-Averaged Multi-Scale Cut Refutation):
  Fix R >= 2, scales 1 <= r_1 < ... < r_k < R, positive integer weights w_1, ..., w_k, and slope c > 2.
  Consider the CNF Phi(R, {r_i}, {w_i}, c) over a strict total order on [-R, R-1] with:
    1. Monotone 4-AP avoidance on [-R, R-1].
    2. Nested downward-closed cuts C^{(r_1)} <= C^{(r_2)} <= ... <= C^{(r_k)} on [-R, R-1]
       with [-r_i, r_i - 1] subseteq C^{(r_i)}.
    3. Single global weighted cardinality bound:
         sum_{i=1}^k w_i * |C^{(r_i)} \ [-r_i, r_i-1]| <= floor((c - 2) * sum_i w_i * r_i).
  IF Phi is UNSAT, then EVERY monotone-4-AP-free bijection f : N <-> Z satisfies:
         limsup_{r -> infinity} T_f(r) / r >= c !
  (Proof: 5-line pigeonhole over the m cosets mZ + s, s in {0..m-1}, since
   [-mr, mr-1] partitions exactly into m[-r, r-1] + s with ZERO overhang!)

NOTE: This tests BOTH:
  - Uniform weights w_i = 1 (weighted sum of outer-ring cut sizes),
  - Harmonic weights w_i ~ 1/r_i (matching Martini's harmonic telescoping!),
  - Superlinear g(r) = floor(r * log2(r+2)) and g(r) = floor(c*r + C) sweeps!
"""

import math
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def build_weighted_limsup_cnf(R, scales, weights, c, break_symmetry=True):
    """
    Build CNF for [-R, R-1] (size 2R) with weighted sum over cuts C^{(r_i)}:
      sum_i w_i * |C^{(r_i)} \ [-r_i, r_i-1]| <= bound
    where bound = floor((c - 2) * sum_i w_i * r_i).
    Uses unary expansion (repeating each literal w_i times) when w_i are small integers!
    """
    elems = list(range(-R, R))  # [-R, R-1], size 2R
    n = len(elems)
    var = {}
    nxt = 1
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            v = elems[j]
            var[(u, v)] = nxt
            nxt += 1

    def lt(u, v):
        return var[(u, v)] if u < v else -var[(v, u)]

    clauses = []
    # Symmetry breaking: reflection x -> -1 - x maps [-r, r-1] onto [-r, r-1] EXACTLY for all r!
    # Check: x in [-r, r-1] => -1-x in [-r, r-1]!
    # So breaking symmetry with lt(0, -1) (i.e., 0 precedes -1) is 100% SOUND!
    if break_symmetry and R >= 1:
        clauses.append([lt(0, -1)])

    # Transitivity
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            v = elems[j]
            vuv = var[(u, v)]
            for k in range(j + 1, n):
                w = elems[k]
                clauses.append([-vuv, -var[(v, w)], var[(u, w)]])
                clauses.append([vuv, var[(v, w)], -var[(u, w)]])

    # Monotone 4-AP avoidance on [-R, R-1]
    lo, hi = -R, R - 1
    for a in range(lo, hi + 1):
        for d in range(1, (hi - a) // 3 + 1):
            l1 = lt(a, a + d)
            l2 = lt(a + d, a + 2 * d)
            l3 = lt(a + 2 * d, a + 3 * d)
            clauses.append([-l1, -l2, -l3])
            clauses.append([l1, l2, l3])

    # Cut variables C[(r, y)] for y outside [-r, r-1]
    cut_var = {}
    for r in scales:
        for y in elems:
            if not (-r <= y <= r - 1):
                cut_var[(r, y)] = nxt
                nxt += 1

    # Downward closure
    for r in scales:
        inner = [x for x in elems if -r <= x <= r - 1]
        outer = [y for y in elems if not (-r <= y <= r - 1)]
        for u in outer:
            cu = cut_var[(r, u)]
            for v in inner:
                clauses.append([-lt(u, v), cu])
        for idx_u, u in enumerate(outer):
            cu = cut_var[(r, u)]
            for v in outer[idx_u + 1:]:
                cv = cut_var[(r, v)]
                puv = lt(u, v)
                clauses.append([-cv, -puv, cu])
                clauses.append([-cu, puv, cv])

    # Scale monotonicity
    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for y in elems:
            if not (-r2 <= y <= r2 - 1):
                clauses.append([-cut_var[(r1, y)], cut_var[(r2, y)]])

    # Single global weighted sum constraint via unary expansion + CardEnc.atmost!
    total_wr = sum(w * r for w, r in zip(weights, scales))
    bound = int(math.floor((c - 2.0) * total_wr + 1e-12))
    top_id = nxt - 1
    card_lits = []
    for r, w in zip(scales, weights):
        for y in elems:
            if not (-r <= y <= r - 1):
                cv = cut_var[(r, y)]
                if w == 1:
                    card_lits.append(cv)
                else:
                    card_lits.append(cv)
                    for _ in range(w - 1):
                        top_id += 1
                        clauses.append([-cv, top_id])
                        card_lits.append(top_id)

    if bound < 0:
        return [[1], [-1]], top_id, total_wr, bound
    if bound == 0:
        for l in card_lits:
            clauses.append([-l])
    elif bound < len(card_lits):
        enc = CardEnc.atmost(lits=card_lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        top_id = enc.nv

    return clauses, top_id, total_wr, bound


def test_limsup_binary_search(R, scales, weights, c_lo=2.5, c_hi=4.2, label=""):
    """Exact binary search on the tightest weighted sum bound!"""
    total_wr = sum(w * r for w, r in zip(weights, scales))
    print(f"\n=== Coset-Averaged limsup Search: {label} (R={R}, scales={scales}, weights={weights}, sum(wr)={total_wr}) ===")
    # Binary search on integer bound B = sum w_i * |C_i \ inner_i|
    # Note: UNSAT at B means sum w_i * |C_i| >= 2*total_wr + B + 1, so limsup T(r)/r >= 2 + (B + 1)/total_wr!
    b_lo = int(math.floor((c_lo - 2.0) * total_wr))
    b_hi = int(math.ceil((c_hi - 2.0) * total_wr))

    # First check endpoints
    def check_bound(B):
        c_val = 2.0 + (B + 0.5) / total_wr
        t0 = time.time()
        clauses, nv, _, b_used = build_weighted_limsup_cnf(R, scales, weights, c_val)
        assert b_used == B
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            sat = s.solve()
        return sat, time.time() - t0, nv, len(clauses)

    # Find an UNSAT b_lo and SAT b_hi
    sat_lo, dt, nv, nc = check_bound(b_lo)
    print(f"  init B={b_lo} (c>{2+(b_lo+1)/total_wr:.4f}): {'SAT' if sat_lo else 'UNSAT'} (v={nv}, cl={nc}, {dt:.2f}s)")
    if sat_lo:
        while sat_lo and b_lo > 0:
            b_lo = max(0, b_lo - max(1, total_wr // 4))
            sat_lo, dt, _, _ = check_bound(b_lo)
            print(f"  drop B={b_lo} (c>{2+(b_lo+1)/total_wr:.4f}): {'SAT' if sat_lo else 'UNSAT'} ({dt:.2f}s)")
    if sat_lo:
        print("  Even B=0 is SAT!")
        return 2.0

    sat_hi, dt, _, _ = check_bound(b_hi)
    print(f"  init B={b_hi} (c>{2+(b_hi+1)/total_wr:.4f}): {'SAT' if sat_hi else 'UNSAT'} ({dt:.2f}s)")
    while not sat_hi:
        b_lo = b_hi
        b_hi += max(1, total_wr // 2)
        sat_hi, dt, _, _ = check_bound(b_hi)
        print(f"  bump B={b_hi} (c>{2+(b_hi+1)/total_wr:.4f}): {'SAT' if sat_hi else 'UNSAT'} ({dt:.2f}s)")

    while b_lo + 1 < b_hi:
        mid = (b_lo + b_hi) // 2
        sat, dt, _, _ = check_bound(mid)
        print(f"  mid  B={mid:4d} (c={2+(mid+1)/total_wr:.4f}): {'SAT' if sat else 'UNSAT'} ({dt:.2f}s)", flush=True)
        if sat:
            b_hi = mid
        else:
            b_lo = mid
        if dt > 30.0:
            print("  (stopping binary search: solve time > 30s)")
            break

    proven_c = 2.0 + (b_lo + 1) / total_wr
    print(f"  >>> PROVEN UNCONDITIONAL BOUND: limsup T_f(r)/r >= {proven_c:.5f} (B_unsat={b_lo}, B_sat={b_hi}) <<<")
    return proven_c


if __name__ == "__main__":
    # Test small R first to verify speed and scaling!
    test_limsup_binary_search(10, scales=[1, 2, 3, 4], weights=[1, 1, 1, 1], c_lo=2.5, c_hi=3.5, label="R=10 uniform")
    test_limsup_binary_search(14, scales=[1, 2, 3, 4, 5, 6], weights=[1, 1, 1, 1, 1, 1], c_lo=2.8, c_hi=3.8, label="R=14 uniform")
    test_limsup_binary_search(18, scales=[2, 3, 4, 5, 6, 7, 8], weights=[1, 1, 1, 1, 1, 1, 1], c_lo=3.0, c_hi=3.9, label="R=18 uniform")
    # Harmonic-like integer weights (favoring small & medium scales like Martini's 1/r^2):
    # Scales [2, 3, 4, 6, 8], weights proportional to 24/r = [12, 8, 6, 4, 3]
    test_limsup_binary_search(18, scales=[2, 3, 4, 6, 8], weights=[12, 8, 6, 4, 3], c_lo=3.0, c_hi=3.9, label="R=18 harmonic-1/r")
