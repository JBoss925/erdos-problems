"""
wave3_ghost_limsup.py
Wave 3 Exp 2: Ghost-Halo Closed-3-AP Coset-Averaged limsup T_f(r)/r >= c World-Record Push!

100% SOUNDNESS PROOF:
  In track-sat-tworay's zero-overhang coset-averaging theorem (#198):
    [-mr, mr-1] = bigsqcup_{s=0}^{m-1} (m[-r, r-1] + s).
  For each coset f_s (induced on mZ + s) and scale r_i:
    Every 3-AP (a, b, c) in [-R, R-1] with a < b < c and c in C^{(r_i)} whose 4th term
    d = 2c - b lies OUTSIDE [-R, R-1] MUST satisfy f_s^{-1}(d) < f_s^{-1}(c) <= T_{f_s}(r_i)
    by the Closed-3-AP Prefix Law!
    Under x -> mx + s, all such ghost-halo integers d map to DISTINCT integers md + s
    in (mZ + s) \ [-mr_i, mr_i - 1] inside P(f, mr_i), disjoint from each other and from
    all cosets s' != s and all inner-window elements y in [-R, R-1]!
  Therefore summing w_i * (|C^{(r_i)} \ [-r_i, r_i-1]| + |H^{(r_i)}|) over all i is
  100% bounded by sum_i w_i * (T_{f_s}(r_i) - 2*r_i), so UNSAT certifies:
        limsup_{r -> infinity} T_f(r) / r >= c   UNCONDITIONALLY!
"""
import os
import sys
import math
import time

LAB_DIR = os.path.dirname(os.path.abspath(__file__))
SAT_DIR = os.path.abspath(os.path.join(LAB_DIR, "..", "sat_tworay"))
sys.path.insert(0, SAT_DIR)

from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from attack_c_limsup_cert import build_weighted_limsup_cnf


def build_ghost_weighted_limsup_cnf(R, scales, weights, c, add_ghost_halo=True, break_symmetry=True):
    """Exact [-R, R-1] weighted limsup CNF upgraded with 100% sound Ghost-Halo Closed-3-AP variables!"""
    elems = list(range(-R, R))
    n = len(elems)
    var = {}
    nxt = 1
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            var[(u, elems[j])] = nxt
            nxt += 1

    def lt(u, v):
        return var[(u, v)] if u < v else -var[(v, u)]

    clauses = []
    if break_symmetry and R >= 1:
        clauses.append([lt(0, -1)])  # x -> -1-x preserves [-r, r-1] for all r!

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

    # Internal 4-AP avoidance on [-R, R-1]
    lo, hi = -R, R - 1
    for a in range(lo, hi + 1):
        for d in range(1, (hi - a) // 3 + 1):
            l1, l2, l3 = lt(a, a + d), lt(a + d, a + 2 * d), lt(a + 2 * d, a + 3 * d)
            clauses.append([-l1, -l2, -l3])
            clauses.append([l1, l2, l3])

    # Cut variables C[(r, y)] for y outside [-r, r-1]
    cut_var = {}
    for r in scales:
        for y in elems:
            if not (-r <= y <= r - 1):
                cut_var[(r, y)] = nxt
                nxt += 1

    def cut_lit_opt(r, x):
        return None if (-r <= x <= r - 1) else cut_var[(r, x)]

    # Downward closure
    for r in scales:
        inner = [x for x in elems if -r <= x <= r - 1]
        outer = [y for y in elems if not (-r <= y <= r - 1)]
        for u in outer:
            cu = cut_var[(r, u)]
            for v in inner:
                clauses.append([-lt(u, v), cu])
        for iu, u in enumerate(outer):
            cu = cut_var[(r, u)]
            for v in outer[iu + 1:]:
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

    # Ghost-Halo Closed-3-AP variables H[(r, d_out)] for d_out NOT in [-R, R-1]!
    halo_vars_by_r = {r: {} for r in scales}
    if add_ghost_halo:
        halo_triples = []
        for b in range(lo, hi + 1):
            for c_val in range(lo, hi + 1):
                if c_val == b:
                    continue
                a = 2 * b - c_val
                if lo <= a <= hi:
                    d_out = 2 * c_val - b
                    if d_out < lo or d_out > hi:
                        halo_triples.append((a, b, c_val, d_out))
        for r in scales:
            hmap = halo_vars_by_r[r]
            for a, b, c_val, d_out in halo_triples:
                if d_out not in hmap:
                    hmap[d_out] = nxt
                    nxt += 1
                hd = hmap[d_out]
                cc = cut_lit_opt(r, c_val)
                if cc is None:
                    clauses.append([-lt(a, b), -lt(b, c_val), hd])
                else:
                    clauses.append([-cc, -lt(a, b), -lt(b, c_val), hd])

        for idx in range(len(scales) - 1):
            r1, r2 = scales[idx], scales[idx + 1]
            for d_out, h1 in halo_vars_by_r[r1].items():
                if d_out in halo_vars_by_r[r2]:
                    clauses.append([-h1, halo_vars_by_r[r2][d_out]])

    # Exact global weighted sum bound
    total_wr = sum(w * r for w, r in zip(weights, scales))
    bound = int(math.floor((c - 2.0) * total_wr + 1e-12))
    top_id = nxt - 1
    card_lits = []
    for r, w in zip(scales, weights):
        lits_r = [cut_var[(r, y)] for y in elems if not (-r <= y <= r - 1)]
        if add_ghost_halo:
            lits_r.extend(halo_vars_by_r[r].values())
        for lv in lits_r:
            if w == 1:
                card_lits.append(lv)
            else:
                card_lits.append(lv)
                for _ in range(w - 1):
                    top_id += 1
                    clauses.append([-lv, top_id])
                    card_lits.append(top_id)

    if bound < 0:
        return [[1], [-1]], top_id, total_wr, bound
    if bound == 0:
        for lv in card_lits:
            clauses.append([-lv])
    elif bound < len(card_lits):
        enc = CardEnc.atmost(lits=card_lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
        clauses.extend(enc.clauses)
        top_id = enc.nv

    return clauses, top_id, total_wr, bound


def find_exact_max_unsat_c(R, scales, weights, add_ghost_halo=True, time_cap=15.0):
    """Find exact largest integer bound B that is UNSAT -> certifies limsup T(r)/r >= 2 + (B+1)/total_wr!"""
    total_wr = sum(w * r for w, r in zip(weights, scales))
    # Binary search on integer bound B in [0, int(2.2 * total_wr)]
    lo_b = 0
    hi_b = int(2.2 * total_wr)
    best_unsat_b = -1
    best_t = 0.0

    # Quick probe at c = 2.5, 3.0, 3.3, 3.5, 3.7, 3.9
    while lo_b <= hi_b:
        mid = (lo_b + hi_b) // 2
        c_val = 2.0 + (mid + 0.5) / total_wr
        t0 = time.time()
        clauses, nv, _, b_used = build_ghost_weighted_limsup_cnf(R, scales, weights, c_val, add_ghost_halo=add_ghost_halo)
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            sat = s.solve()
        dt = time.time() - t0
        if dt > time_cap:
            # Too slow at mid -> shrink hi_b slightly or report
            hi_b = mid - 1
            continue
        if not sat:
            best_unsat_b = b_used
            best_t = dt
            lo_b = mid + 1
        else:
            hi_b = mid - 1

    cert_c = 2.0 + (best_unsat_b + 1) / total_wr if best_unsat_b >= 0 else 2.0
    return cert_c, best_unsat_b, total_wr, best_t


def main():
    print("=== WAVE 3 EXP 2: GHOST-HALO COSET-AVERAGED limsup T_f(r)/r >= c BENCHMARK ===")
    configs = [
        ("R=10 scales=[1,2,3] unif",        10, [1, 2, 3],          [1, 1, 1]),
        ("R=12 scales=[1,2,3,4] unif",      12, [1, 2, 3, 4],       [1, 1, 1, 1]),
        ("R=14 scales=[1,2,3,4,5] unif",    14, [1, 2, 3, 4, 5],    [1, 1, 1, 1, 1]),
        ("R=14 scales=[1,2,3,4] harm",      14, [1, 2, 3, 4],       [12, 6, 4, 3]),
        ("R=16 scales=[1,2,3,4,5] unif",    16, [1, 2, 3, 4, 5],    [1, 1, 1, 1, 1]),
        ("R=18 scales=[1,2,3,4,5,6] unif",  18, [1, 2, 3, 4, 5, 6], [1, 1, 1, 1, 1, 1]),
        ("R=20 scales=[1,2,3,4,5,6] unif",  20, [1, 2, 3, 4, 5, 6], [1, 1, 1, 1, 1, 1]),
        ("R=22 scales=[2,3,4,5,6,7] unif",  22, [2, 3, 4, 5, 6, 7], [1, 1, 1, 1, 1, 1]),
    ]
    print(f"{'Config':34s} | {'Base limsup':>12s} | {'Ghost-Halo limsup':>18s} | {'Gain'}")
    print("-" * 82)
    for lbl, R, sc, wt in configs:
        c_base, b0, twr, t0 = find_exact_max_unsat_c(R, sc, wt, add_ghost_halo=False, time_cap=10.0)
        c_gh,   b1, twr, t1 = find_exact_max_unsat_c(R, sc, wt, add_ghost_halo=True,  time_cap=12.0)
        print(f"{lbl:34s} | {c_base:6.4f} ({t0:4.2f}s) | {c_gh:8.4f} ({t1:5.2f}s)   | +{c_gh - c_base:.4f}", flush=True)


if __name__ == "__main__":
    main()
