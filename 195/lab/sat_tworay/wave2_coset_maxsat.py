"""
Wave 2 Attack 2: Asymptotic limsup T_f(r)/r World-Record Push via
Exact Coset-Averaged Weighted MaxSAT (RC2) + Sound Halo Closed-3-AP Pre-Defusal!

THEOREM (Soundness — 100% Exact, Zero Overhang):
  Fix R >= 2, halo factor H >= 1, scales 1 <= r_1 < ... < r_k < R, integer weights w_1..w_k > 0.
  Consider all monotone-4-AP-free strict linear orders on [-R, R-1] with:
    - Nested downward-closed cuts C^{(r_1)} <= ... <= C^{(r_k)} on [-R, R-1] containing [-r_i, r_i-1].
    - Sound Halo Closed-3-AP variables HaloCut(r_i, z) for z in [-H*R, H*R-1] \ [-R, R-1]:
      if a < a+d < a+2d in [-R, R-1] with a+2d in C^{(r_i)} and z=a+3d in halo, then HaloCut(r_i, z) = True!
      (and symmetrically for decreasing 3-APs a+3d < a+2d < a+d forcing z=a in C^{(r_i)}!)
  Let B_min = min sum_{i=1}^k w_i * (|C^{(r_i)} \ [-r_i, r_i-1]| + |HaloCut^{(r_i)}|).
  Then EVERY monotone-4-AP-free bijection f : N <-> Z satisfies:
      limsup_{r -> infinity} T_f(r) / r  >=  2 + B_min / (sum_{i=1}^k w_i * r_i) !

Key Breakthroughs over Wave 1:
  1. Uses PySAT RC2 exact Weighted MaxSAT -> ZERO sequential-counter variables!
     Arbitrary Martini harmonic weights w_i ~ 1/r_i^2 cost ZERO extra variables!
  2. Adds Sound Halo Closed-3-AP Pre-Defusal on [-3R, 3R-1] \ [-R, R-1],
     closing the top-scale boundary leak where elements outside [-R, R-1] were uncounted!
"""

import math
import time
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2


def build_coset_maxsat_wcnf(R, scales, weights, halo_mult=3, break_symmetry=True):
    elems = list(range(-R, R))  # [-R, R-1], size 2R
    n = len(elems)
    lo, hi = -R, R - 1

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

    wcnf = WCNF()

    # Sound symmetry breaking: x -> -1 - x maps [-r, r-1] onto [-r, r-1] for ALL r!
    if break_symmetry and R >= 1:
        wcnf.append([lt(0, -1)])

    # Transitivity
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            v = elems[j]
            vuv = var[(u, v)]
            for k in range(j + 1, n):
                w = elems[k]
                wcnf.append([-vuv, -var[(v, w)], var[(u, w)]])
                wcnf.append([vuv, var[(v, w)], -var[(u, w)]])

    # Monotone 4-AP avoidance on [-R, R-1]
    for a in range(lo, hi + 1):
        for d in range(1, (hi - a) // 3 + 1):
            l1, l2, l3 = lt(a, a + d), lt(a + d, a + 2 * d), lt(a + 2 * d, a + 3 * d)
            wcnf.append([-l1, -l2, -l3])
            wcnf.append([l1, l2, l3])

    # Cut variables C[(r, y)] for y in [-R, R-1] \ [-r, r-1]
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
                wcnf.append([-lt(u, v), cu])
        for idx_u, u in enumerate(outer):
            cu = cut_var[(r, u)]
            for v in outer[idx_u + 1:]:
                cv = cut_var[(r, v)]
                puv = lt(u, v)
                wcnf.append([-cv, -puv, cu])
                wcnf.append([-cu, puv, cv])

    # Scale monotonicity inside [-R, R-1]
    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for y in elems:
            if not (-r2 <= y <= r2 - 1):
                wcnf.append([-cut_var[(r1, y)], cut_var[(r2, y)]])

    # Sound Halo Closed-3-AP Pre-Defusal on [-halo_mult*R, halo_mult*R-1] \ [-R, R-1]!
    halo_vars = {r: {} for r in scales}
    if halo_mult > 1:
        h_lo, h_hi = -halo_mult * R, halo_mult * R - 1
        # Increasing 3-APs (a, a+d, a+2d) in [-R, R-1] with e = a+3d in halo!
        for a in range(lo, hi + 1):
            for d in range(1, (hi - a) // 2 + 1):
                b, c = a + d, a + 2 * d
                # Forward: a < b < c with c in C^{(r)} => e = c + d in C^{(r)}
                e_fwd = c + d
                if e_fwd > hi and e_fwd <= h_hi:
                    l1, l2 = lt(a, b), lt(b, c)
                    for r in scales:
                        if e_fwd not in halo_vars[r]:
                            halo_vars[r][e_fwd] = nxt
                            nxt += 1
                        he = halo_vars[r][e_fwd]
                        if -r <= c <= r - 1:
                            wcnf.append([-l1, -l2, he])
                        else:
                            wcnf.append([-cut_var[(r, c)], -l1, -l2, he])
                # Backward: c < b < a with a in C^{(r)} => e_bwd = a - d in C^{(r)}
                e_bwd = a - d
                if e_bwd < lo and e_bwd >= h_lo:
                    l1, l2 = lt(c, b), lt(b, a)
                    for r in scales:
                        if e_bwd not in halo_vars[r]:
                            halo_vars[r][e_bwd] = nxt
                            nxt += 1
                        he = halo_vars[r][e_bwd]
                        if -r <= a <= r - 1:
                            wcnf.append([-l1, -l2, he])
                        else:
                            wcnf.append([-cut_var[(r, a)], -l1, -l2, he])
        # Halo scale monotonicity
        for idx in range(len(scales) - 1):
            r1, r2 = scales[idx], scales[idx + 1]
            for z, v1 in halo_vars[r1].items():
                if z in halo_vars[r2]:
                    wcnf.append([-v1, halo_vars[r2][z]])

    # Soft clauses: penalize every True cut/halo variable by weight w_i!
    for r, w in zip(scales, weights):
        for y in elems:
            if not (-r <= y <= r - 1):
                wcnf.append([-cut_var[(r, y)]], weight=w)
        for z, hv in halo_vars[r].items():
            wcnf.append([-hv], weight=w)

    return wcnf, nxt - 1, sum(len(halo_vars[r]) for r in scales)


def run_rc2_experiment(R, scales, weights, halo_mult=3, label=""):
    total_wr = sum(w * r for w, r in zip(weights, scales))
    t0 = time.time()
    wcnf, nvars, nhalo = build_coset_maxsat_wcnf(R, scales, weights, halo_mult=halo_mult)
    t_build = time.time() - t0
    t1 = time.time()
    with RC2(wcnf, solver="cadical195") as rc2:
        model = rc2.compute()
        cost = rc2.cost
    t_solve = time.time() - t1
    bound = 2.0 + cost / total_wr
    print(
        f"  {label:32s} | R={R:2d}, H={halo_mult}, sc={scales}, w={weights} | "
        f"vars={nvars:5d} (halo={nhalo:4d}) | B_min={cost:5d}/{total_wr:5d} => "
        f"limsup >= {bound:.5f} (build={t_build:.2f}s, solve={t_solve:.2f}s)",
        flush=True,
    )
    return bound, cost, total_wr


if __name__ == "__main__":
    print("=== 1. Verification vs Wave 1 (H=1) & Immediate Halo-3x Boost! ===")
    run_rc2_experiment(10, [1, 2, 3, 4], [1, 1, 1, 1], halo_mult=1, label="R=10 unif H=1 (check 2.500)")
    run_rc2_experiment(10, [1, 2, 3, 4], [1, 1, 1, 1], halo_mult=3, label="R=10 unif H=3 (Halo boost!)")
    run_rc2_experiment(14, [1, 2, 3, 4, 5, 6], [1, 1, 1, 1, 1, 1], halo_mult=1, label="R=14 unif H=1 (check 2.619)")
    run_rc2_experiment(14, [1, 2, 3, 4, 5, 6], [1, 1, 1, 1, 1, 1], halo_mult=3, label="R=14 unif H=3 (Halo boost!)")

    print("\n=== 2. Harmonic 1/r^2 Weights (Martini Telescoping!) with Halo-3x ===")
    # At R=14, scales [1..7], harmonic weights round(420 / r^2) or round(100 / r^2)
    # Wait: small scale r=1 has huge 1/r^2 weight; test BOTH including r=1 and starting at r=2!
    for sc, label in [
        ([1, 2, 3, 4, 5, 6], "R=14 harm 1/r^2 [1..6]"),
        ([2, 3, 4, 5, 6, 7], "R=14 harm 1/r^2 [2..7]"),
        ([1, 2, 3, 4, 5, 6, 7, 8], "R=14 harm 1/r [1..8]"),
    ]:
        if "1/r^2" in label:
            w = [max(1, int(round(100.0 / (r * r)))) for r in sc]
        else:
            w = [max(1, int(round(120.0 / r))) for r in sc]
        run_rc2_experiment(14, sc, w, halo_mult=3, label=label)

    print("\n=== 3. Scaling Up R = 16, 18, 20, 22, 24 with Halo-3x ===")
    run_rc2_experiment(16, [2, 3, 4, 5, 6, 7, 8], [1, 1, 1, 1, 1, 1, 1], halo_mult=3, label="R=16 unif [2..8] H=3")
    run_rc2_experiment(16, [2, 3, 4, 5, 6, 7, 8], [36, 16, 9, 6, 4, 3, 2], halo_mult=3, label="R=16 harm [2..8] H=3")
    run_rc2_experiment(18, [2, 3, 4, 5, 6, 7, 8, 9], [1, 1, 1, 1, 1, 1, 1, 1], halo_mult=3, label="R=18 unif [2..9] H=3")
    run_rc2_experiment(18, [2, 3, 4, 5, 6, 7, 8, 9], [36, 16, 9, 6, 4, 3, 2, 2], halo_mult=3, label="R=18 harm [2..9] H=3")
    run_rc2_experiment(20, [2, 3, 4, 5, 6, 7, 8, 9, 10], [1, 1, 1, 1, 1, 1, 1, 1, 1], halo_mult=3, label="R=20 unif [2..10] H=3")
    run_rc2_experiment(22, [3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 1, 1, 1, 1, 1, 1, 1, 1], halo_mult=3, label="R=22 unif [3..11] H=3")
