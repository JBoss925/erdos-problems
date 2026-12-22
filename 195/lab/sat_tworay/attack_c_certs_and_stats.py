"""
Fast completion of Attack C Sections 3 & 4:
  - Minimal scale-set extraction & DRAT proof emission for R*(3.00)=12, R*(3.25)=14, R*(3.50)=18, R*(3.75)=23, R*(4.00)=32
  - Fast skipped-start r >= r0 check for c=3.50 (R <= 26)
  - Local statistical diagnostics of surviving SAT models at c=4.00 (R=31), c=4.50 (R=35), and superlinear 2*r*log2(r+2) (R=35)
"""

import math
import time
from collections import Counter
from pysat.solvers import Solver
from attack_c_multiscale_cut import build_multiscale_cut_cnf, solve_multiscale_cut, inspect_model_ranks
from attack_c_deep import test_drat_and_minimal_scales, inspect_surviving_models


def test_skipped_start_fast():
    print("=== Fast Skipped-Start (r >= r0) Check at c=3.50 ===")
    g = lambda r: int(math.floor(3.50 * r))
    for r0 in [2, 3, 4]:
        for R in [18, 22, 26]:
            scales = [r for r in range(r0, R) if g(r) < 2 * R]
            sat, _, _, _, _, _, _, ts, _ = solve_multiscale_cut(R, g, scales=scales)
            print(f"  c=3.50, r>={r0}, R={R:2d} (scales={scales[0]}..{scales[-1]}): {'SAT  ' if sat else 'UNSAT'} ({ts:.2f}s)", flush=True)
            if not sat or ts > 15.0:
                break


def test_drat_c400():
    print("\n=== DRAT Certificate for c=4.00, R*=32 ===")
    g = lambda r: int(math.floor(4.00 * r))
    R_star = 32
    all_scales = [r for r in range(1, R_star) if g(r) < 2 * R_star]
    clauses, var, _, _, top_id = build_multiscale_cut_cnf(R_star, g, scales=all_scales)
    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as s:
        sat = s.solve()
        assert not sat
        proof = s.get_proof()
    dt = time.time() - t0
    print(f"  c=4.00, R*=32 (all {len(all_scales)} scales): vars={top_id}, clauses={len(clauses)}, DRAT lines={len(proof)} ({dt:.2f}s)")


if __name__ == "__main__":
    test_skipped_start_fast()
    test_drat_and_minimal_scales()
    inspect_surviving_models()
    test_drat_c400()
