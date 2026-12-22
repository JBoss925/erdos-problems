"""
wave4_min_rank_curve.py
Wave 4 Exp 2:
  1. Compute the EXACT Minimal-Rank Curve c_min(R) on [-R, R] (R = 8, 10, 12, 14, 16, 18, 20, 22)
     comparing:
       - Base finite-window SAT:            c_min^base(R)
       - Ghost-Halo Closed-3-AP SAT:        c_min^ghost(R)
       - Ambient-D^(inf) CEGAR SAT:         c_min^amb(R)
  2. Push CEGAR D^(inf) on Z at c = 4.25 (R = 28..32) and inspect how much CEGAR improves
     over Halo-3x R*(4.25) = 32 (#223)!
"""
import os
import sys
import math
import time

LAB_DIR = os.path.dirname(os.path.abspath(__file__))
SAT_DIR = os.path.abspath(os.path.join(LAB_DIR, "..", "sat_tworay"))
sys.path.insert(0, LAB_DIR)
sys.path.insert(0, SAT_DIR)

from pysat.solvers import Solver
from attack_c_multiscale_cut import build_multiscale_cut_cnf
from wave2_dinf_sat_stress import build_ghost_halo_multiscale_cnf
from wave3_cegar_dinf import solve_cegar


def min_slope_base(R, c_grid):
    for c in c_grid:
        g = lambda r, cc=c: int(math.floor(cc * r))
        cl, _, _, _, _ = build_multiscale_cut_cnf(R, g)
        with Solver(name="cadical195", bootstrap_with=cl) as s:
            if s.solve():
                return c
    return None


def min_slope_ghost(R, c_grid):
    for c in c_grid:
        g = lambda r, cc=c: int(math.floor(cc * r))
        cl, _, _, _ = build_ghost_halo_multiscale_cnf(R, g, add_ghost_halo=True, add_pincer=False)
        with Solver(name="cadical195", bootstrap_with=cl) as s:
            if s.solve():
                return c
    return None


def min_slope_cegar(R, c_grid, time_cap=15.0):
    for c in c_grid:
        g = lambda r, cc=c: int(math.floor(cc * r))
        v, rnds, st, dt, seq = solve_cegar(f"c={c:.2f}", R, g, RW_mult=2, max_rounds=35, time_cap=time_cap)
        if v == "AMBIENT_SAT":
            return c, v, rnds, st["learned"], dt
        if v in ("TIMEOUT", "MAX_ROUNDS"):
            return c, v, rnds, st["learned"], dt
    return None, "ALL_UNSAT", 0, 0, 0.0


def main():
    print("=== WAVE 4 EXP 2A: EXACT MINIMAL-RANK CURVE c_min(R) ON Z (Base vs Ghost-Halo vs Ambient-D^(inf)) ===")
    print(f"{'R':>4s} | {'c_min^base':>10s} | {'c_min^ghost':>11s} | {'c_min^amb (status, rnds, lrn, time)':>38s} | {'Gap amb-base'}")
    print("-" * 86)

    c_grid = [round(2.50 + 0.05 * k, 2) for k in range(36)]  # 2.50 .. 4.25 step 0.05

    for R in [8, 10, 12, 14, 16, 18, 20, 22]:
        cb = min_slope_base(R, c_grid)
        # Start ghost search at cb
        g_grid = [c for c in c_grid if cb is None or c >= cb]
        cg = min_slope_ghost(R, g_grid)
        # Start cegar search at cg
        a_grid = [c for c in c_grid if cg is None or c >= cg]
        ca, status, rnds, lrn, dt = min_slope_cegar(R, a_grid, time_cap=15.0)
        gap = (ca - cb) if (ca is not None and cb is not None) else 0.0
        print(f"{R:4d} | {str(cb):>10s} | {str(cg):>11s} | {str(ca):>5s} ({status:11s} r={rnds:2d} l={lrn:2d} {dt:5.2f}s) | +{gap:.2f}", flush=True)

    print("\n=== WAVE 4 EXP 2B: CEGAR D^(inf) PUSH AT c=4.25 (R=28..31) ===")
    g425 = lambda r: int(math.floor(4.25 * r))
    for R in [28, 29, 30, 31]:
        v, rnds, st, dt, _ = solve_cegar("c=4.25", R, g425, RW_mult=2, max_rounds=20, time_cap=30.0)
        print(f"  c=4.25 R={R}: {v:11s} rnds={rnds} lrn={st['learned']} (u={st['uncond_cyc']},m={st['multihop_halo']},c={st['cut_cyc']}) {dt:.2f}s", flush=True)
        if v == "UNSAT":
            break


if __name__ == "__main__":
    main()
