"""
Turbo Unweighted (w_i = 1) + Mild-Weight Coset-Averaged RC2 MaxSAT with Halo-3x!
Testing our discovery from task-153:
  Adding higher scales r = 10, 11, 12, ... with Halo-3x gave marginal excess > 1.10*r (slope > 3.10!),
  AND unweighted (all w_i = 1) RC2 avoids weight-stratification overhead (10x-50x faster!).
Also tests: does Halo-5x boost further, and what is the peak unconditional limsup T_f(r)/r?
"""

import time
from pysat.examples.rc2 import RC2
from wave2_coset_maxsat import build_coset_maxsat_wcnf


def run_one(R, scales, weights, halo_mult=3, label=""):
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
        f"  {label:30s} | R={R:2d} H={halo_mult} sc={scales[0]:2d}..{scales[-1]:2d} | "
        f"vars={nvars:4d} (h={nhalo:4d}) | B={cost:4d}/{total_wr:4d} => limsup >= {bound:.5f} ({t_solve:.2f}s)",
        flush=True,
    )
    return bound, cost, total_wr, t_solve


if __name__ == "__main__":
    print("=== 1. Unweighted (w=1) Consecutive-Scale Sweep with Halo-3x (Full Range!) ===")
    configs = [
        # R=14 sweeping r_max
        (14, list(range(2, 10)), 3, "R=14 unif [2..9]"),
        (14, list(range(2, 12)), 3, "R=14 unif [2..11]"),
        (14, list(range(3, 12)), 3, "R=14 unif [3..11]"),
        # R=16 sweeping r_max
        (16, list(range(2, 12)), 3, "R=16 unif [2..11]"),
        (16, list(range(2, 14)), 3, "R=16 unif [2..13]"),
        (16, list(range(4, 14)), 3, "R=16 unif [4..13]"),
        # R=18 sweeping r_max
        (18, list(range(2, 13)), 3, "R=18 unif [2..12]"),
        (18, list(range(3, 14)), 3, "R=18 unif [3..13]"),
        (18, list(range(4, 15)), 3, "R=18 unif [4..14]"),
        # Check Halo-1 vs Halo-3 vs Halo-5 on R=16 [2..11]!
        (16, list(range(2, 12)), 1, "R=16 unif [2..11] H=1"),
        (16, list(range(2, 12)), 5, "R=16 unif [2..11] H=5"),
    ]
    best = (0.0, "")
    for R, sc, H, label in configs:
        w = [1] * len(sc)
        b, cost, twr, ts = run_one(R, sc, w, halo_mult=H, label=label)
        if b > best[0]:
            best = (b, f"{label} ({cost}/{twr})")

    print("\n=== 2. Mild 2-Tier Weights (Only weights 1, 2, 3 — fast in RC2!) at R=18, 20, 22 ===")
    mild = [
        # Emphasize middle scales [4..10] where marginal excess is highest!
        (18, list(range(2, 12)), [2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 3, "R=18 2-tier [2..11]"),
        (18, list(range(2, 12)), [4, 3, 2, 2, 1, 1, 1, 1, 1, 1], 3, "R=18 mild-harm [2..11]"),
        (20, list(range(2, 12)), [4, 3, 2, 2, 1, 1, 1, 1, 1, 1], 3, "R=20 mild-harm [2..11]"),
        (20, list(range(2, 14)), [4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 3, "R=20 mild-harm [2..13]"),
        (22, list(range(2, 14)), [4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 3, "R=22 mild-harm [2..13]"),
    ]
    for R, sc, w, H, label in mild:
        b, cost, twr, ts = run_one(R, sc, w, halo_mult=H, label=label)
        if b > best[0]:
            best = (b, f"{label} ({cost}/{twr})")
        if ts > 45.0:
            break
    print(f"\n>>> PEAK UNCONDITIONAL ASYMPTOTIC BOUND: limsup T_f(r)/r >= {best[0]:.5f} ({best[1]}) <<<")
