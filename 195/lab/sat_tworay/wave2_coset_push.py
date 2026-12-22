"""
Wave 2 Attack 2 (Push Past 3.00+ Unconditional Asymptotic limsup T_f(r)/r!):
  Key insight from task-143:
    CONSECUTIVE scales [r_min .. r_max] with harmonic weights w_r ~ 1/r^2 (small integers!)
    dramatically outperformed gapped scales (2.80328 at R=20 in 3.89s!).
  Here we:
    1. Sweep consecutive scales [2..r_max] and [3..r_max] across R = 16, 20, 24, 28
       with small-integer harmonic (1/r^2), 1/r, and uniform weights!
    2. Inspect the exact extremal order's per-scale excess E*(r)/r to optimize weights!
    3. Test cutting-plane / weight-boosted RC2 to push the unconditional asymptotic bound as high as possible!
"""

import time
from pysat.examples.rc2 import RC2
from wave2_coset_maxsat import build_coset_maxsat_wcnf


def solve_and_inspect(R, scales, weights, halo_mult=3, label=""):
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
        f"  {label:30s} | R={R:2d}, sc={scales[0]}..{scales[-1]}, w={weights} | "
        f"B={cost:4d}/{total_wr:4d} => limsup >= {bound:.5f} ({t_solve:.2f}s)",
        flush=True,
    )
    return bound, cost, total_wr, t_solve


if __name__ == "__main__":
    print("=== 1. Consecutive-Scale Harmonic RC2 Push (Halo-3x) ===")
    tests = [
        # R=18 consecutive
        (18, list(range(2, 10)), [16, 7, 4, 3, 2, 1, 1, 1], "R=18 harm [2..9]"),
        (18, list(range(2, 11)), [16, 7, 4, 3, 2, 1, 1, 1, 1], "R=18 harm [2..10]"),
        # R=20 consecutive
        (20, list(range(2, 10)), [16, 7, 4, 3, 2, 1, 1, 1], "R=20 harm [2..9]"),
        (20, list(range(2, 11)), [16, 7, 4, 3, 2, 1, 1, 1, 1], "R=20 harm [2..10]"),
        (20, list(range(2, 12)), [16, 7, 4, 3, 2, 1, 1, 1, 1, 1], "R=20 harm [2..11]"),
        # Compare 1/r vs 1/r^2 at R=20
        (20, list(range(2, 11)), [5, 3, 3, 2, 2, 1, 1, 1, 1], "R=20 1/r  [2..10]"),
        (20, list(range(3, 11)), [8, 5, 3, 2, 2, 1, 1, 1], "R=20 harm [3..10]"),
        # R=22 consecutive
        (22, list(range(2, 11)), [16, 7, 4, 3, 2, 1, 1, 1, 1], "R=22 harm [2..10]"),
        (22, list(range(2, 12)), [16, 7, 4, 3, 2, 1, 1, 1, 1, 1], "R=22 harm [2..11]"),
        # R=24 consecutive
        (24, list(range(2, 12)), [16, 7, 4, 3, 2, 1, 1, 1, 1, 1], "R=24 harm [2..11]"),
        (24, list(range(2, 13)), [16, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1], "R=24 harm [2..12]"),
    ]
    best = (0.0, "")
    for R, sc, w, label in tests:
        b, cost, twr, ts = solve_and_inspect(R, sc, w, halo_mult=3, label=label)
        if b > best[0]:
            best = (b, f"{label} ({cost}/{twr})")
        if ts > 60.0:
            print("  (stopping sweep: single instance > 60s)", flush=True)
            break
    print(f"\n>>> PEAK UNCONDITIONAL ASYMPTOTIC BOUND: limsup T_f(r)/r >= {best[0]:.5f} ({best[1]}) <<<")
