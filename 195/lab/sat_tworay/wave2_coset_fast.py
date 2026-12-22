"""
Wave 2 Attack 2 (Fast Sweet-Spot RC2 MaxSAT):
  Exact Coset-Averaged limsup T_f(r)/r Push using small-weight harmonic / geometric scales
  (so RC2 doesn't stall on 120-weight stratification!) + Sound Halo Closed-3-AP Pre-Defusal!
"""

import time
from wave2_coset_maxsat import run_rc2_experiment


if __name__ == "__main__":
    print("=== Sweet-Spot Small-Weight Harmonic & Geometric Scale RC2 Sweep ===")
    configs = [
        # Test small R=14, 16, 18, 20, 22, 24 with small integer harmonic weights (max w <= 9) and R/r_max >= 2.5-3.5!
        (14, [2, 3, 4, 5], [6, 3, 2, 1], 3, "R=14 harm [2..5]"),
        (16, [2, 3, 4, 5, 6], [9, 4, 2, 2, 1], 3, "R=16 harm [2..6]"),
        (16, [3, 4, 5, 6], [4, 2, 1, 1], 3, "R=16 harm [3..6]"),
        (18, [2, 3, 4, 6], [9, 4, 2, 1], 3, "R=18 geom [2,3,4,6]"),
        (18, [3, 4, 5, 6, 7], [6, 3, 2, 1, 1], 3, "R=18 harm [3..7]"),
        (20, [2, 3, 4, 5, 6, 7], [9, 4, 2, 2, 1, 1], 3, "R=20 harm [2..7]"),
        (20, [3, 4, 6, 8], [6, 3, 2, 1], 3, "R=20 geom [3,4,6,8]"),
        (22, [3, 4, 6, 8], [6, 3, 2, 1], 3, "R=22 geom [3,4,6,8]"),
        (24, [2, 3, 4, 6, 8], [12, 6, 3, 2, 1], 3, "R=24 geom [2,3,4,6,8]"),
        (24, [3, 4, 6, 8, 10], [8, 5, 2, 1, 1], 3, "R=24 geom [3,4,6,8,10]"),
    ]
    best = (0.0, "")
    for R, sc, w, H, label in configs:
        b, cost, twr = run_rc2_experiment(R, sc, w, halo_mult=H, label=label)
        if b > best[0]:
            best = (b, f"{label} ({cost}/{twr})")
    print(f"\n>>> BEST UNCONDITIONAL ASYMPTOTIC BOUND SO FAR: limsup T_f(r)/r >= {best[0]:.5f} ({best[1]}) <<<")
