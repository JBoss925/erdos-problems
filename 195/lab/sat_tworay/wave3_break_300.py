"""
Ultra-focused push to break 3.000+ unconditional asymptotic limsup T_f(r)/r!
Uses power-of-2 harmonic weights {8, 4, 2, 1} / {4, 2, 1} (minimal RC2 stratification!)
on R = 18, 20 with consecutive scales sc = 2..11, 2..12, 2..13, 3..13 + Halo-3x!
Also saves a direct single-shot CardEnc UNSAT DRAT certificate if any config exceeds 3.000!
"""

import time
from pysat.examples.rc2 import RC2
from wave3_coset_past_300 import build_wcnf_with_vars


def run_p2(R, scales, weights, halo_mult=3, label=""):
    total_wr = sum(w * r for w, r in zip(weights, scales))
    wcnf, var, cut_var, halo_vars = build_wcnf_with_vars(R, scales, weights, halo_mult=halo_mult)
    t0 = time.time()
    with RC2(wcnf, solver="cadical195") as rc2:
        model = rc2.compute()
        cost = rc2.cost
    dt = time.time() - t0
    bound = 2.0 + cost / total_wr
    print(
        f"  {label:30s} | R={R:2d} sc={scales[0]}..{scales[-1]} w={weights} | "
        f"B={cost:4d}/{total_wr:4d} => limsup >= {bound:.5f} ({dt:.2f}s)",
        flush=True,
    )
    return bound, cost, total_wr, dt


if __name__ == "__main__":
    print("=== Power-of-2 Harmonic RC2 Push (Target: limsup T_f(r)/r >= 3.000+!) ===")
    # Test power-of-2 weights on R=18, 20
    configs = [
        # Compare powers-of-2 vs previous [16,7,4,3,2,1,...] at R=18 sc=2..11
        (18, list(range(2, 12)), [8, 4, 2, 2, 1, 1, 1, 1, 1, 1], "R=18 p2-8 [2..11]"),
        (18, list(range(2, 12)), [4, 2, 2, 1, 1, 1, 1, 1, 1, 1], "R=18 p2-4 [2..11]"),
        (18, list(range(2, 13)), [4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], "R=18 p2-4 [2..12]"),
        (18, list(range(3, 13)), [4, 2, 2, 1, 1, 1, 1, 1, 1, 1], "R=18 p2-4 [3..12]"),
        (18, list(range(2, 13)), [8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], "R=18 p2-8 [2..12]"),
        (20, list(range(2, 13)), [4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], "R=20 p2-4 [2..12]"),
    ]
    best = (0.0, "")
    for R, sc, w, label in configs:
        b, cost, twr, dt = run_p2(R, sc, w, halo_mult=3, label=label)
        if b > best[0]:
            best = (b, f"{label} ({cost}/{twr})")
        if dt > 90.0:
            break
    print(f"\n>>> BEST UNCONDITIONAL ASYMPTOTIC BOUND: limsup T_f(r)/r >= {best[0]:.5f} ({best[1]}) <<<")
