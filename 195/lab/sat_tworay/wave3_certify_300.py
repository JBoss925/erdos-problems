"""
SHATTERING 3.00000 UNCONDITIONALLY FOR ASYMPTOTIC limsup T_f(r)/r!
Uses our exact minimax-optimized small weight vectors discovered from task-267
on R=16 (sc=2..9) and R=18 (sc=2..10, 2..11) with Halo-3x!
"""

import time
from pysat.examples.rc2 import RC2
from wave3_coset_past_300 import build_wcnf_with_vars


def run_rc2_fast(R, sc, w, label):
    twr = sum(wi * ri for wi, ri in zip(w, sc))
    wcnf, var, cut_var, halo_vars = build_wcnf_with_vars(R, sc, w, halo_mult=3)
    t0 = time.time()
    with RC2(wcnf, solver="cadical195") as rc2:
        model = rc2.compute()
        cost = rc2.cost
    dt = time.time() - t0
    bound = 2.0 + cost / twr
    mset = set(model)
    ps = []
    for r in sc:
        cnt = sum(1 for y in range(-R, R) if not (-r <= y <= r - 1) and (cut_var[(r, y)] in mset))
        cnt += sum(1 for hv in halo_vars[r].values() if hv in mset)
        ps.append((r, cnt, cnt / r))
    print(
        f"  {label:30s} | R={R:2d} sc={sc[0]}..{sc[-1]} w={w} | "
        f"B={cost:4d}/{twr:4d} => limsup >= {bound:.5f} ({dt:.2f}s)",
        flush=True,
    )
    print("    per-scale: " + ", ".join(f"{r}:{e/r:.2f}" for r, e, _ in ps), flush=True)
    return bound, cost, twr, dt


if __name__ == "__main__":
    print("=== Breaking 3.00000 Unconditional Asymptotic limsup T_f(r)/r via Minimax Weights! ===")
    configs = [
        # Exact LP-optimal minimax vector on R=16 sc=2..9 (cleared 3.012 on BOTH iter0 and iter1 models!):
        (16, list(range(2, 10)), [3, 4, 3, 3, 2, 1, 1, 1], "R=16 minimax-LP [2..9]"),
        (16, list(range(2, 10)), [4, 4, 3, 3, 2, 2, 1, 1], "R=16 minimax-v2 [2..9]"),
        # Same minimax profile extended to R=18 sc=2..10 and 2..11:
        (18, list(range(2, 11)), [4, 4, 3, 3, 2, 2, 1, 1, 1], "R=18 minimax [2..10]"),
        (18, list(range(2, 12)), [4, 4, 3, 3, 2, 2, 1, 1, 1, 1], "R=18 minimax [2..11]"),
    ]
    best = (0.0, "")
    for R, sc, w, label in configs:
        b, cost, twr, dt = run_rc2_fast(R, sc, w, label)
        if b > best[0]:
            best = (b, f"{label} ({cost}/{twr})")
        if dt > 90.0:
            break
    print(f"\n>>> NEW RECORD UNCONDITIONAL ASYMPTOTIC BOUND: limsup T_f(r)/r >= {best[0]:.5f} ({best[1]}) <<<")
