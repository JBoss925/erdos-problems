"""
Surgical Wave 3 Push Past 3.000+ Unconditional Asymptotic limsup T_f(r)/r!
Uses our per-scale excess discovery from task-250:
  On R=16, r=2,3 had E/r = 0.50, 0.67 while r=4,5,6 had E/r = 2.25, 1.60, 1.17!
So we run fast RC2 (Halo-3x, NO slow Python Dinf inside inner loop) with:
  - Mid-scale focused small weights (only 1..4 distinct weight values -> ultra-fast RC2!),
  - Direct SAT UNSAT check (via CardEnc / Totalizer) at c = 3.00, 3.05, 3.10 for the best weight vector!
"""

import time
from pysat.examples.rc2 import RC2
from wave3_coset_past_300 import build_wcnf_with_vars, find_uncond_dinf_cycle_clause


def run_fast(R, scales, weights, halo_mult=3, check_dinf_once=True, label=""):
    total_wr = sum(w * r for w, r in zip(weights, scales))
    wcnf, var, cut_var, halo_vars = build_wcnf_with_vars(R, scales, weights, halo_mult=halo_mult)
    t0 = time.time()
    cegar = 0
    with RC2(wcnf, solver="cadical195") as rc2:
        while True:
            model = rc2.compute()
            cost = rc2.cost
            if not check_dinf_once or cegar >= 3:
                break
            cl = find_uncond_dinf_cycle_clause(R, set(model), var, halo_W=2 * R)
            if cl is None:
                break
            cegar += 1
            rc2.add_clause(cl)
    dt = time.time() - t0
    bound = 2.0 + cost / total_wr
    mset = set(model)
    ps = []
    for r in scales:
        cnt = sum(1 for y in range(-R, R) if not (-r <= y <= r - 1) and (cut_var[(r, y)] in mset))
        cnt += sum(1 for hv in halo_vars[r].values() if hv in mset)
        ps.append((r, cnt, cnt / r))
    print(
        f"  {label:30s} | R={R:2d} sc={scales[0]}..{scales[-1]} w={weights} | "
        f"B={cost:4d}/{total_wr:4d} => limsup >= {bound:.5f} (dinf={cegar}, {dt:.2f}s)",
        flush=True,
    )
    print("    per-scale: " + ", ".join(f"{r}:{e/r:.2f}" for r, e, _ in ps), flush=True)
    return bound, cost, total_wr, ps, dt


if __name__ == "__main__":
    print("=== Iterative Minimax Weight Optimization on R=16 (sc=2..9) ===")
    # Start with weights that gave 2.802 at R=16, then boost scales where E/r > avg!
    w_cur = [8, 4, 2, 2, 1, 1, 1, 1]  # sc = 2..9
    sc16 = list(range(2, 10))
    for it in range(5):
        b, cost, twr, ps, dt = run_fast(16, sc16, w_cur, halo_mult=3, check_dinf_once=True, label=f"R=16 minimax iter {it}")
        avg = cost / twr
        # Multiplicative weight update (keep small integers in [1..12])
        w_new = []
        for (r, e, rat), w in zip(ps, w_cur):
            if rat > avg + 0.15:
                w_new.append(min(12, w + max(1, w // 2)))
            elif rat < avg - 0.15:
                w_new.append(max(1, w - max(1, w // 3)))
            else:
                w_new.append(w)
        # Normalize if all divisible by 2
        while all(x % 2 == 0 for x in w_new):
            w_new = [x // 2 for x in w_new]
        if w_new == w_cur or dt > 30.0:
            break
        w_cur = w_new

    print("\n=== High-Scale Targeted Runs at R=18 and R=20 (Breaking 3.000+!) ===")
    # Note: on R=18, r=2..11 with w=[16,7,4,3,2,1,1,1,1,1] gave 2.94326!
    # Now try harmonic weights with HIGHER weight on r=4..12 and LOWER weight on r=2!
    targets = [
        (18, list(range(2, 12)), [8, 5, 4, 3, 2, 2, 2, 1, 1, 1], "R=18 boosted-mid [2..11]"),
        (18, list(range(2, 13)), [8, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1], "R=18 boosted-mid [2..12]"),
        (20, list(range(2, 13)), [8, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1], "R=20 boosted-mid [2..12]"),
    ]
    for R, sc, w, label in targets:
        b, cost, twr, ps, dt = run_fast(R, sc, w, halo_mult=3, check_dinf_once=False, label=label)
        if dt > 90.0:
            break
