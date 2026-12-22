"""
Attack C Deep Analysis:
  1. Superlinear g(r) = floor(r * log2(r+2)) and g(r) = floor(2 * r * log2(r+2)) on Z!
  2. Additive-offset & shifted-start tests: g(r) = floor(c*r + C) and scales r >= r0
     (separating small-r pinching from genuine multi-scale obstruction!).
  3. Minimal scale-set extraction & DRAT proof size check for R*(3.0)=12, R*(3.5)=18, R*(3.75)=23, R*(4.0)=32!
  4. Local statistical diagnostics of surviving SAT models (mod 2, 3, 4 coset balance, sign balance,
     empirical T(r)/r curve, jump-ahead shell structure)!
"""

import math
import time
from collections import Counter
from pysat.solvers import Solver
from attack_c_multiscale_cut import build_multiscale_cut_cnf, solve_multiscale_cut, inspect_model_ranks


def test_superlinear():
    print("=== 1. Superlinear Rank-Modulus Sweep on Z ===")
    for name, g in [
        ("floor(r * log2(r+2))", lambda r: int(math.floor(r * math.log2(r + 2)))),
        ("floor(1.5 * r * log2(r+2))", lambda r: int(math.floor(1.5 * r * math.log2(r + 2)))),
        ("floor(2.0 * r * log2(r+2))", lambda r: int(math.floor(2.0 * r * math.log2(r + 2)))),
        ("floor(c=4.5 * r)", lambda r: int(math.floor(4.5 * r))),
        ("floor(c=5.0 * r)", lambda r: int(math.floor(5.0 * r))),
    ]:
        print(f"\n--- {name} ---")
        for R in [10, 15, 20, 25, 30, 35, 40]:
            sat, model, var, scales, nvars, ncl, tb, ts, _ = solve_multiscale_cut(R, g)
            print(f"  R={R:2d} (scales={len(scales):2d}, vars={nvars:6d}, cl={ncl:7d}): {'SAT  ' if sat else 'UNSAT'} ({ts:.2f}s)", flush=True)
            if not sat:
                # Find exact extinction radius
                lo = max(4, R - 4)
                exact = R
                for r_t in range(lo, R):
                    s2, _, _, _, _, _, _, ts2, _ = solve_multiscale_cut(r_t, g)
                    print(f"    exact check R={r_t:2d}: {'SAT' if s2 else 'UNSAT'} ({ts2:.2f}s)", flush=True)
                    if not s2:
                        exact = r_t
                        break
                print(f"  >>> EXACT EXTINCTION RADIUS for {name}: R* = {exact} <<<")
                break
            if ts > 15.0:
                print("  (stopping sweep: solve time > 15s)")
                break


def test_additive_offsets():
    print("\n=== 2. Additive Offset g(r) = floor(c*r + C) & Shifted-Start r >= r0 Sweep ===")
    # Test c=3.50 with C=0, 1, 2, 3, 4
    for c in [3.50, 3.75]:
        for C in [1, 2, 4]:
            g = lambda r, c=c, C=C: int(math.floor(c * r + C))
            hit = None
            for R in [15, 20, 25, 30, 35]:
                sat, _, _, scales, _, _, _, ts, _ = solve_multiscale_cut(R, g)
                if not sat:
                    # refine
                    exact = R
                    for r_t in range(max(5, R - 4), R):
                        s2, _, _, _, _, _, _, _, _ = solve_multiscale_cut(r_t, g)
                        if not s2:
                            exact = r_t
                            break
                    print(f"  c={c:.2f}, C={C}: UNSAT! R* = {exact} (scales={len(scales)}, {ts:.2f}s)", flush=True)
                    hit = exact
                    break
                if ts > 15.0:
                    print(f"  c={c:.2f}, C={C}: SAT through R={R} ({ts:.2f}s, stopping)", flush=True)
                    hit = -1
                    break
            if hit is None:
                print(f"  c={c:.2f}, C={C}: SAT through R=35", flush=True)

    # Also test skipping small scales r < r0 for c = 3.50 and c = 3.75!
    print("\n  Skipping small scales (r >= r0 only, NO bound on r < r0):")
    for c in [3.50, 3.75]:
        g = lambda r, c=c: int(math.floor(c * r))
        for r0 in [2, 3, 4, 5]:
            hit = None
            for R in [18, 22, 26, 30, 35]:
                scales = [r for r in range(r0, R) if g(r) < 2 * R]
                if not scales:
                    continue
                sat, _, _, _, _, _, _, ts, _ = solve_multiscale_cut(R, g, scales=scales)
                if not sat:
                    print(f"    c={c:.2f}, r>={r0}: UNSAT at R={R} (scales={scales[0]}..{scales[-1]}, {ts:.2f}s)", flush=True)
                    hit = R
                    break
                if ts > 15.0:
                    print(f"    c={c:.2f}, r>={r0}: SAT at R={R} ({ts:.2f}s, stopping)", flush=True)
                    hit = -1
                    break
            if hit is None:
                print(f"    c={c:.2f}, r>={r0}: SAT through R=35", flush=True)


def test_drat_and_minimal_scales():
    print("\n=== 3. DRAT Proof Certificate & Minimal Scale-Set Extraction ===")
    for c, R_star in [(3.00, 12), (3.25, 14), (3.50, 18), (3.75, 23)]:
        g = lambda r, c=c: int(math.floor(c * r))
        all_scales = [r for r in range(1, R_star) if g(r) < 2 * R_star]
        # Shrink scales greedily!
        active = list(all_scales)
        for r in list(active):
            cand = [x for x in active if x != r]
            if not cand:
                continue
            sat, _, _, _, _, _, _, _, _ = solve_multiscale_cut(R_star, g, scales=cand)
            if not sat:
                active = cand

        # Extract DRAT proof with cadical195!
        clauses, var, _, _, top_id = build_multiscale_cut_cnf(R_star, g, scales=active)
        t0 = time.time()
        with Solver(name="cadical195", bootstrap_with=clauses, with_proof=True) as s:
            sat = s.solve()
            assert not sat
            proof = s.get_proof()
        dt = time.time() - t0
        # Save DIMACS + DRAT proof for R*(3.00)=12 and R*(3.50)=18 and R*(3.75)=23!
        cnf_path = f"195/lab/sat_tworay/cert_c{int(round(c*100))}_R{R_star}.cnf"
        drat_path = f"195/lab/sat_tworay/cert_c{int(round(c*100))}_R{R_star}.drat"
        with open(cnf_path, "w") as f:
            f.write(f"p cnf {top_id} {len(clauses)}\n")
            for cl in clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        with open(drat_path, "w") as f:
            for line in proof:
                f.write(line + "\n")
        print(
            f"  c={c:.2f}, R*={R_star}: minimal scales={active} (from {len(all_scales)}), "
            f"vars={top_id}, clauses={len(clauses)}, DRAT lines={len(proof)} ({dt:.2f}s)"
        )


def inspect_surviving_models():
    print("\n=== 4. Statistical Diagnostics of Surviving SAT Models ===")
    for name, c, R in [
        ("Near-Extinction c=4.00, R=31", 4.00, 31),
        ("Linear c=4.50, R=35", 4.50, 35),
        ("Superlinear 2*r*log2(r+2), R=35", None, 35),
    ]:
        if c is not None:
            g = lambda r, c=c: int(math.floor(c * r))
        else:
            g = lambda r: int(math.floor(2.0 * r * math.log2(r + 2)))
        sat, model, var, scales, _, _, _, ts, _ = solve_multiscale_cut(R, g)
        if not sat:
            print(f"  {name}: UNSAT!")
            continue
        seq, max_ratio, ratios = inspect_model_ranks(R, model, var, g)
        print(f"\n  {name} (SAT in {ts:.2f}s, len={len(seq)}, max T_R(r)/r={max_ratio:.3f}):")
        print(f"    First 25 elements: {seq[:25]}")
        # Check prefix statistics at K = len(seq)//3, len(seq)//2
        for frac_name, K in [("first 1/3", len(seq) // 3), ("first 1/2", len(seq) // 2), ("first 2/3", 2 * len(seq) // 3)]:
            pref = seq[:K]
            pos_cnt = sum(1 for x in pref if x >= 0)
            neg_cnt = K - pos_cnt
            c2 = Counter(x % 2 for x in pref)
            c3 = Counter(x % 3 for x in pref)
            c4 = Counter(x % 4 for x in pref)
            max_abs = max(abs(x) for x in pref)
            print(
                f"    {frac_name} (K={K:2d}, max|x|={max_abs:2d}): "
                f"+/-=({pos_cnt}/{neg_cnt}), mod2={dict(sorted(c2.items()))}, "
                f"mod3={dict(sorted(c3.items()))}, mod4={dict(sorted(c4.items()))}"
            )
        # Print T_R(r)/r at selected radii
        sel = [(r, tr, f"{rat:.2f}") for r, tr, _, rat in ratios if r in [1, 2, 3, 5, 8, 10, 12, 15, 20, 25, 30]]
        print(f"    T_R(r) profile (r, T_R(r), T/r): {sel}")


if __name__ == "__main__":
    test_superlinear()
    test_additive_offsets()
    test_drat_and_minimal_scales()
    inspect_surviving_models()
