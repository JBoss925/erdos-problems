"""
Attack B2: Extract Minimal UNSAT Cores for Bounded-Ratio (|y| > C|x| => x < y)
on Z and N for C = 2, 5/2, 3, and inspect the EXACT combinatorial mechanism
behind N*(C) ~ 10 (C - 1)^2!
"""
import time
from fractions import Fraction
from attack_b_bounded_ratio import solve_bounded_ratio


def shrink_bounded_ratio_core(elts, C_frac, solver_name='cadical195'):
    cur = sorted(set(elts))
    sat, _, _ = solve_bounded_ratio(cur, C_frac, solver_name=solver_name)
    assert not sat, "Initial set must be UNSAT"
    changed = True
    while changed:
        changed = False
        # Try removing largest |x| first
        for x in sorted(cur, key=lambda v: (-abs(v), -v)):
            trial = [y for y in cur if y != x]
            sat, _, _ = solve_bounded_ratio(trial, C_frac, solver_name=solver_name)
            if not sat:
                cur = trial
                changed = True
                break
    return sorted(cur)


def exact_threshold_and_core(C_frac, domain='Z', lo=2, hi=50, extract_core=True):
    # Binary search exact N*
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        elts = list(range(-mid, mid + 1)) if domain == 'Z' else list(range(0, mid + 1))
        sat, _, _ = solve_bounded_ratio(elts, C_frac)
        if sat:
            lo = mid
        else:
            hi = mid
    print(f"\n=== C = {C_frac} ({float(C_frac):.3f}) on {domain}: SAT@{lo}, UNSAT@{hi} ===", flush=True)
    if extract_core and hi <= 55:
        elts = list(range(-hi, hi + 1)) if domain == 'Z' else list(range(0, hi + 1))
        t0 = time.time()
        core = shrink_bounded_ratio_core(elts, C_frac)
        dt = time.time() - t0
        print(f"  Minimal UNSAT core (|S|={len(core)}, {dt:.2f}s): {core}", flush=True)
        # Analyze core structure
        core_set = set(core)
        aps = []
        for i in range(len(core)):
            for j in range(i + 1, len(core)):
                a, b = core[i], core[j]
                d = b - a
                if (b + d) in core_set and (b + 2 * d) in core_set:
                    aps.append((a, b, b + d, b + 2 * d))
        print(f"  Core 4-APs ({len(aps)}):", aps[:20], flush=True)
        return hi, core
    return hi, None


if __name__ == '__main__':
    print("Extracting Exact Thresholds & Minimal UNSAT Cores for Bounded-Ratio...", flush=True)
    # Exact N* for C = 1.5, 2, 2.5, 3 on Z and N
    exact_threshold_and_core(Fraction(3, 2), 'Z', lo=2, hi=15, extract_core=True)
    exact_threshold_and_core(Fraction(2, 1), 'Z', lo=4, hi=20, extract_core=True)
    exact_threshold_and_core(Fraction(5, 2), 'Z', lo=10, hi=25, extract_core=True)
    exact_threshold_and_core(Fraction(3, 1), 'Z', lo=25, hi=45, extract_core=True)

    exact_threshold_and_core(Fraction(3, 2), 'N', lo=2, hi=20, extract_core=True)
    exact_threshold_and_core(Fraction(2, 1), 'N', lo=10, hi=25, extract_core=True)
    exact_threshold_and_core(Fraction(5, 2), 'N', lo=40, hi=55, extract_core=True)
