"""
Fast standalone runner for Wave 2 Twin-Ray Sections 2 & 3 + Internal Shell Analysis:
  1. Exact Skip-1 Jump-Ahead/Backfill Shell Grammar (S_0 < S_2 < S_1 < S_4 < S_3 < S_6 < S_5 ...)
     for K = 3, 5, 7 shells across geometric ratios rho in [1.8 .. 4.5]!
  2. Superlinear Twin-Ray growth: 1.5*r*log2(r+2), 2.0*r*log2(r+2), r^2 up to N=90 (Halo-3x).
  3. Inspect internal permutation structure & 3-AP statistics of each shell in surviving Twin-Ray!
"""

import math
import time
from collections import Counter
from pysat.solvers import Solver
from wave2_twin_moonshot import build_twin_cnf


def test_skip1_shells():
    print("=== 1. Skip-1 Jump-Ahead/Backfill Shell Grammar (S_0 < S_2 < S_1 < S_4 < S_3 < ...) ===")
    for rho in [1.8, 2.0, 2.2, 2.5, 2.8, 3.0, 3.3, 3.5, 4.0]:
        for s0_end in [1, 2, 3]:
            shells = [(0, s0_end)]
            cur = s0_end
            for k in range(1, 9):
                nxt = max(cur + 2, int(round((cur + 1) * rho)) - 1)
                shells.append((cur + 1, nxt))
                cur = nxt
                if cur > 160:
                    break
            res = []
            for K in [3, 5, 7]:
                if K > len(shells):
                    break
                order_idx = [0]
                for j in range(1, K, 2):
                    order_idx.append(j + 1)
                    order_idx.append(j)
                used_shells = [shells[i] for i in order_idx]
                N = max(hi for _, hi in used_shells)
                if N > 130:
                    break
                t0 = time.time()
                clauses, var, nv = build_twin_cnf(N, shell_blocks=used_shells)
                with Solver(name="cadical195", bootstrap_with=clauses) as s:
                    sat = s.solve()
                dt = time.time() - t0
                res.append((f"K={K}(N={N})", "SAT" if sat else "UNSAT", f"{dt:.2f}s"))
                if not sat:
                    break
            if res:
                print(f"  rho={rho:.1f}, S0=[0..{s0_end}], shells={shells[:5]}: {res}", flush=True)

    # Also test FLEXIBLE Skip-1 shell grammar: allow solver to CHOOSE shell boundaries
    # or test the exact boundaries seen in our N=60 SAT model: [0..3], [4..10], [11..17], [18..38], [39..60], [61..120]!
    print("\n  Testing observed SAT-extracted shell boundaries extrapolated to K=5, K=7:")
    # Observed at N=60: S0=[0,3], S1=[4,10], S2=[11,17], S3=[18,38], S4=[39,60]
    # Note: S0+S1=[0,10], S2=[11,17] (ratio ~1.7x), S3=[18,38] (ratio ~2.2x), S4=[39,60] (ratio ~1.6x)!
    #Wait: S0=[0,3] (len 4), S1=[4,10] (len 7), S2=[11,17] (len 7), S3=[18,38] (len 21), S4=[39,60] (len 22)!
    # WHOA! Look at the lengths: S1 & S2 have EQUAL length (7, 7), S3 & S4 have EQUAL length (21, 22) -> 3x growth PER PAIR!!
    for ratio_pair in [2.5, 3.0, 3.2, 3.5, 4.0]:
        shells = [(0, 3)]
        L = 7
        cur = 3
        for pair_idx in range(3):
            s_odd = (cur + 1, cur + L)
            cur += L
            s_even = (cur + 1, cur + L)
            cur += L
            shells.append(s_odd)
            shells.append(s_even)
            L = int(round(L * ratio_pair))
        res = []
        for K in [3, 5, 7]:
            order_idx = [0]
            for j in range(1, K, 2):
                order_idx.append(j + 1)
                order_idx.append(j)
            used = [shells[i] for i in order_idx]
            N = max(hi for _, hi in used)
            if N > 150:
                break
            t0 = time.time()
            clauses, var, nv = build_twin_cnf(N, shell_blocks=used)
            with Solver(name="cadical195", bootstrap_with=clauses) as s:
                sat = s.solve()
            dt = time.time() - t0
            res.append((f"K={K}(N={N})", "SAT" if sat else "UNSAT", f"{dt:.2f}s"))
            if not sat:
                break
        print(f"  Equal-Pair Skip-1 (pair_ratio={ratio_pair:.1f}), shells={shells[:7]}: {res}", flush=True)


def test_superlinear_and_inspect():
    print("\n=== 2. Superlinear Twin-Ray Growth (Halo-3x) ===")
    for name, g in [
        ("1.5 * r * log2(r+2)", lambda r: int(math.floor(1.5 * r * math.log2(r + 2)))),
        ("2.0 * r * log2(r+2)", lambda r: int(math.floor(2.0 * r * math.log2(r + 2)))),
        ("r^2", lambda r: r * r),
    ]:
        print(f"  {name}:", flush=True)
        for N in [25, 35, 45, 55, 65, 75, 85]:
            clauses, var, nv = build_twin_cnf(N, g_func=g, halo_mult=3)
            t0 = time.time()
            with Solver(name="cadical195", bootstrap_with=clauses) as s:
                sat = s.solve()
                model = s.get_model() if sat else None
            dt = time.time() - t0
            print(f"    N={N:2d}: {'SAT  ' if sat else 'UNSAT'} (vars={nv:6d}, cl={len(clauses):7d}, {dt:.2f}s)", flush=True)
            if not sat:
                # refine
                for n_t in range(max(10, N - 9), N):
                    cl2, _, _ = build_twin_cnf(n_t, g_func=g, halo_mult=3)
                    with Solver(name="cadical195", bootstrap_with=cl2) as s2:
                        if not s2.solve():
                            print(f"    >>> EXACT Halo-3x Twin-Ray N*({name}) = {n_t} <<<", flush=True)
                            break
                break
            if dt > 20.0:
                break

    print("\n=== 3. Internal Shell Anatomy of Twin-Ray c=3.75 at N=75 ===")
    g = lambda r: int(math.floor(3.75 * r))
    clauses, var, nv = build_twin_cnf(75, g_func=g, halo_mult=1)
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        sat = s.solve()
        if sat:
            mset = set(s.get_model())
            ranks = sorted((sum(1 for j in range(76) if j != i and ((var[(j, i)] in mset) if j < i else (-var[(i, j)] in mset))), i) for i in range(76))
            seq = [x for _, x in ranks]
            print(f"  Full Twin-Ray c=3.75, N=75 order:\n    {seq}")
            # Count internal 3-APs (inc vs dec)
            pos = {x: i for i, x in enumerate(seq)}
            inc3 = dec3 = 0
            for a in range(76):
                for d in range(1, (75 - a) // 2 + 1):
                    pa, pb, pc = pos[a], pos[a + d], pos[a + 2 * d]
                    if pa < pb < pc:
                        inc3 += 1
                    elif pa > pb > pc:
                        dec3 += 1
            print(f"  Internal 3-APs on [0..75]: inc3={inc3}, dec3={dec3}")
            for K in [15, 30, 45, 60]:
                pref = seq[:K]
                print(f"    prefix[:{K:2d}]: max={max(pref):2d}, mod2={dict(sorted(Counter(x%2 for x in pref).items()))}, mod3={dict(sorted(Counter(x%3 for x in pref).items()))}")


if __name__ == "__main__":
    test_skip1_shells()
    test_superlinear_and_inspect()
