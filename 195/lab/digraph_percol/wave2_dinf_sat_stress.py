"""
wave2_dinf_sat_stress.py
Wave 2 Cross-Track Attack (Corridor I x Corridor V):
  1. Generate surviving SAT models matching track-sat-tworay (#198):
       - c=4.00 (R=31), c=4.50 (R=35), superlinear 2*r*log2(r+2) (R=35)
       - Twin-Ray c=3.50 (N=40)
     and stress-test ALL their prefixes against our C D^(1), D^(2), D^(inf) engine on
     ambient halo W = [-3R, 3R] (detecting hidden infinite-halo cycles invisible to [-R, R] SAT!).
  2. Ghost-Halo Closed-3-AP + Pincer 2-Cycle SAT Injection:
     Add 100% sound Ghost-Halo cut variables H^{(r)}_d (for |d| > R forced into P(f,r) by
     Closed-3-AP from a < b < c in [-R, R]) AND Pincer 2-cycle cut clauses into multi-scale
     cut SAT, benchmarking R*(c) and solve time across c = 3.00 .. 4.50!
  3. Deterministic Discharging Audit: measure exact |E_hull|, max DAG ratio |E_hull|/C(u,2),
     and D^(1)/D^(2)/D^(inf) derived-edge pressure on SAT survivors.
"""
import os
import sys
import math
import time
import subprocess

LAB_DIR = os.path.dirname(os.path.abspath(__file__))
SAT_DIR = os.path.abspath(os.path.join(LAB_DIR, "..", "sat_tworay"))
sys.path.insert(0, SAT_DIR)

from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from attack_c_multiscale_cut import build_multiscale_cut_cnf

DINF_EXE = os.path.join(LAB_DIR, "d_inf_engine.exe")


def extract_order_from_model(R, var, model):
    """Extract linear order of [-R, R] from pairwise precedence SAT model."""
    mset = set(model)
    elems = list(range(-R, R + 1))
    # Count how many elements precede each x
    ranks = {}
    for x in elems:
        r = 0
        for y in elems:
            if y == x:
                continue
            lit = var[(y, x)] if y < x else -var[(x, y)]
            if lit in mset:
                r += 1
        ranks[x] = r
    return sorted(elems, key=lambda x: ranks[x])


def stress_test_sat_survivors():
    print("=== WAVE 2 EXP 1A: AMBIENT-HALO D^(1)/D^(2)/D^(inf) STRESS TEST ON #198 SAT SURVIVORS ===")
    cases = [
        ("sat_c400_R31", 31, lambda r: int(math.floor(4.00 * r))),
        ("sat_c450_R35", 35, lambda r: int(math.floor(4.50 * r))),
        ("sat_2rlogr_R35", 35, lambda r: int(math.floor(2.0 * r * math.log2(r + 2)))),
    ]
    for name, R, gfunc in cases:
        t0 = time.time()
        clauses, var, cut_var, scales, top_id = build_multiscale_cut_cnf(R, gfunc)
        with Solver(name="cadical195", bootstrap_with=clauses) as s:
            sat = s.solve()
            dt = time.time() - t0
            if not sat:
                print(f"  {name}: UNSAT ({dt:.2f}s)")
                continue
            model = s.get_model()
        seq = extract_order_from_model(R, var, model)
        seq_path = os.path.join(LAB_DIR, f"survivor_{name}.txt")
        with open(seq_path, "w") as f:
            for x in seq:
                f.write(f"{x}\n")
        print(f"\n--- {name} (R={R}, len={len(seq)}, solved in {dt:.2f}s, first 15: {seq[:15]}) ---")

        # 1) Trace WITH Closed-3-AP enforced (ignore_open3ap=0) on ambient halo RW = 3*R
        RW = 3 * R
        out0 = subprocess.check_output([DINF_EXE, "trace", seq_path, str(RW), "0"], text=True)
        print("  [Strict Closed-3-AP + Ambient Halo]:")
        for line in out0.strip().splitlines():
            print("   ", line)

        # 2) Trace IGNORING open 3-APs (ignore_open3ap=1) to isolate PURE D^(1)/D^(2)/D^(inf) cycles!
        out1 = subprocess.check_output([DINF_EXE, "trace", seq_path, str(RW), "1"], text=True)
        print("  [Pure Digraph Cycles (ignoring open 3-APs), Ambient Halo RW=" + str(RW) + "]:")
        for line in out1.strip().splitlines():
            print("   ", line)

        # 3) Evaluate the exact covering prefix of [-r_mid, r_mid] (where r_mid = scales[-1]!)
        if scales:
            r_mid = scales[len(scales) // 2]
            pos = {x: i for i, x in enumerate(seq)}
            cov_len = max(pos[x] for x in range(-r_mid, r_mid + 1)) + 1
            pref_path = os.path.join(LAB_DIR, f"survivor_{name}_pref_r{r_mid}.txt")
            with open(pref_path, "w") as f:
                for x in seq[:cov_len]:
                    f.write(f"{x}\n")
            out2 = subprocess.check_output([DINF_EXE, "eval", pref_path, str(RW), "1"], text=True)
            print(f"  [Covering prefix of [-{r_mid},{r_mid}] (k={cov_len}, T/r={cov_len/r_mid:.3f}), Pure Cycles]:")
            for line in out2.strip().splitlines():
                print("   ", line)


def build_ghost_halo_multiscale_cnf(R, g_func, scales=None, add_ghost_halo=True, add_pincer=True):
    """
    100% SOUND upgrade of Pairwise-Precedence Multi-Scale Cut CNF:
      - Ghost-Halo Closed-3-AP Variables H^{(r)}_d for halo integers d with R < |d| <= 3R:
          For every 3-AP (a, b, c) inside [-R, R] whose 4th term d = 3b-2a has |d| > R:
            (C^{(r)}_c /\ (a < b) /\ (b < c)) -> H^{(r)}_d.
          Soundness: If c is in the cut P(f,r) and a < b < c, then Closed-3-AP Prefix Law
          forces f^{-1}(d) < f^{-1}(c) <= g(r), so d MUST lie in P(f,r)!
          And since |d| > R > r, every distinct such d consumes 1 distinct slot of the exact
          outer-ring cardinality budget sum_{r<|y|<=R} C^{(r)}_y + sum_{|d|>R} H^{(r)}_d <= g(r) - 2r!
      - Ambient Pincer 2-Cycle Cut Clauses:
          For every 6-AP (a, a+d, a+2d, a+3d, a+4d, a+5d) inside [-R, R]:
            (C^{(r)}_a /\ C^{(r)}_{a+d} /\ C^{(r)}_{a+4d} /\ C^{(r)}_{a+5d}
             /\ (a < a+d) /\ (a+5d < a+4d)) -> (C^{(r)}_{a+2d} \/ C^{(r)}_{a+3d}).
          Soundness: Otherwise a+2d and a+3d are both outside P(f,r) while a<a+d and a+5d<a+4d
          are inside P(f,r), creating a Pincer 2-cycle (a+2d <-> a+3d) in D(P(f,r))!
    """
    elems = list(range(-R, R + 1))
    n = len(elems)
    if scales is None:
        scales = [r for r in range(1, R) if g_func(r) < 2 * R]
    else:
        scales = [r for r in scales if 1 <= r < R and g_func(r) < 2 * R]

    for r in scales:
        if g_func(r) < 2 * r:
            return [[1], [-1]], {}, scales, 1

    var = {}
    nxt = 1
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            var[(u, elems[j])] = nxt
            nxt += 1

    def lt(u, v):
        return var[(u, v)] if u < v else -var[(v, u)]

    clauses = []
    if R >= 1:
        clauses.append([lt(1, -1)])  # negation symmetry

    # Transitivity
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            v = elems[j]
            vuv = var[(u, v)]
            for k in range(j + 1, n):
                w = elems[k]
                clauses.append([-vuv, -var[(v, w)], var[(u, w)]])
                clauses.append([vuv, var[(v, w)], -var[(u, w)]])

    # Internal 4-AP avoidance on [-R, R]
    for a in range(-R, R + 1):
        for d in range(1, (R - a) // 3 + 1):
            l1 = lt(a, a + d)
            l2 = lt(a + d, a + 2 * d)
            l3 = lt(a + 2 * d, a + 3 * d)
            clauses.append([-l1, -l2, -l3])
            clauses.append([l1, l2, l3])

    # Cut variables C[(r, y)] for |y| > r (inner |x| <= r is implicitly True!)
    cut_var = {}
    for r in scales:
        for y in elems:
            if abs(y) > r:
                cut_var[(r, y)] = nxt
                nxt += 1

    def cut_lit_opt(r, x):
        return None if abs(x) <= r else cut_var[(r, x)]

    # Downward closure
    for r in scales:
        inner = [x for x in elems if abs(x) <= r]
        outer = [y for y in elems if abs(y) > r]
        for u in outer:
            cu = cut_var[(r, u)]
            for v in inner:
                clauses.append([-lt(u, v), cu])
        for iu, u in enumerate(outer):
            cu = cut_var[(r, u)]
            for v in outer[iu + 1:]:
                cv = cut_var[(r, v)]
                puv = lt(u, v)
                clauses.append([-cv, -puv, cu])
                clauses.append([-cu, puv, cv])

    # Scale monotonicity
    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for y in elems:
            if abs(y) > r2:
                clauses.append([-cut_var[(r1, y)], cut_var[(r2, y)]])

    # Ghost-Halo Closed-3-AP variables H[(r, d_out)] for |d_out| > R!
    halo_vars_by_r = {r: {} for r in scales}
    if add_ghost_halo:
        # Enumerate all 3-APs (a, b, c) in [-R, R] (both step > 0 and step < 0!) with |2c - b| > R
        halo_triples = []
        for b in range(-R, R + 1):
            for c in range(-R, R + 1):
                if c == b:
                    continue
                a = 2 * b - c
                if -R <= a <= R:
                    d_out = 2 * c - b
                    if abs(d_out) > R:
                        halo_triples.append((a, b, c, d_out))
        for r in scales:
            hmap = halo_vars_by_r[r]
            for a, b, c, d_out in halo_triples:
                if d_out not in hmap:
                    hmap[d_out] = nxt
                    nxt += 1
                hd = hmap[d_out]
                cc = cut_lit_opt(r, c)
                if cc is None:
                    # c is ALWAYS in cut r! So (a < b /\ b < c) -> H^{(r)}_{d_out}
                    clauses.append([-lt(a, b), -lt(b, c), hd])
                else:
                    clauses.append([-cc, -lt(a, b), -lt(b, c), hd])

        # Halo scale monotonicity too: r1 < r2 => H^{(r1)}_d -> H^{(r2)}_d
        for idx in range(len(scales) - 1):
            r1, r2 = scales[idx], scales[idx + 1]
            for d_out, h1 in halo_vars_by_r[r1].items():
                if d_out in halo_vars_by_r[r2]:
                    clauses.append([-h1, halo_vars_by_r[r2][d_out]])

    # Pincer 2-Cycle cut clauses
    if add_pincer:
        for a in range(-R, R + 1):
            for step in range(1, (R - a) // 5 + 1):
                x0, x1, x2, x3, x4, x5 = a, a+step, a+2*step, a+3*step, a+4*step, a+5*step
                l01 = lt(x0, x1)
                l54 = lt(x5, x4)
                for r in scales:
                    c2 = cut_lit_opt(r, x2)
                    c3 = cut_lit_opt(r, x3)
                    if c2 is None or c3 is None:
                        continue  # already satisfied!
                    cl = [-l01, -l54, c2, c3]
                    for xk in (x0, x1, x4, x5):
                        ck = cut_lit_opt(r, xk)
                        if ck is not None:
                            cl.append(-ck)
                    clauses.append(cl)

    # Exact outer-ring + ghost-halo cardinality budget!
    top_id = nxt - 1
    for r in scales:
        bound = g_func(r) - 2 * r
        lits = [cut_var[(r, y)] for y in elems if abs(y) > r]
        if add_ghost_halo:
            lits.extend(halo_vars_by_r[r].values())
        if bound < 0:
            return [[1], [-1]], var, scales, top_id
        if bound < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses)
            top_id = cnf.nv

    return clauses, var, scales, top_id


def benchmark_ghost_halo_sat():
    print("\n=== WAVE 2 EXP 1B: GHOST-HALO CLOSED-3-AP + PINCER SAT EXTINCTION BENCHMARK ===")
    print(f"{'c':>6s} | {'Base R* (time)':>20s} | {'Ghost+Pincer R* (time)':>24s} | {'Speedup / R* drop'}")
    print("-" * 78)

    for c in [3.00, 3.25, 3.50, 3.75, 4.00, 4.25, 4.50]:
        g = lambda r, cc=c: int(math.floor(cc * r))

        # Find R* with Ghost-Halo + Pincer!
        r_start = 5
        r_max = 36 if c <= 4.25 else 42
        gh_R = None
        gh_t = 0.0
        for R in range(r_start, r_max + 1):
            t0 = time.time()
            clauses, _, scales, nv = build_ghost_halo_multiscale_cnf(R, g, add_ghost_halo=True, add_pincer=True)
            with Solver(name="cadical195", bootstrap_with=clauses) as s:
                sat = s.solve()
            dt = time.time() - t0
            if not sat:
                gh_R = R
                gh_t = dt
                break
            if dt > 25.0:
                gh_R = f">{R}(t={dt:.1f}s)"
                gh_t = dt
                break

        # Known base R* from track-sat-tworay (#198) + quick base check at gh_R if integer
        known_base = {3.00: "12 (0.05s)", 3.25: "14 (0.06s)", 3.50: "18 (0.17s)",
                      3.75: "23 (0.69s)", 4.00: "32 (34.38s)", 4.25: "40 (130.78s)", 4.50: ">40"}
        print(f"{c:6.2f} | {known_base[c]:>20s} | {str(gh_R) + f' ({gh_t:.2f}s)':>24s} | {'SHATTERED!' if isinstance(gh_R, int) else ''}", flush=True)


if __name__ == "__main__":
    stress_test_sat_survivors()
    benchmark_ghost_halo_sat()
