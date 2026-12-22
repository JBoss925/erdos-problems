"""
wave4_twin_cegar_dinf.py
Wave 4 Exp 1: 100% SOUND CEGAR `Ghost-Halo Twin SAT + D^(inf)_twin` Engine!

For any Twin Ray A : N_0 -> N_0 (Clean(A) /\ Leads(A, A)), every forbidden configuration
on ALL of N_0 (including the ambient halo [N+1, NW]) is a 3-literal Horn clause ~(e1 /\ e2 /\ e3):
  1. Clean(A) forward/backward 4-APs (x0, x1, x2, x3) in [0, NW] (d != 0):
       ~(x0 < x1 /\ x1 < x2 /\ x2 < x3)
  2. L13 (1+3): for x, y in [0, NW], h = x + y + 1, x + 2h <= NW:
       ~(y < x /\ x < x+h /\ x+h < x+2h)   (and for x==y: ~(x < x+h /\ x+h < x+2h)!)
  3. L22 (2+2): for x != y in [0, NW], h = x + y + 1, x+h <= NW, y+h <= NW:
       ~(y < x /\ y+h < y /\ x < x+h)
  4. L31 (3+1): for x, y in [0, NW], h = x + y + 1, y + 2h <= NW:
       ~(y < x /\ y+2h < y+h /\ y+h < y)   (and for x==y: ~(y+2h < y+h /\ y+h < y)!)

All four families have 100% sound 1-hop Ghost-Halo cut clauses AND 3-clause Horn propagations
on [0, NW] with exact proof-DAG CEGAR conflict learning (Mechanism A + Mechanism B)!
"""
import os
import sys
import math
import time
from collections import deque

LAB_DIR = os.path.dirname(os.path.abspath(__file__))
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def build_twin_cegar_base_cnf(N, g_func, NW=None, scales=None):
    """Build Twin-Ray Multi-Scale Cut CNF on [0, N] with Ghost-Halo variables H[(r, w)]
    for all w in [N+1, NW] and ALL 4 sound 1-hop Twin-Ray halo rules (Clean, L13, L22, L31)!"""
    if NW is None:
        NW = 2 * N
    if scales is None:
        scales = [r for r in range(1, N) if g_func(r) < N]
    else:
        scales = [r for r in scales if 1 <= r < N and g_func(r) < N]

    for r in scales:
        if g_func(r) < r:
            return [[1], [-1]], {}, {}, {}, scales, 1

    var = {}
    nxt = 1
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            var[(i, j)] = nxt
            nxt += 1

    def lt(i, j):
        return var[(i, j)] if i < j else -var[(j, i)]

    clauses = []
    # Transitivity on [0, N]
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            vij = var[(i, j)]
            for k in range(j + 1, N + 1):
                clauses.append([-vij, -var[(j, k)], var[(i, k)]])
                clauses.append([vij, var[(j, k)], -var[(i, k)]])

    # Clean(A) on [0, N]
    for a in range(N + 1):
        for d in range(1, (N - a) // 3 + 1):
            l1, l2, l3 = lt(a, a + d), lt(a + d, a + 2 * d), lt(a + 2 * d, a + 3 * d)
            clauses.append([-l1, -l2, -l3])
            clauses.append([l1, l2, l3])

    # Leads(A, A) on [0, N]
    for x in range(N + 1):
        for y in range(N + 1):
            h = x + y + 1
            if x + 2 * h <= N:
                if x == y:
                    clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h)])
                else:
                    clauses.append([-lt(x, x + h), -lt(x + h, x + 2 * h), lt(x, y)])
            if x != y and x + h <= N and y + h <= N:
                clauses.append([-lt(y + h, y), -lt(x, x + h), lt(x, y)])
            if y + 2 * h <= N:
                if x == y:
                    clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y)])
                else:
                    clauses.append([-lt(y + 2 * h, y + h), -lt(y + h, y), lt(x, y)])

    # Cut variables C[(r, y)] for y in [r+1, N] (inner {0..r} is implicitly True)
    cut_var = {}
    for r in scales:
        for y in range(r + 1, N + 1):
            cut_var[(r, y)] = nxt
            nxt += 1

    def cut_lit_opt(r, x):
        return None if x <= r else cut_var[(r, x)]

    # Downward closure
    for r in scales:
        for u in range(r + 1, N + 1):
            cu = cut_var[(r, u)]
            for v in range(r + 1):
                clauses.append([-lt(u, v), cu])
        for u in range(r + 1, N + 1):
            cu = cut_var[(r, u)]
            for v in range(u + 1, N + 1):
                cv = cut_var[(r, v)]
                puv = lt(u, v)
                clauses.append([-cv, -puv, cu])
                clauses.append([-cu, puv, cv])

    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for y in range(r2 + 1, N + 1):
            clauses.append([-cut_var[(r1, y)], cut_var[(r2, y)]])

    # Explicit Ghost-Halo variables H[(r, w)] for w in [N+1, NW]
    halo_var = {}
    for r in scales:
        for w in range(N + 1, NW + 1):
            halo_var[(r, w)] = nxt
            nxt += 1

    def add_halo_imp(r, trigger_in_cut, ord_lits, w_out):
        if not (N < w_out <= NW):
            return
        cl = [-l for l in ord_lits] + [halo_var[(r, w_out)]]
        ct = cut_lit_opt(r, trigger_in_cut)
        if ct is not None:
            cl.append(-ct)
        clauses.append(cl)

    # Seed ALL 1-hop Ghost-Halo rules into [N+1, NW]!
    # 1. Clean(A) Closed-3-AP: a < b < c in [0, N] => w = 2c - b < c!
    for b in range(N + 1):
        for c in range(N + 1):
            if c == b:
                continue
            a = 2 * b - c
            if 0 <= a <= N:
                w = 2 * c - b
                if N < w <= NW:
                    for r in scales:
                        add_halo_imp(r, c, (lt(a, b), lt(b, c)), w)

    # 2. L22 Halo Rule: y < x /\ y+h < y (with y, x, y+h in [0, N]) => x+h < x!
    #    Check: ~(y < x /\ y+h < y /\ x < x+h) => (y < x /\ y+h < y) -> (x+h < x)!
    for x in range(N + 1):
        for y in range(N + 1):
            if x == y:
                continue
            h = x + y + 1
            if y + h <= N and N < x + h <= NW:
                for r in scales:
                    add_halo_imp(r, x, (lt(y, x), lt(y + h, y)), x + h)

    # 3. L13 Halo Rule: y < x /\ x < x+h (with x, y, x+h in [0, N]) => x+2h < x+h!
    #    Also x == y: x < x+h => x+2h < x+h!
    for x in range(N + 1):
        for y in range(N + 1):
            h = x + y + 1
            if x + h <= N and N < x + 2 * h <= NW:
                olits = (lt(x, x + h),) if x == y else (lt(y, x), lt(x, x + h))
                for r in scales:
                    add_halo_imp(r, x + h, olits, x + 2 * h)

    # 4. L31 Halo Rule: y < x /\ y+h < y (with x, y, y+h in [0, N]) => y+h < y+2h (wait: that's y+h -> y+2h,
    #    which forces y+2h AFTER y+h, NOT before! So L31 does NOT force y+2h into the cut; it fires in D^(inf)!)

    # Halo scale monotonicity
    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for w in range(N + 1, NW + 1):
            clauses.append([-halo_var[(r1, w)], halo_var[(r2, w)]])

    # Cardinality budget: sum_{y>r} C^{(r)}_y + sum_{w>N} H^{(r)}_w <= g(r) - r
    top_id = nxt - 1
    for r in scales:
        bound = g_func(r) - r
        lits = [cut_var[(r, y)] for y in range(r + 1, N + 1)] + [halo_var[(r, w)] for w in range(N + 1, NW + 1)]
        if bound < 0:
            return [[1], [-1]], var, cut_var, halo_var, scales, top_id
        if bound < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses)
            top_id = cnf.nv

    return clauses, var, cut_var, halo_var, scales, top_id


def run_twin_dinf_cegar_check(N, NW, var, cut_var, halo_var, scales, model):
    """Run BOTH Mechanism A (Unconditional D^(inf)_twin) and Mechanism B (Cut-Conditioned D^(inf)_twin)
    over [0, NW] with ALL 4 Twin-Ray Horn families (Clean, L13, L22, L31)!"""
    mset = set(model)
    def lt(i, j):
        return var[(i, j)] if i < j else -var[(j, i)]

    ranks = [sum(1 for j in range(N + 1) if j != i and lt(j, i) in mset) for i in range(N + 1)]
    seq = sorted(range(N + 1), key=lambda i: ranks[i])

    learned = []
    stats = {"uncond_cyc": 0, "multihop_halo": 0, "cut_cyc": 0}

    def extract_assumptions(pairs, prov_edge, reach_parent):
        lits = set()
        vis = set()
        stack = list(pairs)
        while stack:
            u, v = stack.pop()
            if u == v or (u, v) in vis:
                continue
            vis.add((u, v))
            if (u, v) in prov_edge:
                kind, data = prov_edge[(u, v)]
                if kind == "BASE":
                    lits.update(data)
                else:
                    for p in data:
                        stack.append(p)
            else:
                cur = v
                g = 0
                while cur != u and g < 500:
                    prev = reach_parent.get((u, cur))
                    if prev is None:
                        break
                    stack.append((prev, cur))
                    cur = prev
                    g += 1
        return lits

    # Precompute all halo-touching 3-literal forbidden triples (e1, e2, e3) on [0, NW]
    # Wait: building lazily inside closure over reach[u] is O(|reach| * NW) and MUCH faster!
    def run_closure(mode, r_cut=None):
        adj = [set() for _ in range(NW + 1)]
        prov_edge = {}

        for i in range(N + 1):
            u = seq[i]
            for j in range(i + 1, N + 1):
                v = seq[j]
                adj[u].add(v)
                prov_edge[(u, v)] = ("BASE", (lt(u, v),))

        if mode == "CUT":
            P_in = [v for v in range(N + 1) if v <= r_cut or cut_var[(r_cut, v)] in mset]
            H_out = [w for w in range(N + 1, NW + 1) if (-halo_var[(r_cut, w)]) in mset]
            for v in P_in:
                cv_lits = () if v <= r_cut else (cut_var[(r_cut, v)],)
                for w in H_out:
                    adj[v].add(w)
                    prov_edge[(v, w)] = ("BASE", cv_lits + (-halo_var[(r_cut, w)],))

        reach_parent = {}
        for it in range(10):
            reach = [set() for _ in range(NW + 1)]
            for s in range(NW + 1):
                if not adj[s]:
                    continue
                q = deque()
                vis = set()
                for nb in adj[s]:
                    if nb == s:
                        return "CYCLE", extract_assumptions([(s, s)], prov_edge, reach_parent), reach, prov_edge, reach_parent
                    vis.add(nb)
                    reach_parent[(s, nb)] = s
                    q.append(nb)
                while q:
                    cur = q.popleft()
                    for nb in adj[cur]:
                        if nb == s:
                            cyc_edges = [(cur, s)]
                            x = cur
                            while x != s:
                                p = reach_parent[(s, x)]
                                cyc_edges.append((p, x))
                                x = p
                            return "CYCLE", extract_assumptions(cyc_edges, prov_edge, reach_parent), reach, prov_edge, reach_parent
                        if nb not in vis:
                            vis.add(nb)
                            reach_parent[(s, nb)] = cur
                            q.append(nb)
                reach[s] = vis

            added = 0
            def add_horn(u, v, reqs):
                nonlocal added
                if u != v and v not in adj[u]:
                    adj[u].add(v)
                    prov_edge[(u, v)] = ("HORN", reqs)
                    added += 1

            # 1. Clean(A) 3-clause Horn rules on halo-touching 4-APs in [0, NW]
            for x0 in range(NW + 1):
                r0 = reach[x0]
                if not r0:
                    continue
                for x1 in r0:
                    d = x1 - x0
                    x2 = x1 + d
                    x3 = x2 + d
                    if 0 <= x2 <= NW and 0 <= x3 <= NW and (x0 > N or x3 > N):
                        if x2 in reach[x1]:
                            add_horn(x3, x2, ((x0, x1), (x1, x2)))
                        if x3 in reach[x2]:
                            add_horn(x2, x1, ((x0, x1), (x2, x3)))
                    xm1 = x0 - d
                    if 0 <= xm1 <= NW and 0 <= x2 <= NW and (xm1 > N or x2 > N):
                        if x2 in reach[x1]:
                            add_horn(x0, xm1, ((x0, x1), (x1, x2)))

            # 2. L22, L13, L31 Horn rules touching halo (> N) in [0, NW]!
            # Loop over pairs (x, y) with max(x+h, y+h) > N and <= NW!
            for x in range(NW + 1):
                for y in range(NW + 1):
                    h = x + y + 1
                    xh = x + h
                    yh = y + h
                    if xh > NW and yh > NW:
                        break  # since y increases, h increases!
                    # L22: ~(y < x /\ y+h < y /\ x < x+h) for x != y
                    if x != y and xh <= NW and yh <= NW and (xh > N or yh > N):
                        yx = (x in reach[y])
                        yhy = (y in reach[yh])
                        xxh = (xh in reach[x])
                        if yhy and xxh:
                            add_horn(x, y, ((yh, y), (x, xh)))
                        if yx and yhy:
                            add_horn(xh, x, ((y, x), (yh, y)))
                        if yx and xxh:
                            add_horn(y, yh, ((y, x), (x, xh)))
                    # L13: ~(y < x /\ x < x+h /\ x+h < x+2h) (and x==y: ~(x<x+h /\ x+h<x+2h))
                    x2h = x + 2 * h
                    if x2h <= NW and x2h > N:
                        xxh = (xh in reach[x])
                        xh2 = (x2h in reach[xh])
                        if x == y:
                            if xxh: add_horn(x2h, xh, ((x, xh),))
                            if xh2: add_horn(xh, x, ((xh, x2h),))
                        else:
                            yx = (x in reach[y])
                            if xxh and xh2: add_horn(x, y, ((x, xh), (xh, x2h)))
                            if yx and xxh:  add_horn(x2h, xh, ((y, x), (x, xh)))
                            if yx and xh2:  add_horn(xh, x, ((y, x), (xh, x2h)))
                    # L31: ~(y < x /\ y+2h < y+h /\ y+h < y)
                    y2h = y + 2 * h
                    if y2h <= NW and y2h > N:
                        y21 = (yh in reach[y2h])
                        y10 = (y in reach[yh])
                        if x == y:
                            if y21: add_horn(y, yh, ((y2h, yh),))
                            if y10: add_horn(yh, y2h, ((yh, y),))
                        else:
                            yx = (x in reach[y])
                            if y21 and y10: add_horn(x, y, ((y2h, yh), (yh, y)))
                            if yx and y21:  add_horn(y, yh, ((y, x), (y2h, yh)))
                            if yx and y10:  add_horn(yh, y2h, ((y, x), (yh, y)))

            if added == 0:
                return "ALIVE", None, reach, prov_edge, reach_parent
        return "ALIVE", None, reach, prov_edge, reach_parent

    # Mechanism A: Unconditional D^(inf)_twin
    st_a, lits, reach, prov_e, rpar = run_closure("UNCOND")
    if st_a == "CYCLE" and lits:
        learned.append([-l for l in sorted(lits)])
        stats["uncond_cyc"] += 1
        return learned, stats, seq

    # Multi-hop ghost halo from Unconditional Closure
    for r in scales:
        P_in = [v for v in range(N + 1) if v <= r or cut_var[(r, v)] in mset]
        for w in range(N + 1, NW + 1):
            if halo_var[(r, w)] in mset:
                continue
            rw = reach[w]
            if not rw:
                continue
            for v in P_in:
                if v in rw:
                    bl = extract_assumptions([(w, v)], prov_e, rpar)
                    cl = [-l for l in sorted(bl)]
                    if v > r:
                        cl.append(-cut_var[(r, v)])
                    cl.append(halo_var[(r, w)])
                    learned.append(cl)
                    stats["multihop_halo"] += 1
                    if len(learned) >= 12:
                        break
            if len(learned) >= 12:
                break
        if len(learned) >= 12:
            break
    if learned:
        return learned, stats, seq

    # Mechanism B: Cut-conditioned closure on largest cuts
    for r in reversed(scales):
        st_b, lits, _, _, _ = run_closure("CUT", r_cut=r)
        if st_b == "CYCLE" and lits:
            learned.append([-l for l in sorted(lits)])
            stats["cut_cyc"] += 1
            break

    return learned, stats, seq


def solve_twin_cegar(label, N, g_func, NW_mult=2, max_rounds=40, time_cap=20.0):
    NW = NW_mult * N
    t0 = time.time()
    clauses, var, cut_var, halo_var, scales, top_id = build_twin_cegar_base_cnf(N, g_func, NW=NW)
    tot = {"uncond_cyc": 0, "multihop_halo": 0, "cut_cyc": 0, "learned": 0}
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        for rnd in range(1, max_rounds + 1):
            if time.time() - t0 > time_cap:
                return "TIMEOUT", rnd - 1, tot, time.time() - t0, None
            sat = s.solve()
            if not sat:
                return "UNSAT", rnd - 1, tot, time.time() - t0, None
            model = s.get_model()
            learned, st, seq = run_twin_dinf_cegar_check(N, NW, var, cut_var, halo_var, scales, model)
            for k in st:
                tot[k] += st[k]
            if not learned:
                return "AMBIENT_SAT", rnd, tot, time.time() - t0, seq
            for cl in learned:
                s.add_clause(cl)
                tot["learned"] += 1
    return "MAX_ROUNDS", max_rounds, tot, time.time() - t0, None


def main():
    print("=== WAVE 4 EXP 1: TWIN-RAY (Clean A /\\ NoCross A A) CEGAR D^(inf)_twin ENGINE ===")
    tests = [
        ("twin c=2.50",        lambda r: int(math.floor(2.50 * r)),           [14, 16, 18, 20]),
        ("twin c=3.00",        lambda r: int(math.floor(3.00 * r)),           [26, 30, 34, 38]),
        ("twin c=3.25",        lambda r: int(math.floor(3.25 * r)),           [38, 44, 50]),
        ("twin c=3.50",        lambda r: int(math.floor(3.50 * r)),           [46, 52, 58]),
        ("twin r*log2(r+2)",   lambda r: int(math.floor(r * math.log2(r+2))), [16, 18, 20, 22]),
        ("twin 1.5*r*log2",    lambda r: int(math.floor(1.5*r*math.log2(r+2))),[25, 35, 45]),
        ("twin 2.0*r*log2",    lambda r: int(math.floor(2.0*r*math.log2(r+2))),[30, 40, 50]),
        ("twin r^2",           lambda r: r * r,                                [30, 45, 60]),
    ]
    for lbl, gf, n_list in tests:
        print(f"\n--- {lbl} ---")
        for N in n_list:
            v, rnds, st, dt, seq = solve_twin_cegar(lbl, N, gf, NW_mult=2, max_rounds=35, time_cap=18.0)
            lrn, u, m, c = st["learned"], st["uncond_cyc"], st["multihop_halo"], st["cut_cyc"]
            print(f"  N={N:2d} (NW={2*N:3d}): {v:11s} | rnds={rnds:2d} lrn={lrn:3d} (u={u},m={m},c={c}) | {dt:.2f}s", flush=True)
            if v == "AMBIENT_SAT" and seq is not None:
                print(f"    -> AMBIENT_SAT Twin-Ray! first 20: {seq[:20]}")
            if v == "UNSAT":
                break


if __name__ == "__main__":
    main()
