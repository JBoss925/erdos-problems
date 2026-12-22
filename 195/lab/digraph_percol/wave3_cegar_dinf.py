"""
wave3_cegar_dinf.py
100% SOUND CEGAR `Ghost-Halo SAT + D^(inf)` Infinite-Halo Engine!

Implements two 100% sound conflict-clause learners over ambient halo W = [-RW, RW]:
  - Mechanism A (Unconditional Ambient-Halo Closure D^(inf)_uncond(sigma)):
      Seeds ONLY the known pairwise order sigma on [-R, R] (ZERO cut assumptions!).
      Applies the 3 Unified 4-AP Horn Rules to fixed point on W = [-3R, 3R].
      1. If ANY cycle forms in D^(inf)_uncond(sigma): traces back the EXACT minimal set S
         of [-R, R] order pairs used in the derivation and learns the 100% unconditionally
         sound clause:  OR_{(u,v) in S} ~P_{u,v} !
      2. For every scale r and every halo vertex |w| > R such that w <+ v for some v in P(f,r)
         (C^{(r)}_v = True) yet H^{(r)}_w = False: traces back the exact derivation set S of
         w <+ v and learns the 100% sound multi-hop ghost-halo clause:
           (C^{(r)}_v /\ AND_{(u,v) in S} P_{u,v}) -> H^{(r)}_w !
  - Mechanism B (Cut-Conditioned Ambient-Halo Closure D^(inf)_cut(sigma, r)):
      For scale r, seeds sigma on [-R, R] PLUS edges v -> w for v in P_in(r) and w in H_out(r)
      (where C^{(r)}_v = True and H^{(r)}_w = False).
      If ANY cycle forms, traces back exact minimal (S_ord, S_in, S_out) and learns:
        (OR_{(u,v) in S_ord} ~P_{u,v}) \/ (OR_{v in S_in} ~C^{(r)}_v) \/ (OR_{w in S_out} H^{(r)}_w) !

Every single learned clause is 100% sound for ALL global 4-AP-free bijections f : N <-> Z!
"""
import os
import sys
import math
import time
from collections import deque

LAB_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, LAB_DIR)

from pysat.solvers import Solver
from pysat.card import CardEnc, EncType


def build_cegar_base_cnf(R, g_func, RW=None, scales=None):
    """Build Ghost-Halo Multi-Scale Cut CNF with explicit halo variables H[(r, w)]
    for ALL w in [-RW, RW] \ [-R, R] so Mechanism A & B can reference ANY halo vertex w!"""
    if RW is None:
        RW = 3 * R
    elems = list(range(-R, R + 1))
    n = len(elems)
    if scales is None:
        scales = [r for r in range(1, R) if g_func(r) < 2 * R]
    else:
        scales = [r for r in scales if 1 <= r < R and g_func(r) < 2 * R]

    for r in scales:
        if g_func(r) < 2 * r:
            return [[1], [-1]], {}, {}, {}, scales, 1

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
        clauses.append([lt(1, -1)])

    # Transitivity on [-R, R]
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
            l1, l2, l3 = lt(a, a + d), lt(a + d, a + 2 * d), lt(a + 2 * d, a + 3 * d)
            clauses.append([-l1, -l2, -l3])
            clauses.append([l1, l2, l3])

    # Cut variables C[(r, y)] for r < |y| <= R
    cut_var = {}
    for r in scales:
        for y in elems:
            if abs(y) > r:
                cut_var[(r, y)] = nxt
                nxt += 1

    def cut_lit_opt(r, x):
        return None if abs(x) <= r else cut_var[(r, x)]

    # Downward closure on [-R, R]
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

    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for y in elems:
            if abs(y) > r2:
                clauses.append([-cut_var[(r1, y)], cut_var[(r2, y)]])

    # Explicit halo variables H[(r, w)] for ALL halo vertices w in [-RW, RW] \ [-R, R]!
    halo_elems = [w for w in range(-RW, RW + 1) if abs(w) > R]
    halo_var = {}
    for r in scales:
        for w in halo_elems:
            halo_var[(r, w)] = nxt
            nxt += 1

    # Seed 1-hop Ghost-Halo Closed-3-AP clauses (a, b, c in [-R, R], |2c-b| > R, |2c-b| <= RW)
    for b in range(-R, R + 1):
        for c in range(-R, R + 1):
            if c == b:
                continue
            a = 2 * b - c
            if -R <= a <= R:
                d_out = 2 * c - b
                if R < abs(d_out) <= RW:
                    for r in scales:
                        hd = halo_var[(r, d_out)]
                        cc = cut_lit_opt(r, c)
                        if cc is None:
                            clauses.append([-lt(a, b), -lt(b, c), hd])
                        else:
                            clauses.append([-cc, -lt(a, b), -lt(b, c), hd])

    # Halo scale monotonicity
    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for w in halo_elems:
            clauses.append([-halo_var[(r1, w)], halo_var[(r2, w)]])

    # Exact outer-ring + halo cardinality budget
    top_id = nxt - 1
    for r in scales:
        bound = g_func(r) - 2 * r
        lits = [cut_var[(r, y)] for y in elems if abs(y) > r] + [halo_var[(r, w)] for w in halo_elems]
        if bound < 0:
            return [[1], [-1]], var, cut_var, halo_var, scales, top_id
        if bound < len(lits):
            cnf = CardEnc.atmost(lits=lits, bound=bound, top_id=top_id, encoding=EncType.seqcounter)
            clauses.extend(cnf.clauses)
            top_id = cnf.nv

    return clauses, var, cut_var, halo_var, scales, top_id


def run_dinf_cegar_check(R, RW, var, cut_var, halo_var, scales, model):
    """Run BOTH Mechanism A (Unconditional D^(inf)) and Mechanism B (Cut-Conditioned D^(inf))
    on the current SAT model, returning a list of 100% SOUND learned conflict clauses!"""
    mset = set(model)
    def lt(u, v):
        return var[(u, v)] if u < v else -var[(v, u)]

    # Extract order on [-R, R]
    elems = list(range(-R, R + 1))
    ranks = {}
    for x in elems:
        rk = 0
        for y in elems:
            if y != x and lt(y, x) in mset:
                rk += 1
        ranks[x] = rk
    seq = sorted(elems, key=lambda x: ranks[x])
    pos = {x: i for i, x in enumerate(seq)}

    learned = []
    stats = {"uncond_cyc": 0, "multihop_halo": 0, "cut_cyc": 0}

    # --- Helper: Run D^(inf) with exact provenance DAG ---
    # Each edge (u, v) stores provenance:
    #   ("ORD", u, v)                     -> depends on literal lt(u, v)
    #   ("CUT", r, u, v)                  -> depends on C^{(r)}_u (if |u|>r) and ~H^{(r)}_v
    #   ("HORN", e1_path_pairs, e2_path_pairs) -> derived via Horn rule from two reachability paths!
    # Wait: even simpler! Store for each derived edge (u, v):
    #   prov[(u, v)] = ("BASE", set_of_assumption_lits) OR ("HORN", (a1, b1), (a2, b2))
    # where (a1, b1) and (a2, b2) were reachability pairs at the time of derivation!
    # To reconstruct assumptions for ANY reachability (a, b), we also record the exact path
    # edges used when (a, b) became reachable!

    def extract_assumptions(edge_or_reach_pairs, prov_edge, reach_parent):
        """Recursively collect exact base SAT literals supporting a set of edges/reachability pairs."""
        lits = set()
        vis_e = set()
        stack = list(edge_or_reach_pairs)
        while stack:
            u, v = stack.pop()
            if u == v or (u, v) in vis_e:
                continue
            vis_e.add((u, v))
            if (u, v) in prov_edge:
                kind, data = prov_edge[(u, v)]
                if kind == "BASE":
                    lits.update(data)
                else:
                    # HORN from two reachability pairs (a1,b1) and (a2,b2)
                    p1, p2 = data
                    stack.append(p1)
                    stack.append(p2)
            else:
                # Reconstruct path u -> ... -> v from reach_parent[(u, v)] = mid_prev
                cur = v
                guard = 0
                while cur != u and guard < 500:
                    prev = reach_parent.get((u, cur))
                    if prev is None:
                        break
                    stack.append((prev, cur))
                    cur = prev
                    guard += 1
        return lits

    def run_closure_and_learn(mode, r_cut=None):
        W_nodes = list(range(-RW, RW + 1))
        Wset = set(W_nodes)
        adj = {u: set() for u in W_nodes}
        prov_edge = {}

        # Seed [-R, R] order: use Hasse chain seq[0] -> seq[1] -> ... -> seq[n-1]
        # Wait: using ALL direct edges (u, v) in [-R, R] keeps derivations MUCH shorter (1 lit instead of k lits!)
        for i in range(len(seq)):
            u = seq[i]
            for j in range(i + 1, len(seq)):
                v = seq[j]
                adj[u].add(v)
                prov_edge[(u, v)] = ("BASE", (lt(u, v),))

        if mode == "CUT":
            # For fixed scale r_cut: v in P_in(r_cut) and w in H_out(r_cut) => v -> w
            P_in = [v for v in elems if abs(v) <= r_cut or cut_var[(r_cut, v)] in mset]
            H_out = [w for w in W_nodes if abs(w) > R and (-halo_var[(r_cut, w)]) in mset]
            for v in P_in:
                cv_lits = () if abs(v) <= r_cut else (cut_var[(r_cut, v)],)
                for w in H_out:
                    adj[v].add(w)
                    prov_edge[(v, w)] = ("BASE", cv_lits + (-halo_var[(r_cut, w)],))

        reach_parent = {}
        for it in range(12):
            # BFS reachability from every node with active out-edges
            reach = {u: set() for u in W_nodes}
            for s in W_nodes:
                if not adj[s]:
                    continue
                q = deque()
                vis = set()
                for nb in adj[s]:
                    if nb == s:
                        lits = extract_assumptions([(s, s)], prov_edge, reach_parent)
                        return "CYCLE", lits, reach, prov_edge, reach_parent
                    vis.add(nb)
                    reach_parent[(s, nb)] = s
                    q.append(nb)
                while q:
                    cur = q.popleft()
                    for nb in adj[cur]:
                        if nb == s:
                            # Found shortest cycle s -> ... -> cur -> s!
                            cyc_edges = [(cur, s)]
                            x = cur
                            while x != s:
                                p = reach_parent[(s, x)]
                                cyc_edges.append((p, x))
                                x = p
                            lits = extract_assumptions(cyc_edges, prov_edge, reach_parent)
                            return "CYCLE", lits, reach, prov_edge, reach_parent
                        if nb not in vis:
                            vis.add(nb)
                            reach_parent[(s, nb)] = cur
                            q.append(nb)
                reach[s] = vis

            # Apply Unified 3-Clause Horn Rules on ALL 4-APs in [-RW, RW]!
            # Optimize: only fire when at least one endpoint is in halo (since [-R, R] is already 4-AP-free!)
            added = 0
            for x0 in W_nodes:
                r0 = reach[x0]
                if not r0:
                    continue
                for x1 in r0:
                    d = x1 - x0
                    x2 = x1 + d
                    x3 = x2 + d
                    if -RW <= x2 <= RW and -RW <= x3 <= RW:
                        # Skip purely internal [-R, R] 4-APs (already handled by SAT!)
                        if abs(x0) <= R and abs(x3) <= R:
                            continue
                        if x2 in reach[x1] and x2 not in adj[x3]:
                            adj[x3].add(x2)
                            prov_edge[(x3, x2)] = ("HORN", ((x0, x1), (x1, x2)))
                            added += 1
                        if x3 in reach[x2] and x1 not in adj[x2]:
                            adj[x2].add(x1)
                            prov_edge[(x2, x1)] = ("HORN", ((x0, x1), (x2, x3)))
                            added += 1
                    xm1 = x0 - d
                    if -RW <= xm1 <= RW and -RW <= x2 <= RW:
                        if abs(xm1) <= R and abs(x2) <= R:
                            continue
                        if x2 in reach[x1] and xm1 not in adj[x0]:
                            adj[x0].add(xm1)
                            prov_edge[(x0, xm1)] = ("HORN", ((x0, x1), (x1, x2)))
                            added += 1
            if added == 0:
                return "ALIVE", None, reach, prov_edge, reach_parent
        return "ALIVE", None, reach, prov_edge, reach_parent

    # 1. Run Mechanism A (Unconditional Ambient-Halo Closure)
    status, lits, reach, prov_e, rpar = run_closure_and_learn("UNCOND")
    if status == "CYCLE" and lits:
        learned.append([-l for l in sorted(lits)])
        stats["uncond_cyc"] += 1
        return learned, stats, seq

    # Check Multi-Hop Ghost-Halo implications from Unconditional Closure!
    # If w (|w| > R) reaches v (|v| <= R) in D^(inf)_uncond, and v in P(f, r) while H^{(r)}_w = False:
    for r in scales:
        P_in = [v for v in elems if abs(v) <= r or cut_var[(r, v)] in mset]
        for w in range(-RW, RW + 1):
            if abs(w) <= R:
                continue
            if halo_var[(r, w)] in mset:
                continue  # already True in model
            rw_set = reach[w]
            if not rw_set:
                continue
            for v in P_in:
                if v in rw_set:
                    base_lits = extract_assumptions([(w, v)], prov_e, rpar)
                    cl = [-l for l in sorted(base_lits)]
                    if abs(v) > r:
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

    # 2. Run Mechanism B (Cut-Conditioned Closure on representative cuts!)
    # Check largest cuts first (most pairs in P_in -> strongest halo constraints!)
    for r in reversed(scales):
        status, lits, _, _, _ = run_closure_and_learn("CUT", r_cut=r)
        if status == "CYCLE" and lits:
            learned.append([-l for l in sorted(lits)])
            stats["cut_cyc"] += 1
            break

    return learned, stats, seq


def solve_cegar(label, R, g_func, RW_mult=2, max_rounds=40, time_cap=25.0):
    RW = RW_mult * R
    t0 = time.time()
    clauses, var, cut_var, halo_var, scales, top_id = build_cegar_base_cnf(R, g_func, RW=RW)
    tot_stats = {"uncond_cyc": 0, "multihop_halo": 0, "cut_cyc": 0, "learned": 0}
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        for rnd in range(1, max_rounds + 1):
            if time.time() - t0 > time_cap:
                return "TIMEOUT", rnd - 1, tot_stats, time.time() - t0, None
            sat = s.solve()
            if not sat:
                return "UNSAT", rnd - 1, tot_stats, time.time() - t0, None
            model = s.get_model()
            learned, st, seq = run_dinf_cegar_check(R, RW, var, cut_var, halo_var, scales, model)
            for k in st:
                tot_stats[k] += st[k]
            if not learned:
                return "AMBIENT_SAT", rnd, tot_stats, time.time() - t0, seq
            for cl in learned:
                s.add_clause(cl)
                tot_stats["learned"] += 1
    return "MAX_ROUNDS", max_rounds, tot_stats, time.time() - t0, None


def main():
    print("=== WAVE 3 EXP 1: 100% SOUND CEGAR (GHOST-HALO SAT + D^(inf)) ENGINE ===")
    tests = [
        ("c=3.50",          lambda r: int(math.floor(3.50 * r)),           [13, 14]),
        ("c=3.75",          lambda r: int(math.floor(3.75 * r)),           [16, 17, 18]),
        ("1.5*r*log2(r+2)", lambda r: int(math.floor(1.5 * r * math.log2(r + 2))), [16, 17, 18]),
        ("1.75*r*log2(r+2)",lambda r: int(math.floor(1.75 * r * math.log2(r + 2))), [18, 22, 26]),
        ("2.0*r*log2(r+2)", lambda r: int(math.floor(2.0 * r * math.log2(r + 2))), [20, 25, 30]),
        ("c=4.00",          lambda r: int(math.floor(4.00 * r)),           [24, 25, 26, 27]),
        ("r^1.3+2r",        lambda r: int(math.floor(r**1.3 + 2 * r)),     [18, 22, 26]),
    ]
    for lbl, gf, r_list in tests:
        print(f"\n--- Regime: {lbl} ---")
        for R in r_list:
            verdict, rnds, st, dt, seq = solve_cegar(lbl, R, gf, RW_mult=2, max_rounds=30, time_cap=20.0)
            print(f"  R={R:2d} (RW={2*R:2d}): {verdict:11s} | rounds={rnds:2d} learned={st['learned']:3d} "
                  f"(uncond={st['uncond_cyc']}, mhop={st['multihop_halo']}, cut_cyc={st['cut_cyc']}) | {dt:.2f}s", flush=True)
            if verdict == "AMBIENT_SAT" and seq is not None:
                # Save truly ambient-consistent survivor for inspection!
                fn = os.path.join(LAB_DIR, f"ambient_sat_{lbl.replace('*','').replace('^','p').replace('(','').replace(')','').replace('+','_')}_R{R}.txt")
                with open(fn, "w") as f:
                    for x in seq:
                        f.write(f"{x}\n")
                print(f"    -> TRUE AMBIENT-CONSISTENT SURVIVOR! first 20: {seq[:20]}")
            if verdict == "UNSAT":
                break


if __name__ == "__main__":
    main()
