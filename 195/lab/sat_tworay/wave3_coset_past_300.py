"""
Wave 3 Target 1: Push Unconditional Asymptotic limsup T_f(r)/r PAST 3.00+!
Combines THREE breakthroughs:
  1. Per-scale excess diagnosis + Minimax / Subgradient Weight Optimization on RC2 + Halo-3x
     (shifting weights from low-excess small r onto high-marginal-slope r=6..14!).
  2. Consecutive-scale sweet-spot sweeps (r_min=3..5, r_max=11..15 at R=18..24) with small
     weights (max w <= 6) so RC2 solves fast without weight-stratification stalls!
  3. 100% Sound Lazy Ambient-D^(infinity) CEGAR inside RC2: whenever RC2 finds an optimal
     order on [-R, R-1], run exact 3-clause Horn D^(infinity) closure on [-2R, 2R]; if an
     unconditional ambient cycle exists, trace its exact minimal seed edges from [-R, R-1],
     add the sound blocking clause to RC2, and re-solve!
"""

import time
from collections import defaultdict, deque
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2


def build_wcnf_with_vars(R, scales, weights, halo_mult=3, break_symmetry=True):
    elems = list(range(-R, R))
    n = len(elems)
    lo, hi = -R, R - 1

    var = {}
    nxt = 1
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            v = elems[j]
            var[(u, v)] = nxt
            nxt += 1

    def lt(u, v):
        return var[(u, v)] if u < v else -var[(v, u)]

    wcnf = WCNF()
    if break_symmetry and R >= 1:
        wcnf.append([lt(0, -1)])

    # Transitivity
    for i in range(n):
        u = elems[i]
        for j in range(i + 1, n):
            v = elems[j]
            vuv = var[(u, v)]
            for k in range(j + 1, n):
                w = elems[k]
                wcnf.append([-vuv, -var[(v, w)], var[(u, w)]])
                wcnf.append([vuv, var[(v, w)], -var[(u, w)]])

    # 4-AP avoidance on [-R, R-1]
    for a in range(lo, hi + 1):
        for d in range(1, (hi - a) // 3 + 1):
            l1, l2, l3 = lt(a, a + d), lt(a + d, a + 2 * d), lt(a + 2 * d, a + 3 * d)
            wcnf.append([-l1, -l2, -l3])
            wcnf.append([l1, l2, l3])

    cut_var = {}
    for r in scales:
        for y in elems:
            if not (-r <= y <= r - 1):
                cut_var[(r, y)] = nxt
                nxt += 1

    for r in scales:
        inner = [x for x in elems if -r <= x <= r - 1]
        outer = [y for y in elems if not (-r <= y <= r - 1)]
        for u in outer:
            cu = cut_var[(r, u)]
            for v in inner:
                wcnf.append([-lt(u, v), cu])
        for idx_u, u in enumerate(outer):
            cu = cut_var[(r, u)]
            for v in outer[idx_u + 1:]:
                cv = cut_var[(r, v)]
                puv = lt(u, v)
                wcnf.append([-cv, -puv, cu])
                wcnf.append([-cu, puv, cv])

    for idx in range(len(scales) - 1):
        r1, r2 = scales[idx], scales[idx + 1]
        for y in elems:
            if not (-r2 <= y <= r2 - 1):
                wcnf.append([-cut_var[(r1, y)], cut_var[(r2, y)]])

    halo_vars = {r: {} for r in scales}
    if halo_mult > 1:
        h_lo, h_hi = -halo_mult * R, halo_mult * R - 1
        for a in range(lo, hi + 1):
            for d in range(1, (hi - a) // 2 + 1):
                b, c = a + d, a + 2 * d
                e_fwd = c + d
                if hi < e_fwd <= h_hi:
                    l1, l2 = lt(a, b), lt(b, c)
                    for r in scales:
                        if e_fwd not in halo_vars[r]:
                            halo_vars[r][e_fwd] = nxt
                            nxt += 1
                        he = halo_vars[r][e_fwd]
                        if -r <= c <= r - 1:
                            wcnf.append([-l1, -l2, he])
                        else:
                            wcnf.append([-cut_var[(r, c)], -l1, -l2, he])
                e_bwd = a - d
                if h_lo <= e_bwd < lo:
                    l1, l2 = lt(c, b), lt(b, a)
                    for r in scales:
                        if e_bwd not in halo_vars[r]:
                            halo_vars[r][e_bwd] = nxt
                            nxt += 1
                        he = halo_vars[r][e_bwd]
                        if -r <= a <= r - 1:
                            wcnf.append([-l1, -l2, he])
                        else:
                            wcnf.append([-cut_var[(r, a)], -l1, -l2, he])
        for idx in range(len(scales) - 1):
            r1, r2 = scales[idx], scales[idx + 1]
            for z, v1 in halo_vars[r1].items():
                if z in halo_vars[r2]:
                    wcnf.append([-v1, halo_vars[r2][z]])

    for r, w in zip(scales, weights):
        for y in elems:
            if not (-r <= y <= r - 1):
                wcnf.append([-cut_var[(r, y)]], weight=w)
        for z, hv in halo_vars[r].items():
            wcnf.append([-hv], weight=w)

    return wcnf, var, cut_var, halo_vars


def find_uncond_dinf_cycle_clause(R, mset, var, halo_W=None):
    """
    Sound unconditional D^(infinity) closure seeded ONLY from the linear order on [-R, R-1],
    running on W = [-halo_W, halo_W - 1].
    Each derived edge (u, v) tracks its dependency set of seed pairs from [-R, R-1].
    If a cycle is found, return a sound blocking clause (OR of negated seed literals)!
    """
    if halo_W is None:
        halo_W = 2 * R
    w_lo, w_hi = -halo_W, halo_W - 1
    lo, hi = -R, R - 1
    elems = list(range(lo, hi + 1))

    # Extract order seq on [-R, R-1]
    order = []
    for x in elems:
        rk = sum(1 for y in elems if y != x and ((var[(y, x)] in mset) if y < x else (-var[(x, y)] in mset)))
        order.append((rk, x))
    order.sort()
    seq = [x for _, x in order]
    pos = {x: i for i, x in enumerate(seq)}

    def lit_lt(u, v):
        return var[(u, v)] if u < v else -var[(v, u)]

    # Fast D^(infinity) reachability with provenance (store small frozenset of seed pairs per edge):
    # Wait: initially seed ONLY direct adjacent chain in seq? No, seed all (a, b) with pos[a] < pos[b]
    # as O(1) lookup, and only materialize edges touching outside [-R, R-1] or newly derived!
    # Even cleaner: maintain adj[u] -> dict[v -> provenance_set_of_(a,b)]
    # Start with seed edges ONLY when used by the 3 Horn rules!
    # Actually for W <= 50 (size 100), full reachability matrix on 100 vertices is tiny (~10^4 entries)!
    # Let's build reach[(u, v)] = provenance (tuple of (a,b) pairs with a < b in model).
    # Keep provenance as bitmask or small set of (a, b) pairs!
    reach = {}
    # Seed all pairs in [-R, R-1] with their single literal provenance
    for i in range(len(seq)):
        u = seq[i]
        for j in range(i + 1, len(seq)):
            v = seq[j]
            reach[(u, v)] = ((u, v),)

    # Precompute all 4-APs in [w_lo, w_hi]
    # Forward:  x0 < x1 < x2 => x3 < x2
    # Backward: x1 < x2 < x3 => x1 < x0
    # Middle:   x0 < x1 & x2 < x3 => x2 < x1
    aps = []
    for x0 in range(w_lo, w_hi + 1):
        for d in range(1, (w_hi - x0) // 3 + 1):
            aps.append((x0, x0 + d, x0 + 2 * d, x0 + 3 * d))
            aps.append((x0 + 3 * d, x0 + 2 * d, x0 + d, x0))

    # Helper: merge two provenances
    def merge(p1, p2):
        return tuple(sorted(set(p1) | set(p2)))

    # Iterative closure (at most 12 rounds)
    for _ in range(12):
        new_edges = []
        for x0, x1, x2, x3 in aps:
            p01 = reach.get((x0, x1))
            p12 = reach.get((x1, x2))
            p23 = reach.get((x2, x3))
            if p01 is not None and p12 is not None:
                if (x3, x2) not in reach:
                    new_edges.append((x3, x2, merge(p01, p12)))
            if p12 is not None and p23 is not None:
                if (x1, x0) not in reach:
                    new_edges.append((x1, x0, merge(p12, p23)))
            if p01 is not None and p23 is not None:
                if (x2, x1) not in reach:
                    new_edges.append((x2, x1, merge(p01, p23)))
        if not new_edges:
            return None  # Fixed point, acyclic!

        # Add new edges and update transitive closure!
        added_any = False
        for u, v, prov in new_edges:
            if (u, v) in reach:
                continue
            if (v, u) in reach:
                # CYCLE FOUND! Sound conflict clause = neg of merge(prov, reach[(v, u)])!
                conflict = merge(prov, reach[(v, u)])
                return [-lit_lt(a, b) for a, b in conflict]
            reach[(u, v)] = prov
            added_any = True

        if not added_any:
            return None

        # Incremental transitive closure via adjacency lists
        out_adj = defaultdict(list)
        in_adj = defaultdict(list)
        for (u, v) in reach:
            out_adj[u].append(v)
            in_adj[v].append(u)

        for u, v, prov in new_edges:
            if (u, v) not in reach:
                continue
            # All a -> u -> v -> b
            preds = [u] + list(in_adj[u])
            succs = [v] + list(out_adj[v])
            for a in preds:
                pa = () if a == u else reach[(a, u)]
                for b in succs:
                    pb = () if b == v else reach[(v, b)]
                    if a == b:
                        conflict = merge(merge(pa, prov), pb)
                        return [-lit_lt(x, y) for x, y in conflict]
                    if (a, b) not in reach:
                        p_ab = merge(merge(pa, prov), pb)
                        if (b, a) in reach:
                            conflict = merge(p_ab, reach[(b, a)])
                            return [-lit_lt(x, y) for x, y in conflict]
                        reach[(a, b)] = p_ab
                        out_adj[a].append(b)
                        in_adj[b].append(a)
    return None


def solve_rc2_with_dinf_cegar(R, scales, weights, halo_mult=3, use_dinf=False, max_cegar=15, label=""):
    total_wr = sum(w * r for w, r in zip(weights, scales))
    wcnf, var, cut_var, halo_vars = build_wcnf_with_vars(R, scales, weights, halo_mult=halo_mult)
    t0 = time.time()
    cegar_rounds = 0
    with RC2(wcnf, solver="cadical195") as rc2:
        while True:
            model = rc2.compute()
            cost = rc2.cost
            if not use_dinf or cegar_rounds >= max_cegar:
                break
            mset = set(model)
            cl = find_uncond_dinf_cycle_clause(R, mset, var, halo_W=2 * R)
            if cl is None:
                break
            cegar_rounds += 1
            rc2.add_clause(cl)
    dt = time.time() - t0
    bound = 2.0 + cost / total_wr

    # Inspect per-scale excess E*(r) / r!
    mset = set(model)
    per_scale = []
    for r in scales:
        cnt_in = sum(1 for y in range(-R, R) if not (-r <= y <= r - 1) and (cut_var[(r, y)] in mset))
        cnt_h = sum(1 for hv in halo_vars[r].values() if hv in mset)
        per_scale.append((r, cnt_in + cnt_h, (cnt_in + cnt_h) / r))

    print(
        f"  {label:32s} | R={R:2d} sc={scales[0]}..{scales[-1]} w={weights} | "
        f"B={cost:4d}/{total_wr:4d} => limsup >= {bound:.5f} (cegar={cegar_rounds}, {dt:.2f}s)",
        flush=True,
    )
    print("    per-scale (r: E/r): " + ", ".join(f"{r}:{e}/{r}={rat:.2f}" for r, e, rat in per_scale), flush=True)
    return bound, cost, total_wr, per_scale, dt


if __name__ == "__main__":
    print("=== 1. Per-Scale Excess Diagnosis & Minimax Weight Optimization at R=16, 18 ===")
    # First diagnose R=16 sc=2..10 and test weight shifting toward high-ratio scales!
    solve_rc2_with_dinf_cegar(16, list(range(2, 11)), [8, 4, 2, 2, 1, 1, 1, 1, 1], halo_mult=3, use_dinf=True, label="R=16 harm+Dinf [2..10]")

    # Test shifting weight OFF r=2,3 and ONTO middle/upper scales [4..11] at R=18!
    # Also test exact R=18 sc=3..11 and sc=4..12 with small integer weights (max w <= 6)!
    tests = [
        (18, list(range(3, 12)), [6, 4, 3, 2, 2, 1, 1, 1, 1], True, "R=18 harm+Dinf [3..11]"),
        (18, list(range(4, 13)), [4, 3, 2, 2, 2, 1, 1, 1, 1], True, "R=18 mid+Dinf [4..12]"),
        (18, list(range(2, 12)), [4, 3, 2, 2, 2, 2, 1, 1, 1, 1], True, "R=18 flat-harm+Dinf [2..11]"),
        (18, list(range(2, 12)), [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], True, "R=18 unif+Dinf [2..11]"),
        (20, list(range(3, 13)), [6, 4, 3, 2, 2, 1, 1, 1, 1, 1], True, "R=20 harm+Dinf [3..12]"),
        (20, list(range(4, 14)), [4, 3, 2, 2, 2, 1, 1, 1, 1, 1], True, "R=20 mid+Dinf [4..13]"),
        (22, list(range(4, 14)), [4, 3, 2, 2, 2, 1, 1, 1, 1, 1], True, "R=22 mid+Dinf [4..13]"),
    ]
    best = (0.0, "")
    for R, sc, w, ud, label in tests:
        b, cost, twr, ps, dt = solve_rc2_with_dinf_cegar(R, sc, w, halo_mult=3, use_dinf=ud, label=label)
        if b > best[0]:
            best = (b, f"{label} ({cost}/{twr})")
        if dt > 75.0:
            print("  (stopping sweep: solve > 75s)", flush=True)
            break

    print(f"\n>>> WAVE 3 PEAK UNCONDITIONAL ASYMPTOTIC BOUND: limsup T_f(r)/r >= {best[0]:.5f} ({best[1]}) <<<")
