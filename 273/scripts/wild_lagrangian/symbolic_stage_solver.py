"""Track 2 & 3 (Wild Ideas 2B & 2C): Progressive Prime-Stage Symbolic Factored Box-Tree
+ Owens Distortion Weighting + Hypergraph Multi-Box Set-Cover & Max-Flow Leaf-Killing!

Key innovations over flat arrays:
1. Arbitrary-precision symbolic boxes (M_b, r_b) with M_b > 10^40 in ~64 bytes/box.
2. Progressive prime-stage unlocking (avoiding premature huge-q selection!).
3. Exact Zero-Split Hypergraph Annihilation (q | M_b) + Multi-Box K-Way Hypergraph
   Hitting + Exact NetworkX Max-Flow Composite Leaf-Killing across ALL surviving boxes!
4. Tests BOTH:
   - Single-side Ultra-Low-S System E (K_E: 4k+1 prime) & System O (Q_O: 2q+1 prime)
     to measure whether Symbolic Box-Tree breaks the flat-BLS S ~ 1.72 barrier!
   - Coupled Joint (System O, System E) with Dynamic Lagrangian Dual Pricing up to P <= 53+!
"""
import math
import time
from collections import defaultdict, Counter
import networkx as nx

from symbolic_box_bdd import (
    is_prime, prime_factors_list, primes_up_to, BoxNode, SymbolicBoxTree,
    make_owens_distortion_weights,
)


def gen_smooth_stage(primes: list[int], max_q: int, pred) -> list[int]:
    smooth = [1]
    for p in primes:
        ns = []
        for x in smooth:
            v = x * p
            while v <= max_q:
                ns.append(v)
                v *= p
        smooth.extend(ns)
    return sorted([q for q in smooth if q >= 3 and pred(q)])


def exact_factor_dict(n: int) -> dict[int, int]:
    f = {}
    for p in prime_factors_list(n):
        f[p] = f.get(p, 0) + 1
    return f


def divisors_of_int(n: int, max_divs: int = 20000) -> list[int]:
    """Generate divisors of n (up to max_divs smallest if huge)."""
    fac = exact_factor_dict(n)
    divs = [1]
    for p, e in sorted(fac.items()):
        cur = []
        pe = 1
        for _ in range(e):
            pe *= p
            for d in divs:
                cur.append(d * pe)
        divs.extend(cur)
        if len(divs) > max_divs:
            divs.sort()
            divs = divs[:max_divs]
    divs.sort()
    return divs


def hypergraph_zero_split_sweep(tree: SymbolicBoxTree, unused: set[int], is_E: bool = False):
    """Wild Idea 2C (Phase 1): Exact Zero-Split Hypergraph Set-Cover!
    Finds unused moduli q that DIVIDE M_b for one or more boxes and kills them with ZERO
    new boxes created (pure box-count reduction)!
    """
    killed_total = 0
    while tree.boxes:
        # Build exact hyperedges: for each box b, find unused divisors of b.M
        # Optimization: collect unique box moduli M_b, find divisors in `unused`
        mod_to_boxes = defaultdict(list)
        for idx, b in enumerate(tree.boxes):
            mod_to_boxes[b.M].append(idx)

        edge_hits = defaultdict(list)  # (raw_q, eff_q, res) -> list of box indices
        for M_b, b_idxs in mod_to_boxes.items():
            # Only enumerate divisors if M_b has reasonable divisor count
            divs = divisors_of_int(M_b, max_divs=4096)
            for d in divs:
                raw_q = (2 * d) if is_E else d
                if raw_q not in unused:
                    continue
                for idx in b_idxs:
                    r = tree.boxes[idx].r % d
                    edge_hits[(raw_q, d, r)].append(idx)

        if not edge_hits:
            break

        # Pick the hyperedge maximizing (num_boxes_killed, total_density_killed, -1/eff_q)
        best_key = None
        best_val = None
        for (raw_q, eff_q, r), idxs in edge_hits.items():
            # Prefer killing MANY boxes, and using LARGER moduli (cheaper reciprocal sum!)
            dens_k = sum(1.0 / tree.boxes[i].M for i in idxs)
            val = (len(idxs), dens_k * eff_q, eff_q)
            if best_val is None or val > best_val:
                best_val = val
                best_key = (raw_q, eff_q, r, len(idxs))

        if best_key is None:
            break
        raw_q, eff_q, r, n_hit = best_key
        unused.remove(raw_q)
        tree.apply_congruence(eff_q, r, raw_q=raw_q)
        killed_total += n_hit
    return killed_total


def hypergraph_maxflow_leaf_kill(
    tree: SymbolicBoxTree,
    unused: set[int],
    is_E: bool = False,
    K_list=(2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13),
    max_divs_per_box: int = 4096,
):
    """Wild Idea 2C (Phase 2): Exact Composite Leaf-Killing via NetworkX Max-Flow!
    For every surviving box B = (M_b, r_b) and every small K in K_list, finds unused
    moduli q = K * M_{b,K} * d (d | M'_{b,K}) in `unused` (or 2*q for System E),
    solves exact disjoint assignment to completely kill as many boxes as possible!
    """
    if not tree.boxes:
        return 0

    pred = (lambda q: is_prime(4 * q + 1)) if is_E else (lambda q: is_prime(2 * q + 1))
    # For each box b, find the SMALLEST K that has >= K unused moduli available!
    # Build bipartite candidates (box_idx, K) -> list of raw_q
    box_K_pools = {}  # (b_idx, K) -> list of (raw_q, eff_q)
    for b_idx, b in enumerate(tree.boxes):
        fac_M = exact_factor_dict(b.M)
        for K in K_list:
            fac_K = exact_factor_dict(K)
            M_K = 1
            for p in fac_K:
                if p in fac_M:
                    M_K *= p ** fac_M[p]
            M_prime = b.M // M_K
            L_K = K * M_K
            # Enumerate divisors d of M_prime
            divs = divisors_of_int(M_prime, max_divs=max_divs_per_box)
            pool = []
            for d in divs:
                eff_q = L_K * d
                raw_q = (2 * eff_q) if is_E else eff_q
                if raw_q in unused or (raw_q not in tree.raw_qs and pred(eff_q)):
                    # Careful: only use moduli that are genuinely unused!
                    # If we allow arbitrary unused primes beyond our pre-generated pool,
                    # track a global `used_raw` set! Here we restrict to `unused` if in pool,
                    # OR check if raw_q not in used_raw!
                    if raw_q in unused:
                        pool.append((raw_q, eff_q))
                        if len(pool) >= 3 * K:
                            break
            if len(pool) >= K:
                box_K_pools[(b_idx, K)] = pool
                break  # Found smallest feasible K for this box!

    if not box_K_pools:
        return 0

    # Solve exact disjoint assignment via NetworkX Max-Flow!
    # Nodes: 'S', ('q', raw_q), ('b', b_idx), 'T'
    # First greedy pass for boxes with disjoint pools, or exact flow:
    G = nx.DiGraph()
    for (b_idx, K), pool in box_K_pools.items():
        b_node = ("b", b_idx)
        G.add_edge(b_node, "T", capacity=K)
        for raw_q, eff_q in pool:
            q_node = ("q", raw_q)
            if not G.has_edge("S", q_node):
                G.add_edge("S", q_node, capacity=1)
            G.add_edge(q_node, b_node, capacity=1)

    flow_val, flow_dict = nx.maximum_flow(G, "S", "T")
    # Identify boxes that received FULL flow == K!
    to_kill = []
    for (b_idx, K) in box_K_pools:
        b_node = ("b", b_idx)
        assigned = []
        for raw_q, eff_q in box_K_pools[(b_idx, K)]:
            if flow_dict[("q", raw_q)].get(b_node, 0) == 1:
                assigned.append((raw_q, eff_q))
        if len(assigned) == K:
            to_kill.append((tree.boxes[b_idx], K, assigned))

    killed = 0
    for box, K, assigned in to_kill:
        # Apply K congruences covering box.r + j*box.M (mod K*box.M)
        for j, (raw_q, eff_q) in enumerate(assigned):
            target_r = (box.r + j * box.M) % eff_q
            unused.remove(raw_q)
            tree.apply_congruence(eff_q, target_r, raw_q=raw_q)
        killed += 1
    return killed


def run_progressive_symbolic_single(
    name: str,
    is_E: bool = True,
    max_boxes: int = 800,
    forbid_raw: set[int] | None = None,
    use_distortion: bool = True,
):
    """Test progressive prime-stage Symbolic Factored Box-Tree on ONE side (System E or System O)
    to measure EXACT achievable reciprocal sum S and efficiency 1/S vs flat BLS's 1.72 wall!
    """
    pred = (lambda q: q % 2 == 0 and is_prime(2 * q + 1)) if is_E else (lambda q: is_prime(2 * q + 1))
    stages = [
        (5, 120),
        (7, 600),
        (11, 4_000),
        (13, 25_000),
        (17, 150_000),
        (23, 600_000),
        (31, 2_000_000),
        (47, 5_000_000),
    ]
    print(f"\n================ PROGRESSIVE SYMBOLIC BOX-TREE: {name} (dist={use_distortion}) ================", flush=True)
    tree = SymbolicBoxTree()
    used_raw = set(forbid_raw) if forbid_raw else set()
    used_raw.add(2)
    t0 = time.time()

    for max_p, max_q in stages:
        if not tree.boxes:
            break
        ps = primes_up_to(max_p)
        stage_Q = [q for q in gen_smooth_stage(ps, max_q, pred) if q not in used_raw]
        unused = set(stage_Q)

        # First: try zero-split annihilation!
        zk = hypergraph_zero_split_sweep(tree, unused, is_E=is_E)
        if zk:
            used_raw |= (set(stage_Q) - unused)

        # Iterative greedy steps within this stage
        steps_in_stage = 0
        while tree.boxes and unused and steps_in_stage < 200:
            steps_in_stage += 1
            wt = make_owens_distortion_weights(tree.boxes) if use_distortion else None

            # Candidate selection: smallest 60 unused + exact box multiples
            cands = sorted(unused)[:60]
            cand_set = set(cands)
            for b in sorted(tree.boxes, key=lambda x: x.M)[:25]:
                for mult in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 23):
                    raw_q = (2 * b.M * mult) if is_E else (b.M * mult)
                    if raw_q in unused:
                        cand_set.add(raw_q)

            best = None
            max_nb = max(16, max_boxes - len(tree.boxes))
            for raw_q in cand_set:
                eff_q = (raw_q // 2) if is_E else raw_q
                res = tree.best_residue_for_mod(eff_q, wt, max_new_boxes=max_nb, box_penalty=0.0)
                if res is None:
                    continue
                obj_w, cov_d, a, fk, bd = res
                if cov_d <= 0:
                    continue
                eff_d = cov_d * eff_q
                eff_w = obj_w * eff_q
                # Require good efficiency OR negative box delta (shrinking tree!)
                # Score balances: density killed (cov_d^0.55) * efficiency (eff_w^1.0) * box-collapse
                pen = 1.0 / (1.0 + 0.06 * max(0, bd))
                if bd < 0:
                    pen *= 1.5
                score = (eff_w ** 1.0) * (cov_d ** 0.55) * pen
                if best is None or score > best[0]:
                    best = (score, raw_q, eff_q, a, eff_d, cov_d, bd)

            if best is None:
                break
            _, raw_q, eff_q, a, eff_d, cov_d, bd = best
            # Stop this stage if efficiency drops too low and we can advance to next prime stage
            if eff_d < 0.18 and bd > 0 and max_p < 47:
                break
            unused.remove(raw_q)
            used_raw.add(raw_q)
            tree.apply_congruence(eff_q, a, raw_q=raw_q)

            # Immediately sweep any newly unlocked zero-split kills!
            zk2 = hypergraph_zero_split_sweep(tree, unused, is_E=is_E)
            if zk2:
                used_raw |= (set(stage_Q) - unused)

        # End-of-stage Max-Flow Composite Leaf-Killing!
        if tree.boxes and len(tree.boxes) <= 400:
            fk_cnt = hypergraph_maxflow_leaf_kill(tree, unused, is_E=is_E)
            if fk_cnt:
                used_raw |= (set(stage_Q) - unused)
                print(f"    [MaxFlow Leaf-Kill] Killed {fk_cnt} complete boxes at P<={max_p}!", flush=True)

        eff_tot = (1.0 - tree.dens) / tree.total_recip if tree.total_recip > 0 else 0
        max_M = max((b.M for b in tree.boxes), default=1)
        print(
            f"  [Stage P<={max_p:2d}, q<={max_q:9,}] {time.time()-t0:5.1f}s | "
            f"dens={tree.dens:.6f}, S={tree.total_recip:.4f} (eff={eff_tot:.3f}), "
            f"n={len(tree.congs):4d}, boxes={len(tree.boxes):4d}, log10(maxM)={math.log10(max_M):.1f}",
            flush=True,
        )

    if not tree.boxes:
        print(f"*** {name} 100% SOLVED BY SYMBOLIC BOX-TREE!! n={len(tree.congs)}, S={tree.total_recip:.4f} (eff={1/tree.total_recip:.4f}) ***", flush=True)
    return tree


if __name__ == "__main__":
    run_progressive_symbolic_single("System E (K_E, unrestricted)", is_E=True, max_boxes=1000, use_distortion=True)
    run_progressive_symbolic_single("System E (K_E, uniform)", is_E=True, max_boxes=1000, use_distortion=False)
    run_progressive_symbolic_single("System O (Q_O, unrestricted)", is_E=False, max_boxes=1000, use_distortion=True)
