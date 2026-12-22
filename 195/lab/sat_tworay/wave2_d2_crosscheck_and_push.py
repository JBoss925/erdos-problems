"""
Cross-Track Stress Test (Track 4 <-> Track 1 #204/#205):
  Check surviving SAT models from Track 4 (c=4.00 R=31, c=4.50 R=35, superlinear 2*r*log2 R=35,
  and Twin-Ray c=3.50 N=60 / c=3.75 N=75 merged to Z) for:
    1. External Closed-3-AP pre-defusal leaks outside [-R, R]!
    2. Ambient-Z D^(1)(P_n) cycles (should be 0 by Convex-Hull Localization Theorem!).
    3. Ambient-Z D^(2)(P_n) cycles (Level-2 hyperedge propagation on ambient Z)!
  AND run targeted R=18/20 sc=2..12/13 harmonic RC2 push to maximize unconditional limsup T_f(r)/r!
"""

import math
import time
from collections import defaultdict, deque
from pysat.solvers import Solver
from attack_c_multiscale_cut import solve_multiscale_cut, inspect_model_ranks
from wave2_coset_maxsat import run_rc2_experiment


def check_ambient_d1_d2(seq, label):
    """
    Given a prefix sequence seq of distinct integers (the full 4-AP-free order on [-R, R]),
    test prefix slices P_n = seq[:n] for:
      - Open external 3-APs (a < b < c in P_n with 2c-b not in P_n -> Closed-3-AP leak!)
      - Ambient D^(1)(P_n) cycles (edges (3b-2a) -> (2b-a) for a < b in P_n with both outside P_n)
      - Ambient D^(2)(P_n) cycles (adding R1: u ->+ v, 2u-v in P_n, 2v-u not in P_n => (2v-u) -> v;
                                         R2: u ->+ v, 3u-2v in P_n, 2u-v not in P_n => u -> (2u-v))
    """
    print(f"\n--- Ambient D^(1)/D^(2) & Closed-3-AP Check: {label} (len={len(seq)}, range=[{min(seq)},{max(seq)}]) ---")
    P_set = set(seq)
    pos = {x: i for i, x in enumerate(seq)}
    n = len(seq)

    # 1. Check external Closed-3-AP leaks of the FULL set P = seq!
    ext_3aps = []
    for i in range(n):
        a = seq[i]
        for j in range(i + 1, n):
            b = seq[j]
            c = 2 * b - a
            pc = pos.get(c)
            if pc is not None and pc > j:
                e = 2 * c - b
                if e not in P_set:
                    ext_3aps.append((a, b, c, e))
    print(f"  Full-set external Closed-3-AP leaks (a<b<c in P, 2c-b outside P): {len(ext_3aps)} (sample={ext_3aps[:5]})")

    # 2. Check prefix-by-prefix D^(1) and D^(2) at checkpoints n_k (including full n)!
    # Note: for a genuine prefix of a bijection, EVERY prefix P_k MUST have 0 external 3-AP leaks?
    # Wait: if e = 2c-b is inside seq[k:], it's ALREADY violated inside seq (impossible since seq is 4-AP-free!).
    # So ONLY e outside seq can leak!
    def build_and_check_d1_d2(pref):
        pset = set(pref)
        adj = defaultdict(set)
        k = len(pref)
        for i in range(k):
            a = pref[i]
            for j in range(i + 1, k):
                b = pref[j]
                v = 2 * b - a
                u = 3 * b - 2 * a
                if u not in pset and v not in pset:
                    adj[u].add(v)

        def find_cycle(graph):
            indeg = defaultdict(int)
            nodes = set(graph.keys())
            for u, vs in graph.items():
                for v in vs:
                    nodes.add(v)
                    indeg[v] += 1
            q = deque([x for x in nodes if indeg[x] == 0])
            vis = 0
            while q:
                x = q.popleft()
                vis += 1
                for y in graph.get(x, ()):
                    indeg[y] -= 1
                    if indeg[y] == 0:
                        q.append(y)
            return vis < len(nodes), len(nodes), sum(len(vs) for vs in graph.values())

        has_c1, nv1, ne1 = find_cycle(adj)

        # Compute reachability & iterate D^(2) closure!
        adj2 = defaultdict(set, {u: set(vs) for u, vs in adj.items()})
        derived = 0
        for it in range(5):
            # Compute all reachable pairs u ->+ v via BFS from each u with out-edges
            new_edges = []
            for u in list(adj2.keys()):
                seen = set()
                dq = deque(adj2[u])
                while dq:
                    v = dq.popleft()
                    if v in seen:
                        continue
                    seen.add(v)
                    for w in adj2.get(v, ()):
                        if w not in seen:
                            dq.append(w)
                for v in seen:
                    if u == v:
                        return has_c1, True, nv1, ne1, derived
                    # R1: u ->+ v, 2u-v in P, 2v-u in U => (2v-u) -> v
                    if (2 * u - v) in pset:
                        w = 2 * v - u
                        if w not in pset and v not in adj2[w]:
                            new_edges.append((w, v))
                    # R2: u ->+ v, 3u-2v in P, 2u-v in U => u -> (2u-v)
                    if (3 * u - 2 * v) in pset:
                        w = 2 * u - v
                        if w not in pset and w not in adj2[u]:
                            new_edges.append((u, w))
            if not new_edges:
                break
            for x, y in new_edges:
                if y not in adj2[x]:
                    adj2[x].add(y)
                    derived += 1
            has_c2, _, _ = find_cycle(adj2)
            if has_c2:
                return has_c1, True, nv1, ne1, derived
        has_c2, _, _ = find_cycle(adj2)
        return has_c1, has_c2, nv1, ne1, derived

    for frac_k in [n // 3, n // 2, 2 * n // 3, n]:
        c1, c2, nv1, ne1, der = build_and_check_d1_d2(seq[:frac_k])
        print(f"  prefix[:{frac_k:2d}]: D1_cycle={c1}, D2_cycle={c2} (|V_D1|={nv1}, |E_D1|={ne1}, D2_derived={der})")


if __name__ == "__main__":
    print("=== 1. Cross-Track Ambient D^(1)/D^(2) Check on Surviving SAT Models ===")
    for name, g, R in [
        ("Linear c=4.00, R=31", lambda r: int(math.floor(4.00 * r)), 31),
        ("Linear c=4.50, R=35", lambda r: int(math.floor(4.50 * r)), 35),
        ("Superlinear 2*r*log2(r+2), R=35", lambda r: int(math.floor(2.0 * r * math.log2(r + 2))), 35),
    ]:
        sat, model, var, _, _, _, _, _, _ = solve_multiscale_cut(R, g)
        assert sat
        seq, _, _ = inspect_model_ranks(R, model, var, g)
        check_ambient_d1_d2(seq, name)

    print("\n=== 2. Targeted High-r_max Harmonic RC2 Push at R=18 (sc=2..12, 2..13, 2..14) ===")
    for r_max in [11, 12, 13]:
        sc = list(range(2, r_max + 1))
        w = [max(1, int(round(64.0 / (r * r)))) for r in sc]
        run_rc2_experiment(18, sc, w, halo_mult=3, label=f"R=18 harm [2..{r_max}]")
