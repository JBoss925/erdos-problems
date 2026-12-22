"""
test_jump_backfill.py
Test the Skip-1 Jump-Ahead / Backfill Shell Grammar (S_0, S_2, S_1, S_4, S_3, ...)
directly inside the exact D^(1)(P_n) & D^(2)(P_n) engine!
Tests:
  1. Pure shell-guided legal source-peeling (peel ONLY from current target shell S_k,
     preferring cycle-free sources inside S_k) for ratios gamma in [2.0, 2.5, 3.0, 3.5, 4.0].
  2. Measure exact step of first Closed-3-AP violation, D^(1) cycle, or D^(2) cycle,
     and how high covered_r reaches!
"""
import math
from collections import deque
from deep_probe import PyDigraph


def is_d1_acyclic(g, x_cand=None):
    """Exact D^(1) acyclicity check (optionally after tentatively adding x_cand)."""
    if x_cand is not None:
        # Check quick pincer first
        for a in g.placed:
            v = 2 * x_cand - a
            u = 3 * x_cand - 2 * a
            if u != x_cand and v != x_cand and u not in g.pos and v not in g.pos:
                if u in g.out_e.get(v, ()):
                    return False
    L = g.min_p if x_cand is None else min(g.min_p, x_cand)
    R = g.max_p if x_cand is None else max(g.max_p, x_cand)

    # Build temporary adjacency on hull core + new edges
    extra = []
    if x_cand is not None:
        for a in g.placed:
            v = 2 * x_cand - a
            u = 3 * x_cand - 2 * a
            if u != x_cand and v != x_cand and L < u < R and L < v < R and u not in g.pos and v not in g.pos:
                extra.append((u, v))
        if not extra:
            return True

    nodes = set()
    for v, outs in g.out_e.items():
        if v != x_cand and outs and g.in_e.get(v) and L < v < R:
            nodes.add(v)
    for u, v in extra:
        nodes.add(u)
        nodes.add(v)
    if not nodes:
        return True

    adj = {v: [] for v in nodes}
    indeg = {v: 0 for v in nodes}
    for u in nodes:
        for v in g.out_e.get(u, ()):
            if v in nodes:
                adj[u].append(v)
                indeg[v] += 1
    for u, v in extra:
        adj[u].append(v)
        indeg[v] += 1

    q = deque([v for v in nodes if indeg[v] == 0])
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    return seen == len(nodes)


def key2(x, bits=18):
    u = x & ((1 << bits) - 1)
    r = 0
    for _ in range(bits):
        r = (r << 1) | (u & 1)
        u >>= 1
    return r


def test_jump_backfill(r0, gamma, inner_mode="2adic_peel", max_shells=6):
    """Build shells S_0 = [-r0, r0], S_k = [-r_k, r_k] \ [-r_{k-1}, r_{k-1}] with r_k = round(r0 * gamma^k).
    Schedule: S_0, S_2, S_1, S_4, S_3, S_6, S_5, ...
    Inside each shell S_k, greedily peel legal D^(1)-acyclic sources from S_k!"""
    radii = [r0]
    for k in range(1, max_shells + 2):
        radii.append(int(round(radii[-1] * gamma)))

    def get_shell(k):
        hi = radii[k]
        lo = -1 if k == 0 else radii[k - 1]
        return [x for x in range(-hi, hi + 1) if abs(x) > lo]

    schedule = [0]
    for pair in range(1, max_shells, 2):
        schedule.append(pair + 1)
        schedule.append(pair)

    g = PyDigraph()
    shell_results = []
    for idx, k in enumerate(schedule):
        sh = [x for x in get_shell(k) if x not in g.pos]
        if inner_mode == "2adic_peel":
            sh.sort(key=lambda x: key2(x), reverse=(idx % 2 == 1))
        elif inner_mode == "outward_peel":
            sh.sort(key=lambda x: (abs(x), x))
        elif inner_mode == "inward_peel":
            sh.sort(key=lambda x: (-abs(x), x))

        placed_in_sh = 0
        rem = list(sh)
        while rem:
            # Find first legal cycle-free source in rem
            picked = None
            for x in rem:
                if len(g.in_e.get(x, ())) == 0 and is_d1_acyclic(g, x):
                    picked = x
                    break
            if picked is None:
                break
            g.place(picked)
            rem.remove(picked)
            placed_in_sh += 1

        # Compute covered_r and D^(2) status
        cov_r = 0
        while cov_r in g.pos and (-cov_r) in g.pos:
            cov_r += 1
        cov_r -= 1
        d2_ok = None
        if len(g.placed) <= 250:
            d2_ok, der, _ = g.check_d2_with_trace(hull_only=True)
        shell_results.append((k, len(sh), placed_in_sh, len(rem), cov_r, len(g.placed), d2_ok))
        if len(rem) > 0:
            break

    print(f"r0={r0} gamma={gamma:.1f} mode={inner_mode:12s} | total_n={len(g.placed):4d} | shells={shell_results}")


if __name__ == "__main__":
    print("=== SKIP-1 JUMP-AHEAD/BACKFILL SHELL GRAMMAR (S_0, S_2, S_1, S_4, S_3, ...) IN D(P_n) ===")
    for mode in ["2adic_peel", "inward_peel", "outward_peel"]:
        for gamma in [2.0, 2.5, 3.0, 3.5]:
            test_jump_backfill(r0=2, gamma=gamma, inner_mode=mode, max_shells=5)
