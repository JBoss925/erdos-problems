"""
deep_probe.py
1. Trace exact D^(2)(P_n) death step & minimal cycle on seq_direct_min_abs.txt and other strategies.
2. Measure exact halo Ancestor-Cone & Nilpotency Index explosion of 2adic_full([-r, r]).
3. Test an Anti-Hydra / D^(2)-guarded constructive builder on Z!
"""
import os
import sys
from collections import deque, defaultdict

LAB_DIR = os.path.dirname(os.path.abspath(__file__))


class PyDigraph:
    """Exact D(P_n) + D^(2)(P_n) tracker with full witness & cycle provenance."""
    def __init__(self):
        self.placed = []
        self.pos = {}
        self.out_e = defaultdict(set)
        self.in_e = defaultdict(set)
        self.min_p = 10**18
        self.max_p = -10**18

    def place(self, x):
        assert x not in self.pos
        t = len(self.placed)
        # remove incident active edges
        for y in list(self.out_e.get(x, ())):
            self.in_e[y].discard(x)
        self.out_e.pop(x, None)
        for u in list(self.in_e.get(x, ())):
            self.out_e[u].discard(x)
        self.in_e.pop(x, None)

        self.pos[x] = t
        self.placed.append(x)
        if x < self.min_p: self.min_p = x
        if x > self.max_p: self.max_p = x

        for a in self.placed[:-1]:
            v = 2 * x - a
            u = 3 * x - 2 * a
            if u not in self.pos and v not in self.pos:
                self.out_e[u].add(v)
                self.in_e[v].add(u)

    def anc_size(self, target):
        if target in self.pos:
            return 0
        vis = {target}
        q = deque([target])
        while q:
            v = q.popleft()
            for u in self.in_e.get(v, ()):
                if u not in vis:
                    vis.add(u)
                    q.append(u)
        return len(vis) - 1

    def nilpotency_index(self):
        nodes = set(self.out_e.keys()) | set(self.in_e.keys())
        nodes = {v for v in nodes if v not in self.pos and (self.out_e[v] or self.in_e[v])}
        if not nodes:
            return 1
        indeg = {v: len(self.in_e[v]) for v in nodes}
        q = deque([v for v in nodes if indeg[v] == 0])
        dist = {v: 0 for v in nodes}
        seen = 0
        while q:
            u = q.popleft()
            seen += 1
            du = dist[u]
            for v in self.out_e[u]:
                if v in indeg:
                    if du + 1 > dist[v]:
                        dist[v] = du + 1
                    indeg[v] -= 1
                    if indeg[v] == 0:
                        q.append(v)
        if seen < len(nodes):
            return -1
        return max(dist.values()) + 1

    def check_d2_with_trace(self, hull_only=True):
        """Run exact D^(2) closure on active vertices in (min_p, max_p) (or all active).
        Returns (is_acyclic, num_derived, cycle_trace_list_or_None)."""
        nodes = set()
        for u, vs in self.out_e.items():
            if vs:
                if not hull_only or (self.min_p < u < self.max_p):
                    nodes.add(u)
                for v in vs:
                    if not hull_only or (self.min_p < v < self.max_p):
                        nodes.add(v)
        if not nodes:
            return True, 0, None

        adj = {u: set() for u in nodes}
        prov = {}  # (u, v) -> reason string
        for u in nodes:
            for v in self.out_e[u]:
                if v in nodes:
                    adj[u].add(v)
                    a = 3 * v - 2 * u
                    b = 2 * v - u
                    prov[(u, v)] = f"D1({a}@{self.pos[a]}<{b}@{self.pos[b]})"

        derived = 0
        while True:
            # Compute reachability via DFS/BFS per node (N <= 400 is instant!)
            reach = {}
            for s in nodes:
                vis = set()
                stack = list(adj[s])
                while stack:
                    cur = stack.pop()
                    if cur == s:
                        # Found cycle! Extract shortest cycle via BFS
                        q = deque([(s, [s])])
                        bvis = {s}
                        while q:
                            curr, path = q.popleft()
                            for nxt in adj[curr]:
                                if nxt == s:
                                    cyc = path + [s]
                                    trace = [(cyc[i], cyc[i+1], prov[(cyc[i], cyc[i+1])])
                                             for i in range(len(cyc)-1)]
                                    return False, derived, trace
                                if nxt not in bvis:
                                    bvis.add(nxt)
                                    q.append((nxt, path + [nxt]))
                    if cur not in vis:
                        vis.add(cur)
                        stack.extend(adj[cur])
                reach[s] = vis

            added = 0
            for u in nodes:
                for v in reach[u]:
                    # Rule 1: a = 2u - v in P_n, w = 2v - u in nodes => w -> v
                    a1 = 2 * u - v
                    if a1 in self.pos:
                        w1 = 2 * v - u
                        if w1 in nodes and v not in adj[w1]:
                            adj[w1].add(v)
                            prov[(w1, v)] = f"D2_R1(a={a1}@{self.pos[a1]}, {u}<*{v})"
                            derived += 1
                            added += 1
                    # Rule 2: a = 3u - 2v in P_n, w = 2u - v in nodes => u -> w
                    a2 = 3 * u - 2 * v
                    if a2 in self.pos:
                        w2 = 2 * u - v
                        if w2 in nodes and w2 not in adj[u]:
                            adj[u].add(w2)
                            prov[(u, w2)] = f"D2_R2(a={a2}@{self.pos[a2]}, {u}<*{v})"
                            derived += 1
                            added += 1
            if added == 0:
                return True, derived, None


def trace_d2_death(seq_file):
    path = os.path.join(LAB_DIR, seq_file)
    if not os.path.exists(path):
        return
    with open(path) as f:
        seq = [int(x.strip()) for x in f if x.strip()]
    g = PyDigraph()
    print(f"\n=== EXACT D^(2) DEATH TRACE: {seq_file} ===")
    for i, x in enumerate(seq[:80]):
        g.place(x)
        if i >= 6:
            ok, der, trace = g.check_d2_with_trace(hull_only=True)
            if not ok:
                print(f"  FIRST D^(2) DEATH at step n={i+1}, placed x={x}, derived={der}!")
                print(f"  Prefix P_{i+1}: {seq[:i+1]}")
                print(f"  Exact D^(2) cycle (len={len(trace)}):")
                for u, v, rsn in trace:
                    print(f"    {u} -> {v}   [{rsn}]")
                return
    print("  Survived D^(2) through first 80 steps!")


def probe_2adic_halo():
    print("\n=== 2ADIC_FULL([-r, r]) HALO ANCESTOR-CONE & NILPOTENCY EXPLOSION ===")
    print(f"{'r':>4s} {'n=2r+1':>7s} {'active_E':>10s} {'nilpot':>8s} {'anc(r+1)':>10s} {'anc(r+2)':>10s} {'anc(-r-1)':>10s} {'max_anc_2r':>11s} {'T_lb(2r)/2r':>12s}")
    for r in [4, 8, 12, 16, 24, 32, 48, 64]:
        vals = list(range(-r, r + 1))
        def key2(x, bits=12):
            u = x & ((1 << bits) - 1)
            res = 0
            for _ in range(bits):
                res = (res << 1) | (u & 1)
                u >>= 1
            return res
        seq = sorted(vals, key=lambda v: key2(v))
        g = PyDigraph()
        for x in seq:
            g.place(x)
        n = len(seq)
        active_e = sum(len(vs) for vs in g.out_e.values())
        nilp = g.nilpotency_index()
        a1 = g.anc_size(r + 1)
        a2 = g.anc_size(r + 2)
        am1 = g.anc_size(-r - 1)
        max_anc = max(g.anc_size(v) for v in range(-2*r, 2*r+1) if v not in g.pos)
        t_lb = (n + max_anc) / (2.0 * r)
        print(f"{r:4d} {n:7d} {active_e:10d} {nilp:8d} {a1:10d} {a2:10d} {am1:10d} {max_anc:11d} {t_lb:12.4f}")


if __name__ == "__main__":
    for fn in ["seq_direct_min_abs.txt", "seq_direct_beck.txt", "seq_direct_2adic_hybrid.txt", "seq_direct_unlock_target.txt"]:
        trace_d2_death(fn)
    probe_2adic_halo()
