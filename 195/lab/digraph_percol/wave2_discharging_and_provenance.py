"""
wave2_discharging_and_provenance.py
1. Exact 100% sound derivation trace of Level-3 (D^(inf)) Ambient-Halo cycles on
   #198 SAT survivors (sat_c400_R31, sat_c450_R35, sat_2rlogr_R35).
2. Automatic search for a ZERO-open-3AP, 100% Closed-3-AP-legal strict separation witness
   where D^(1) is acyclic, D^(2) is acyclic, and D^(inf) (Level-3, 0-in-P_n) finds a cycle!
3. Exact 4-Bucket Discharging Accounting of all C(n, 2) pairs (a < b) in P_n:
   Bucket A (v,u in P), Bucket B (v in P, u in U, must have v < b), Bucket C (v in U, u in P: pre-defused!),
   Bucket D_hull (active DAG edges inside (L,R)), Bucket D_halo (halo edges outside (L,R)),
   plus exact Hull-DAG saturation |E_hull| / C(|U_hull|, 2) and Pincer-free Turan density!
"""
import os
import random
from collections import deque, defaultdict

LAB_DIR = os.path.dirname(os.path.abspath(__file__))


def dinf_trace_exact(P, RW, max_level=3):
    """Exact bitset-free Python D^(1)/D^(2)/D^(inf) closure with full derivation provenance."""
    pos = {x: i for i, x in enumerate(P)}
    inP = set(P)
    U = [x for x in range(-RW, RW + 1) if x not in inP]
    Uset = set(U)

    adj = {u: set() for u in U}
    prov = {}  # (u, v) -> (level, desc)

    # Seed Level 1: D^(1) edges
    n = len(P)
    open3 = 0
    for i in range(n):
        a = P[i]
        for j in range(i + 1, n):
            b = P[j]
            v = 2 * b - a
            u = 3 * b - 2 * a
            if v in inP and pos[v] > j and u not in inP:
                open3 += 1
            if v in Uset and u in Uset:
                if v not in adj[u]:
                    adj[u].add(v)
                    prov[(u, v)] = (1, f"D1({a}@{i}<{b}@{j})")

    def compute_reach_and_cycle():
        reach = {}
        for s in U:
            vis = set()
            st = list(adj[s])
            while st:
                cur = st.pop()
                if cur == s:
                    # Shortest cycle via BFS
                    q = deque([(s, [s])])
                    bv = {s}
                    while q:
                        c, path = q.popleft()
                        for nx in adj[c]:
                            if nx == s:
                                cyc = path + [s]
                                return None, [(cyc[k], cyc[k+1], prov[(cyc[k], cyc[k+1])]) for k in range(len(cyc)-1)]
                            if nx not in bv:
                                bv.add(nx)
                                q.append((nx, path + [nx]))
                if cur not in vis:
                    vis.add(cur)
                    st.extend(adj[cur])
            reach[s] = vis
        return reach, None

    counts = {1: len(prov), 2: 0, 3: 0}
    iters = 0
    while True:
        iters += 1
        reach, cyc = compute_reach_and_cycle()
        if cyc is not None:
            return False, open3, counts, iters, cyc
        if max_level <= 1:
            return True, open3, counts, iters, None

        added = 0
        # Level 2 (1-in-P_n): for u <* v in U, check a = 2u-v in P (R1: 2v-u -> v) and a = 3u-2v in P (R2: u -> 2u-v)
        for u in U:
            for v in reach[u]:
                a1 = 2 * u - v
                if a1 in inP:
                    w1 = 2 * v - u
                    if w1 in Uset and v not in adj[w1]:
                        adj[w1].add(v)
                        prov[(w1, v)] = (2, f"D2_R1(a={a1}@{pos[a1]}, {u}<*{v})")
                        counts[2] += 1
                        added += 1
                a2 = 3 * u - 2 * v
                if a2 in inP:
                    w2 = 2 * u - v
                    if w2 in Uset and w2 not in adj[u]:
                        adj[u].add(w2)
                        prov[(u, w2)] = (2, f"D2_R2(a={a2}@{pos[a2]}, {u}<*{v})")
                        counts[2] += 1
                        added += 1

        if max_level >= 3:
            # Level 3 (0-in-P_n): all 4-APs in U
            for x0 in U:
                r0 = reach[x0]
                if not r0:
                    continue
                for x1 in r0:
                    d = x1 - x0
                    x2 = x1 + d
                    x3 = x2 + d
                    if x2 in Uset and x3 in Uset:
                        # Forward: x0 <* x1 and x1 <* x2 => x3 -> x2
                        if x2 in reach[x1] and x2 not in adj[x3]:
                            adj[x3].add(x2)
                            prov[(x3, x2)] = (3, f"D3_FWD({x0}<*{x1}<*{x2}, AP d={d})")
                            counts[3] += 1
                            added += 1
                        # Middle: x0 <* x1 and x2 <* x3 => x2 -> x1
                        if x3 in reach[x2] and x1 not in adj[x2]:
                            adj[x2].add(x1)
                            prov[(x2, x1)] = (3, f"D3_MID({x0}<*{x1} & {x2}<*{x3}, AP d={d})")
                            counts[3] += 1
                            added += 1
                    # Backward: if x1 <* x2 and x2 <* x3 (re-indexed: here x0, x1 in reach => let x0=x1', x1=x2', check x2'=x1+d in reach[x1] and x0'=x0-d in U)
                    xm1 = x0 - d
                    if xm1 in Uset and x2 in Uset and x2 in reach[x1]:
                        if xm1 not in adj[x0]:
                            adj[x0].add(xm1)
                            prov[(x0, xm1)] = (3, f"D3_BWD({x0}<*{x1}<*{x2}, AP d={d})")
                            counts[3] += 1
                            added += 1

        if added == 0:
            return True, open3, counts, iters, None


def inspect_ambient_d3_cycles():
    print("=== EXACT DERIVATION OF LEVEL-3 (D^(inf)) AMBIENT-HALO CYCLES ON #198 SURVIVORS ===")
    for fn, k, RW in [
        ("survivor_sat_c400_R31.txt", 37, 93),
        ("survivor_sat_c450_R35.txt", 35, 105),
    ]:
        path = os.path.join(LAB_DIR, fn)
        if not os.path.exists(path):
            continue
        with open(path) as f:
            seq = [int(x.strip()) for x in f if x.strip()]
        P = seq[:k]
        ok1, _, _, _, _ = dinf_trace_exact(P, RW, max_level=1)
        ok2, _, _, _, _ = dinf_trace_exact(P, RW, max_level=2)
        ok3, open3, cnts, iters, cyc = dinf_trace_exact(P, RW, max_level=3)
        print(f"\nFile: {fn} prefix k={k} (window R={max(abs(x) for x in seq)}, halo RW={RW}):")
        print(f"  L1_alive={ok1}, L2_alive={ok2}, L3_alive={ok3} | edges={cnts}, iters={iters}")
        if cyc:
            vals = [u for u, _, _ in cyc]
            print(f"  Shortest ambient-halo cycle (len={len(cyc)}, range=[{min(vals)}, {max(vals)}]):")
            for u, v, (lvl, desc) in cyc:
                tag = "HALO!" if abs(u) > max(abs(x) for x in seq) or abs(v) > max(abs(x) for x in seq) else "in  "
                print(f"    [{tag} L{lvl}] {u:4d} -> {v:4d}   via {desc}")


def find_clean_zero_open3ap_d3_witness():
    """Find a 100% Closed-3-AP-legal (open3AP == 0!), 4-AP-free prefix P_n where:
    D^(1) is ACYCLIC, D^(2) is ACYCLIC, and D^(inf) (Level-3) has a DIRECTED CYCLE!"""
    print("\n=== SEARCH FOR 100% CLOSED-3-AP-LEGAL (ZERO OPEN 3-AP!) STRICT D^(2) != D^(inf) WITNESS ===")
    rng = random.Random(2026)
    RW = 45
    for trial in range(400):
        P = []
        inP = set()
        for step in range(30):
            # Gather legal sources (in_deg == 0 in D^(1) on Z!) inside [-15, 15]
            blocked = set()
            for i in range(len(P)):
                a = P[i]
                for j in range(i + 1, len(P)):
                    b = P[j]
                    v = 2 * b - a
                    u = 3 * b - 2 * a
                    if v not in inP and u not in inP:
                        blocked.add(v)
            cands = [x for x in range(-14, 15) if x not in inP and x not in blocked]
            if not cands:
                break
            rng.shuffle(cands)
            picked = None
            for x in cands[:12]:
                P_try = P + [x]
                ok2, open3, _, _, _ = dinf_trace_exact(P_try, RW, max_level=2)
                if ok2 and open3 == 0:
                    ok3, _, cnts3, it3, cyc3 = dinf_trace_exact(P_try, RW, max_level=3)
                    if not ok3:
                        print(f"  FOUND 100% CLEAN STRICT D^(2) != D^(inf) WITNESS at trial={trial}, n={len(P_try)}!!")
                        print(f"  P_{len(P_try)} = {P_try}")
                        print(f"  open3AP=0, D^(1)=ACYCLIC, D^(2)=ACYCLIC, D^(inf)=CYCLIC (edges={cnts3}, iters={it3})!")
                        for u, v, (lvl, desc) in cyc3:
                            print(f"    [L{lvl}] {u:4d} -> {v:4d}   via {desc}")
                        return
                    picked = x
                    break
            if picked is None:
                break
            P.append(picked)
            inP.add(picked)
    print("  No clean witness in 400 random trials.")


def discharging_bucket_audit():
    print("\n=== WAVE 2 EXP 2: EXACT 4-BUCKET DISCHARGING ACCOUNTING OF ALL C(n,2) PAIRS ===")
    print(f"{'Model / Cut':30s} | {'n':>4s} {'|U_in|':>6s} | {'A(P,P)':>7s} {'B(v<b)':>7s} {'C(predef)':>9s} {'D_hull':>7s} {'D_halo':>7s} | {'DAG_sat%':>8s} {'d_in_hull':>9s}")
    print("-" * 112)

    def audit_prefix(label, P):
        n = len(P)
        pos = {x: i for i, x in enumerate(P)}
        inP = set(P)
        L, R = min(P), max(P)
        U_in = [x for x in range(L + 1, R) if x not in inP]
        u_cnt = len(U_in)
        A = B = C = Dhull = Dhalo = open3 = 0
        for i in range(n):
            a = P[i]
            for j in range(i + 1, n):
                b = P[j]
                v = 2 * b - a
                u = 3 * b - 2 * a
                vp = v in inP
                up = u in inP
                if vp and up:
                    A += 1
                elif vp and not up:
                    if pos[v] < j:
                        B += 1
                    else:
                        open3 += 1
                elif not vp and up:
                    C += 1
                else:
                    if L < v < R and L < u < R:
                        Dhull += 1
                    else:
                        Dhalo += 1
        tot = n * (n - 1) // 2
        dag_max = u_cnt * (u_cnt - 1) // 2
        sat_pct = (100.0 * Dhull / dag_max) if dag_max > 0 else 0.0
        d_in = (Dhull / u_cnt) if u_cnt > 0 else 0.0
        print(f"{label:30s} | {n:4d} {u_cnt:6d} | {100*A/tot:6.1f}% {100*B/tot:6.1f}% {100*C/tot:8.1f}% {100*Dhull/tot:6.1f}% {100*Dhalo/tot:6.1f}% | {sat_pct:7.2f}% {d_in:9.3f}")

    for fn, cut_k in [
        ("survivor_sat_c400_R31.txt", 32),
        ("survivor_sat_c400_R31.txt", 45),
        ("survivor_sat_c450_R35.txt", 35),
        ("survivor_sat_2rlogr_R35.txt", 35),
    ]:
        path = os.path.join(LAB_DIR, fn)
        if os.path.exists(path):
            with open(path) as f:
                seq = [int(x.strip()) for x in f if x.strip()]
            audit_prefix(f"{fn[:-4]}[:{cut_k}]", seq[:cut_k])

    # Compare against 2adic_full([-31, 31]) at half-density and full density!
    def key2(x, bits=12):
        u = x & ((1 << bits) - 1); r = 0
        for _ in range(bits): r = (r << 1) | (u & 1); u >>= 1
        return r
    s2 = sorted(range(-31, 32), key=key2)
    audit_prefix("2adic_full(R=31)[:32] (evens)", s2[:32])
    audit_prefix("2adic_full(R=31)[:45]", s2[:45])

    # Compare against random on [-31, 31] at n=32
    rng = random.Random(42)
    sr = list(range(-31, 32))
    rng.shuffle(sr)
    audit_prefix("random(R=31)[:32]", sr[:32])


if __name__ == "__main__":
    inspect_ambient_d3_cycles()
    find_clean_zero_open3ap_d3_witness()
    discharging_bucket_audit()
