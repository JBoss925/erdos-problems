"""
Wave 3 Moonshot: Instant Clause-Core Extraction for Joint (2,3)-Scale on Z!
Uses selector assumptions on ALL 4-APs to extract the EXACT minimal set of 4-APs
and integers used in the UNSAT proof of:
  - M=42, N=68 with the 5 edges [(-2,-51), (-2,-45), (-2,63), (2,45), (2,51)]
  - M=35, N=60 with the 6 edges [(-2,-51), (-2,-45), (-2,-39), (-2,39), (2,45), (2,51)]
  - M=28, N=53 with the 7 edges [(-2,-45), (-2,-39), (-2,-33), (-2,33), (-2,39), (2,45), (2,51)]
"""
import time
from pysat.solvers import Solver


def extract_minimal_4ap_proof(N, extra_edges, m_list=(2, 3)):
    elts = list(range(-N, N + 1))
    n = len(elts)
    idx = {x: i for i, x in enumerate(elts)}
    var_id = {}
    vid = 1
    for i in range(n):
        for j in range(i + 1, n):
            var_id[(i, j)] = vid
            vid += 1
    def lt(i, j): return var_id[(i, j)] if i < j else -var_id[(j, i)]

    clauses = []
    # Transitivity
    for i in range(n):
        for j in range(i + 1, n):
            vij = var_id[(i, j)]
            for k in range(j + 1, n):
                vjk, vik = var_id[(j, k)], var_id[(i, k)]
                clauses.append([-vij, -vjk, vik])
                clauses.append([vij, vjk, -vik])
    # 0 < x, x < mx
    i0 = idx[0]
    for x in elts:
        if x != 0:
            clauses.append([lt(i0, idx[x])])
            for m in m_list:
                if (m * x) in idx:
                    clauses.append([lt(idx[x], idx[m * x])])
    # Scale invariance
    for m in m_list:
        for i in range(n):
            mxi = m * elts[i]
            if mxi not in idx: continue
            imxi = idx[mxi]
            for j in range(i + 1, n):
                mxj = m * elts[j]
                if mxj not in idx: continue
                l1, l2 = lt(i, j), lt(imxi, idx[mxj])
                clauses.append([-l1, l2])
                clauses.append([l1, -l2])
    # Extra edges
    for u, v in extra_edges:
        clauses.append([lt(idx[u], idx[v])])

    # 4-APs WITH selector variables!
    ap_sels = []
    sel_to_ap = {}
    es = set(elts)
    for i in range(n):
        a = elts[i]
        for j in range(i + 1, n):
            b = elts[j]
            d = b - a
            c, e = b + d, b + 2 * d
            if c in es and e in es:
                sel = vid
                vid += 1
                ap_sels.append(sel)
                sel_to_ap[sel] = (a, b, c, e)
                lab, lbc, lce = lt(i, j), lt(j, idx[c]), lt(idx[c], idx[e])
                clauses.append([-sel, -lab, -lbc, -lce])
                clauses.append([-sel, lab, lbc, lce])

    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=clauses) as s:
        sat = s.solve(assumptions=ap_sels)
        assert not sat, "Expected UNSAT!"
        core = list(s.get_core())
        print(f"  Initial 4-AP core size: {len(core)} (from {len(ap_sels)} 4-APs) in {time.time()-t0:.2f}s", flush=True)
        # Shrink to EXACT minimal 4-AP subset!
        for sel in list(core):
            trial = [x for x in core if x != sel]
            if not s.solve(assumptions=trial):
                core = trial
        aps = sorted([sel_to_ap[x] for x in core])
        verts = sorted({v for ap in aps for v in ap} | {v for ed in extra_edges for v in ed})
        print(f"  MINIMAL 4-AP CORE: {len(aps)} 4-APs, {len(verts)} touched integers ({time.time()-t0:.2f}s)!", flush=True)
        print(f"  Touched integers: {verts}", flush=True)
        print(f"  Minimal 4-APs:", flush=True)
        for ap in aps:
            print(f"    {ap}  (d={ap[1]-ap[0]})", flush=True)
        return aps, verts


if __name__ == '__main__':
    print("=== Extracting Exact Minimal 4-AP Proof for M=42, N=68 (5 edges) ===", flush=True)
    e5 = [(-2, -51), (-2, -45), (-2, 63), (2, 45), (2, 51)]
    aps42, v42 = extract_minimal_4ap_proof(68, e5)

    print("\n=== Extracting Exact Minimal 4-AP Proof for M=35, N=60 (6 edges) ===", flush=True)
    e6 = [(-2, -51), (-2, -45), (-2, -39), (-2, 39), (2, 45), (2, 51)]
    aps35, v35 = extract_minimal_4ap_proof(60, e6)
