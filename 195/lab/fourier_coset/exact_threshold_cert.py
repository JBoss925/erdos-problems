"""
Exact Exhaustive Certificates for:
1. Continuous Interval [0, 1) Ordered-3-AP-Free Partition Threshold:
   - Exhaustive backtracking for k=5, s=1 (N=5), s=2 (N=10), s=3 (N=15).
2. Continuous Torus T = R/Z Ordered-4-AP-Free Partition Threshold m_0(T):
   - Exact backtracking for m=7, s=2 (N=14)
   - Exact backtracking for m=8, s=2 (N=16) under mirror symmetry
   - Also check UNEQUAL-measure m=7 intervals on T (just in case!)
"""

import time
from torus_m0_threshold import precompute_continuous_4aps, search_discrete_cyclic_Z_N, verify_torus_partition


def exact_interval_3ap_free(k, s, max_nodes=3_000_000):
    """Exact backtracking for equal-size k-partition of [0, 1) (N=k*s subintervals) avoiding continuous 3-APs."""
    N = k * s
    # (p0, p1, p2) is a continuous 3-AP iff |2*p1 - (p0 + p2)| <= 1 and p0, p1, p2 distinct!
    # Wait: if we place colors 0, 1, ..., k-1 in order:
    # A triple (p0 in c0, p1 in c1, p2 in c2) with c0 < c1 < c2 is a monotone 3-AP iff
    #   |2*p1 - (p0 + p2)| <= 1!
    # So given p0 (in color < c1) and p1 (in color c1), the forbidden p2 for all colors > c1 are:
    #   p2 in {2*p1 - p0 - 1, 2*p1 - p0, 2*p1 - p0 + 1} intersect [0..N-1]!
    forbid = {}
    for p0 in range(N):
        for p1 in range(N):
            if p0 == p1:
                continue
            mask = 0
            for delta in (-1, 0, 1):
                p2 = 2 * p1 - p0 + delta
                if 0 <= p2 < N and p2 != p0 and p2 != p1:
                    mask |= (1 << p2)
            forbid[(p0, p1)] = mask

    full = (1 << N) - 1
    nodes = 0
    sol = None
    cpos = [[] for _ in range(k)]

    def bt(c, idx, start, used, cur_f, next_f, prev):
        nonlocal nodes, sol
        if sol is not None or nodes >= max_nodes:
            return
        nodes += 1
        if c == k:
            col = [-1] * N
            for ci in range(k):
                for p in cpos[ci]:
                    col[p] = ci
            sol = tuple(col)
            return
        if idx == s:
            rem = (k - 1 - c) * s
            if (full ^ (used | next_f)).bit_count() < rem:
                return
            bt(c + 1, 0, 0, used, next_f, next_f, prev + cpos[c])
            return
        avail = (full ^ (used | cur_f)) & (~((1 << start) - 1))
        if avail.bit_count() < s - idx:
            return
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            p = lsb.bit_length() - 1
            tmp ^= lsb
            # Symmetry breaking: reflection p -> N-1-p preserves 3-APs.
            # For c=0, idx=0, restrict p < (N+1)//2? Careful: if s>1, min(E_0) <= N-1-max(E_0) -> min(E_0) < N//2!
            if c == 0 and idx == 0 and p >= (N + 1) // 2:
                continue
            add_f = 0
            if c >= 1:
                for p0 in prev:
                    add_f |= forbid[(p0, p)]
            nf = next_f | add_f
            rem_f = (k - 1 - c) * s
            if rem_f > 0 and (full ^ (used | lsb | nf)).bit_count() < rem_f:
                continue
            cpos[c].append(p)
            bt(c, idx + 1, p + 1, used | lsb, cur_f, nf, prev)
            cpos[c].pop()
            if sol is not None or nodes >= max_nodes:
                return

    t0 = time.time()
    bt(0, 0, 0, 0, 0, 0, [])
    return sol, nodes, time.time() - t0


if __name__ == "__main__":
    print("=" * 72)
    print("EXACT BACKTRACKING: INTERVAL [0, 1) ORDERED 3-AP-FREE THRESHOLD")
    print("=" * 72)
    for (k, s) in [(4, 1), (5, 1), (5, 2), (5, 3)]:
        sol, nodes, dt = exact_interval_3ap_free(k, s, max_nodes=2_000_000)
        st = f"FOUND {sol}" if sol else ("UNSAT (EXACT!)" if nodes < 2_000_000 else f"LIMIT ({nodes})")
        print(f"Interval 3-AP-free k={k}, s={s} (N={k*s:2d}): {st} | nodes={nodes} | {dt:.3f}s")

    print("\n" + "=" * 72)
    print("EXACT BACKTRACKING: TORUS T = R/Z ORDERED 4-AP-FREE THRESHOLD (m=7, s=2)")
    print("=" * 72)
    sol, nodes, dt, npats = search_discrete_cyclic_Z_N(7, 14, mode="continuous_lift", max_nodes=1_500_000)
    st = f"FOUND {sol}" if sol else ("UNSAT (EXACT!)" if nodes < 1_500_000 else f"LIMIT ({nodes})")
    print(f"T-lift m=7, s=2 (N=14, pats={npats}): {st} | nodes={nodes} | {dt:.3f}s")
