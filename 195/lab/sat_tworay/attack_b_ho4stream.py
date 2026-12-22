"""
Attack B: Boon Suan Ho's Sep 2026 4-AP-Free Permutation of N_0 and the 4-Stream Ho-Interleaving Ansatz.

Implements Ho's exact algorithm from arXiv:2609.12780 (ho-2026-four-ap-free-nat.md),
verifies 4-AP-freeness on N_0, then tests:
  1. 2-stream even-ray interleaving E_+ = 2*pi_Ho(N_0) and E_- = -2 - 2*pi_Ho(N_0) (equiv to pi_Ho vs -1-pi_Ho).
  2. Exact crossing rectangle / synchronization deadlock between E_+ and E_-.
  3. Full 4-stream interleaving E_+, E_-, O_+, O_- (both standard and shifted/asymmetric offsets!).
  4. SAT search for longest valid schedule W in {E_+, E_-, O_+, O_-}^L advancing all 4 streams!
"""

import time
from functools import cmp_to_key
from pysat.solvers import Solver


def lt2(m: int, n: int) -> bool:
    """Ho's reverse-colex 2-adic order: m <_2 n iff at least differing bit k, m_k=1, n_k=0."""
    if m == n:
        return False
    diff = m ^ n
    lsb = diff & -diff
    return bool(m & lsb)


def cmp_rev_lt2(m: int, n: int) -> int:
    """Comparator for reverse <_2 order (0 is smallest, i.e., placed FIRST)."""
    if m == n:
        return 0
    return -1 if lt2(n, m) else 1


def ho_extend(P: list[int], T: set[int]) -> list[int]:
    """
    Exact implementation of Ho's Extend(P, T) from arXiv:2609.12780.
    """
    if not P or max(P) == 0:
        S = set(P) | set(T)
        res = sorted(S, key=cmp_to_key(cmp_rev_lt2))
        assert res[:len(P)] == P
        return res

    P_set = set(P)
    T_rem = T - P_set
    if not T_rem:
        return list(P)

    P0 = [x // 2 for x in P if x % 2 == 0]
    P1 = [(x - 1) // 2 for x in P if x % 2 == 1]

    T0 = {x // 2 for x in T_rem if x % 2 == 0}
    R0 = ho_extend(P0, T0)
    E0 = R0[len(P0):]
    E = [2 * x for x in E0]
    h = max(E) if E else 0

    T1 = {(x - 1) // 2 for x in T_rem if x % 2 == 1}
    # Defuser barrier: {x in N_0 : x < h}
    # Wait: verify whether barrier is x < h (meaning odd 2x+1 < 2h+1, i.e., odd y <= 2h-1)
    # In ho-2026-four-ap-free-nat.md:
    # "set h = max E (or 0 if E = empty). T_1 = {x : 2x+1 in T} U {x in N_0 : x < h}"
    # Since h is even (h = max E), odd y <= 2h <=> 2x+1 <= 2h <=> 2x+1 <= 2h-1 <=> x <= h-1 <=> x < h!
    # EXACT MATCH!
    if h > 0:
        T1 |= set(range(h))

    R1 = ho_extend(P1, T1)
    O1 = R1[len(P1):]
    O = [2 * x + 1 for x in O1]

    return list(P) + O + E


def check_4ap_free_seq(seq: list[int]):
    """Check if sequence seq has any monotone 4-AP. Returns first offending 4-AP or None."""
    pos = {v: i for i, v in enumerate(seq)}
    n = len(seq)
    for i in range(n):
        a = seq[i]
        for j in range(i + 1, n):
            b = seq[j]
            d = b - a
            c = b + d
            pc = pos.get(c)
            if pc is not None and pc > j:
                e = c + d
                pe = pos.get(e)
                if pe is not None and pe > pc:
                    return (a, b, c, e), (i, j, pc, pe)
    return None


def generate_ho_prefix(max_target=5):
    P = []
    for t in range(max_target + 1):
        if t in set(P):
            print(f"  target {t}: already in P (len={len(P)})")
            continue
        t0 = time.time()
        P = ho_extend(P, {t})
        dt = time.time() - t0
        print(f"  after target {t}: len(P)={len(P)}, max(P)={max(P)}, time={dt:.3f}s, prefix={P[:16]}")
        if len(P) > 20000:
            break
    return P


def find_first_2stream_crossing(pi: list[int], offset: int = 1, scale_neg: int = 1):
    """
    Test whether stream A_seq = [pi[0], pi[1], ...] and B_seq = [-offset - scale_neg * pi[0], ...]
    can be interleaved into a 4-AP-free sequence!
    Even better: use SAT on interleaving variables!
    Let A[i] = pi[i] for i < m, B[j] = -offset - scale_neg * pi[j] for j < m.
    We fix the internal order A[0] < A[1] < ... < A[m-1] and B[0] < B[1] < ... < B[m-1],
    and introduce Boolean variables X_{i,j} meaning A[i] precedes B[j].
    Wait: monotonicity of X_{i,j} gives:
      - If A[i] < B[j] and i' < i, then A[i'] < B[j]: X_{i,j} -> X_{i',j}
      - If A[i] < B[j] and j' > j, then A[i] < B[j']: X_{i,j} -> X_{i,j'}
    That's ALL we need for a valid interleaving (order-preserving merge of two chains)!
    Check: any monotone 2D matrix X_{i,j} defines a unique shuffle of A[0..m-1] and B[0..m-1]!
    AND every mixed-sign 4-AP among {A[0..m-1]} U {B[0..m-1]} is a SINGLE clause (often 1-literal or 2-literal!) in X_{i,j}!
    Let's verify:
      - (1+3) B[j] < A[i1] < A[i2] < A[i3] (where i1 < i2 < i3): forbids ~X_{i1, j} => unit clause X_{i1, j}!
      - (2+2) B[j1] < B[j2] < A[i1] < A[i2] (where j1 < j2, i1 < i2): forbids ~X_{i1, j2} => unit clause X_{i1, j2}!
      - (3+1) B[j1] < B[j2] < B[j3] < A[i] (where j1 < j2 < j3): forbids ~X_{i, j3} => unit clause X_{i, j3}!
      - And similarly A before B gives unit clauses ~X_{i, j}!
    WAIT A SECOND! EVERY SINGLE CROSS-STREAM 4-AP IN A 2-STREAM INTERLEAVING IS A UNIT CLAUSE ON X_{i, j}!!
    THAT MEANS 2-STREAM INTERLEAVING IS POLYNOMIAL-TIME (2-SAT / HORN / DIRECT RECTANGLE CHECK)!
    """
    pass


def test_2stream_interleaving(pi: list[int], offset: int = 1, max_m: int = 500, reverse_sign_only=True):
    """
    Exact check whether A = [pi[0..m-1]] and B = [-offset - pi[0..m-1]] can be interleaved without 4-APs!
    Every cross-stream 4-AP (with internal chains fixed) forces either A[i] < B[j] (must_A_before_B)
    or B[j] < A[i] (must_B_before_A)!
    A valid interleaving exists iff there is NO pair (i1, j1) with A[i1] < B[j1] forced
    and (i2, j2) with B[j2] < A[i2] forced such that i2 <= i1 and j1 <= j2!
    (Because A[i2] <= A[i1] < B[j1] <= B[j2] < A[i2] is a cycle — literally Marquez's Crossing Rectangle!)
    """
    m = min(max_m, len(pi))
    A = pi[:m]
    B = [-offset - x for x in pi[:m]]
    posA = {v: i for i, v in enumerate(A)}
    posB = {v: j for j, v in enumerate(B)}

    # Collect forced relations:
    # A_before_B: list of (i, j, ap4, kind) meaning A[i] MUST precede B[j]
    # B_before_A: list of (j, i, ap4, kind) meaning B[j] MUST precede A[i]
    # To avoid O(m^2) for huge m, we incrementally find the smallest m that deadlocks!
    A_bef = []  # (max_idx_needed, i, j, ap, kind)
    B_bef = []  # (max_idx_needed, j, i, ap, kind)

    all_vals = [(v, 'A', i) for i, v in enumerate(A)] + [(v, 'B', j) for j, v in enumerate(B)]
    val_map = {}
    for v, s, idx in all_vals:
        val_map[v] = (s, idx)

    # Enumerate all 4-APs in A U B that cross streams
    # Wait: for each pair in A or B? Better: iterate over pairs (x in A, y in B) that form the crossing step!
    # In any mixed-sign 4-AP (t0, t1, t2, t3) of integers (either increasing or decreasing):
    # It crosses between B (<0) and A (>=0) at exactly one adjacent pair (u, v) with u in B, v in A (or vice versa)!
    # Wait: if offset > 1, all of B is < 0 and all of A is >= 0!
    for i, a in enumerate(A):
        for j, b in enumerate(B):
            h = a - b  # > 0 since a >= 0 > b
            if h <= 0:
                continue
            # Check all 3 crossing positions for increasing AP (b -> a, step +h) and decreasing AP (a -> b, step -h):
            # 1) (b, a, a+h, a+2h):
            c1 = posA.get(a + h)
            c2 = posA.get(a + 2 * h)
            if c1 is not None and c2 is not None:
                # Increasing in time: b < a < c1 < c2 (forbids B[j] < A[i] when i < c1 < c2) -> forces A[i] < B[j]
                if i < c1 < c2:
                    A_bef.append((max(i, j, c1, c2), i, j, (b, a, a + h, a + 2 * h), "1+3_inc"))
                # Decreasing in time: c2 < c1 < a < b (forbids A[i] < B[j] when c2 < c1 < i) -> forces B[j] < A[i]
                if c2 < c1 < i:
                    B_bef.append((max(i, j, c1, c2), j, i, (a + 2 * h, a + h, a, b), "3+1_dec"))
            # 2) (b-h, b, a, a+h):
            d1 = posB.get(b - h)
            if d1 is not None and c1 is not None:
                # Inc in time: d1 < j and i < c1, forbids B[j] < A[i] -> forces A[i] < B[j]
                if d1 < j and i < c1:
                    A_bef.append((max(i, j, d1, c1), i, j, (b - h, b, a, a + h), "2+2_inc"))
                # Dec in time: c1 < i and j < d1, forbids A[i] < B[j] -> forces B[j] < A[i]
                if c1 < i and j < d1:
                    B_bef.append((max(i, j, d1, c1), j, i, (a + h, a, b, b - h), "2+2_dec"))
            # 3) (b-2h, b-h, b, a):
            d2 = posB.get(b - 2 * h)
            if d1 is not None and d2 is not None:
                # Inc in time: d2 < d1 < j, forbids B[j] < A[i] -> forces A[i] < B[j]
                if d2 < d1 < j:
                    A_bef.append((max(i, j, d1, d2), i, j, (b - 2 * h, b - h, b, a), "3+1_inc"))
                # Dec in time: j < d1 < d2, forbids A[i] < B[j] -> forces B[j] < A[i]
                if j < d1 < d2:
                    B_bef.append((max(i, j, d1, d2), j, i, (a, b, b - h, b - 2 * h), "1+3_dec"))

    # Find smallest prefix M (meaning all involved indices < M) that has a crossing rectangle!
    best_M = None
    best_pair = None
    for m1, i1, j1, ap1, k1 in A_bef:
        for m2, j2, i2, ap2, k2 in B_bef:
            if i2 <= i1 and j1 <= j2:
                M_req = max(m1, m2) + 1
                if best_M is None or M_req < best_M:
                    best_M = M_req
                    best_pair = ((i1, j1, ap1, k1), (j2, i2, ap2, k2))

    return best_M, best_pair, len(A_bef), len(B_bef)


def test_4stream_ho_sat(pi: list[int], L_per_stream: int = 12, offsets=(0, -2, 1, -1), scales=(2, -2, 2, -2)):
    """
    Full 4-stream interleaving SAT check:
      Streams s in {0,1,2,3}:
        S_s[k] = offsets[s] + scales[s] * pi[k]   for k = 0 .. L_per_stream - 1.
    Internal order of each stream is FIXED: S_s[0] < S_s[1] < ... < S_s[L-1].
    Variables: P[(s1, i1, s2, i2)] for s1 < s2 meaning S_{s1}[i1] precedes S_{s2}[i2].
    """
    K = L_per_stream
    streams = [[offsets[s] + scales[s] * pi[k] for k in range(K)] for s in range(4)]
    # Verify all elements are distinct
    val_to_loc = {}
    for s in range(4):
        for k, v in enumerate(streams[s]):
            assert v not in val_to_loc, f"Collision at {v}!"
            val_to_loc[v] = (s, k)

    # Create pairwise order vars between elements of DIFFERENT streams
    var = {}
    nxt = 1
    for s1 in range(4):
        for s2 in range(s1 + 1, 4):
            for i in range(K):
                for j in range(K):
                    var[(s1, i, s2, j)] = nxt
                    nxt += 1

    def lt_loc(loc1, loc2):
        s1, i1 = loc1
        s2, i2 = loc2
        if s1 == s2:
            return None  # constant: i1 < i2
        if s1 < s2:
            return var[(s1, i1, s2, i2)]
        else:
            return -var[(s2, i2, s1, i1)]

    clauses = []
    # Monotonicity with each stream's fixed internal order:
    # S_{s1}[i] < S_{s2}[j] => S_{s1}[i-1] < S_{s2}[j] and S_{s1}[i] < S_{s2}[j+1]
    for s1 in range(4):
        for s2 in range(s1 + 1, 4):
            for i in range(K):
                for j in range(K):
                    v = var[(s1, i, s2, j)]
                    if i > 0:
                        clauses.append([-v, var[(s1, i - 1, s2, j)]])
                    if j + 1 < K:
                        clauses.append([-v, var[(s1, i, s2, j + 1)]])

    # Cross-stream transitivity for 3 distinct streams (s1 < s2 < s3)
    for s1 in range(4):
        for s2 in range(s1 + 1, 4):
            for s3 in range(s2 + 1, 4):
                for i in range(K):
                    for j in range(K):
                        v12 = var[(s1, i, s2, j)]
                        for k in range(K):
                            v23 = var[(s2, j, s3, k)]
                            v13 = var[(s1, i, s3, k)]
                            clauses.append([-v12, -v23, v13])
                            clauses.append([v12, v23, -v13])

    # All 4-APs among the 4*K integers!
    all_vals = sorted(val_to_loc.keys())
    val_set = set(all_vals)
    n_ap = 0
    for idx_a, a in enumerate(all_vals):
        for b in all_vals[idx_a + 1:]:
            d = b - a
            c = b + d
            if c in val_set and (c + d) in val_set:
                locs = [val_to_loc[a], val_to_loc[b], val_to_loc[c], val_to_loc[c + d]]
                # Forward: a < b < c < c+d forbidden
                for seq_locs in [locs, list(reversed(locs))]:
                    lits = []
                    impossible = False
                    for u, v in zip(seq_locs, seq_locs[1:]):
                        if u[0] == v[0]:
                            if u[1] > v[1]:
                                impossible = True
                                break
                        else:
                            lits.append(-lt_loc(u, v))
                    if not impossible:
                        clauses.append(lits)
                        n_ap += 1

    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        sat = s.solve()
    return sat, len(clauses), n_ap


if __name__ == "__main__":
    print("=== Generating Boon Suan Ho's 4-AP-Free Permutation of N_0 ===")
    pi = generate_ho_prefix(max_target=8)
    print(f"Generated {len(pi)} elements. Checking 4-AP-freeness on first 300 elements...")
    bad = check_4ap_free_seq(pi[:300])
    print("4-AP check on pi[:300]:", "CLEAN (0 4-APs)!" if bad is None else f"FAIL: {bad}")

    print("\n=== Test 1: 2-Stream Even/Mirror Ho-Interleaving (pi_Ho vs -offset - pi_Ho) ===")
    for offset in [1, 2, 3, 4, 5, 7, 10]:
        best_M, best_pair, nA, nB = test_2stream_interleaving(pi, offset=offset, max_m=400)
        if best_M is not None:
            (i1, j1, ap1, k1), (j2, i2, ap2, k2) = best_pair
            print(f"  offset={offset:2d}: DEADLOCK at prefix length M={best_M}! (A_bef={nA}, B_bef={nB})")
            print(f"    Force A[{i1}] < B[{j1}] via {k1} AP {ap1}")
            print(f"    Force B[{j2}] < A[{i2}] via {k2} AP {ap2}  (with i2={i2} <= i1={i1} and j1={j1} <= j2={j2})")
        else:
            print(f"  offset={offset:2d}: SURVIVED up to m=400! (A_bef={nA}, B_bef={nB})")

    print("\n=== Test 2: Full 4-Stream Ho-Interleaving (E+, E-, O+, O-) SAT Sweep ===")
    # Standard: E+ = 2*pi, E- = -2 - 2*pi, O+ = 1 + 2*pi, O- = -1 - 2*pi
    for name, offsets, scales in [
        ("Standard (0,-2,1,-1)", (0, -2, 1, -1), (2, -2, 2, -2)),
        ("Shifted-E (-4) (0,-4,1,-1)", (0, -4, 1, -1), (2, -2, 2, -2)),
        ("Shifted-All (0,-6,1,-3)", (0, -6, 1, -3), (2, -2, 2, -2)),
        ("Asym-Scale (0,-2,1,-1) (2,-2,4,-4)", (0, -2, 1, -1), (2, -2, 4, -4)),
    ]:
        print(f"  Variant: {name}")
        for K in [4, 6, 8, 10, 12, 15, 20, 25, 30]:
            if K > len(pi):
                break
            t0 = time.time()
            sat, ncl, nap = test_4stream_ho_sat(pi, L_per_stream=K, offsets=offsets, scales=scales)
            dt = time.time() - t0
            print(f"    K={K:2d} (L={4*K:3d}): {'SAT  ' if sat else 'UNSAT'} (4AP_clauses={nap}, total={ncl}, {dt:.3f}s)")
            if not sat:
                break
