"""
Wave 3 Target 2: Interleaved (Non-Monolithic!) Multi-Scale Jump-Backfill Grammars on Twin Rays!

Since 39/39 monolithic Skip-1 grammars (S_0 < S_2 < S_1 < S_4 < S_3 < ...) died at K <= 7,
we test THREE genuinely interleaved / multi-channel Twin-Ray templates using our fast partial-order solver:
  A1. Paired-Band Contiguous Shells: B_0 < B_1 < B_2 < B_3 < ... where jump-ahead & backfill
      interleave FREELY inside each band B_k! (Pinpoints exact band-ratio wall rho* on Twin Rays!)
  A2. Mod-3-Channel & Mod-2-Channel Interleaved Skip-1: split each shell S_k into residue channels
      matching our c=3.75 spontaneous `1 mod 3` condensation:
        S_0 < S_2^(c1) < S_1^(c1) < S_2^(rest) < S_1^(rest) < S_4^(c1) < S_3^(c1) < ...
  A3. Partially-Relaxed Skip-1 DAG (removing the monolithic S_{2k} < S_{2k-1} wall so jump & backfill
      interleave freely, OR removing S_{2k-1} < S_{2k+2} so backfill interleaves with next jump!).
"""

import time
from pysat.solvers import Solver


def solve_partial_order_twin(N, forced_precedences):
    """
    Fast SAT solver for Clean(A) /\ Leads(A, A) on [0..N] given a partial order
    `forced_precedences` = set/matrix of (i, j) pairs where A(i) < A(j) is FIXED True!
    Only creates Boolean variables for UNCOMPARED pairs (i, j)!
    """
    # Build quick lookup: fixed[i][j] = 1 (i<j), -1 (i>j), 0 (free)
    fixed = [[0] * (N + 1) for _ in range(N + 1)]
    for i, j in forced_precedences:
        fixed[i][j] = 1
        fixed[j][i] = -1

    var = {}
    nxt = 1
    for i in range(N + 1):
        fi = fixed[i]
        for j in range(i + 1, N + 1):
            if fi[j] == 0:
                var[(i, j)] = nxt
                nxt += 1

    def lt_val(i, j):
        if i == j:
            return False
        f = fixed[i][j]
        if f == 1:
            return True
        if f == -1:
            return False
        return var[(i, j)] if i < j else -var[(j, i)]

    def neg(x):
        return (not x) if isinstance(x, bool) else -x

    clauses = []

    def add_cl(lits):
        cl = []
        for x in lits:
            if x is True:
                return
            if x is False:
                continue
            cl.append(x)
        clauses.append(cl)

    # Transitivity ONLY for triples containing at least one free variable!
    for i in range(N + 1):
        for j in range(i + 1, N + 1):
            lij = lt_val(i, j)
            for k in range(j + 1, N + 1):
                ljk = lt_val(j, k)
                lik = lt_val(i, k)
                if isinstance(lij, bool) and isinstance(ljk, bool) and isinstance(lik, bool):
                    continue
                add_cl([neg(lij), neg(ljk), lik])
                add_cl([lij, ljk, neg(lik)])

    # Clean(A)
    for a in range(N + 1):
        for d in range(1, (N - a) // 3 + 1):
            l1, l2, l3 = lt_val(a, a + d), lt_val(a + d, a + 2 * d), lt_val(a + 2 * d, a + 3 * d)
            add_cl([neg(l1), neg(l2), neg(l3)])
            add_cl([l1, l2, l3])

    # Leads(A, A) <-> NoCross(A, A)
    for x in range(N + 1):
        for y in range(N + 1):
            h = x + y + 1
            if x + 2 * h <= N:
                l1, l2 = lt_val(x, x + h), lt_val(x + h, x + 2 * h)
                add_cl([neg(l1), neg(l2)] if x == y else [neg(l1), neg(l2), lt_val(x, y)])
            if x + h <= N and y + h <= N and x != y:
                add_cl([neg(lt_val(y + h, y)), neg(lt_val(x, x + h)), lt_val(x, y)])
            if y + 2 * h <= N:
                l1, l2 = lt_val(y + 2 * h, y + h), lt_val(y + h, y)
                add_cl([neg(l1), neg(l2)] if x == y else [neg(l1), neg(l2), lt_val(x, y)])

    t0 = time.time()
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        sat = s.solve()
    return sat, nxt - 1, len(clauses), time.time() - t0


def test_a1_paired_bands():
    print("=== A1. Paired-Band Contiguous Shells (B_0 < B_1 < B_2 < ..., FREE jump/backfill INSIDE each band!) ===")
    # Note: In our observed c=3.50 model, B_0=[0..3], B_1=[4..17] (ratio 4.5x), B_2=[18..60] (ratio 3.4x)!
    # Test geometric band ratios rho = 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0 for K = 2, 3, 4 bands!
    for rho in [2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5, 6.0]:
        for b0_end in [1, 2, 3]:
            bands = [(0, b0_end)]
            cur = b0_end
            for _ in range(5):
                nxt = max(cur + 2, int(round((cur + 1) * rho)) - 1)
                bands.append((cur + 1, nxt))
                cur = nxt
            res = []
            for K in [2, 3, 4, 5]:
                used = bands[:K]
                N = used[-1][1]
                if N > 220:
                    break
                # Forced precedences: all of B_i precedes all of B_j for i < j
                forced = []
                for bi in range(K):
                    for bj in range(bi + 1, K):
                        for u in range(used[bi][0], used[bi][1] + 1):
                            for v in range(used[bj][0], used[bj][1] + 1):
                                forced.append((u, v))
                sat, nv, nc, dt = solve_partial_order_twin(N, forced)
                res.append((f"K={K}(N={N})", "SAT" if sat else "UNSAT", f"{dt:.2f}s"))
                if not sat or dt > 15.0:
                    break
            print(f"  rho={rho:.1f}, B0=[0..{b0_end}], bands={bands[:4]}: {res}", flush=True)


def test_a2_mod3_and_mod2_channels():
    print("\n=== A2. Mod-3 & Mod-2 Channel-Split Skip-1 Grammars (Interleaving 1 mod 3 Ahead!) ===")
    # Take Equal-Pair shells S_0=[0..3], S_1=[4..10], S_2=[11..17], S_3=[18..38], S_4=[39..59], S_5=[60..122], S_6=[123..185]
    shells = [(0, 3), (4, 10), (11, 17), (18, 38), (39, 59), (60, 122), (123, 185)]

    # Variant 1: Mod-3 Split inside each pair (S_{2k-1}, S_{2k}):
    #   S_0 < [S_2^(c) < S_1^(c) < S_2^(rest) < S_1^(rest)] < [S_4^(c) < ...]
    for lead_mod, lead_set in [("mod3={1}", {1}), ("mod3={0}", {0}), ("mod3={2}", {2}), ("mod2={1}", {1}), ("mod2={0}", {0})]:
        m = 3 if "mod3" in lead_mod else 2
        res = []
        for K in [3, 5, 7]:
            N = shells[K - 1][1]
            # Build ordered buckets
            buckets = [[x for x in range(shells[0][0], shells[0][1] + 1)]]
            for j in range(1, K, 2):
                s_back = list(range(shells[j][0], shells[j][1] + 1))
                s_jump = list(range(shells[j + 1][0], shells[j + 1][1] + 1))
                buckets.append([x for x in s_jump if x % m in lead_set])
                buckets.append([x for x in s_back if x % m in lead_set])
                buckets.append([x for x in s_jump if x % m not in lead_set])
                buckets.append([x for x in s_back if x % m not in lead_set])
            forced = []
            for bi in range(len(buckets)):
                for bj in range(bi + 1, len(buckets)):
                    for u in buckets[bi]:
                        for v in buckets[bj]:
                            forced.append((u, v))
            sat, nv, nc, dt = solve_partial_order_twin(N, forced)
            res.append((f"K={K}(N={N})", "SAT" if sat else "UNSAT", f"{dt:.2f}s"))
            if not sat:
                break
        print(f"  Channel-Split Skip-1 ({lead_mod} ahead): {res}", flush=True)

    # Variant 2: TRUE Interleaved 2-Channel (NO cross-channel ordering between lead_set and rest inside a pair!):
    #   Inside each pair (S_{2k-1}, S_{2k}), enforce S_jump^(c) < S_back^(c) AND S_jump^(rest) < S_back^(rest),
    #   AND enforce earlier pairs < later pairs, while letting the two channels interleave FREELY!
    for lead_mod, lead_set in [("mod3={1} vs {0,2}", {1}), ("mod2={0} vs {1}", {0})]:
        m = 3 if "mod3" in lead_mod else 2
        res = []
        for K in [3, 5, 7]:
            N = shells[K - 1][1]
            # Groups: G_0 = S_0, G_p = S_{2p-1} U S_{2p} for p >= 1
            forced = []
            # Strict pair-band separation: G_0 < G_1 < G_2 < ...
            pair_groups = [list(range(shells[0][0], shells[0][1] + 1))]
            for j in range(1, K, 2):
                pair_groups.append(list(range(shells[j][0], shells[j + 1][1] + 1)))
            for gi in range(len(pair_groups)):
                for gj in range(gi + 1, len(pair_groups)):
                    for u in pair_groups[gi]:
                        for v in pair_groups[gj]:
                            forced.append((u, v))
            # Within each pair, jump < backfill WITHIN each channel separately!
            for j in range(1, K, 2):
                s_back = list(range(shells[j][0], shells[j][1] + 1))
                s_jump = list(range(shells[j + 1][0], shells[j + 1][1] + 1))
                for u in s_jump:
                    for v in s_back:
                        if (u % m in lead_set) == (v % m in lead_set):
                            forced.append((u, v))
            sat, nv, nc, dt = solve_partial_order_twin(N, forced)
            res.append((f"K={K}(N={N})", "SAT" if sat else "UNSAT", f"{dt:.2f}s"))
            if not sat or dt > 25.0:
                break
        print(f"  2-Channel Free-Interleave ({lead_mod}): {res}", flush=True)


def test_a3_partial_overlap_dag():
    print("\n=== A3. Staggered Overlap DAG (Allowing S_{2k-1} <-> S_{2k+2} Interleaving Across Pair Boundaries!) ===")
    # In monolithic Skip-1: S_0 < S_2 < S_1 < S_4 < S_3 < S_6 < S_5
    # What if we ONLY enforce the 2-step separation S_i < S_{i+3} in time order (allowing EVERY adjacent time-shell pair to interleave freely)?!
    # Time-ordered sequence of shells: T_0=S_0, T_1=S_2, T_2=S_1, T_3=S_4, T_4=S_3, T_5=S_6, T_6=S_5
    # Enforce T_a < T_b whenever b >= a + 2 (so adjacent time-shells T_a, T_{a+1} can interleave FREELY!).
    for pair_ratio in [2.5, 3.0, 3.5]:
        shells = [(0, 3)]
        L = 7
        cur = 3
        for _ in range(3):
            shells.append((cur + 1, cur + L))
            cur += L
            shells.append((cur + 1, cur + L))
            cur += L
            L = int(round(L * pair_ratio))
        res = []
        for K in [5, 7]:
            order_idx = [0]
            for j in range(1, K, 2):
                order_idx.append(j + 1)
                order_idx.append(j)
            T = [list(range(shells[i][0], shells[i][1] + 1)) for i in order_idx]
            N = shells[K - 1][1]
            if N > 210:
                break
            forced = []
            for a in range(len(T)):
                for b in range(a + 2, len(T)):
                    for u in T[a]:
                        for v in T[b]:
                            forced.append((u, v))
            sat, nv, nc, dt = solve_partial_order_twin(N, forced)
            res.append((f"K={K}(N={N})", "SAT" if sat else "UNSAT", f"{dt:.2f}s"))
            if not sat or dt > 25.0:
                break
        print(f"  Adjacent-Interleaved Skip-1 (b>=a+2, pair_ratio={pair_ratio:.1f}): {res}", flush=True)


if __name__ == "__main__":
    test_a1_paired_bands()
    test_a2_mod3_and_mod2_channels()
    test_a3_partial_overlap_dag()
