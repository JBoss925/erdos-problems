"""
Wave 5 Script 2:
Testing Non-Monotone Superlinear Jump-Ahead/Backfill + Mod-3 / Parity-Soliton Constructions
Against BOTH Monotone 4-AP Avoidance AND Exact Ambient-Halo D^(infinity) Closure (#213)!

Explicitly tests constructions that VIOLATE Hypothesis (2) of our Universal Base-3 Coset-Barrier
No-Go Theorem (radius-monotonicity within each mod-3 class) by introducing Ho-style skip-1
jump-ahead / backfill inside each coset and across shells!
"""

from collections import deque
import math
import numpy as np
from quadratic_behrend_constructions import count_monotone_4aps_fast, count_total_4aps


def check_d_inf_acyclic(prefix, R_halo):
    """
    Exact Python implementation of the Unified 3-Clause Horn Closure D^(infinity)(P_n)
    on ambient halo W = [-R_halo, R_halo] from #213 (`digraph-dinf-hierarchy-and-ambient-halo-delocalization`):
      Seed: p_0 -> p_1 -> ... -> p_{n-1} -> every u in W \ P_n
      Rules (on every 4-AP (x0, x1, x2, x3) in W with d != 0):
        (Forward)  x0 <+ x1 <+ x2  ==>  x3 -> x2
        (Backward) x1 <+ x2 <+ x3  ==>  x1 -> x0
        (Middle)   x0 <+ x1 and x2 <+ x3  ==>  x2 -> x1
    Returns (is_acyclic, num_derived_edges, first_cycle_or_None).
    """
    W_lo, W_hi = -R_halo, R_halo
    M = 2 * R_halo + 1
    def idx(x): return x + R_halo
    def val(i): return i - R_halo

    # Represent reachability bitsets: reach[u] is bitmask of all v reachable from u (strictly!)
    # Initially seed prefix chain and P -> U
    P_idx = [idx(x) for x in prefix if W_lo <= x <= W_hi]
    P_set = set(P_idx)
    U_mask = 0
    for i in range(M):
        if i not in P_set:
            U_mask |= (1 << i)

    adj = [0] * M
    reach = [0] * M
    # Prefix chain: P_idx[i] -> P_idx[j] for i < j, and P_idx[i] -> U
    for a_i, u in enumerate(P_idx):
        mask = U_mask
        for b_i in range(a_i + 1, len(P_idx)):
            mask |= (1 << P_idx[b_i])
        adj[u] = mask
        reach[u] = mask

    # Also maintain reverse reachability `anc[v]` = bitmask of u that can reach v
    anc = [0] * M
    for u in P_idx:
        # For v in reach[u]: anc[v] |= (1 << u)
        m = reach[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            anc[v] |= (1 << u)
            m ^= lsb

    def add_edge(u, v):
        if u == v:
            return False, (val(u), val(v))
        if (reach[v] >> u) & 1:
            return False, (val(u), val(v))
        if (reach[u] >> v) & 1:
            return True, None
        # Add edge u -> v and update transitive closure!
        # Every a in ({u} U anc[u]) now reaches every b in ({v} U reach[v])!
        adj[u] |= (1 << v)
        new_targets = (1 << v) | reach[v]
        sources = (1 << u) | anc[u]
        sm = sources
        while sm:
            lsb = sm & -sm
            a = lsb.bit_length() - 1
            sm ^= lsb
            added = new_targets & ~reach[a]
            if added:
                reach[a] |= added
                # Update anc for newly reached b
                am = added
                while am:
                    blsb = am & -am
                    b = blsb.bit_length() - 1
                    anc[b] |= (1 << a)
                    am ^= blsb
        return True, None

    # Precompute all directed 4-APs (x0, x1, x2, x3) in [0..M-1] (both d > 0 and d < 0!)
    # Check iteratively until fixed point!
    derived = 0
    for rnd in range(20):
        changed = False
        for d in range(1, (M - 1) // 3 + 1):
            for x0 in range(0, M - 3 * d):
                x1, x2, x3 = x0 + d, x0 + 2 * d, x0 + 3 * d
                # Both directions: (x0,x1,x2,x3) and (x3,x2,x1,x0)
                for (a, b, c, e) in ((x0, x1, x2, x3), (x3, x2, x1, x0)):
                    ab = (reach[a] >> b) & 1
                    bc = (reach[b] >> c) & 1
                    ce = (reach[c] >> e) & 1
                    if ab and bc:
                        if not ((reach[e] >> c) & 1):
                            ok, cyc = add_edge(e, c)
                            derived += 1
                            changed = True
                            if not ok:
                                return False, derived, cyc
                    if bc and ce:
                        if not ((reach[b] >> a) & 1):
                            ok, cyc = add_edge(b, a)
                            derived += 1
                            changed = True
                            if not ok:
                                return False, derived, cyc
                    if ab and ce:
                        if not ((reach[c] >> b) & 1):
                            ok, cyc = add_edge(c, b)
                            derived += 1
                            changed = True
                            if not ok:
                                return False, derived, cyc
        if not changed:
            break
    return True, derived, None


def verify_p16_benchmark():
    """Verify our D^(inf) checker reproduces #213's exact P_16 witness at R_halo = 42!"""
    P16 = [9, -5, -10, 3, -6, 8, 2, -11, -4, 5, 4, -8, -13, 0, -14, -2]
    ok41, d41, cyc41 = check_d_inf_acyclic(P16, 41)
    ok42, d42, cyc42 = check_d_inf_acyclic(P16, 42)
    print(f"  P_16 sanity check (#213): R_halo=41 -> acyclic={ok41} (derived={d41}) | R_halo=42 -> acyclic={ok42} (derived={d42}, cycle_edge={cyc42})")
    assert ok41 and (not ok42), "P_16 benchmark mismatch!"


def parity_split(arr):
    if len(arr) <= 1:
        return arr
    return parity_split(arr[0::2]) + parity_split(arr[1::2])


def build_nonmono_mod3_skip1_jump(R_max):
    """
    Non-Monotone Superlinear Base-3 Jump-Ahead/Backfill Construction (explicitly violating
    Hypothesis (2) of Theorem B: radius-monotonicity within each mod-3 class!):
    Partition each residue class r in {0, 1, 2} mod 3 into geometric shells S_{k, r} of ratio ~ 3:
      S_{0, r} = {|x| <= 2, x == r mod 3}
      S_{k, r} = {R_{k-1} < |x| <= R_k, x == r mod 3}
    Schedule within EACH class r in skip-1 jump-ahead/backfill order:
      S_{0,r}, S_{2,r}, S_{1,r}, S_{4,r}, S_{3,r}, ... (NON-MONOTONE in radius!)
    Interleave classes across macro-epochs:
      At epoch j: peel class (j % 3) jump-shell, then backfill!
    """
    bounds = [0, 2]
    while bounds[-1] < R_max * 4:
        bounds.append(bounds[-1] * 3)
    K = len(bounds) - 1

    # Build shells S[k][r]
    S = [[[] for _ in range(3)] for _ in range(K)]
    for k in range(K):
        lo = 0 if k == 0 else bounds[k] + 1
        hi = bounds[k + 1]
        elems = [0] + [s * x for x in range(1, hi + 1) for s in (1, -1)] if k == 0 else [s * x for x in range(lo, hi + 1) for s in (1, -1)]
        for x in elems:
            S[k][x % 3].append(x)

    # Skip-1 shell order: 0, 2, 1, 4, 3, ...
    sched = [0]
    for p in range(1, K, 2):
        if p + 1 < K:
            sched.append(p + 1)
        sched.append(p)

    variants = {}
    # Variant 1: Global skip-1 shells, inside each shell peel 0 mod 3 then {1,2} mod 3 (3-AP-free internally)
    p1 = []
    for idx_s, k in enumerate(sched):
        p1.extend(parity_split(sorted(S[k][0])))
        p1.extend(parity_split(sorted(S[k][1] + S[k][2])))
    variants["NonMono-Skip1 + Mod3-Peel (0 before 1,2)"] = p1

    # Variant 2: Staggered skip-1 across mod 3 (0 mod 3 runs 1 epoch ahead, 1&2 backfill!)
    p2 = []
    for idx_s, k in enumerate(sched):
        # Place S[k][0] and S[prev][1,2]
        p2.extend(parity_split(sorted(S[k][0])))
        if idx_s > 0:
            kp = sched[idx_s - 1]
            p2.extend(parity_split(sorted(S[kp][1] + S[kp][2])))
    # Flush last
    p2.extend(parity_split(sorted(S[sched[-1]][1] + S[sched[-1]][2])))
    variants["NonMono-Staggered-Skip1 (0 leads by 1 jump)"] = p2

    # Variant 3: Wave-Matched (3, 1, 0, 2) Alternating-Sign Skip-1 Soliton!
    # Mimics #219's ambient_sat survivor: S_0 center, then S_2(+), S_1(-), S_2(-), S_1(+) with parity-soliton!
    p3 = []
    p3.extend(parity_split(sorted(S[0][0] + S[0][1] + S[0][2])))
    for pair in range(1, K, 2):
        k_in = pair
        k_out = pair + 1 if pair + 1 < K else None
        in_neg = sorted([x for r in range(3) for x in S[k_in][r] if x < 0])
        in_pos = sorted([x for r in range(3) for x in S[k_in][r] if x > 0])
        if k_out is not None:
            out_neg = sorted([x for r in range(3) for x in S[k_out][r] if x < 0])
            out_pos = sorted([x for r in range(3) for x in S[k_out][r] if x > 0])
            # (3,1,0,2) order: in_neg(1), out_pos(2-jump), in_pos(2-fill), out_neg(3)
            # Parity soliton: flip parity between neg and pos!
            p3.extend(parity_split(in_neg))
            p3.extend(parity_split([x for x in out_pos if x % 2 == 0]) + parity_split([x for x in out_pos if x % 2 == 1]))
            p3.extend(parity_split(in_pos))
            p3.extend(parity_split([x for x in out_neg if x % 2 == 1]) + parity_split([x for x in out_neg if x % 2 == 0]))
        else:
            p3.extend(parity_split(in_neg) + parity_split(in_pos))
    variants["NonMono-Skip1 Sign-Wave (3,1,0,2) + Soliton"] = p3

    return variants


if __name__ == "__main__":
    print("=" * 84)
    print("PART 1: EXACT D^(infinity) CLOSURE SANITY CHECK (#213 P_16 WITNESS)")
    print("=" * 84)
    verify_p16_benchmark()

    print("\n" + "=" * 84)
    print("PART 2: NON-MONOTONE SKIP-1 MOD-3 / SOLITON CONSTRUCTIONS vs 4-APs & D^(inf)")
    print("=" * 84)
    R_win = 80
    exp4 = count_total_4aps(2 * R_win + 1) / 12.0
    variants = build_nonmono_mod3_skip1_jump(R_win)
    for name, full_seq in variants.items():
        win = [x for x in full_seq if -R_win <= x <= R_win]
        n4, _, _ = count_monotone_4aps_fast(win)
        # Find exact first prefix length n where either (a) a 4-AP appears, or (b) D^(inf) on halo [-45, 45] goes cyclic!
        first_4ap = None
        first_dinf_cyc = None
        pos_map = {}
        for step in range(1, min(len(full_seq), 55) + 1):
            pref = full_seq[:step]
            x_new = pref[-1]
            # Check if x_new creates a 4-AP in pref
            if first_4ap is None:
                for i in range(step - 1):
                    c = pref[i]
                    d = x_new - c
                    if d != 0 and (c - d) in pos_map and (c - 2 * d) in pos_map:
                        if pos_map[c - 2 * d] < pos_map[c - d] < i:
                            first_4ap = (step, (c - 2 * d, c - d, c, x_new))
                            break
            pos_map[x_new] = step - 1
            if first_dinf_cyc is None and step >= 6 and step % 2 == 0:
                max_a = max(abs(v) for v in pref)
                if max_a <= 30:
                    ok, der, cyc = check_d_inf_acyclic(pref, min(50, max(25, 2 * max_a)))
                    if not ok:
                        first_dinf_cyc = (step, der, cyc)
        print(f"  {name:<46} | 4APs[-80,80]={n4:4d} ({n4/exp4:.3f}x)")
        print(f"      first_4AP={first_4ap} | first_D^(inf)_cycle={first_dinf_cyc}")
