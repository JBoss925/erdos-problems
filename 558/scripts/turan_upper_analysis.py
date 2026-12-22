"""Analyze Turan upper bounds and exact max-edge K_{2,t}-free graphs:
  1. Enumerate valid degree sequences (satisfying KST + handshake + Erdos-Gallai + neighborhood-sum bounds)
     for:
     - ex(10, K_{2,3}) <= 22 (target e=23)
     - ex(11, C_4)     <= 18 (target e=19)
     - ex(30, K_{2,4}) <= 144 (target e=145)
     - ex(36, K_{2,3}) <= 157 (target e=158)
  2. Check Layer-1 (vertex neighborhood sum: sum_{u in N(v)} (d(u) - 1) <= (t-1)*(n - 1 - d(v)) + e(N(v))*?
     WAIT: EXACT identity for ANY vertex v in a K_{2,t}-free graph G!
     Let d = d(v), N = N(v), R = V \ ({v} U N).
     Each edge inside N contributes 2 to sum_{u in N} d_N(u), and each u in N has at most t-1 neighbors in N!
     Even better: count paths v - u - w with u in N, w != v:
       sum_{u in N} (d(u) - 1) = sum_{w != v} codeg(v, w) <= (t - 1) * (n - 1)!!
     WHOA! Check that identity:
     For ANY vertex v, sum_{u in N(v)} (d(u) - 1) = sum_{w != v} |N(v) cap N(w)| <= (t - 1) * (n - 1)!!
     AND because u in N(v) implies u != v, if we sum over ALL edges {u, v} of G:
       sum_v d(v) * ... wait: for a FIXED vertex v, let d(v) = Delta (maximum degree).
       The sum of the Delta SMALLEST degrees in G \ {v} minus Delta MUST be <= (t - 1) * (n - 1)!!
       Wait: that's sum_{i=1}^{Delta} (d_min_i - 1) <= (t - 1) * (n - 1)!!
"""
from collections import Counter


def kst_max_edges(n, t):
    """Exact KST upper bound on e for K_{2,t}-free graph on n vertices via discrete convexity."""
    L = t - 1
    limit = L * n * (n - 1) // 2
    best_e = 0
    for e in range(n * (n - 1) // 2 + 1):
        s = 2 * e
        q, r = divmod(s, n)
        lhs = r * (q + 1) * q // 2 + (n - r) * q * (q - 1) // 2
        if lhs <= limit:
            best_e = e
    return best_e


def enum_deg_seqs(n, e, t, max_count=50000):
    """Enumerate all non-increasing degree sequences d_0 >= d_1 >= ... >= d_{n-1} >= 0
    with sum d_i = 2e, sum C(d_i, 2) <= (t-1)*C(n, 2), and Layer-1 neighborhood bound:
    for each vertex i, the sum of the d_i smallest other (d_j - 1) <= (t-1)*(n-1)."""
    L = t - 1
    wedge_lim = L * n * (n - 1) // 2
    nbr_lim = L * (n - 1)
    seqs = []

    def backtrack(idx, rem_sum, rem_wedge, max_d, cur):
        if len(seqs) >= max_count:
            return
        left = n - idx
        if left == 0:
            if rem_sum == 0:
                # Check Layer-1 neighborhood bound for largest degree d_0:
                d0 = cur[0]
                if d0 > n - 1:
                    return
                # Smallest d0 degrees among cur[1:]
                tail_sum = sum(cur[n - d0:]) - d0
                if tail_sum > nbr_lim:
                    return
                # Also check Erdos-Gallai
                ps = 0
                for k in range(1, n + 1):
                    ps += cur[k - 1]
                    rhs = k * (k - 1) + sum(min(cur[j], k) for j in range(k, n))
                    if ps > rhs:
                        return
                seqs.append(tuple(cur))
            return
        # Lower bound on remaining wedges using balanced distribution of rem_sum over `left` vertices
        if rem_sum < 0 or rem_sum > left * max_d:
            return
        q, r = divmod(rem_sum, left)
        min_w = r * (q + 1) * q // 2 + (left - r) * q * (q - 1) // 2
        if min_w > rem_wedge:
            return
        # Minimum possible value for cur[idx] is ceil(rem_sum / left)
        lo = (rem_sum + left - 1) // left
        hi = min(max_d, rem_sum)
        for d in range(hi, lo - 1, -1):
            w = d * (d - 1) // 2
            if w > rem_wedge:
                continue
            cur.append(d)
            backtrack(idx + 1, rem_sum - d, rem_wedge - w, d, cur)
            cur.pop()

    backtrack(0, 2 * e, wedge_lim, n - 1, [])
    return seqs


if __name__ == "__main__":
    for name, n, t, e_target in [
        ("ex(6, C_4) <= 7", 6, 2, 8),
        ("ex(10, K_{2,3}) <= 22", 10, 3, 23),
        ("ex(11, C_4) <= 18", 11, 2, 19),
        ("ex(30, K_{2,4}) <= 144", 30, 4, 145),
        ("ex(36, K_{2,3}) <= 157", 36, 3, 158),
        ("ex(39, K_{2,5}) <= 246", 39, 5, 247),
    ]:
        kst = kst_max_edges(n, t)
        seqs = enum_deg_seqs(n, e_target, t, max_count=50000)
        print(f"{name:24s} | KST_max={kst:3d} | target e={e_target:3d} | surviving deg seqs={len(seqs)}{'+' if len(seqs)==50000 else ''}")
        if len(seqs) <= 20:
            for s in seqs:
                print(f"    {s} (wedges={sum(d*(d-1)//2 for d in s)} / {(t-1)*n*(n-1)//2})")
