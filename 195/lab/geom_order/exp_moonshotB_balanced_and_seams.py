import time
import math
from pysat.solvers import Cadical195

# ==============================================================================
# PART 1: Clean(A) + Leads_full(A,A) vs Leads_22_only(A,A)
# ==============================================================================
def solve_twin_ray_variant(N, lam=None, clauses='full'):
    """
    clauses in {'clean_only', '22_only', 'full'}
    """
    M = N + 1
    lt_map = {}
    nxt = 1
    for i in range(M):
        for j in range(i + 1, M):
            lt_map[(i, j)] = nxt
            nxt += 1

    def lt(i, j):
        return lt_map[(i, j)] if i < j else -lt_map[(j, i)]

    solver = Cadical195()

    # Transitivity
    for i in range(M):
        for j in range(i + 1, M):
            for k in range(j + 1, M):
                a, b, c = lt(i, j), lt(j, k), lt(k, i)
                solver.add_clause([-a, -b, -c])
                solver.add_clause([a, b, c])

    # Clean(A): 4-AP-free on {0..N}
    for a in range(M):
        for d in range(1, (N - a) // 3 + 1):
            solver.add_clause([-lt(a, a+d), -lt(a+d, a+2*d), -lt(a+2*d, a+3*d)])
            solver.add_clause([lt(a, a+d), lt(a+d, a+2*d), lt(a+2*d, a+3*d)])

    if clauses in ('22_only', 'full'):
        for x in range(M):
            for y in range(M):
                h = x + y + 1
                if x == y:
                    if clauses == 'full' and x + 2 * h <= N:
                        solver.add_clause([-lt(x, x+h), -lt(x+h, x+2*h)])
                        solver.add_clause([lt(x, x+h), lt(x+h, x+2*h)])
                else:
                    if x + h <= N and y + h <= N:
                        # (2+2): A(x) < A(x+h) & A(y+h) < A(y) => A(x) < A(y)
                        solver.add_clause([-lt(x, x+h), -lt(y+h, y), lt(x, y)])
                    if clauses == 'full':
                        if x + 2 * h <= N:
                            solver.add_clause([-lt(x, x+h), -lt(x+h, x+2*h), lt(x, y)])
                        if y + 2 * h <= N:
                            solver.add_clause([-lt(y+2*h, y+h), -lt(y+h, y), lt(x, y)])

    if lam is not None:
        for x in range(M):
            for y in range(M):
                if y > lam * x:
                    solver.add_clause([lt(x, y)])

    t0 = time.time()
    sat = solver.solve()
    dt = time.time() - t0
    order = None
    if sat:
        model = set(solver.get_model())
        pos = [(sum(1 for j in range(M) if i != j and (lt(j, i) in model)), i) for i in range(M)]
        pos.sort()
        order = [x for _, x in pos]
    solver.delete()
    return sat, dt, order

print("=== PART 1: Isolating the (2+2) Balanced Obstruction in Twin-Ray Leads(A,A) ===")
for lam in [2, 3, 4]:
    print(f"\n--- lag ratio lam = {lam} ---")
    for variant in ['clean_only', '22_only', 'full']:
        for N in [10, 12, 15, 20, 25, 30, 40, 50, 60]:
            sat, dt, _ = solve_twin_ray_variant(N, lam=lam, clauses=variant)
            if not sat:
                print(f"  {variant:10s}: UNSAT at N={N} ({dt:.3f}s)")
                break
        else:
            print(f"  {variant:10s}: SAT up to N=60")

# ==============================================================================
# PART 2: Exact Ho (2026) #196 Bijection + 2D Mutual-Rescue Matrix W(s,t)
# ==============================================================================
def rev_colex_key(n):
    """Reverse-colex 2-adic order key: odd precedes even; 0 is greatest."""
    # Compare two nonnegative integers m, n: at least bit k where they differ, 1 < 0.
    # For finite prefix sorting, compute bit-reversed complement over B bits.
    return n

def lt_triangle2(m, n):
    """True iff m <_2 n in Ho's reverse-colex 2-adic order (1 < 0 at LSB diff)."""
    if m == n:
        return False
    diff = m ^ n
    lsb = diff & -diff
    return (m & lsb) != 0  # 1 < 0

from functools import cmp_to_key
def sort_rev_triangle2(S):
    # Reverse of triangle2: 0 < 1 at LSB diff (so 0 is smallest!)
    return sorted(S, key=cmp_to_key(lambda a, b: 0 if a == b else (-1 if lt_triangle2(b, a) else 1)))

def ho_extend(P, T):
    """Exact Ho (2026) Extend(P, T) algorithm on N_0."""
    P_set = set(P)
    m = max(P) if P else 0
    if m == 0:
        # P is [] or [0]
        return sort_rev_triangle2(list(P_set | set(T)))
    P0 = [x // 2 for x in P if x % 2 == 0]
    P1 = [(x - 1) // 2 for x in P if x % 2 == 1]
    T0 = [x // 2 for x in T if x % 2 == 0]
    R0 = ho_extend(P0, T0)
    E0 = R0[len(P0):]
    E = [2 * x for x in E0]
    h = max(E) if E else 0
    T1 = set((x - 1) // 2 for x in T if x % 2 == 1) | set(range(h))
    R1 = ho_extend(P1, list(T1))
    O1 = R1[len(P1):]
    O = [2 * x + 1 for x in O1]
    return list(P) + O + E

P = []
for t in range(5):
    P = ho_extend(P, [t])
    if len(P) > 4000:
        break
print(f"\n=== PART 2: Ho (2026) exact prefix (len={len(P)}, covers 0..{t}) ===")
print("  First 25 terms:", P[:25])

# Check 2D Mutual Rescue Matrix W(s, t) for twin Ho rays:
# L_+ = P on N_0, L_- = -1 - P on Z_{<0}
pos_map = {v: i for i, v in enumerate(P)}
M_cov = 0
while M_cov in pos_map:
    M_cov += 1
print(f"  Contiguous coverage [0..{M_cov - 1}] (also total {len(P)} elements up to max {max(P)})")

# Compute W(s, t) on available (s, t) with 2s+t-1 and 2t+s in pos_map
# Remember: x = t >= 0, y = s-1 >= 0, h = x + y + 1 = s + t
# X(s, t): -(2s+t) <_L- -s  <=>  pos_map[2s+t-1] < pos_map[s-1]
# Y(s, t): t <_L+ 2t+s      <=>  pos_map[t] < pos_map[2t+s]
# W = +1 if X and Y (forces t < -s); W = -1 if ~X and ~Y (forces -s < t); W = 0 if rescue!
plus1, minus1, rescue = 0, 0, 0
crossings_22 = 0
S_vals = [x for x in P[:250]]  # first 250 elements of Ho
# Check all pairs (x, y) in S_vals where x+h and y+h are in pos_map
plus_pairs = []
minus_pairs = []
for x in S_vals:
    for y in S_vals:
        h = x + y + 1
        if (x + h) in pos_map and (y + h) in pos_map:
            X = pos_map[y + h] < pos_map[y]
            Y = pos_map[x] < pos_map[x + h]
            if X and Y:
                plus1 += 1
                plus_pairs.append((x, y))
            elif (not X) and (not Y):
                minus1 += 1
                minus_pairs.append((x, y))
            else:
                rescue += 1

print(f"  Over first 250 elements of Ho (defined 2+2 pairs = {plus1+minus1+rescue}):")
print(f"    W=+1 (forces x < -1-y): {plus1}, W=-1 (forces -1-y < x): {minus1}, W=0 (mutual rescue): {rescue}")
# Check if any (x1, y1) in plus_pairs and (x2, y2) in minus_pairs form a 2+2 crossing rectangle!
# Remember: W(x, y) = +1 forces A(x) < B(y); W(x', y') = -1 forces B(y') < A(x')
# Crossing iff A(x') <= A(x) and B(y) <= B(y')!
found_cross = None
for x, y in plus_pairs:
    ax, by = pos_map[x], pos_map[y]
    for xp, yp in minus_pairs:
        if pos_map[xp] <= ax and by <= pos_map[yp]:
            found_cross = ((x, y), (xp, yp))
            break
    if found_cross:
        break
print(f"  2+2 Crossing rectangle in twin Ho rays? {found_cross is not None} -> {found_cross}")

# ==============================================================================
# PART 3: Alex Lopez Theorem H & Corollary Z1 + Dynamic Seam-Closing Test
# ==============================================================================
def build_lopez_thmH(S_stages=5, base=3):
    """
    Build Alex Lopez Theorem H listing up to stage S_stages:
    At stage s >= 0: modulus m_s = 2^(s+1).
    Band magnitudes roughly [base^s, base^(s+1)) with residue-dependent staggering.
    Specifically, let's test the exact Geneson/Lopez band structure:
      Stage s has modulus m = 2^(s+1).
      Order residue classes r mod m in 2-adic bit-reversal order (3-AP-free mod m!).
      Within stage s, place negatives in 2-adic order, positives in reversed 2-adic order,
      with band [base^s, base^(s+1)).
    """
    def bitrev(r, bits):
        out = 0
        for _ in range(bits):
            out = (out << 1) | (r & 1)
            r >>= 1
        return out

    seq = [0]
    stage_of = {0: -1}
    seen = {0}
    for s in range(S_stages):
        lo = base ** s
        hi = base ** (s + 1)
        bits = s + 1
        m = 1 << bits
        # 2-adic order on residues mod m
        res_order = sorted(range(m), key=lambda r: bitrev(r, bits))
        # Negatives in [-hi+1, -lo] in 2-adic order of residues, decreasing |x| or 2-adic within residue
        neg_block = []
        for r in res_order:
            # all x in [-hi+1, -lo] with x % m == r
            xs = [x for x in range(-hi + 1, -lo + 1) if x % m == r and x not in seen]
            # sort xs in 2-adic order (3-AP-free!)
            xs = sort_rev_triangle2(xs) if False else sorted(xs, key=cmp_to_key(lambda a, b: 0 if a == b else (-1 if lt_triangle2(a & 0xFFFFFFFF, b & 0xFFFFFFFF) else 1)))
            neg_block.extend(xs)
        # Positives in [lo, hi-1] in REVERSED 2-adic order of residues
        pos_block = []
        for r in reversed(res_order):
            xs = [x for x in range(lo, hi) if x % m == r and x not in seen]
            xs = sorted(xs, key=cmp_to_key(lambda a, b: 0 if a == b else (-1 if lt_triangle2(b, a) else 1)))
            pos_block.extend(xs)
        for x in neg_block + pos_block:
            seq.append(x)
            stage_of[x] = s
            seen.add(x)
    return seq, stage_of

def count_4aps(seq):
    pos = {v: i for i, v in enumerate(seq)}
    n = len(seq)
    aps = []
    # For each pair (a, b) with pos[a] < pos[b], check 2b-a, 3b-2a
    for i in range(n):
        a = seq[i]
        for j in range(i + 1, n):
            b = seq[j]
            c = 2 * b - a
            pc = pos.get(c)
            if pc is not None and pc > j:
                d = 3 * b - 2 * a
                pd = pos.get(d)
                if pd is not None and pd > pc:
                    aps.append((a, b, c, d))
    return aps

print("\n=== PART 3: Alex Lopez Valuation-Band Seam Analysis (Base 3 vs Fibonacci/Non-Uniform) ===")
for label, base in [("Base 3 (Lopez Thm H)", 3), ("Base 4", 4)]:
    seq, st = build_lopez_thmH(S_stages=4, base=base)
    aps = count_4aps(seq)
    v2_hist = {}
    for a, b, c, d in aps:
        diff = abs(b - a)
        v2 = (diff & -diff).bit_length() - 1
        v2_hist[v2] = v2_hist.get(v2, 0) + 1
    print(f"  {label}: len={len(seq)} ([-{base**4-1}..{base**4-1}]), total monotone 4-APs = {len(aps)}, v2(d) hist = {dict(sorted(v2_hist.items()))}")
    if aps:
        print(f"    sample 4-APs: {aps[:5]}")
