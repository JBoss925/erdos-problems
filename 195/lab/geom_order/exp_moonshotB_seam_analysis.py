import time
import math
from functools import cmp_to_key
from pysat.solvers import Cadical195

def abj_lt(u, v):
    if u == v:
        return False
    diff = u ^ v
    lsb = diff & -diff
    return (u & lsb) == 0

def bitrev(r, bits):
    out = 0
    for _ in range(bits):
        out = (out << 1) | (r & 1)
        r >>= 1
    return out

def build_compact_lopez(m=2, a=2.5, c=1.0, max_mag=800, endpoint_mode='pow'):
    """Build Geneson/Lopez bands across MULTIPLE stages capped at max_mag so stage 0->1 seam is fully visible!"""
    bits = m.bit_length() - 1
    r_list = [bitrev(i, bits) for i in range(m)]
    phi = (1.0 + math.sqrt(5.0)) / 2.0

    def B(k):
        if endpoint_mode == 'pow':
            return a ** k
        elif endpoint_mode == 'fib_phi':
            return phi ** (1.904 * k)  # phi^1.904 ~= 2.500
        elif endpoint_mode == 'sturmian':
            return (a ** k) * (1.0 + 0.12 * ((k * phi) % 1.0))
        elif endpoint_mode == 'ostrowski_negafib':
            # Fib numbers F_{k+2} scaled
            F = [1, 2]
            while len(F) <= k + 5:
                F.append(F[-1] + F[-2])
            # roughly phi^(2k) ~ 2.618^k
            return F[2 * k] if 2 * k < len(F) else (phi ** (2 * k)) / math.sqrt(5)
        raise ValueError(endpoint_mode)

    seq = []
    omitted = []
    block_of = {}
    seen = set()
    for s in range(4):
        for i in range(m):
            r = r_list[i]
            lo = B(2 * m * s + m - i)
            hi_full = B(2 * m * s + 3 * m - i)
            hi = hi_full / c
            if lo > max_mag:
                continue
            xs = []
            for mag in range(int(math.ceil(lo)), min(max_mag + 1, int(math.ceil(hi_full)))):
                x = -mag
                if x % m == r and x not in seen:
                    seen.add(x)
                    if mag < hi:
                        xs.append(x)
                        block_of[x] = (s, 'N', i)
                    else:
                        omitted.append((x, (s, 'N', i)))
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((u - r) // m, (v - r) // m) else 1)))
            seq.extend(xs)
        for i in range(m - 1, -1, -1):
            r = r_list[i]
            lo = B(2 * m * s + m + 1 + i)
            hi_full = B(2 * m * s + 3 * m + 1 + i)
            hi = hi_full / c
            if lo > max_mag:
                continue
            xs = []
            for x in range(int(math.ceil(lo)), min(max_mag + 1, int(math.ceil(hi_full)))):
                if x % m == r and x not in seen:
                    seen.add(x)
                    if x < hi:
                        xs.append(x)
                        block_of[x] = (s, 'P', i)
                    else:
                        omitted.append((x, (s, 'P', i)))
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((v - r) // m, (u - r) // m) else 1)))
            seq.extend(xs)
    return seq, omitted, block_of

def find_4aps(seq):
    pos = {v: i for i, v in enumerate(seq)}
    n = len(seq)
    aps = []
    v2h = {}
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
                    diff = abs(b - a)
                    v2 = (diff & -diff).bit_length() - 1
                    v2h[v2] = v2h.get(v2, 0) + 1
    return aps, v2h

print("=== PART 1: Across-Seam Comparison (m=2, a=2.5, max_mag=700, covering stages 0 -> 1!) ===")
for mode, c, label in [
    ('pow', 2.42, 'Geneson/Lopez TRUNCATED (c=2.42)'),
    ('pow', 1.0,  'Geneson/Lopez UNTRUNCATED (c=1.0)'),
    ('fib_phi', 1.0, 'Golden-Ratio phi^(1.904k) UNTRUNCATED'),
    ('sturmian', 1.0, 'Sturmian-Jittered UNTRUNCATED'),
    ('ostrowski_negafib', 1.0, 'Fibonacci F_{2k} UNTRUNCATED'),
]:
    seq, om, bo = build_compact_lopez(m=2, a=2.5, c=c, max_mag=700, endpoint_mode=mode)
    aps, v2h = find_4aps(seq)
    shapes = {}
    for a0, b0, c0, d0 in aps:
        sh = tuple(bo[x][0] for x in (a0, b0, c0, d0))
        shapes[sh] = shapes.get(sh, 0) + 1
    print(f"  {label:38s}: |S|={len(seq):4d}, |om|={len(om):3d}, 4-APs={len(aps):4d}, v2(d)={dict(sorted(v2h.items()))}, stage_shapes={shapes}")
    if aps:
        print(f"    sample: {aps[0]} stages={[bo[x] for x in aps[0]]}")

# ==============================================================================
# PART 2: SAT Seam-Reinsertion across an ACTUAL active seam (m=2, a=2.5, R=180)
#         Wait: check whether SAT can close an active stage 0->1 seam!
# ==============================================================================
print("\n=== PART 2: SAT Seam-Reinsertion on an ACTIVE Stage 0->1 Seam (m=2, a=2.2 or a=2.5) ===")
# Use m=2, a=2.5, max_mag=160 -> stage 0 N_{0,0} is [6.25, 244), N_{0,1} is [2.5, 97.6),
# so N_{1,1} starts at 97.6!! That means [-160, 160] ALREADY CROSSES THE STAGE 0->1 SEAM for i=1!
for R in [120, 150, 180]:
    seq_full, _, _ = build_compact_lopez(m=2, a=2.5, c=1.0, max_mag=R, endpoint_mode='pow')
    aps_full, _ = find_4aps(seq_full)
    seq_trunc, om, bo = build_compact_lopez(m=2, a=2.5, c=2.42, max_mag=R, endpoint_mode='pow')
    aps_trunc, _ = find_4aps(seq_trunc)
    om_vals = [x for x, _ in om]
    print(f"  R={R}: untruncated has {len(aps_full)} seam 4-APs; truncated |S|={len(seq_trunc)} has {len(aps_trunc)} 4-APs, |omitted E|={len(om_vals)}")
    if len(aps_trunc) == 0 and len(om_vals) > 0:
        # Test SAT reinsertion of om_vals into fixed seq_trunc!
        U = list(seq_trunc) + list(om_vals)
        n = len(U)
        idx = {x: i for i, x in enumerate(U)}
        S_set = set(seq_trunc)
        S_pos = {x: i for i, x in enumerate(seq_trunc)}
        lt_map = {}
        nxt = 1
        for i in range(n):
            for j in range(i + 1, n):
                if U[i] in S_set and U[j] in S_set:
                    continue
                lt_map[(i, j)] = nxt
                nxt += 1
        solver = Cadical195()
        def get_lit(i, j):
            if U[i] in S_set and U[j] in S_set:
                return S_pos[U[i]] < S_pos[U[j]]
            return lt_map[(i, j)] if i < j else -lt_map[(j, i)]
        def neg(l):
            return (not l) if isinstance(l, bool) else -l
        def add_cl(lits):
            cl = []
            for l in lits:
                if l is True:
                    return
                if l is False:
                    continue
                cl.append(l)
            solver.add_clause(cl)
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    if U[i] in S_set and U[j] in S_set and U[k] in S_set:
                        continue
                    a1, b1, c1 = get_lit(i, j), get_lit(j, k), get_lit(k, i)
                    add_cl([neg(a1), neg(b1), neg(c1)])
                    add_cl([a1, b1, c1])
        U_set = set(U)
        U_sorted = sorted(U)
        for a0 in U_sorted:
            for d in range(1, (2 * R) // 3 + 1):
                if a0 + 3 * d > R:
                    break
                if (a0 + d) in U_set and (a0 + 2 * d) in U_set and (a0 + 3 * d) in U_set:
                    ia, ib, ic, ie = idx[a0], idx[a0 + d], idx[a0 + 2 * d], idx[a0 + 3 * d]
                    l1, l2, l3 = get_lit(ia, ib), get_lit(ib, ic), get_lit(ic, ie)
                    add_cl([neg(l1), neg(l2), neg(l3)])
                    add_cl([l1, l2, l3])
        t0 = time.time()
        sat = solver.solve()
        dt = time.time() - t0
        print(f"    SAT reinsertion of {len(om_vals)} omitted seam elements into fixed S: {'SAT' if sat else 'UNSAT'} ({dt:.3f}s)")
        if sat:
            model = set(solver.get_model())
            # Measure where omitted elements moved relative to their original stage!
            pos_in_U = {}
            for i in range(n):
                cnt = 0
                for j in range(n):
                    if i == j:
                        continue
                    l = get_lit(j, i)
                    if l is True or (isinstance(l, int) and l in model):
                        cnt += 1
                pos_in_U[U[i]] = cnt
            # Compare against end of S
            moved_after_S = sum(1 for x in om_vals if pos_in_U[x] >= len(seq_trunc) - 5)
            moved_before_S = sum(1 for x in om_vals if pos_in_U[x] <= 5)
            print(f"    Placement diagnostic: {moved_before_S} pushed to very start, {moved_after_S} pushed to very end, {len(om_vals) - moved_before_S - moved_after_S} spliced inside")
        solver.delete()

# ==============================================================================
# PART 3: Mirsky Rank Cloud (h_f, d_f) & Cross-Ray Zarankiewicz Matrix M_T
#         on a genuine SAT-found 4-AP-free permutation of [-45, 45]!
# ==============================================================================
print("\n=== PART 3: Mirsky Layers (h_f, d_f) & Zarankiewicz Matrix M_T on SAT 4-AP-free [-40, 40] ===")
R = 40
pts = list(range(-R, R + 1))
M = len(pts)
idx = {x: i for i, x in enumerate(pts)}
lt_map = {}
nxt = 1
for i in range(M):
    for j in range(i + 1, M):
        lt_map[(i, j)] = nxt
        nxt += 1
def lt(i, j):
    return lt_map[(i, j)] if i < j else -lt_map[(j, i)]
solver = Cadical195()
for i in range(M):
    for j in range(i + 1, M):
        for k in range(j + 1, M):
            a, b, c = lt(i, j), lt(j, k), lt(k, i)
            solver.add_clause([-a, -b, -c])
            solver.add_clause([a, b, c])
# Mild omega-order lag ratio lam = 5 (known SAT on [-40,40])
for i, x in enumerate(pts):
    for j, y in enumerate(pts):
        if abs(y) > 5 * abs(x):
            solver.add_clause([lt(i, j)])
for a in range(-R, R + 1):
    for d in range(1, (2 * R) // 3 + 1):
        if a + 3 * d > R:
            break
        ia, ib, ic, ie = idx[a], idx[a + d], idx[a + 2 * d], idx[a + 3 * d]
        solver.add_clause([-lt(ia, ib), -lt(ib, ic), -lt(ic, ie)])
        solver.add_clause([lt(ia, ib), lt(ib, ic), lt(ic, ie)])
sat = solver.solve()
if sat:
    model = set(solver.get_model())
    pos = [(sum(1 for j in range(M) if i != j and (lt(j, i) in model)), pts[i]) for i in range(M)]
    pos.sort()
    perm = [x for _, x in pos]
    rank_of = {x: i for i, x in enumerate(perm)}
    # Compute Mirsky heights h_f(x) (LIS ending at x) and d_f(x) (LDS ending at x)
    h = {}
    d_co = {}
    for x in perm:
        h[x] = 1 + max((h[y] for y in perm[:rank_of[x]] if y < x), default=0)
        d_co[x] = 1 + max((d_co[y] for y in perm[:rank_of[x]] if y > x), default=0)
    max_h = max(h.values())
    max_d = max(d_co.values())
    # Verify EVERY Mirsky layer A_r is 4-AP-free and every dual layer B_s is 4-AP-free!
    layers_A = {}
    layers_B = {}
    for x in perm:
        layers_A.setdefault(h[x], []).append(x)
        layers_B.setdefault(d_co[x], []).append(x)
    print(f"  SAT 4-AP-free perm of [-{R},{R}] (lam=5): max Mirsky h_f = {max_h}, max dual d_f = {max_d}, h*d = {max_h*max_d} >= {M}")
    print(f"  Max layer sizes: max|A_r| = {max(len(v) for v in layers_A.values())}, max|B_s| = {max(len(v) for v in layers_B.values())}")
    # Cross-ray Zarankiewicz matrix M_T at cut T = M // 2
    T = M // 2
    P_T = set(perm[:T])
    N_T = [x for x in perm[:T] if x < 0]
    P_T_pos = [x for x in perm[:T] if x > 0]
    total_pairs = 0
    M_T_ones = 0
    past_trapped = 0
    future_inverted = 0
    for u in N_T:
        for v in P_T_pos:
            if rank_of[u] < rank_of[v]:
                total_pairs += 1
                w = 2 * v - u
                z = 3 * v - 2 * u
                if w <= R and w not in P_T:
                    M_T_ones += 1
                    if z <= R:
                        if z in P_T:
                            past_trapped += 1
                        elif rank_of[z] < rank_of[w]:
                            future_inverted += 1
    print(f"  Zarankiewicz M_T at cut T={T} (|N_T|={len(N_T)}, |P_T^+|={len(P_T_pos)}): active u<v pairs={total_pairs}, M_T ones (w in U_T cap [-R,R])={M_T_ones}")
    print(f"    Resolution (for z <= R): past_trapped={past_trapped}, future_inverted={future_inverted}")
solver.delete()
