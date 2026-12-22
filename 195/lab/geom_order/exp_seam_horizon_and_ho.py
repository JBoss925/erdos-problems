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

# ==============================================================================
# PART 1: Bounded-Horizon Seam-Closing SAT Test (Forbid pushing E_0 to infinity!)
# ==============================================================================
print("=== PART 1: Bounded-Horizon SAT Seam-Closing on Geneson/Lopez (m=2, a=2.5, c=2.42) ===")
def test_bounded_seam(R=160, m=2, a=2.5, c=2.42):
    bits = m.bit_length() - 1
    r_list = [bitrev(i, bits) for i in range(m)]
    S = []
    E0 = []
    stage_of = {}
    seen = set()
    for s in range(3):
        for i in range(m):
            r = r_list[i]
            lo = a ** (2 * m * s + m - i)
            hi_full = a ** (2 * m * s + 3 * m - i)
            hi = hi_full / c
            if lo > R:
                continue
            xs = []
            for mag in range(int(math.ceil(lo)), min(R + 1, int(math.ceil(hi_full)))):
                x = -mag
                if x % m == r and x not in seen:
                    seen.add(x)
                    if mag < hi:
                        xs.append(x)
                        stage_of[x] = s
                    elif s == 0:
                        E0.append(x)
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((u - r) // m, (v - r) // m) else 1)))
            S.extend(xs)
        for i in range(m - 1, -1, -1):
            r = r_list[i]
            lo = a ** (2 * m * s + m + 1 + i)
            hi_full = a ** (2 * m * s + 3 * m + 1 + i)
            hi = hi_full / c
            if lo > R:
                continue
            xs = []
            for x in range(int(math.ceil(lo)), min(R + 1, int(math.ceil(hi_full)))):
                if x % m == r and x not in seen:
                    seen.add(x)
                    if x < hi:
                        xs.append(x)
                        stage_of[x] = s
                    elif s == 0:
                        E0.append(x)
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((v - r) // m, (u - r) // m) else 1)))
            S.extend(xs)

    # Find indices of end of stage 0 and end of stage 1 in S
    st0_indices = [i for i, x in enumerate(S) if stage_of[x] == 0]
    st1_indices = [i for i, x in enumerate(S) if stage_of[x] == 1]
    last_st0 = max(st0_indices) if st0_indices else -1
    first_st1 = min(st1_indices) if st1_indices else len(S)
    last_st1 = max(st1_indices) if st1_indices else len(S) - 1
    print(f"  R={R}: |S|={len(S)} (stage0: {len(st0_indices)}, stage1: {len(st1_indices)}), |E0|={len(E0)}")

    for mode_name, max_anchor_idx in [
        ("Inside stage 0 (before first stage-1 elem)", first_st1),
        ("Before end of stage 1 (before last 10 of stage 1)", max(first_st1, last_st1 - 10)),
        ("Before last element of stage 1", last_st1),
    ]:
        if max_anchor_idx >= len(S):
            continue
        U = list(S) + list(E0)
        n = len(U)
        idx = {x: i for i, x in enumerate(U)}
        S_set = set(S)
        S_pos = {x: i for i, x in enumerate(S)}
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

        # Transitivity
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    if U[i] in S_set and U[j] in S_set and U[k] in S_set:
                        continue
                    a1, b1, c1 = get_lit(i, j), get_lit(j, k), get_lit(k, i)
                    add_cl([neg(a1), neg(b1), neg(c1)])
                    add_cl([a1, b1, c1])

        # Horizon constraint: every x in E0 must precede S[max_anchor_idx]
        anchor_i = idx[S[max_anchor_idx]]
        for x in E0:
            add_cl([get_lit(idx[x], anchor_i)])

        # 4-AP-free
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
        print(f"    Horizon [{mode_name}]: {'SAT' if sat else 'UNSAT'} ({dt:.3f}s)")
        solver.delete()

test_bounded_seam(R=140)
test_bounded_seam(R=165)

# ==============================================================================
# PART 2: Sturmian / Periodic / Thue-Morse / Growing-Block Two-Ray Interleaving
#         of Ho's exact #196 sequence (stage covering 0..8)!
# ==============================================================================
print("\n=== PART 2: Two-Ray Interleavings of Ho's #196 Permutation ===")
def lt_triangle2(m, n):
    if m == n:
        return False
    diff = m ^ n
    lsb = diff & -diff
    return (m & lsb) != 0

def sort_rev_triangle2(S):
    return sorted(S, key=cmp_to_key(lambda a, b: 0 if a == b else (-1 if lt_triangle2(b, a) else 1)))

def ho_extend(P, T):
    P_set = set(P)
    m = max(P) if P else 0
    if m == 0:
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
for t in [0, 1, 2, 3, 4]:
    P = ho_extend(P, [t])
P_big = ho_extend(P, [8])
print(f"  Ho prefix covering [0..8]: length = {len(P_big)}, max = {max(P_big)}")
print(f"  First 20 terms: {P_big[:20]}")

# Take first K=300 terms of Ho for g_+(n) and g_-(n) = -1 - g_+(n)
K = min(300, len(P_big))
gp = P_big[:K]
gm = [-1 - x for x in gp]

def interleave(gp, gm, sched_name):
    out = []
    ip, im = 0, 0
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    n = 0
    block_sz = 1
    cur_side = 0
    cur_left = 1
    while ip < len(gp) and im < len(gm):
        if sched_name == 'periodic':
            take_p = (n % 2 == 0)
        elif sched_name == 'sturmian_phi':
            # Sturmian word of slope 1/phi^2 vs 1/phi
            take_p = (int(math.floor((n + 1) / phi)) - int(math.floor(n / phi))) == 1
        elif sched_name == 'thue_morse':
            take_p = (bin(n).count('1') % 2 == 0)
        elif sched_name == 'growing_blocks':
            take_p = (cur_side == 0)
            cur_left -= 1
            if cur_left == 0:
                cur_side ^= 1
                block_sz *= 2
                cur_left = block_sz
        if take_p:
            out.append(gp[ip]); ip += 1
        else:
            out.append(gm[im]); im += 1
        n += 1
    return out

for sched in ['periodic', 'sturmian_phi', 'thue_morse', 'growing_blocks']:
    seq = interleave(gp, gm, sched)
    pos = {v: i for i, v in enumerate(seq)}
    shape_counts = {}
    first_ap = None
    for i in range(len(seq)):
        a = seq[i]
        for j in range(i + 1, len(seq)):
            b = seq[j]
            c = 2 * b - a
            pc = pos.get(c)
            if pc is not None and pc > j:
                d = 3 * b - 2 * a
                pd = pos.get(d)
                if pd is not None and pd > pc:
                    n_neg = sum(1 for x in (a, b, c, d) if x < 0)
                    shape_counts[n_neg] = shape_counts.get(n_neg, 0) + 1
                    if first_ap is None:
                        first_ap = (a, b, c, d)
    print(f"  Ho twin interleave [{sched:14s}] (len={len(seq)}): 4-APs by #negatives = {dict(sorted(shape_counts.items()))}, first={first_ap}")

# Also compute 2D Mutual Rescue Matrix W(s,t) on P_big[:400]!
pos_map = {v: i for i, v in enumerate(P_big)}
S_vals = P_big[:400]
plus_pairs, minus_pairs = [], []
rescue = 0
for x in S_vals:
    for y in S_vals:
        h = x + y + 1
        if (x + h) in pos_map and (y + h) in pos_map:
            X = pos_map[y + h] < pos_map[y]
            Y = pos_map[x] < pos_map[x + h]
            if X and Y:
                plus_pairs.append((x, y))
            elif (not X) and (not Y):
                minus_pairs.append((x, y))
            else:
                rescue += 1
found_cross = None
for x, y in plus_pairs:
    ax, by = pos_map[x], pos_map[y]
    for xp, yp in minus_pairs:
        if pos_map[xp] <= ax and by <= pos_map[yp]:
            found_cross = ((x, y), (xp, yp))
            break
    if found_cross:
        break
print(f"  Ho 2D Mutual-Rescue Matrix W on first 400 terms: W=+1: {len(plus_pairs)}, W=-1: {len(minus_pairs)}, W=0 (rescue): {rescue}")
print(f"    2+2 Crossing rectangle in twin Ho rays? {found_cross is not None} -> {found_cross}")
