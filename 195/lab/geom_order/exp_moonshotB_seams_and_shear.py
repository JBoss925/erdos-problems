import time
import math
from functools import cmp_to_key
from pysat.solvers import Cadical195

# ==============================================================================
# PART 1: Exact Geneson (2026) / Alex Lopez Valuation Bands & SAT Seam-Closing
# ==============================================================================
def abj_lt(u, v):
    """Ardal-Brown-Jungic 2-adic chaotic order on Z: at least bit k where u, v differ, 0 < 1."""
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

def build_geneson_lopez_bands(m=4, a=3, c=2.4, n_stages=2, endpoint_mode='pow'):
    """
    Exact Geneson (2026) / Alex Lopez (Nov 2026) construction:
    r_i = bitrev(i, log2(m))
    N_{s, i} = { x < 0 : x % m == r_i, B(2ms + m - i) <= |x| < B(2ms + 3m - i) / c }
    P_{s, i} = { x > 0 : x % m == r_i, B(2ms + m + 1 + i) <= x < B(2ms + 3m + 1 + i) / c }
    Stage s order: N_{s,0}, ..., N_{s,m-1}, P_{s,m-1}, ..., P_{s,0}
    with ABJ 2-adic order on (x - r_i)//m for N_{s,i}, and REVERSED ABJ on (x - r_i)//m for P_{s,i}.
    """
    bits = m.bit_length() - 1
    assert (1 << bits) == m
    r_list = [bitrev(i, bits) for i in range(m)]

    phi = (1.0 + math.sqrt(5.0)) / 2.0
    def B(k):
        if endpoint_mode == 'pow':
            return a ** k
        elif endpoint_mode == 'fib_phi':
            # Irrational golden-ratio pacing with similar growth rate ~ a^k
            # Use phi^(2.3 * k) ~ 3.02^k
            return phi ** (2.3 * k)
        elif endpoint_mode == 'sturmian_jitter':
            # Irrational Sturmian-perturbed power endpoints
            jitter = 1.0 + 0.15 * ((k * phi) % 1.0)
            return (a ** k) * jitter
        raise ValueError(endpoint_mode)

    seq = []
    omitted = []
    seen = set()
    # Small core elements below stage 0 lower bounds
    for s in range(n_stages):
        # Negative blocks N_{s, 0..m-1}
        for i in range(m):
            r = r_list[i]
            lo = B(2 * m * s + m - i)
            hi_full = B(2 * m * s + 3 * m - i)
            hi = hi_full / c
            xs = []
            xs_om = []
            # x < 0 with lo <= -x < hi_full and x % m == r
            k_lo = int(math.ceil(lo))
            k_hi = int(math.ceil(hi_full))
            for mag in range(k_lo, k_hi):
                x = -mag
                if x % m == r and x not in seen:
                    if mag < hi:
                        xs.append(x)
                        seen.add(x)
                    else:
                        xs_om.append(x)
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((u - r) // m, (v - r) // m) else 1)))
            seq.extend(xs)
            omitted.extend(xs_om)

        # Positive blocks P_{s, m-1..0}
        for i in range(m - 1, -1, -1):
            r = r_list[i]
            lo = B(2 * m * s + m + 1 + i)
            hi_full = B(2 * m * s + 3 * m + 1 + i)
            hi = hi_full / c
            xs = []
            xs_om = []
            k_lo = int(math.ceil(lo))
            k_hi = int(math.ceil(hi_full))
            for x in range(k_lo, k_hi):
                if x % m == r and x not in seen:
                    if x < hi:
                        xs.append(x)
                        seen.add(x)
                    else:
                        xs_om.append(x)
            # Reversed ABJ order on (x - r)//m
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((v - r) // m, (u - r) // m) else 1)))
            seq.extend(xs)
            omitted.extend(xs_om)

    return seq, omitted

def find_4aps_fast(seq, max_report=10):
    pos = {v: i for i, v in enumerate(seq)}
    n = len(seq)
    count = 0
    samples = []
    v2_hist = {}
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
                    count += 1
                    diff = abs(b - a)
                    v2 = (diff & -diff).bit_length() - 1
                    v2_hist[v2] = v2_hist.get(v2, 0) + 1
                    if len(samples) < max_report:
                        samples.append((a, b, c, d))
    return count, v2_hist, samples

print("=== PART 1: Exact Geneson (2026) / Alex Lopez Theorem G & Z1 Verification ===")
# Use m=2, a=3 (smaller bounds so full stage 0..1 fits easily in memory!)
# Note for m=2, a=3: 2ms + 3m = 4s + 6. Stage s=0 goes up to 3^7 = 2187.
for m, a, c, stages, mode, label in [
    (2, 3, 2.4, 2, 'pow', 'm=2, a=3, c=2.4 (TRUNCATED, 2 stages)'),
    (2, 3, 1.0, 2, 'pow', 'm=2, a=3, c=1.0 (UNTRUNCATED Thm G, 2 stages)'),
    (2, 3, 1.0, 2, 'fib_phi', 'm=2, phi^(2.3k), c=1.0 (IRRATIONAL Golden endpoints)'),
    (2, 3, 1.0, 2, 'sturmian_jitter', 'm=2, a=3*Sturmian, c=1.0 (STURMIAN jitter)'),
]:
    # Cap n_stages so |seq| <= 6000 for speed
    seq, om = build_geneson_lopez_bands(m=m, a=a, c=c, n_stages=stages, endpoint_mode=mode)
    # To keep O(n^2) fast, if len(seq) > 3500 take first 3500
    if len(seq) > 3500:
        seq_chk = seq[:3500]
        note = f" (checked prefix 3500/{len(seq)})"
    else:
        seq_chk = seq
        note = ""
    cnt, v2h, samps = find_4aps_fast(seq_chk)
    print(f"  {label}{note}: |S|={len(seq)}, |omitted|={len(om)}, 4-APs={cnt}, v2(d)={dict(sorted(v2h.items()))}")
    if samps:
        print(f"    samples: {samps[:4]}")

# ==============================================================================
# PART 2: SAT Seam-Closing Test on Truncated Geneson/Lopez S + Omitted E!
# ==============================================================================
print("\n=== PART 2: SAT Seam-Closing Test (Can omitted seam elements E be reinserted into fixed S?) ===")
# Build a compact Geneson/Lopez window with m=2, a=2.5 (or m=2, a=3 on a single residue class / small range)
# Better yet: take m=2, a=2.5 (still > 1 + sqrt(2) = 2.4142!!), c=2.42, 2 stages -> max ~ 2.5^9 ~ 3814
# Wait: restrict to elements in [-R, R] so SAT has ~100-200 elements!
def test_seam_reinsertion_sat(R=120, m=2, a=2.5, c=2.42):
    # Generate truncated S and omitted E for stage 0 and stage 1 inside [-R, R]
    # Use a=2.5 (note 2.5 > 1 + sqrt(2) = 2.414)
    bits = m.bit_length() - 1
    r_list = [bitrev(i, bits) for i in range(m)]
    S = []
    E = []
    seen = set()
    for s in range(3):
        for i in range(m):
            r = r_list[i]
            lo = a ** (2 * m * s + m - i)
            hi_full = a ** (2 * m * s + 3 * m - i)
            hi = hi_full / c
            xs = []
            for mag in range(int(math.ceil(lo)), min(R + 1, int(math.ceil(hi_full)))):
                x = -mag
                if x % m == r and x not in seen:
                    seen.add(x)
                    if mag < hi:
                        xs.append(x)
                    else:
                        E.append(x)
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((u - r) // m, (v - r) // m) else 1)))
            S.extend(xs)
        for i in range(m - 1, -1, -1):
            r = r_list[i]
            lo = a ** (2 * m * s + m + 1 + i)
            hi_full = a ** (2 * m * s + 3 * m + 1 + i)
            hi = hi_full / c
            xs = []
            for x in range(int(math.ceil(lo)), min(R + 1, int(math.ceil(hi_full)))):
                if x % m == r and x not in seen:
                    seen.add(x)
                    if x < hi:
                        xs.append(x)
                    else:
                        E.append(x)
            xs.sort(key=cmp_to_key(lambda u, v: 0 if u == v else (-1 if abj_lt((v - r) // m, (u - r) // m) else 1)))
            S.extend(xs)

    cnt_S, _, _ = find_4aps_fast(S)
    print(f"  Window [-{R}, {R}] (m={m}, a={a}, c={c}): |S|={len(S)} (4-APs in S = {cnt_S}), |omitted E|={len(E)}")
    if cnt_S > 0 or len(E) == 0:
        return

    # Now ask SAT: keeping the relative order of S 100% FIXED, can we insert ALL elements of E
    # into S (at ANY positions!) to obtain a 4-AP-free total order of S U E?!
    # Also test: inserting ALL missing elements of [-R, R] \ S (including the tiny core around 0)!
    for label, extra in [("Omitted seam E only", E), ("ALL missing [-R,R]\\S", [x for x in range(-R, R+1) if x not in set(S)])]:
        U = list(S) + list(extra)
        n = len(U)
        idx = {x: i for i, x in enumerate(U)}
        S_set = set(S)
        S_pos = {x: i for i, x in enumerate(S)}

        # Pairwise variables only for pairs NOT both in S!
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
            # returns True/False if fixed, else int literal
            if U[i] in S_set and U[j] in S_set:
                return S_pos[U[i]] < S_pos[U[j]]
            return lt_map[(i, j)] if i < j else -lt_map[(j, i)]

        def add_clause_simp(lits):
            cl = []
            for l in lits:
                if l is True:
                    return
                if l is False:
                    continue
                cl.append(l)
            solver.add_clause(cl)

        def neg(l):
            if isinstance(l, bool):
                return not l
            return -l

        # Transitivity (only triples not all in S)
        for i in range(n):
            for j in range(i + 1, n):
                for k in range(j + 1, n):
                    if U[i] in S_set and U[j] in S_set and U[k] in S_set:
                        continue
                    a1, b1, c1 = get_lit(i, j), get_lit(j, k), get_lit(k, i)
                    add_clause_simp([neg(a1), neg(b1), neg(c1)])
                    add_clause_simp([a1, b1, c1])

        # 4-AP-free on U
        U_set = set(U)
        U_sorted = sorted(U)
        for a0 in U_sorted:
            for d in range(1, (2 * R) // 3 + 1):
                if a0 + 3 * d > R:
                    break
                if (a0 + d) in U_set and (a0 + 2 * d) in U_set and (a0 + 3 * d) in U_set:
                    ia, ib, ic, ie = idx[a0], idx[a0 + d], idx[a0 + 2 * d], idx[a0 + 3 * d]
                    l1, l2, l3 = get_lit(ia, ib), get_lit(ib, ic), get_lit(ic, ie)
                    add_clause_simp([neg(l1), neg(l2), neg(l3)])
                    add_clause_simp([l1, l2, l3])

        t0 = time.time()
        sat = solver.solve()
        dt = time.time() - t0
        print(f"    SAT reinsertion [{label}] (|U|={n}, |extra|={len(extra)}): {'SAT' if sat else 'UNSAT'} ({dt:.3f}s)")
        solver.delete()

for R in [40, 60, 80, 100]:
    test_seam_reinsertion_sat(R=R, m=2, a=2.5, c=2.42)
