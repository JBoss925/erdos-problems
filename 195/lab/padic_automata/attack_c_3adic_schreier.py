"""
Attack C: 3-adic Selective Kill, Balanced Ternary, Grigorchuk / Gupta-Sidki / Hanoi
Schreier Rays, Twisted Cantor Trees (Aut(T_3) + van der Put), Asynchronous
Higman-Thompson V_3 Prefix-Rewriting Bijections, and Doubly-Infinite (omega* + omega) Tests!

Empirically measures:
  - Exact 4-AP counts (and 3-AP / 5-AP counts) on first N elements
  - Earliest monotone 4-AP, sign pattern, and 2-adic / 3-adic valuation profile
  - Longest monotone AP
  - 2-adic and 3-adic ball-shattering numbers
  - Both omega-bijections (N -> Z) and doubly-infinite (omega* + omega: Z -> Z) bijections!
"""
import math
import random
from collections import Counter


# ============================================================
# 1. Fast Exact 4-AP / 5-AP Diagnostics on a Listing seq = [x_0, x_1, ...]
# ============================================================

def analyze_listing(name, seq, max_check_n=2500, is_doubly_infinite=False):
    """
    seq: list of distinct integers (either f(0), f(1), ..., f(N-1) or f(-M), ..., f(M)).
    Finds earliest monotone 4-AP, counts monotone 4-APs in prefix, checks 5-APs,
    sign shapes, and valuation profiles.
    """
    sub = seq[:max_check_n]
    n = len(sub)
    pos = {x: i for i, x in enumerate(sub)}

    earliest_4ap = None
    earliest_l = n + 1
    count_4ap = 0
    count_5ap = 0
    count_3ap = 0
    sign_shapes = Counter()

    # Exact O(n^2) scan over pairs (i, j) with i < j
    for i in range(n):
        a = sub[i]
        for j in range(i + 1, n):
            b = sub[j]
            d = b - a
            c = b + d
            pc = pos.get(c)
            if pc is not None and pc > j:
                count_3ap += 1
                e = c + d
                pe = pos.get(e)
                if pe is not None and pe > pc:
                    count_4ap += 1
                    shape = ''.join('+' if v >= 0 else '-' for v in (a, b, c, e))
                    sign_shapes[shape] += 1
                    if pe < earliest_l:
                        earliest_l = pe
                        earliest_4ap = (a, b, c, e, i, j, pc, pe)
                    f5 = e + d
                    pf5 = pos.get(f5)
                    if pf5 is not None and pf5 > pe:
                        count_5ap += 1

    # Check 3-adic and 2-adic ball shattering at level k=1,2
    def shat(p, k):
        mod = p ** k
        # max number of runs across cosets
        runs = Counter()
        prev = None
        for x in sub:
            r = x % mod
            if r != prev:
                runs[r] += 1
                prev = r
        return sum(runs.values()) / mod

    s2_1 = shat(2, 1)
    s3_1 = shat(3, 1)
    s3_2 = shat(3, 2)

    # Also compute cover radius covered by seq
    s_set = set(sub)
    r_cov = 0
    while (r_cov in s_set) and (-r_cov in s_set):
        r_cov += 1
    r_cov -= 1

    tag = "Z->Z (w*+w)" if is_doubly_infinite else "N->Z (omega)"
    print(f"\n[{name}] ({tag}, N={n}, full_ball=[-{r_cov},{r_cov}], range=[{min(sub)},{max(sub)}])")
    print(f"  3-APs: {count_3ap:7d} | 4-APs: {count_4ap:6d} | 5-APs: {count_5ap:5d}")
    print(f"  Avg ball-shattering: Shat_2(mod2)={s2_1:.1f}, Shat_3(mod3)={s3_1:.1f}, Shat_3(mod9)={s3_2:.1f}")
    if earliest_4ap:
        a, b, c, e, i, j, pc, pe = earliest_4ap
        d = b - a
        v2d = (d & -d).bit_length() - 1 if d != 0 else -1
        v3d = 0
        tmp = abs(d)
        while tmp > 0 and tmp % 3 == 0:
            v3d += 1
            tmp //= 3
        print(f"  Earliest 4-AP: ({a}, {b}, {c}, {e}) at idx ({i}, {j}, {pc}, {pe}), d={d}, v2(d)={v2d}, v3(d)={v3d}")
        print(f"  Top sign shapes: {sign_shapes.most_common(6)}")
    else:
        print(f"  >>> ZERO MONOTONE 4-APs IN FIRST {n} TERMS!! <<<")
    return count_4ap, count_5ap, earliest_4ap


# ============================================================
# 2. Numeration Decoders (Negabinary, Balanced Ternary)
# ============================================================

def decode_negabinary(bits):
    """bits = [b_0, b_1, ...] LSB-first -> sum b_k (-2)^k"""
    val = 0
    p = 1
    for b in bits:
        if b:
            val += p
        p *= -2
    return val

def encode_negabinary(n):
    if n == 0:
        return []
    bits = []
    while n != 0:
        r = n % -2
        n = n // -2
        if r < 0:
            r += 2
            n += 1
        bits.append(r)
    return bits

def decode_balanced_ternary(trits):
    """trits in {-1, 0, +1}, LSB-first -> sum t_k 3^k"""
    val = 0
    p = 1
    for t in trits:
        val += t * p
        p *= 3
    return val

def encode_balanced_ternary(n):
    if n == 0:
        return []
    trits = []
    while n != 0:
        r = n % 3
        if r == 2:
            r = -1
            n = (n + 1) // 3
        else:
            n = (n - r) // 3
        trits.append(r)
    return trits


# ============================================================
# 3. Construction (i): Grigorchuk 1-Ended Schreier Ray f_G
# ============================================================

def grigorchuk_apply(gen, bits):
    """
    Grigorchuk group acting on finite 0-tailed binary strings (LSB-first):
    With 0^infty as the 1-ended spine:
      a: flip bit 0
      b = (c, a): if bit 0 == 0 recurse c on tail; if bit 0 == 1 apply a to tail
      c = (d, a): if bit 0 == 0 recurse d on tail; if bit 0 == 1 apply a to tail
      d = (b, 1): if bit 0 == 0 recurse b on tail; if bit 0 == 1 identity on tail
    """
    res = list(bits)
    pos = 0
    cur = gen
    while True:
        while pos >= len(res):
            res.append(0)
        if cur == 'a':
            res[pos] ^= 1
            break
        elif cur == '1':
            break
        else:
            b0 = res[pos]
            pos += 1
            if cur == 'b':
                cur = 'c' if b0 == 0 else 'a'
            elif cur == 'c':
                cur = 'd' if b0 == 0 else 'a'
            elif cur == 'd':
                cur = 'b' if b0 == 0 else '1'
    while res and res[-1] == 0:
        res.pop()
    return res

def grigorchuk_ray(N):
    """
    Walk the 1-ended Schreier ray of Grigorchuk group from 0^infty.
    Edge sequence: a, b, a, c, a, b, a, d, ... (alternating a with {b,c,d} according to v2(k) mod 3).
    """
    bcd = ['b', 'c', 'd']
    cur = []
    seq = [0]
    seen = {0}
    for step in range(1, N):
        if step % 2 == 1:
            gen = 'a'
        else:
            k = step // 2
            v2 = (k & -k).bit_length() - 1
            # Let's check which generator gives a genuine non-backtracking ray!
            gen = bcd[v2 % 3]
        nxt = grigorchuk_apply(gen, cur)
        val = decode_negabinary(nxt)
        if val in seen:
            # Try the other two of {b,c,d} if needed (Schreier ray unique neighbor)
            for alt in bcd:
                nxt2 = grigorchuk_apply(alt, cur)
                v2_val = decode_negabinary(nxt2)
                if v2_val not in seen:
                    nxt = nxt2
                    val = v2_val
                    break
        cur = nxt
        seen.add(val)
        seq.append(val)
    return seq


# ============================================================
# 4. Construction (ii): Gupta-Sidki 3-Group & Hanoi H^(3) Balanced-Ternary Rays
# ============================================================

def hanoi_balanced_ternary_ray(N):
    """
    Hanoi Towers H^(3) / ternary Gray code Hamiltonian ray on T_3,
    decoded via balanced ternary!
    Standard ternary Gray code visits all 3^k strings of length <= k with 1-trit flips.
    """
    # Map {0,1,2} -> {0, 1, -1} (so 0^infty is 0!)
    digit_map = {0: 0, 1: 1, 2: -1}
    # Reflected ternary Gray code on N >= 0:
    seq = []
    for n in range(N):
        # Convert n to base 3
        d = []
        tmp = n
        while tmp > 0:
            d.append(tmp % 3)
            tmp //= 3
        if not d:
            seq.append(0)
            continue
        # Reflected Gray code in base 3 (from MSB to LSB)
        gray = [0] * len(d)
        parity = 0
        for i in range(len(d) - 1, -1, -1):
            g = (d[i] + parity) % 3  # or reflected
            # True reflected ternary Gray code:
            if parity % 2 == 1:
                g = 2 - d[i]
            else:
                g = d[i]
            gray[i] = g
            parity += d[i]
        trits = [digit_map[g] for g in gray]
        seq.append(decode_balanced_ternary(trits))
    return seq

def gupta_sidki_apply(gen, trits):
    """
    Gupta-Sidki 3-group G = <a, t> acting on {0,1,2}^omega (0 = 0^infty spine):
      a: cyclic shift (0 -> 1 -> 2 -> 0) on first trit
      t = (t, a, a^{-1}): on 0-branch recurse t; on 1-branch apply a; on 2-branch apply a^{-1}.
    Note: t has order 3, fixes 0^infty! Wait: to traverse 0^infty transitively,
    a moves 0 -> 1 -> 2, and t acts on 1-branch by a and 2-branch by a^{-1}.
    We construct the BFS / 1-ended Schreier ray of <a, t> from 0^infty!
    """
    res = list(trits)
    pos = 0
    cur = gen
    while True:
        if cur in ('t', 't_inv') and pos >= len(res):
            break
        while pos >= len(res):
            res.append(0)
        if cur == 'a':
            res[pos] = (res[pos] + 1) % 3
            break
        elif cur == 'a_inv':
            res[pos] = (res[pos] - 1) % 3
            break
        elif cur == 't':
            d = res[pos]
            pos += 1
            if d == 0:
                cur = 't'
            elif d == 1:
                cur = 'a'
            else:
                cur = 'a_inv'
        elif cur == 't_inv':
            d = res[pos]
            pos += 1
            if d == 0:
                cur = 't_inv'
            elif d == 1:
                cur = 'a_inv'
            else:
                cur = 'a'
    while res and res[-1] == 0:
        res.pop()
    return res

def gupta_sidki_ray(N):
    """
    1-ended Schreier traversal of Gupta-Sidki 3-group on {0,1,2}^* 0^infty,
    decoded via balanced ternary (0->0, 1->1, 2->-1).
    """
    from collections import deque
    dmap = {0: 0, 1: 1, 2: -1}
    start = ()
    q = deque([start])
    seen = {start}
    seq = []
    gens = ['a', 'a_inv', 't', 't_inv']
    while q and len(seq) < N:
        u = q.popleft()
        seq.append(decode_balanced_ternary([dmap[x] for x in u]))
        for g in gens:
            v = tuple(gupta_sidki_apply(g, u))
            if v not in seen:
                seen.add(v)
                q.append(v)
    return seq


# ============================================================
# 5. Construction (iii): 3-adic Selective Kill & Mixed (2,3)-adic Height Bijections
# ============================================================

def padic_val(n, p):
    if n == 0:
        return 10**6
    v = 0
    n = abs(n)
    while n % p == 0:
        v += 1
        n //= p
    return v

def bt_length(n):
    return len(encode_balanced_ternary(n))

def ternary_lsb_key(n, twist_perm=(0, 1, 2)):
    """
    Exact 3-adic ball-convex tree order on Z!
    Two integers x, y are compared at the LEAST significant trit k = v_3(x - y)
    where their balanced-ternary (or standard mod-3^k) expansions differ!
    Uses canonical 3-adic expansion x = sum_{k>=0} d_k 3^k with d_k in {0, 1, 2}.
    """
    # Return a tuple of first K 3-adic digits (mod 3^k) mapped through twist_perm
    digits = []
    x = n
    for _ in range(16):
        digits.append(twist_perm[x % 3])
        x //= 3
    return tuple(digits)

def make_3adic_height_bijection(alpha_len=1.0, beta_v3=0.0, gamma_v2=0.0, R=10000, twist=(0, 1, 2)):
    """
    Orders Z by a non-Archimedean height filtration:
      h(x) = alpha_len * bt_length(x) + beta_v3 * v3(x) + gamma_v2 * v2(x)
    breaking ties by pure 3-adic ball-convex LSB tree order!
    When alpha_len > 0, beta_v3 >= 0, gamma_v2 >= 0, every sublevel set is FINITE -> omega-order!
    """
    elts = list(range(-R, R + 1))
    def key(x):
        if x == 0:
            return (-1e9, ())
        h = alpha_len * bt_length(x) + beta_v3 * padic_val(x, 3) + gamma_v2 * padic_val(x, 2)
        return (h, ternary_lsb_key(x, twist))
    elts.sort(key=key)
    return elts


# ============================================================
# 6. Construction (iv): Asynchronous Higman-Thompson V_3 Prefix-Rewriting Bijections
#    AND Doubly-Infinite (omega* + omega) 3-adic Selective Kill Bijections!
# ============================================================

def thompson_v3_asynchronous_bijection(N, weight_map=(1, 2, 3)):
    """
    Asynchronous prefix-rewriting on T_3:
    Instead of uniform word-length shells (all trits cost 1), assign ASYMMETRIC
    weights w(0), w(1), w(-1) to balanced-ternary digits (modeling asynchronous
    Higman-Thompson V_3 cone inflation!), and order within each weighted shell
    by 3-adic LSB ball-convex order!
    """
    # Generate all balanced ternary integers up to a weight bound
    w0, w1, wm1 = weight_map
    # Weight of a balanced-ternary string t_0 t_1 ... t_{L-1} (t_{L-1} != 0):
    # cost = sum_{i=0}^{L-1} w(t_i)
    # Wait: every integer has a UNIQUE finite balanced-ternary string -> finite sublevel sets!
    items = [(0, 0, ())]
    # DFS to generate all strings with total weight <= Wmax
    Wmax = 18
    stack = [(0, 0, 1, [])]  # (val, weight, pow3, trits)
    while stack:
        val, wt, p3, trits = stack.pop()
        for t, w in [(0, w0), (1, w1), (-1, wm1)]:
            nw = wt + w
            if nw <= Wmax:
                nval = val + t * p3
                ntrits = trits + [t]
                if t != 0:
                    items.append((nw, nval, ternary_lsb_key(nval)))
                stack.append((nval, nw, p3 * 3, ntrits))
    items.sort(key=lambda it: (it[0], it[2]))
    return [it[1] for it in items[:N]]


def test_doubly_infinite_3adic(R=1500):
    """
    CRITICAL TEST: Does 3-adic selective kill produce a DOUBLY-INFINITE (omega* + omega)
    4-AP-free bijection Z -> Z?!
    Wait: pure 3-adic LSB order on Z has dense order type eta, NOT omega* + omega!
    What if we build a Z -> Z bijection by taking 3-adic balls or two-sided 3-adic shells?
    Let's test:
      (a) Pure 3-adic LSB order restricted to [-R, R] (MUST have 0 4-APs and >0 3-APs — verifies Theorem 3!)
      (b) Pure 2-adic LSB order restricted to [-R, R] (MUST have 0 3-APs — verifies Theorem 1!)
      (c) Two-sided balanced-ternary signed shells:
          negative-leading-trit shells in decreasing length (order type omega*)
          followed by 0 followed by positive-leading-trit shells in increasing length (order type omega),
          ordered by 3-adic LSB order INSIDE each shell!
      (d) Two-sided 3-adic coset interleaving:
          Map k in Z to a bijection Z -> Z using 3-adic valuation layers!
    """
    elts = list(range(-R, R + 1))

    # (a) Pure 3-adic LSB order (verify selective kill!)
    pure_3 = sorted(elts, key=lambda x: ternary_lsb_key(x))
    analyze_listing("Verify Thm 3: Pure 3-adic LSB tree order (dense eta)", pure_3, max_check_n=min(2000, len(pure_3)))

    # (b) Pure 2-adic LSB order (verify over-kill of 3-APs!)
    def binary_lsb_key(x):
        d = []
        t = x
        for _ in range(20):
            d.append(t & 1)
            t >>= 1
        return tuple(d)
    pure_2 = sorted(elts, key=binary_lsb_key)
    analyze_listing("Verify Thm 1: Pure 2-adic LSB tree order (dense eta)", pure_2, max_check_n=min(2000, len(pure_2)))

    # (c) Doubly-infinite (omega* + omega) balanced-ternary shells with 3-adic LSB inside each shell!
    # Negative integers ordered by (-bt_length(x), 3-adic LSB), then 0, then positive by (+bt_length(x), 3-adic LSB)
    def bt_omega_star_omega_key(x):
        if x < 0:
            return (-1, -bt_length(x), ternary_lsb_key(x))
        elif x == 0:
            return (0, 0, ())
        else:
            return (1, bt_length(x), ternary_lsb_key(x))
    di_bt = sorted(elts, key=bt_omega_star_omega_key)
    analyze_listing("Doubly-infinite (w*+w) Balanced-Ternary Shells + 3-adic LSB", di_bt, max_check_n=len(di_bt), is_doubly_infinite=True)

    # (d) Doubly-infinite (w*+w) with reversed 3-adic order on negative side!
    def bt_omega_star_omega_rev_key(x):
        if x < 0:
            return (-1, -bt_length(x), ternary_lsb_key(-x))
        elif x == 0:
            return (0, 0, ())
        else:
            return (1, bt_length(x), ternary_lsb_key(x))
    di_bt_rev = sorted(elts, key=bt_omega_star_omega_rev_key)
    analyze_listing("Doubly-infinite (w*+w) Mirror Balanced-Ternary + 3-adic LSB", di_bt_rev, max_check_n=len(di_bt_rev), is_doubly_infinite=True)


if __name__ == '__main__':
    N = 1500
    print("Attack C: 3-adic Selective Kill, Grigorchuk, Gupta-Sidki, Hanoi, Thompson V_3", flush=True)

    # Verify pure p-adic theorems & doubly-infinite (w*+w)
    test_doubly_infinite_3adic(R=600)

    # (i) Grigorchuk 1-ended Schreier ray
    g_seq = grigorchuk_ray(N)
    analyze_listing("Grigorchuk 1-ended Schreier ray (negabinary)", g_seq, max_check_n=N)

    # (ii) Hanoi H^(3) and Gupta-Sidki 3-group balanced ternary rays
    h_seq = hanoi_balanced_ternary_ray(N)
    analyze_listing("Hanoi H^(3) Gray-code ray (balanced ternary)", h_seq, max_check_n=N)

    gs_seq = gupta_sidki_ray(N)
    analyze_listing("Gupta-Sidki 3-group Schreier ray (balanced ternary)", gs_seq, max_check_n=N)

    # (iii) 3-adic selective kill height filtrations (omega-orders)
    for name, a_len, b_v3, g_v2 in [
        ("BT length shells + 3-adic LSB (a=1, v3=0, v2=0)", 1.0, 0.0, 0.0),
        ("Mixed 3-adic height (a=1, v3=1, v2=0)", 1.0, 1.0, 0.0),
        ("Mixed 3-adic height (a=1, v3=2, v2=0)", 1.0, 2.0, 0.0),
        ("Mixed (2,3)-adic height (a=1, v3=1, v2=1)", 1.0, 1.0, 1.0),
        ("Mixed (2,3)-adic height (a=1, v3=0.5, v2=1.5)", 1.0, 0.5, 1.5),
    ]:
        seq = make_3adic_height_bijection(a_len, b_v3, g_v2, R=6000)[:N]
        analyze_listing(name, seq, max_check_n=N)

    # (iv) Asynchronous Higman-Thompson V_3 weighted prefix bijections
    for wmap in [(1, 2, 3), (2, 1, 3), (1, 3, 5), (3, 1, 2)]:
        seq = thompson_v3_asynchronous_bijection(N, weight_map=wmap)
        analyze_listing(f"Async Thompson V_3 weighted {wmap} + 3-adic LSB", seq, max_check_n=len(seq))
