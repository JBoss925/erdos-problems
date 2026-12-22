"""
moonshot_probe.py
Test structured algebraic, U^2 (irrational rotation), U^3 (quadratic Bohr phase),
mirror 2-adic / 3-adic alternating shells, and Thompson prefixes inside D(P_n) & D^(2)(P_n)!
"""
import math
from collections import deque, defaultdict
from deep_probe import PyDigraph


def test_order_in_digraph(name, seq, check_d2_limit=200):
    """Feed seq into D(P_n), tracking:
    - first Closed-3-AP violation (placing x with in_deg(x) > 0!)
    - first internal monotone 4-AP
    - first D^(1) directed cycle (and its length)
    - first D^(2) cycle (up to check_d2_limit)
    """
    g = PyDigraph()
    first_closed3ap_viol = None
    first_d1_cycle = None
    first_d1_len = 0
    first_pincer = None
    first_d2_death = None
    n_closed3ap_viols = 0

    for step, x in enumerate(seq):
        if len(g.in_e.get(x, ())) > 0:
            n_closed3ap_viols += 1
            if first_closed3ap_viol is None:
                u = next(iter(g.in_e[x]))
                a = 3 * x - 2 * u
                b = 2 * x - u
                first_closed3ap_viol = (step + 1, x, (a, b, x, u))
        g.place(x)
        # Check pincer quickly on newly added edges? Or check cycle via Kahn on hull
        if first_d1_cycle is None and step >= 3:
            # Quick Kahn on hull core
            L, R = g.min_p, g.max_p
            core = [v for v, outs in g.out_e.items()
                    if outs and g.in_e.get(v) and L < v < R]
            if core:
                cset = set(core)
                indeg = {v: 0 for v in core}
                for u in core:
                    for v in g.out_e[u]:
                        if v in cset:
                            indeg[v] += 1
                q = deque([v for v in core if indeg[v] == 0])
                seen = 0
                while q:
                    u = q.popleft()
                    seen += 1
                    for v in g.out_e[u]:
                        if v in cset:
                            indeg[v] -= 1
                            if indeg[v] == 0:
                                q.append(v)
                if seen < len(core):
                    first_d1_cycle = step + 1
                    # Check if 2-cycle exists
                    rem = {v for v in core if indeg[v] > 0}
                    is2 = any(v in g.out_e[u] and u in g.out_e[v] for u in rem for v in g.out_e[u] if v in rem)
                    first_d1_len = 2 if is2 else 3  # 3 means >=3

        if first_d1_cycle is None and first_d2_death is None and 8 <= step < check_d2_limit and step % 5 == 0:
            ok2, der, tr = g.check_d2_with_trace(hull_only=True)
            if not ok2:
                first_d2_death = (step + 1, len(tr), der)

    # Also check internal 4-APs
    pos = {x: i for i, x in enumerate(seq)}
    n4 = 0
    for i, a in enumerate(seq):
        for j in range(i + 1, len(seq)):
            b = seq[j]
            c = 2 * b - a
            pc = pos.get(c, -1)
            if pc > j:
                d = 3 * b - 2 * a
                pd = pos.get(d, -1)
                if pd > pc:
                    n4 += 1
                    if n4 >= 1:
                        break
        if n4 >= 1:
            break

    print(f"{name:34s} | n={len(seq):4d} | 4AP={n4>0!s:5s} | 1st_open3AP={str(first_closed3ap_viol[0] if first_closed3ap_viol else None):>5s} "
          f"| 1st_D1_cyc={str(first_d1_cycle):>5s} (L{first_d1_len}) | 1st_D2={str(first_d2_death):>18s}")


def key2(x, bits=18):
    u = x & ((1 << bits) - 1)
    r = 0
    for _ in range(bits):
        r = (r << 1) | (u & 1)
        u >>= 1
    return r


def key3(x, trits=11):
    p3 = 3 ** trits
    u = x % p3
    r = 0
    for _ in range(trits):
        r = r * 3 + (u % 3)
        u //= 3
    return r


def main():
    R = 200
    vals = list(range(-R, R + 1))

    print(f"=== STRUCTURED PERCOLATION & CYCLE TEST ON [-{R}, {R}] (M={2*R+1}) ===")
    # 1. Pure U^2 irrational rotation: sort by frac(sqrt(2) * x)
    phi = (math.sqrt(5) - 1) / 2
    test_order_in_digraph("U2_rot_golden", sorted(vals, key=lambda x: (x * phi) % 1.0))
    test_order_in_digraph("U2_rot_sqrt2", sorted(vals, key=lambda x: (x * math.sqrt(2)) % 1.0))

    # 2. Pure U^3 quadratic Bohr phase: sort by frac(alpha * x^2)
    test_order_in_digraph("U3_quad_golden_x2", sorted(vals, key=lambda x: (x * x * phi) % 1.0))
    test_order_in_digraph("U3_quad_sqrt2_x2", sorted(vals, key=lambda x: (x * x * math.sqrt(2)) % 1.0))
    test_order_in_digraph("U3_quad_pi_x2_plus_phi_x", sorted(vals, key=lambda x: (x * x * math.pi + x * phi) % 1.0))
    test_order_in_digraph("U3_cubic_sqrt2_x3", sorted(vals, key=lambda x: (x * x * x * math.sqrt(2)) % 1.0))

    # 3. Mirror 2-adic alternating shells: S_0=[-r0,r0] in <2, S_1 in >2, S_2 in <2, ...
    for ratio in [2, 3, 4, 5, 6]:
        seq = []
        placed = set()
        r_prev = 0
        r_cur = 2
        k = 0
        while r_prev < R:
            hi = min(r_cur, R)
            shell = [x for x in range(-hi, hi + 1) if x not in placed]
            shell.sort(key=lambda x: key2(x), reverse=(k % 2 == 1))
            seq.extend(shell)
            placed.update(shell)
            r_prev = hi
            r_cur = int(round(r_cur * ratio))
            k += 1
        test_order_in_digraph(f"mirror_2adic_ratio={ratio}", seq)

    # 4. Mirror 3-adic alternating shells
    for ratio in [2, 3, 4]:
        seq = []
        placed = set()
        r_prev = 0
        r_cur = 3
        k = 0
        while r_prev < R:
            hi = min(r_cur, R)
            shell = [x for x in range(-hi, hi + 1) if x not in placed]
            shell.sort(key=lambda x: key3(x), reverse=(k % 2 == 1))
            seq.extend(shell)
            placed.update(shell)
            r_prev = hi
            r_cur = int(round(r_cur * ratio))
            k += 1
        test_order_in_digraph(f"mirror_3adic_ratio={ratio}", seq)

    # 5. Negabinary length-shell + 2-adic inside (and reversed!)
    def negabin_len(n):
        if n == 0:
            return 0
        L = 0
        while n != 0:
            rem = n % (-2)
            n //= (-2)
            if rem < 0:
                rem += 2
                n += 1
            L += 1
        return L
    test_order_in_digraph("negabinary_shell_2adic", sorted(vals, key=lambda x: (negabin_len(x), key2(x))))
    test_order_in_digraph("negabinary_shell_alt2adic", sorted(vals, key=lambda x: (negabin_len(x), key2(x) if negabin_len(x) % 2 == 0 else -key2(x))))

    # 6. Thompson prefix 2^j - 1 (j = 0..19)
    thomp = [2**j - 1 for j in range(20)]
    test_order_in_digraph("thompson_2^j-1 (n=20)", thomp)

    # 7. Exact 2adic_full vs 3adic_full
    test_order_in_digraph("2adic_full", sorted(vals, key=lambda x: key2(x)))
    test_order_in_digraph("3adic_full", sorted(vals, key=lambda x: key3(x)))


if __name__ == "__main__":
    main()
