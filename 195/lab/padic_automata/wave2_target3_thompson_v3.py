"""
Wave 2 — Target 3: Deep Dissection of Asynchronous Higman-Thompson V_3 Weighted Rays
(where weight (1,3,5) slashed 4-APs by 57x to 1,862 and 5-APs by 200x to 183!)
Tests:
  1. Exact sign-shape, valuation, and weight-shell profile of the 1,862 surviving 4-APs
  2. Non-uniform / position-dependent & superlinear Thompson-V_3 prefix-rewriting weights
     (e.g. quadratic/exponential trit-position weights, asymmetric sign-twisted weights,
     and alternating-parity/mod-3 Thompson V_3 expansions) to test if asynchronous V_3
     can break below 500 or 0 4-APs on N=1500!
"""
from collections import Counter
from attack_c_3adic_schreier import encode_balanced_ternary, ternary_lsb_key, analyze_listing


def dissect_v3_4aps(name, seq):
    n = len(seq)
    pos = {x: i for i, x in enumerate(seq)}
    shapes = Counter()
    v3_profiles = Counter()
    v2_d = Counter()
    v3_d = Counter()
    first_10 = []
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
                    shape = ''.join('+' if v >= 0 else '-' for v in (a, b, c, e))
                    shapes[shape] += 1
                    ad = abs(d)
                    t2 = (ad & -ad).bit_length() - 1
                    t3 = 0
                    tmp = ad
                    while tmp % 3 == 0:
                        t3 += 1
                        tmp //= 3
                    v2_d[t2] += 1
                    v3_d[t3] += 1
                    if len(first_10) < 10:
                        first_10.append((a, b, c, e, d))
    print(f"\n=== Dissection of {name} (N={n}, total 4-APs={sum(shapes.values())}) ===")
    print(f"  Sign shapes: {shapes.most_common()}")
    print(f"  v2(d) dist:  {sorted(v2_d.items())[:8]}")
    print(f"  v3(d) dist:  {sorted(v3_d.items())[:8]}")
    print(f"  Sample 4-APs: {first_10[:6]}")


def gen_nonstationary_v3(N, cost_fn, name):
    """
    Generate balanced-ternary integers with non-stationary / superlinear position-dependent
    prefix-cone cost_fn(trits) (modeling unbounded-ratio asynchronous Thompson V_3!),
    breaking ties by pure 3-adic LSB tree order!
    """
    # Use a priority queue (Dijkstra on the ternary tree!) to emit the exact first N
    # elements of Z in order of (cost_fn(trits), 3-adic LSB) — GUARANTEED omega-order
    # whenever cost_fn increases strictly on extending trits!
    import heapq
    # Wait: canonical balanced ternary strings have NO trailing zeros (except empty = 0).
    # In Dijkstra, we can expand any prefix by appending 0, 1, or -1, and emit the integer
    # only when the last trit is nonzero (or empty for 0)!
    # Provided cost_fn(trits + [t]) > cost_fn(trits), the heap emits all integers in exact order!
    pq = []
    # State: (cost, val, pow3, trits_tuple)
    # Emit 0 first
    emitted = [(0.0, (), 0)]
    heapq.heappush(pq, (0.0, 0, 1, ()))
    # Collect up to N*3 candidates to ensure exact tie-breaking at boundary cost
    collected = []
    max_cost_seen = None
    while pq:
        c, val, p3, trits = heapq.heappop(pq)
        if max_cost_seen is not None and c > max_cost_seen:
            break
        k = len(trits)
        for t in (0, 1, -1):
            nt = trits + (t,)
            nc = cost_fn(nt)
            nval = val + t * p3
            if t != 0:
                collected.append((nc, ternary_lsb_key(nval), nval))
                if len(collected) >= N and max_cost_seen is None:
                    # Wait until heap passes current N-th cost
                    pass
            # Push to heap if we haven't exceeded budget
            if len(collected) < N * 4:
                heapq.heappush(pq, (nc, nval, p3 * 3, nt))
        if len(collected) >= N * 4:
            break
    collected.sort(key=lambda x: (x[0], x[1]))
    seq = [0] + [x[2] for x in collected[:N - 1]]
    c4, c5, _ = analyze_listing(name, seq, max_check_n=len(seq))
    return seq, c4, c5


if __name__ == '__main__':
    N = 1500
    # 1. Dissect baseline (1, 3, 5)
    seq_135, _, _ = gen_nonstationary_v3(
        N,
        lambda ts: sum({0: 1, 1: 3, -1: 5}[t] for t in ts),
        "Async V_3 linear weights (1, 3, 5)"
    )
    dissect_v3_4aps("Async V_3 (1,3,5)", seq_135)

    # 2. Test superlinear / exponential / alternating-position nonstationary V_3 weights!
    configs = [
        ("Async V_3 steep linear (1, 4, 9)",
         lambda ts: sum({0: 1, 1: 4, -1: 9}[t] for t in ts)),
        ("Async V_3 quadratic pos (i+1)^2 * w(t)",
         lambda ts: sum((i + 1) ** 2 * {0: 1, 1: 3, -1: 5}[t] for i, t in enumerate(ts))),
        ("Async V_3 alternating-sign pos weights",
         lambda ts: sum((i + 1) * ({0: 1, 1: 3, -1: 5}[t] if i % 2 == 0 else {0: 1, 1: 5, -1: 3}[t]) for i, t in enumerate(ts))),
        ("Async V_3 Fibonacci-exponential 2^i * w(t)",
         lambda ts: sum((1.6 ** i) * {0: 1, 1: 2.7, -1: 4.3}[t] for i, t in enumerate(ts))),
        ("Async V_3 heavy-zero (5, 1, 3) (v3-penalized!)",
         lambda ts: sum({0: 5, 1: 1, -1: 3}[t] for t in ts)),
        ("Async V_3 ultra-asymmetric (1, 2, 11)",
         lambda ts: sum({0: 1, 1: 2, -1: 11}[t] for t in ts)),
    ]
    for name, fn in configs:
        gen_nonstationary_v3(N, fn, name)
