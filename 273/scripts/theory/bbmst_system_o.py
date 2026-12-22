r"""
Rigorous BBMST (2022) Distortion Sieve + Infinite Tail Bound + CRT Leaf-Killing Analysis
for Erdős Problem #273 (Full Pool, System O = Q\{2}, System O\{3}, etc.).

Uses BBMST (arXiv:1811.03547, Inventiones Math. 2022) Theorem 3.1 & Theorem 3.2:
For a set of moduli D, let p_1 < p_2 < ... < p_n be the primes dividing lcm(D).
For any delta_1, ..., delta_n in (0, 1/2], let
    nu(m) = prod_{p_j | m} (1 - delta_j)^{-1}
    N_i   = { d in D : P^+(d) = p_i }
For each d in N_i, write d = m_d * p_i^{j_d} with p_i \nmid m_d.
Then:
    M_i^{(1)} <= sum_{d in N_i} nu(m_d) / d
    M_i^{(2)} <= sum_{d1, d2 in N_i} nu(lcm(m_{d1}, m_{d2})) / (p_i^{j_1 + j_2} * lcm(m_{d1}, m_{d2}))
And if
    eta(D, delta) = sum_{i=1}^n min( M_i^{(1)}, M_i^{(2)} / (4 * delta_i * (1 - delta_i)) ) < 1,
then NO covering system exists with moduli in D!

IMPORTANT FOR INFINITE TAIL (all primes p_i > P_0):
Even dropping the primality condition completely for all p_i > P_0,
    M_i^{(2)} <= (1 / (p_i - 1)^2) * prod_{r < p_i} (1 + (3r - 1) / ((r - 1)^2 * (1 - delta_r)))
Wait: check the exact factor for prime r!
For pairs (a, b) of non-negative integers:
    sum_{a >= 0, b >= 0} r^{-max(a, b)} = 1 + sum_{k >= 1} (2k + 1) r^{-k}
    Wait: for k >= 1, number of (a, b) with max(a, b) = k is (k+1)^2 - k^2 = 2k + 1!
    sum_{k >= 1} (2k + 1) x^k = 2x / (1-x)^2 + x / (1-x) = x(3 - x) / (1 - x)^2
    With x = 1/r: (3r - 1) / (r - 1)^2.
    Wait: for a=b=0, r does NOT divide lcm(m1, m2), so nu factor is 1.
    For max(a, b) >= 1, r DOES divide lcm(m1, m2), so nu factor is (1 - delta_r)^{-1}.
    Hence the exact product over all r < p_i (dropping primality) is:
        P(p_i) = prod_{r < p_i} (1 + (3r - 1) / ((r - 1)^2 * (1 - delta_r))).
    Wait: what if r = 2 or 3 has restricted exponents in D? For System O, ALL exponents are allowed
    except m_d = 2? No, q = 2 is excluded, so d = 2 is excluded (only affects p_i = 2).
    For large p_i, using P(p_i) is a RIGOROUS UPPER BOUND on M_i^{(2)}!
"""

import math
from collections import defaultdict

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True

def factorize(n):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def lcm(a, b):
    return a // math.gcd(a, b) * b

def bbmst_eval(moduli, delta_map, verbose=False):
    """Evaluate exact BBMST upper bound eta(moduli, delta_map)."""
    # Group moduli by largest prime factor
    groups = defaultdict(list)
    all_primes = set()
    for d in moduli:
        fac = factorize(d)
        p_max = max(fac.keys())
        all_primes.update(fac.keys())
        j = fac[p_max]
        m_d = d // (p_max ** j)
        groups[p_max].append((d, m_d, j, frozenset(p for p in fac if p != p_max)))

    primes = sorted(all_primes)
    def nu(prime_set):
        val = 1.0
        for p in prime_set:
            val /= (1.0 - delta_map.get(p, 0.0))
        return val

    total_eta = 0.0
    details = []
    for p in primes:
        items = groups[p]
        if not items:
            continue
        m1 = sum(nu(pset) / d for d, m_d, j, pset in items)
        delta = delta_map.get(p, 0.0)
        if delta > 0:
            # Compute M2 exactly
            # Group by m_d to speed up O(|N_i|^2)
            by_m = defaultdict(lambda: [0.0, None])
            for d, m_d, j, pset in items:
                by_m[m_d][0] += 1.0 / (p ** j)
                by_m[m_d][1] = pset
            m_list = list(by_m.items())
            m2 = 0.0
            for idx1, (m1_val, (s1, ps1)) in enumerate(m_list):
                # diagonal
                m2 += (s1 * s1) * nu(ps1) / m1_val
                for idx2 in range(idx1 + 1, len(m_list)):
                    m2_val, (s2, ps2) = m_list[idx2]
                    L = lcm(m1_val, m2_val)
                    m2 += 2.0 * s1 * s2 * nu(ps1 | ps2) / L
            term2 = m2 / (4.0 * delta * (1.0 - delta))
        else:
            m2 = float('inf')
            term2 = float('inf')
        contrib = min(m1, term2)
        total_eta += contrib
        details.append((p, len(items), delta, m1, m2, term2, contrib))
    if verbose:
        print(f"  {'p':>5s} | {'|N_p|':>5s} | {'delta':>6s} | {'M1':>9s} | {'M2':>9s} | {'M2/4d(1-d)':>10s} | {'min':>9s}")
        for p, cnt, delta, m1, m2, term2, contrib in details[:25]:
            t2s = f"{term2:10.6f}" if term2 < 1e6 else "       inf"
            m2s = f"{m2:9.6f}" if m2 < 1e6 else "      inf"
            print(f"  {p:5d} | {cnt:5d} | {delta:6.3f} | {m1:9.6f} | {m2s} | {t2s} | {contrib:9.6f}")
        if len(details) > 25:
            print(f"  ... ({len(details) - 25} more primes, tail sum = {sum(x[6] for x in details[25:]):.6f})")
    return total_eta, details

def optimize_delta_greedy(moduli, init_delta=None):
    """Coordinate-descent optimize delta_p in [0, 0.5] to minimize eta."""
    all_primes = set()
    for d in moduli:
        all_primes.update(factorize(d).keys())
    primes = sorted(all_primes)
    delta_map = {p: 0.0 for p in primes}
    if init_delta:
        delta_map.update(init_delta)
    best_eta, _ = bbmst_eval(moduli, delta_map)
    # Try grid search per prime from smallest to largest (since delta_p affects all r > p via nu)
    grid = [0.0, 0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45, 0.5]
    for rnd in range(3):
        improved = False
        for p in primes:
            cur_d = delta_map[p]
            best_d = cur_d
            for g in grid:
                delta_map[p] = g
                e, _ = bbmst_eval(moduli, delta_map)
                if e < best_eta - 1e-9:
                    best_eta = e
                    best_d = g
                    improved = True
            delta_map[p] = best_d
        if not improved:
            break
    return best_eta, delta_map

def test_bbmst_pools():
    print("=" * 78)
    print("A. REPRODUCE FULL POOL {p - 1 : 5 <= p <= P} AND TEST SYSTEM O = Q \\ {2}")
    print("=" * 78)

    # 1. Full pool p <= 877
    full_877 = [p - 1 for p in range(5, 878) if is_prime(p)]
    eta_f, dmap_f = optimize_delta_greedy(full_877)
    print(f"\n[Full Pool p <= 877] |D|={len(full_877)}, sum(1/d)={sum(1/d for d in full_877):.5f}, opt eta = {eta_f:.6f}")
    bbmst_eval(full_877, dmap_f, verbose=True)

    # 2. System O: q >= 3, 2q+1 prime, q <= Qmax
    for qmax in [100, 200, 300, 500, 1000, 2000]:
        sysO = [q for q in range(3, qmax + 1) if is_prime(2*q + 1)]
        # Quick optimize
        if qmax <= 500:
            eta_o, dmap_o = optimize_delta_greedy(sysO)
        else:
            # reuse delta_map with 0.5 for new primes
            dmap_o2 = dict(dmap_o)
            for q in sysO:
                for p in factorize(q):
                    if p not in dmap_o2:
                        dmap_o2[p] = 0.5
            eta_o, _ = bbmst_eval(sysO, dmap_o2)
            dmap_o = dmap_o2
        print(f"[System O: q in [3, {qmax:4d}]] |D|={len(sysO):4d}, sum(1/q)={sum(1/q for q in sysO):.5f}, eta = {eta_o:.6f}")
        if qmax == 200:
            bbmst_eval(sysO, dmap_o, verbose=True)

    # 3. System O WITHOUT q = 3: q >= 5, 2q+1 prime!
    print("\n" + "=" * 78)
    print("B. CRITICAL TEST: SYSTEM O WITHOUT q = 3 (i.e. min modulus >= 5 in Q!)")
    print("=" * 78)
    for qmax in [200, 500, 1000, 2000, 5000]:
        sysO5 = [q for q in range(5, qmax + 1) if is_prime(2*q + 1)]
        if qmax <= 500:
            eta_5, dmap_5 = optimize_delta_greedy(sysO5)
        else:
            dmap_5n = dict(dmap_5)
            for q in sysO5:
                for p in factorize(q):
                    if p not in dmap_5n:
                        dmap_5n[p] = 0.5
            eta_5, _ = bbmst_eval(sysO5, dmap_5n)
            dmap_5 = dmap_5n
        print(f"[System O \\ {{3}}: q in [5, {qmax:4d}]] |D|={len(sysO5):4d}, sum(1/q)={sum(1/q for q in sysO5):.5f}, eta = {eta_5:.6f}")
        if qmax == 500:
            bbmst_eval(sysO5, dmap_5, verbose=True)

    # 4. System O WITHOUT q = 3, 5: q >= 6, 2q+1 prime!
    print("\n" + "=" * 78)
    print("C. CRITICAL TEST: SYSTEM O WITHOUT q = 3, 5 (min modulus >= 6 in Q!)")
    print("=" * 78)
    for qmax in [500, 2000]:
        sysO6 = [q for q in range(6, qmax + 1) if is_prime(2*q + 1)]
        if qmax == 500:
            eta_6, dmap_6 = optimize_delta_greedy(sysO6)
        else:
            dmap_6n = dict(dmap_6)
            for q in sysO6:
                for p in factorize(q):
                    if p not in dmap_6n:
                        dmap_6n[p] = 0.5
            eta_6, _ = bbmst_eval(sysO6, dmap_6n)
            dmap_6 = dmap_6n
        print(f"[System O \\ {{3,5}}: q in [6, {qmax:4d}]] |D|={len(sysO6):4d}, sum(1/q)={sum(1/q for q in sysO6):.5f}, eta = {eta_6:.6f}")

    # 5. CHECK INFINITE-POOL BBMST PRODUCT GROWTH!
    print("\n" + "=" * 78)
    print("D. INFINITE-POOL BBMST TAIL CHECK (does sum_{p > P} M_p^(2)/(4*d*(1-d)) stay < 1?)")
    print("=" * 78)
    # Using exact factor for ALL integers (upper bound without primality) when delta_r = 0 for r in {2,3,5}, delta_r = 0.5 for r >= 7!
    # Wait: compute P(p) = prod_{r < p} (1 + (3r - 1)/((r-1)^2 (1 - delta_r)))
    # and sum_{p >= P_start} P(p) / ((p - 1)^2 * 4 * delta_p * (1 - delta_p))!
    small_ps = [n for n in range(2, 20000) if is_prime(n)]
    for label, d_init in [
        ("delta=0 for {2,3}, 0.5 for r>=5", {2: 0.0, 3: 0.0}),
        ("delta=0 for {2,3,5}, 0.5 for r>=7", {2: 0.0, 3: 0.0, 5: 0.0}),
        ("delta=0 for {2,3,5,7}, 0.5 for r>=11", {2: 0.0, 3: 0.0, 5: 0.0, 7: 0.0}),
        ("delta=0.25 for {2,3}, 0.5 for r>=5", {2: 0.25, 3: 0.25}),
    ]:
        P = 1.0
        tail_50 = 0.0
        tail_100 = 0.0
        tail_500 = 0.0
        for r in small_ps:
            dr = d_init.get(r, 0.5)
            if dr > 0:
                term = P / (((r - 1) ** 2) * 4.0 * dr * (1.0 - dr))
                if r >= 50: tail_50 += term
                if r >= 100: tail_100 += term
                if r >= 500: tail_500 += term
            P *= (1.0 + (3*r - 1.0) / (((r - 1.0)**2) * (1.0 - dr)))
        print(f"{label:40s} | P(20000)={P:11.2f} | tail(>=50)={tail_50:.4f} | tail(>=100)={tail_100:.4f} | tail(>=500)={tail_500:.4f}")

if __name__ == '__main__':
    test_bbmst_pools()
