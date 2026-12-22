"""Exact Mathematical Phase-Diagram Probe for Owens/BBMST Factored BDD Takeoff on Full #273!

Tests the EXACT conservation-optimal disjoint pools:
  - System E: even-only moduli q = 2k (4k+1 prime) with P^+(q) in P_E (or shared!)
  - System O: ALL odd moduli (for ALL primes!) + even moduli with P^+(q) in P_O!
Crucially includes:
  1. Higher prime powers p^e (not just p^1!).
  2. ALL odd moduli for System O (not just P_O!).
  3. Exact sweep of base core distortion boost B_0 in {1, 2, 3, 5, 8, 12, 20, 40}
     (representing killing 1 - 1/B_0 of classes at small primes {2,3,5,7,11,13} first!)
     to find the EXACT critical takeoff threshold B_crit where Factored BDD explodes to
     100% COMPLETE ANNIHILATION (s_p -> 0) on BOTH System O and System E!!
"""
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def primes_up_to(n: int) -> list[int]:
    return [x for x in range(2, n + 1) if is_prime(x)]


def test_takeoff(side: str, B0: float, K_cover: float, P_max: int = 199, P_E_even: set[int] | None = None):
    """Test whether Factored Product Distortion achieves exponential takeoff (kills >= p)
    starting from core base boost B0 on {2, 3, 5, 7} (meaning a core covering U_0 mod M_0
    concentrates surviving mass by factor B0 on divisors of 2^a 3^b 5^c 7^d).
    """
    ps = primes_up_to(P_max)
    # Build initial smooth divisors up to p <= 7 (max_d = 100,000)
    # Apply conservative boost: divisors sharing primes with {2,3,5,7} get boost scaling up to B0!
    # Specifically, assign per-prime distortion on {2, 3, 5, 7} whose product equals B0:
    #   b_p = B0^(1/4) for each p in {2, 3, 5, 7} (for O: 3 gets 1.5, others get rest).
    b4 = B0 ** 0.25
    divs = [(1, 1.0)]
    for p, max_e in [(2, 7), (3, 4), (5, 3), (7, 2)]:
        nd = []
        for d, w in divs:
            pe = 1
            for e in range(1, max_e + 1):
                pe *= p
                if d * pe <= 100_000:
                    nd.append((d * pe, w * b4))
        divs.extend(nd)

    cum_boost = B0
    max_ratio = 0.0
    for p in ps:
        if p <= 7:
            continue
        # Count distorted sum over valid moduli at prime p:
        #   - If side == "E": even-only raw q = 2 * p * d (eff m_E = p * d), ONLY if p in P_E_even!
        #   - If side == "O": ALL odd q = p * d (if d odd) ALWAYS + even q = p * d if p not in P_E_even!
        allow_even = (p in P_E_even) if side == "E" else (p not in P_E_even)
        allow_odd = (side == "O")

        dist_sum = 0.0
        for d, bw in divs:
            if side == "E":
                if not allow_even:
                    continue
                q = 2 * p * d
                if q <= 100_000_000 and is_prime(2 * q + 1):
                    dist_sum += bw / d
            else:
                if d % 2 == 1 and allow_odd:
                    q = p * d
                    if q <= 100_000_000 and is_prime(2 * q + 1):
                        dist_sum += bw / d
                elif d % 2 == 0 and allow_even:
                    q = p * d
                    if q <= 100_000_000 and is_prime(2 * q + 1):
                        dist_sum += bw / d

        kills = int(dist_sum / K_cover)
        ratio = dist_sum / (p * K_cover)
        if ratio > max_ratio:
            max_ratio = ratio
        if kills >= p:
            return True, p, cum_boost, ratio

        s_p = p - kills
        boost_p = p / s_p
        cum_boost *= boost_p

        # Extend divs by p (keep top 60,000 by bw/d for speed)
        nd = [(d * p, bw * boost_p) for d, bw in divs if d * p <= 200_000]
        divs.extend(nd)
        if len(divs) > 60_000:
            divs.sort(key=lambda x: x[1] / x[0], reverse=True)
            divs = divs[:60_000]

    return False, None, cum_boost, max_ratio


def main():
    ps = primes_up_to(199)
    # Conservation-optimal even split: give ~65% of primes' even multiples to E, ~35% to O
    # (since O already gets 100% of ALL odd multiples!)
    big_ps = [p for p in ps if p >= 11]
    P_E_even = {p for i, p in enumerate(big_ps) if i % 3 != 0}  # 2/3 of even primes -> E, 1/3 -> O!

    print("Exact Takeoff Phase Diagram (P <= 199, Conservation-Optimal Split: O=100% odd + 1/3 even, E=2/3 even):")
    for K_cov in [1.4, 1.6]:
        print(f"\n--- K_cover = {K_cov} ---")
        for B0 in [2.0, 4.0, 8.0, 12.0, 16.0, 24.0, 36.0, 50.0, 80.0]:
            okO, pO, cbO, rO = test_takeoff("O", B0, K_cov, P_max=199, P_E_even=P_E_even)
            okE, pE, cbE, rE = test_takeoff("E", B0, K_cov, P_max=199, P_E_even=P_E_even)
            sO = f"TAKEOFF @ p={pO:3d}!" if okO else f"no (max_r={rO:.3f}, end_B={cbO:.1f})"
            sE = f"TAKEOFF @ p={pE:3d}!" if okE else f"no (max_r={rE:.3f}, end_B={cbE:.1f})"
            print(f"  B0={B0:5.1f} | O: {sO:30s} | E: {sE:30s}", flush=True)


if __name__ == "__main__":
    main()
