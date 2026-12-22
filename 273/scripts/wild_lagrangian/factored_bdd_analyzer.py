"""Exact Factored Cartesian Product BDD (Owens-Style Prime-by-Prime Distortion) Simulator
for Joint (System O, System E) of Erdős Problem #273!

Computes, prime by prime p = 2, 3, 5, 7, 11, ..., 101:
- Given surviving residue counts s_q <= q (or exact distortion factor nu_q = q / s_q) at
  previous primes, computes the EXACT distorted covering density available at prime p:
      Total_Distorted_Sum(p) = sum_{d | M_{<p}, 2*p*d+1 prime} (1/d) * prod_{r | d} (r / s_r)
  (and similarly for System E using even moduli q = 2*p*d -> eff = p*d!).
- Simulates killing r_p = floor(Total_Distorted_Sum(p) / K_cover) entire residue classes mod p!
- Tracks whether BOTH System O and System E hit EXPONENTIAL DISTORTION TAKEOFF
  (s_p -> 0, i.e., 100% COMPLETE COVERING OF Z) and AT WHICH PRIME P!!
"""
import math
from collections import defaultdict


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


def simulate_factored_distortion(
    name: str,
    side: str,
    primes: list[int],
    p_allowed: set[int],
    K_cover: float = 1.65,
    max_d_per_prime: int = 500_000,
    base_boost_23: dict[int, float] | None = None,
    max_q_cap: int = 10_000_000,
):
    """Simulate Owens prime-by-prime factored Cartesian product distortion.
    base_boost_23: effective density multiplier from small primes {2, 3} (or core M_0).
    """
    print(f"\n=== {name} (side={side}, K_cover={K_cover}) ===", flush=True)
    # Track smooth divisors d of previous primes with their exact distorted weight w(d) = (1/d) * prod (r/s_r)
    # Keep prime powers for small primes (2^a, 3^b, 5^c, 7^d) and squarefree for larger primes!
    # Start with 2^a * 3^b base!
    # For System O: q = 3 kills 0 mod 3 -> s_3 = 2/3 -> boost 3/2 = 1.5 on 3|d.
    # For System E: q = 6 (eff 3) kills 0 mod 3 -> boost 1.5; q = 8 (eff 4) kills 0 mod 4 -> boost 4/3!
    s_frac = {}  # p -> s_p / p (surviving fraction mod p)
    if base_boost_23:
        for p, frac in base_boost_23.items():
            s_frac[p] = frac

    # Maintain list of (d, boost_factor) for all smooth d <= max_d_per_prime
    # Start with 2^a * 3^b up to max_d_per_prime
    base_divs = [(1, 1.0)]
    for p, max_e in [(2, 8), (3, 5)]:
        new_divs = []
        bf = 1.0 / s_frac.get(p, 1.0)
        for d, w in base_divs:
            pe = 1
            for e in range(1, max_e + 1):
                pe *= p
                if d * pe <= max_d_per_prime:
                    # Wait: boost from p^e depends on surviving fraction mod p (or p^e)!
                    # Conservatively only apply single-p boost bf once (from mod p survival)!
                    new_divs.append((d * pe, w * bf))
        base_divs.extend(new_divs)

    cum_dens = 1.0
    for f in s_frac.values():
        cum_dens *= f

    active_divs = base_divs  # list of (d, boost_w)
    for p in primes:
        if p <= 3:
            continue
        if p not in p_allowed:
            # Prime p belongs to the OTHER side (no P^+(q)=p moduli here, so s_p = p, frac = 1.0)
            # Still add p to smooth divisors if we want? Wait: if P^+(q)=p is owned by other side,
            # can our side use multiples of p with larger P^+(q)? YES, ONLY if our side owns larger P^+!
            # Add p with boost 1.0!
            new_d = [(d * p, w) for d, w in active_divs if d * p <= max_d_per_prime]
            active_divs.extend(new_d)
            if len(active_divs) > 400_000:
                active_divs.sort(key=lambda x: x[1] / x[0], reverse=True)
                active_divs = active_divs[:400_000]
            continue

        # Compute exact distorted sum of ALL unused moduli q = p * d (or 2*p*d for System E!)
        # Wait: for System E (even-only), raw q = 2 * p * d has eff modulus m_E = p * d,
        # and primality condition is 2 * (2 * p * d) + 1 = 4 * p * d + 1 prime!
        # Wait: what if d is already even? Still 2 * (2*p*d) + 1 = 4*p*d + 1 prime!
        # For System O (100% odd + own even): raw q = p * d, primality is 2 * p * d + 1 prime!
        dist_sum = 0.0
        raw_sum = 0.0
        n_valid = 0
        for d, bw in active_divs:
            if side == "O":
                q = p * d
                if q > max_q_cap:
                    continue
                if is_prime(2 * q + 1):
                    # Distorted weight of q inside U (per unit of 1/p): bw / d
                    dist_sum += bw / d
                    raw_sum += 1.0 / d
                    n_valid += 1
            else:
                # System E: raw q = 2 * p * d (even!), effective modulus m_E = p * d!
                q = 2 * p * d
                if q > max_q_cap:
                    continue
                if is_prime(2 * q + 1):
                    dist_sum += bw / d
                    raw_sum += 1.0 / d
                    n_valid += 1

        # How many entire residue classes mod p can we kill?
        # Each killed class c mod p needs distorted sum K_cover!
        kills = int(dist_sum / K_cover)
        if kills >= p:
            print(
                f"  p={p:3d}: n_mod={n_valid:6d}, raw_sum={raw_sum:6.3f}, dist_sum={dist_sum:9.3f}, "
                f"ratio=dist/(p*K)={dist_sum/(p*K_cover):.3f} ==> *** COMPLETE KILL ({kills}/{p})!! U = EMPTY!! ***"
            )
            return True, p

        s_p = p - kills
        frac_p = s_p / p
        boost_p = p / s_p
        cum_dens *= frac_p
        s_frac[p] = frac_p

        print(
            f"  p={p:3d}: n_mod={n_valid:6d}, raw_sum={raw_sum:6.3f}, dist_sum={dist_sum:8.3f}, "
            f"kills={kills:2d}/{p:2d} -> s_p={s_p:2d} (boost={boost_p:.3f}x), cum_dens={cum_dens:.6f}",
            flush=True,
        )

        # Extend smooth divisors by p (with boost_p!)
        max_e = 2 if p <= 7 else 1
        new_d = []
        for d, bw in active_divs:
            pe = 1
            for e in range(1, max_e + 1):
                pe *= p
                if d * pe <= max_d_per_prime:
                    new_d.append((d * pe, bw * boost_p))
        active_divs.extend(new_d)
        # Keep top 400,000 divisors by distorted weight bw / d (exact highest-value divisors!)
        if len(active_divs) > 400_000:
            active_divs.sort(key=lambda x: x[1] / x[0], reverse=True)
            active_divs = active_divs[:400_000]

    return False, None


def main():
    ps = primes_up_to(101)
    # Test 1: Conservation-optimal disjoint P^+(q) split!
    # System O gets ALL odd moduli + even moduli with P^+(q) in P_O!
    # Wait: even simpler! Split primes >= 5 into P_O and P_E completely disjoint by P^+(q)!
    # Check BOTH:
    #   (A) Pure disjoint P^+(q) split (O uses ALL q with P^+(q) in P_O; E uses EVEN q with P^+(q) in P_E)
    #   (B) Even-only E with P^+(q) in P_E, O gets ALL ODD q (even for P^+(q) in P_E!!) + even q with P^+(q) in P_O!
    P_O = {5, 11, 17, 23, 31, 41, 53, 61, 71, 83, 97}
    P_E = {7, 13, 19, 29, 37, 43, 47, 59, 67, 73, 79, 89, 101}

    for K_cov in [1.35, 1.50, 1.65, 1.80]:
        print("\n" + "#" * 84)
        print(f"TEST WITH K_cover = {K_cov:.2f}")
        print("#" * 84)
        # System O base: q=3 kills 0 mod 3 (s_3=2/3), q=8 kills 0 mod 8 -> conservative 7/8 on 2
        simulate_factored_distortion(
            "System O (Disjoint P_O)", "O", ps, P_O, K_cover=K_cov,
            base_boost_23={3: 2/3, 2: 7/8}, max_d_per_prime=200_000, max_q_cap=50_000_000,
        )
        # System E base: q=6 (eff 3) kills 0 mod 3 (s_3=2/3), q=8 or 12.. wait q=8 gave to O, so E has q=24? No 49=7^2, q=48 (eff 24), q=18 (eff 9 -> 1/9 inside 2/3)
        simulate_factored_distortion(
            "System E (Disjoint P_E, even-only)", "E", ps, P_E, K_cover=K_cov,
            base_boost_23={3: 2/3, 2: 1.0}, max_d_per_prime=200_000, max_q_cap=50_000_000,
        )


if __name__ == "__main__":
    main()
