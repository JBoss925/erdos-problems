"""
Lens 4: Exact Structural Impossibility Theorems for Lean 4!
1) Minimal composite-witness proof of omega(lcm) >= 4 (NO 2- or 3-prime-factor solution!)
   including minimal witness list for 5-smooth, {2,3,7}-smooth, {2,3,r>=11}, and {2,r1>=5,r2}.
2) If 3 does not divide lcm(p-1), how many distinct prime factors MUST divide lcm(p-1)?!
3) Exact Fourier / Parseval L^2 overlap spectrum & maximal-modulus antichain analysis
   of our verified 432-congruence System O (273/data/system_O_verified.json).
4) Exact Neumann-Herzog-Schonheim index-sum & forced-divisibility analysis.
"""

from fractions import Fraction
import json
import math
import cmath

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True

def smallest_divisor(n: int) -> int:
    for d in range(2, int(math.isqrt(n)) + 1):
        if n % d == 0:
            return d
    return n

def smooth_up_to(primes, limit):
    nums = [1]
    for p in primes:
        new_nums = []
        for x in nums:
            v = x
            while v <= limit:
                new_nums.append(v)
                v *= p
        nums = new_nums
    return sorted(nums)

def main():
    print("=" * 76)
    print("1. MINIMAL COMPOSITE-WITNESS PROOF OF omega(lcm(p-1)) >= 4")
    print("=" * 76)

    # Case A: 5-smooth {2, 3, 5}. Total sum = 15/4 = 3.75.
    # Subtract 1 + 1/2 = 3/2 => remaining budget = 9/4 = 2.25.
    # Need sum of 1/q over composite 5-smooth q >= 3 to EXCEED 2.25 - 1.5 = 3/4 = 0.75!
    nums5 = smooth_up_to([2, 3, 5], 5000)
    comp5 = [q for q in nums5 if q >= 3 and not is_prime(2 * q + 1)]
    s = Fraction(0)
    witness5 = []
    for q in comp5:
        s += Fraction(1, q)
        witness5.append((q, 2 * q + 1, smallest_divisor(2 * q + 1)))
        if s > Fraction(3, 4):
            break
    print(f"Case {{2, 3, 5}} (5-smooth): ONLY {len(witness5)} composite witnesses needed!")
    print(f"  Sum of 1/q over witnesses = {s} = {float(s):.6f} > 3/4 = 0.750000!")
    print(f"  => Remaining 5-smooth prime sum <= {Fraction(9,4) - s} = {float(Fraction(9,4) - s):.6f} < 3/2!")
    print(f"  Witnesses (q, 2q+1, small_factor): {witness5}")

    # Case B: {2, 3, 7}. Total sum = 7/2 = 3.5. Minus 3/2 = 2.0. Need composite sum > 1/2 = 0.5!
    nums237 = smooth_up_to([2, 3, 7], 500)
    comp237 = [q for q in nums237 if q >= 3 and not is_prime(2 * q + 1)]
    s = Fraction(0)
    witness237 = []
    for q in comp237:
        s += Fraction(1, q)
        witness237.append((q, 2 * q + 1, smallest_divisor(2 * q + 1)))
        if s > Fraction(1, 2):
            break
    print(f"\nCase {{2, 3, 7}}: ONLY {len(witness237)} composite witnesses needed!")
    print(f"  Sum = {s} = {float(s):.6f} > 1/2!")
    print(f"  Witnesses: {witness237}")

    # Case C: {2, 3, r} for r >= 11:
    # Total sum <= 2 * 3/2 * 11/10 = 33/10 = 3.3. Minus 3/2 = 1.8. Need > 0.30 from powers of 2 & 3!
    # Just q in {4, 16}: 1/4 + 1/16 = 5/16 = 0.3125 > 0.30!
    print(f"\nCase {{2, 3, r >= 11}}: ONLY 2 witnesses q in {{4, 16}} (sum 5/16 = 0.3125 > 0.30)!")
    print(f"  33/10 - 3/2 - 5/16 = {Fraction(33,10) - Fraction(3,2) - Fraction(5,16)} = {float(Fraction(33,10) - Fraction(3,2) - Fraction(5,16)):.6f} < 3/2!")

    # Case D: {2, r1, r2} with 5 <= r1 < r2:
    # Total sum <= 2 * 5/4 * 7/6 = 35/12. Minus 3/2 = 17/12 < 3/2! ZERO witnesses needed!
    print(f"\nCase {{2, r1>=5, r2>r1}}: ZERO witnesses needed! 35/12 - 3/2 = 17/12 = {17/12:.6f} < 3/2!")

    print("\n" + "=" * 76)
    print("2. WHAT IF 3 DOES NOT DIVIDE lcm(p-1)?! (3-FREE PRIME-SUPPORT LOWER BOUND)")
    print("=" * 76)
    # If 3 does not divide L, all q are 3-free, AND q != 1 mod 3!
    # Wait: for any 3-free set of k primes {2, p_1, ..., p_{k-1}} with p_i >= 5:
    # Maximum product prod p/(p-1) is achieved by taking the FIRST k-1 primes >= 5!
    odd_ge5 = [p for p in range(5, 200) if is_prime(p)]
    prod = Fraction(2, 1)
    used_primes = [2]
    for k in range(1, 15):
        p = odd_ge5[k - 1]
        prod *= Fraction(p, p - 1)
        used_primes.append(p)
        # Note: even WITHOUT any primality checks beyond q != 1 mod 3:
        # Wait: every q = 1 mod 3 is FORBIDDEN! What fraction of 3-free integers are 1 mod 3?
        # EXACTLY 1/2 asymptotically! Even better, check exact product minus {1, 2, 4, 16} AND exact 1 mod 3 sum!
        # EXACT IDENTITY for sum_{q in <2, p_1, ..., p_{k-1}>, q = 1 mod 3} 1/q:
        # Using the Dirichlet character chi_3(n) = (+1 if n=1 mod 3, -1 if n=2 mod 3):
        #   sum_{q = 1 mod 3} 1/q - sum_{q = 2 mod 3} 1/q = prod_{r in S} 1 / (1 - chi_3(r)/r) !
        # WHOA!! CHECK THAT EULER PRODUCT IDENTITY!!
        #   Let P_+ = prod_{r in S} 1 / (1 - 1/r) = sum_{all q in <S>} 1/q
        #   Let P_- = prod_{r in S} 1 / (1 - chi_3(r)/r) = sum_{q = 1 mod 3} 1/q - sum_{q = 2 mod 3} 1/q !!
        #   THEREFORE, since every q in <S> is 3-free (either 1 mod 3 or 2 mod 3):
        #     sum_{q in <S>, q = 2 mod 3} 1/q = (P_+ - P_-) / 2  EXACTLY!!
        # OH!! MY!! GOD!! THAT IS AN EXACT DIRICHLET L-FUNCTION / CHARACTER IDENTITY IN LEAN 4!!
        P_plus = Fraction(1)
        P_minus = Fraction(1)
        for r in used_primes:
            P_plus *= Fraction(r, r - 1)
            chi = 1 if r % 3 == 1 else -1
            P_minus *= Fraction(r, r - chi)
        sum_2mod3 = (P_plus - P_minus) / 2
        # Subtract q = 2 (which is 2 mod 3!!):
        sum_2mod3_ge3 = sum_2mod3 - Fraction(1, 2)
        verdict = "IMPOSSIBLE (< 3/2)!!" if sum_2mod3_ge3 < Fraction(3, 2) else ">= 3/2"
        print(f"  3-free k={k+1:2d} primes (up to {p:2d}): P_+={float(P_plus):.5f}, P_-={float(P_minus):.5f}, "
              f"EXACT sum_{{q>=3, q=2 mod 3}} 1/q = {float(sum_2mod3_ge3):.5f}  --> {verdict}")

    print("\n" + "=" * 76)
    print("3. CHECKING GENERAL 4-PRIME-FACTOR CASE {2, 3, r1, r2}!")
    print("=" * 76)
    # Wait: we know {2, 3, 5, 7} has sum 1.6324 > 1.5, what about {2, 3, 5, 11}, {2, 3, 7, 11}, {2, 3, 11, 13}?!
    for r1, r2 in [(5, 7), (5, 11), (5, 13), (5, 17), (5, 19), (7, 11), (7, 13), (11, 13)]:
        ps = [2, 3, r1, r2]
        tot = Fraction(1)
        for r in ps:
            tot *= Fraction(r, r - 1)
        # Also exact 1-mod-3 exclusion on the 3-free part!
        # Wait: every q = 3^0 * m (m in <2, r1, r2>) with m = 1 mod 3 is forbidden!
        # Sum of 3-free m = 1 mod 3 is (P_+^{(3-free)} + P_-^{(3-free)}) / 2 (which includes m=1!).
        # Plus q = 2 is excluded!
        P_p = Fraction(1)
        P_m = Fraction(1)
        for r in [2, r1, r2]:
            P_p *= Fraction(r, r - 1)
            chi = 1 if r % 3 == 1 else -1
            P_m *= Fraction(r, r - chi)
        forb_1mod3 = (P_p + P_m) / 2  # includes q=1
        after_mod3 = tot - forb_1mod3 - Fraction(1, 2)
        nums = smooth_up_to(ps, 100000)
        emp = sum(1.0 / q for q in nums if q >= 3 and is_prime(2 * q + 1))
        print(f"  {{2, 3, {r1:2d}, {r2:2d}}}: prod={float(tot):.4f}, after mod3 & q=2: {float(after_mod3):.4f}, "
              f"emp prime sum={emp:.5f} {'<-- < 1.5!!' if emp < 1.5 else ''}")

    print("\n" + "=" * 76)
    print("4. FOURIER / PARSEVAL L^2 & DIVISIBILITY SPECTRUM OF VERIFIED SYSTEM O (432 CONGS)")
    print("=" * 76)
    with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_verified.json") as f:
        data = json.load(f)
    congs = [(c["q"], c["r"]) for c in data["odd_congs"]]
    print(f"Loaded System O: {len(congs)} congruences")
    qs = [c[0] for c in congs]
    rs = [c[1] for c in congs]
    S_O = sum(1.0 / q for q in qs)
    # Maximal moduli under divisibility (antichain!)
    q_set = set(qs)
    maximals = [q for q in qs if not any(q2 != q and q2 % q == 0 for q2 in qs)]
    # Exact Parseval lower bound from maximal moduli: sum_{q max} phi(q)/q^2
    def phi(n):
        res = n
        d = 2
        x = n
        while d * d <= x:
            if x % d == 0:
                while x % d == 0:
                    x //= d
                res -= res // d
            d += 1
        if x > 1:
            res -= res // x
        return res
    max_fourier_lb = sum(phi(q) / (q * q) for q in maximals)
    # Exact E[f^2] = sum_{i,j} [gcd(q_i,q_j) | (r_i - r_j)] / lcm(q_i, q_j)
    ef2 = 0.0
    n = len(congs)
    for i in range(n):
        qi, ri = congs[i]
        ef2 += 1.0 / qi
        for j in range(i + 1, n):
            qj, rj = congs[j]
            g = math.gcd(qi, qj)
            if (ri - rj) % g == 0:
                ef2 += 2.0 / (qi // g * qj)
    eg = S_O - 1.0
    eg2 = ef2 - 2.0 * S_O + 1.0
    var_f = ef2 - S_O * S_O
    print(f"  S_O = E[f] = {S_O:.6f}, E[g] = {eg:.6f}")
    print(f"  EXACT E[f^2] = {ef2:.6f}, E[g^2] = {eg2:.6f} (>= E[g]={eg:.6f}: gap E[g(g-1)] = {eg2 - eg:.6f})")
    print(f"  EXACT Parseval non-DC energy sum_{{xi!=0}} |f_hat(xi)|^2 = Var(f) = {var_f:.6f}")
    print(f"  Maximal-modulus antichain size: {len(maximals)} / {len(qs)} moduli, antichain L^2 LB = {max_fourier_lb:.6e}")
    # Check Fourier coefficients at small divisors d
    print("  Top low-frequency Fourier modes |f_hat(L/d)|:")
    for d in [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 18, 20, 24, 30]:
        val = sum(cmath.exp(-2j * math.pi * r / d) / q for q, r in congs if q % d == 0)
        print(f"    d={d:2d}: |f_hat(L/d)| = {abs(val):.5f}  (phase = {cmath.phase(val):.3f} rad, #multiples={sum(1 for q in qs if q%d==0)})")

if __name__ == "__main__":
    main()
