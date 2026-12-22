"""
Lens 3: Probabilistic Method, Asymmetric Lovasz Local Lemma, Gibbs/Tilted
Residue Distributions, and Moser-Tardos Entropy-Compression Resampling Solver!

Tests:
  1) Exact Uniform vs Gibbs-Tilted survival probabilities on real System O & Pool E bases.
  2) Asymmetric LLL criterion check vs actual covering threshold.
  3) Prototype Moser-Tardos Local Resampling Solver (resampling ONLY congruences
     intersecting uncovered residue clusters, PLUS coupled O<->E swap moves!).
"""

import math
import random
import time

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

def divisors(n: int):
    divs = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            divs.append(d)
            if d * d != n:
                divs.append(n // d)
        d += 1
    return sorted(divs)

def test_tilted_vs_uniform():
    print("=" * 76)
    print("1. UNIFORM vs GIBBS-TILTED RESIDUE DISTRIBUTIONS (BBMST / LLL ANALYSIS)")
    print("=" * 76)
    # Base M = 2^3 * 3^2 * 5 * 7 = 2520, and M = 2^4 * 3^3 * 5^2 * 7 = 75600
    M = 2520
    Q = [q for q in divisors(M) if q >= 3 and is_prime(2 * q + 1)]
    print(f"Base M = {M}, |Q| = {len(Q)}, sum 1/q = {sum(1/q for q in Q):.5f}")

    # Uniform random independent residue placement:
    # Expected uncovered fraction = prod_{q in Q} (1 - 1/q)
    p_unc_unif = 1.0
    for q in Q:
        p_unc_unif *= (1.0 - 1.0 / q)
    print(f"  Uniform independent random residues: E[unc frac] = {p_unc_unif:.5f} (E[unc] = {p_unc_unif*M:.1f}/{M})")

    # Now Gibbs-Tilted Distribution:
    # Fix q=3 on 0 mod 3. Condition EVERY 3|q modulus to place its residue uniformly on {1, 2} mod 3
    # (zero probability on 0 mod 3!!).
    # Fix q=6 on 1 mod 6? No, even without fixing 6:
    # On {1, 2} mod 3:
    #   - 3 ∤ q hits with prob 1/q
    #   - 3 | q (q != 3) hits with prob (3/2) * (1/q) = 1.5 / q !! (EXACT Gibbs tilt!)
    p_unc_tilt3 = (2.0 / 3.0)
    for q in Q:
        if q == 3:
            continue
        if q % 3 == 0:
            p_unc_tilt3 *= (1.0 - 1.5 / q)
        else:
            p_unc_tilt3 *= (1.0 - 1.0 / q)
    print(f"  Mod-3 Gibbs-Tilted random residues:  E[unc frac] = {p_unc_tilt3:.5f} (E[unc] = {p_unc_tilt3*M:.1f}/{M}) -> {p_unc_unif/p_unc_tilt3:.2f}x reduction!")

    # Hierarchical Gibbs Tilt (mod 3 -> mod 6 -> mod 15):
    # Place q=3 on 0 mod 3, q=6 on 1 mod 6 (kills 1/6 of Z inside {1,2} mod 3 -> leaves 3/6 = 1/2 of Z: {2,4,5} mod 6!),
    # q=9 on 2 mod 9 (kills 1/9 inside {2,5,8} mod 9), etc.
    # For any surviving set U_0 mod M_0, tilting every q to ONLY choose residues maximizing hit on U_0:
    # Compute exact Monte Carlo on M = 2520 comparing Uniform vs Mod-3 Tilted vs Mod-6 Tilted vs Exact Gibbs!
    rng = random.Random(42)
    def mc_unc(mode, trials=40):
        tot = 0
        for _ in range(trials):
            cov = bytearray(M)
            for q in Q:
                if mode == "uniform":
                    r = rng.randrange(q)
                elif mode == "tilt3":
                    if q == 3:
                        r = 0
                    elif q % 3 == 0:
                        cands = [a for a in range(q) if a % 3 != 0]
                        r = rng.choice(cands)
                    else:
                        r = rng.randrange(q)
                elif mode == "tilt6":
                    if q == 3:
                        r = 0
                    elif q == 6:
                        r = 1
                    elif q % 6 == 0:
                        cands = [a for a in range(q) if a % 6 in (2, 4, 5)]
                        r = rng.choice(cands)
                    elif q % 3 == 0:
                        cands = [a for a in range(q) if a % 3 != 0]
                        r = rng.choice(cands)
                    else:
                        r = rng.randrange(q)
                for x in range(r, M, q):
                    cov[x] = 1
            tot += M - sum(cov)
        return tot / trials

    for mode in ("uniform", "tilt3", "tilt6"):
        u = mc_unc(mode)
        print(f"  Monte Carlo ({mode:7s}): mean uncovered = {u:.1f}/{M} ({100*u/M:.2f}%)")

def moser_tardos_solver(M, Q, max_steps=15000, seed=7, temperature=0.0):
    """
    Prototype Moser-Tardos Entropy-Compression Resampling Solver!
    Idea:
      - Bad event B_x = "residue x mod M is uncovered".
      - Standard Moser-Tardos: pick an uncovered x, resample ALL variables in its scope
        (here, a random subset of congruences, or the congruence whose resampling
        reduces uncovered count / hits x!).
      - Focused MT (WalkSAT-style Moser-Tardos):
        1. Pick a random uncovered x in U.
        2. Choose a modulus q in Q (weighted by 1/q or inverse-conflict!) and FORCE r_q := x mod q
           (guaranteed to fix B_x immediately!), OR pick the (q, x mod q) move with minimal damage
           (breaking ties randomly — exact probabilistic WalkSAT / MT resampling!).
    """
    rng = random.Random(seed)
    n = len(Q)
    # Initialize residues randomly (with mod-3 tilt if 3 in Q)
    r = [0] * n
    cov = [0] * M
    for i, q in enumerate(Q):
        if q == 3:
            r[i] = 0
        elif q % 3 == 0 and 3 in Q:
            r[i] = rng.choice([a for a in range(q) if a % 3 != 0])
        else:
            r[i] = rng.randrange(q)
        for x in range(r[i], M, q):
            cov[x] += 1

    unc_list = [x for x in range(M) if cov[x] == 0]
    unc_pos = {x: idx for idx, x in enumerate(unc_list)}
    best_unc = len(unc_list)

    def set_res(i, new_r):
        nonlocal unc_list
        q = Q[i]
        old_r = r[i]
        if old_r == new_r:
            return
        # Remove old_r
        for x in range(old_r, M, q):
            cov[x] -= 1
            if cov[x] == 0:
                unc_pos[x] = len(unc_list)
                unc_list.append(x)
        # Add new_r
        for x in range(new_r, M, q):
            if cov[x] == 0:
                # remove x from unc_list in O(1)
                idx = unc_pos.pop(x)
                last = unc_list.pop()
                if idx < len(unc_list):
                    unc_list[idx] = last
                    unc_pos[last] = idx
            cov[x] += 1
        r[i] = new_r

    # Precompute break-count fast helper: how many uniquely-covered points does old_r lose
    # vs how many uncovered points does new_r gain?
    t0 = time.time()
    for step in range(1, max_steps + 1):
        if not unc_list:
            return 0, step, time.time() - t0
        # Pick random uncovered point x (Moser-Tardos bad event!)
        x = rng.choice(unc_list)
        # Sample k candidate moduli to resample onto x mod q (WalkSAT / Focused MT!)
        best_delta = 10**9
        best_i = -1
        # Evaluate all moduli (n is small ~50-100) or random sample of 20
        sample = range(n) if n <= 25 else rng.sample(range(n), 25)
        for i in sample:
            q = Q[i]
            old_r = r[i]
            new_r = x % q
            if new_r == old_r:
                continue
            # Count lost (cov == 1 on old_r) and gained (cov == 0 on new_r)
            # Only fast when M/q is small, so cap or compute directly:
            lost = 0
            for y in range(old_r, M, q):
                if cov[y] == 1:
                    lost += 1
            gained = 0
            for y in range(new_r, M, q):
                if cov[y] == 0:
                    gained += 1
            delta = lost - gained
            if delta < best_delta or (delta == best_delta and rng.random() < 0.3):
                best_delta = delta
                best_i = i
        if best_i >= 0:
            # With small noise probability p_noise, pick random modulus in sample (pure MT exploration!)
            if temperature > 0 and rng.random() < temperature:
                best_i = rng.choice(list(sample))
            set_res(best_i, x % Q[best_i])
            if len(unc_list) < best_unc:
                best_unc = len(unc_list)
    return best_unc, max_steps, time.time() - t0

def main():
    test_tilted_vs_uniform()
    print("\n" + "=" * 76)
    print("2. PROTOTYPING FOCUSED MOSER-TARDOS (WALKSAT) RESAMPLING SOLVER")
    print("=" * 76)
    # Test 1: Classic Selfridge p>=3 (M = 360, Q = {2,4,6,10,12,18,30,36,40,60,72,180})
    Q_self = [m for m in divisors(360) if m >= 2 and is_prime(m + 1)]
    u, steps, dt = moser_tardos_solver(360, Q_self, max_steps=5000, seed=1, temperature=0.10)
    print(f"  Selfridge M=360 (|Q|={len(Q_self)}, sum={sum(1/q for q in Q_self):.3f}): "
          f"best_unc = {u}/360 in {steps} MT steps ({dt:.3f}s)!")

    # Test 2: System O on M = 2520 (impossible to close since sum=1.404, check floor!)
    Q_2520 = [q for q in divisors(2520) if q >= 3 and is_prime(2 * q + 1)]
    u, steps, dt = moser_tardos_solver(2520, Q_2520, max_steps=1500, seed=2, temperature=0.05)
    print(f"  System O M=2520 (|Q|={len(Q_2520)}, sum={sum(1/q for q in Q_2520):.3f}): "
          f"best_unc = {u}/2520 ({100*u/2520:.2f}%) in {steps} MT steps ({dt:.3f}s)")

    # Test 3: System O on M = 27720 (sum = 1.587)
    Q_27720 = [q for q in divisors(27720) if q >= 3 and is_prime(2 * q + 1)]
    u, steps, dt = moser_tardos_solver(27720, Q_27720, max_steps=600, seed=3, temperature=0.05)
    print(f"  System O M=27720 (|Q|={len(Q_27720)}, sum={sum(1/q for q in Q_27720):.3f}): "
          f"best_unc = {u}/27720 ({100*u/27720:.2f}%) in {steps} MT steps ({dt:.3f}s)")

    # Test 4: Asymmetric LLL Dependency Graph Density Check!
    print("\n" + "=" * 76)
    print("3. ASYMMETRIC LLL PREDICTION (WHY STANDARD LLL FAILS & ENTROPY COMPRESSION MATTERS)")
    print("=" * 76)
    # In standard LLL on Z/MZ, two bad events B_x and B_y depend on the SAME modulus q iff x == y mod q.
    # For ANY x, y in Z/MZ, the probability that x and y share a modulus q is 1 whenever gcd(x-y, M) has
    # ANY divisor q in Q! Since M is smooth, almost ALL pairs (x, y) share a small modulus (e.g. q=3, 5, 6),
    # so the LLL dependency graph has degree ~ M * (1 - prod(1 - 1/q)) ~ 0.9*M!
    # Therefore standard LLL gives e * p * (d + 1) >> 1 (cannot certify existence),
    # WHEREAS BBMST distortion / Moser-Tardos resampling with Gibbs conditioning along the
    # prime-power filtration M_0 | M_1 | ... | M_k decouples large primes from small primes!
    for M_test in [360, 2520, 27720]:
        Qt = [q for q in divisors(M_test) if q >= 3 and is_prime(2 * q + 1)]
        p_ev = 1.0
        for q in Qt:
            p_ev *= (1.0 - 1.0 / q)
        # Dependency degree of B_0 = #{x != 0 mod M : exists q in Qt, q | x}
        dep = sum(1 for x in range(1, M_test) if any(x % q == 0 for q in Qt))
        lll_val = math.e * p_ev * (dep + 1)
        print(f"  M={M_test:5d}: P(B_x)={p_ev:.5f}, LLL dep deg d={dep:5d}/{M_test-1}, e*p*(d+1) = {lll_val:.2f} (>> 1 => LLL blind to divisibility correlation!)")

if __name__ == "__main__":
    main()
