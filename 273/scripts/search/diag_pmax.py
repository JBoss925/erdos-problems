"""Exact diagnostic: inspect Pool E and Pool O of @theory-273's P^+(q) split!
1. Check how many moduli and how much S_eff Pool E has at each prime (7, 13, 19, 29, 37, 43, 53).
2. Check if locking mod 6 (B=2 -> B=12) in Round 0 of Pool E works in 1 shot!
3. ALSO check @theory-273's Winning Split #2 AND check what happens when Pool E gets {6, 8} + P^+(q) in {7, 13, 19, 29, ...}
   vs Pool O gets {3, 5, 9, 11, 15, ...} + P^+(q) in {5, 11, 17, 23, 31, ...}!
"""
import math
from hierarchical_bls import is_prime, get_divisors
from true_rg_solver import max_prime_factor, make_pool_E_pred

def check_pool_E_by_prime(give_8=True):
    pred_E = make_pool_E_pred(give_8_to_E=give_8)
    # Build up M = 2^5 * 3^3 * 5^2 * 7 * 11 * 13 * 19 * 29 * 37
    # Group by P^+(q) and compute S_eff on B=2 (1 mod 2), B=4, B=12!
    pp = {2: 5, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1, 19: 1, 29: 1}
    divs = get_divisors(pp)
    by_mp = {}
    for q in divs:
        if pred_E(q):
            mp = max_prime_factor(q)
            by_mp.setdefault(mp, []).append(q)
    print(f"\n=== Pool E (give_8={give_8}) breakdown by P^+(q) inside {pp} ===")
    for mp in sorted(by_mp.keys()):
        qs = by_mp[mp]
        s2 = sum(1.0 / (q // math.gcd(2, q)) for q in qs)
        s4 = sum(1.0 / (q // math.gcd(4, q)) for q in qs)
        s12 = sum(1.0 / (q // math.gcd(12, q)) for q in qs)
        s36 = sum(1.0 / (q // math.gcd(36, q)) for q in qs)
        print(f"  P^+={mp:2d}: count={len(qs):4d} | S(B=2)={s2:.4f} | S(B=4)={s4:.4f} | S(B=12)={s12:.4f} | S(B=36)={s36:.4f}")
    tot2 = sum(1.0 / (q // math.gcd(2, q)) for qs in by_mp.values() for q in qs)
    tot12 = sum(1.0 / (q // math.gcd(12, q)) for qs in by_mp.values() for q in qs)
    print(f"  TOTAL: S(B=2)={tot2:.4f} | S(B=12)={tot12:.4f}")

def check_pool_O_by_prime(give_8_to_E=True):
    # Pool O: odd 3-smooth + ({8} if not give_8_to_E) + P^+(q) in {5, 11, 17, 23, 31, ...}
    O_primes = {5, 11, 17, 23, 31, 41, 47, 59}
    def pred_O(q):
        if q <= 2 or not is_prime(2*q+1): return False
        mp = max_prime_factor(q)
        if mp <= 3:
            if q == 8: return not give_8_to_E
            return (q % 2 == 1)
        return mp in O_primes

    pp = {2: 5, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 23: 1}
    divs = get_divisors(pp)
    by_mp = {}
    for q in divs:
        if pred_O(q):
            mp = max_prime_factor(q)
            by_mp.setdefault(mp, []).append(q)
    print(f"\n=== Pool O (give_8_to_E={give_8_to_E}) breakdown by P^+(q) inside {pp} ===")
    for mp in sorted(by_mp.keys()):
        qs = by_mp[mp]
        s1 = sum(1.0 / q for q in qs)
        s2 = sum(1.0 / (q // math.gcd(2, q)) for q in qs)
        s6 = sum(1.0 / (q // math.gcd(6, q)) for q in qs)
        s18 = sum(1.0 / (q // math.gcd(18, q)) for q in qs)
        print(f"  P^+={mp:2d}: count={len(qs):4d} | S(B=1)={s1:.4f} | S(B=2)={s2:.4f} | S(B=6)={s6:.4f} | S(B=18)={s18:.4f}")
    tot1 = sum(1.0 / q for qs in by_mp.values() for q in qs)
    tot6 = sum(1.0 / (q // math.gcd(6, q)) for qs in by_mp.values() for q in qs)
    print(f"  TOTAL: S(B=1)={tot1:.4f} | S(B=6)={tot6:.4f}")

check_pool_E_by_prime(True)
check_pool_E_by_prime(False)
check_pool_O_by_prime(True)
check_pool_O_by_prime(False)
