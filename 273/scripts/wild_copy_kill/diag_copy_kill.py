"""Diagnostic: Measure exact Copy-Killing capacity and critical density delta_crit(M, r)
for both Pool E and Pool O across fresh primes and prime powers!"""
import math
import time
from collections import Counter
import numpy as np


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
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


def get_divisors(pp: dict[int, int]) -> list[int]:
    divs = [1]
    for p, e in pp.items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return divs


def max_prime_factor(n: int) -> int:
    mp = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            mp = d
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        mp = n
    return mp


def analyze_fresh_prime_copy_kill_budget(name: str, B: int, pp_L: dict[int, int], pool_pred, primes_to_test: list[int]):
    """
    Suppose x = A + B*y, y in U subset Z/LZ (L = prod pp_L).
    For each fresh prime r not dividing B*L (or existing prime r | B, r not dividing L):
    compute ALL q = g * r^(v_r(B)+1) * d (g | B_coprime_r, d | L) in pool!
    Report:
      - count of d=1 (instant copy killers!)
      - total count N_r
      - total W_r = sum(1/d)
      - W_r / (r - 1)  (reciprocal sum PER COPY to kill r-1 copies!)
      - N_r / (r - 1)  (modulus count PER COPY!)
      - theoretical max |U| killable per copy ~ (N_r/(r-1)) * exp(W_r/(r-1)) (rough uniform estimate)
    """
    L = 1
    for p, e in pp_L.items():
        L *= p ** e
    # Factor B
    pp_B = {}
    tmp = B
    d = 2
    while d * d <= tmp:
        while tmp % d == 0:
            pp_B[d] = pp_B.get(d, 0) + 1
            tmp //= d
        d += 1 if d == 2 else 2
    if tmp > 1:
        pp_B[tmp] = 1

    divs_L = sorted(get_divisors(pp_L))
    print(f"\n=== {name}: B={B} (pp_B={pp_B}), L={L:,} (D(L)={len(divs_L)}) ===")
    print(f"{'r':>4} {'type':>5} {'d=1':>4} {'N_r':>6} {'W_r':>8} {'W/(r-1)':>8} {'N/(r-1)':>8} {'top_d_counts'}")
    for r in primes_to_test:
        if r in pp_L:
            continue
        v_r = pp_B.get(r, 0)
        pp_B_no_r = {p: e for p, e in pp_B.items() if p != r}
        divs_B_no_r = get_divisors(pp_B_no_r)
        r_pow = r ** (v_r + 1)

        d_list = []
        for d_val in divs_L:
            for g in divs_B_no_r:
                q = g * r_pow * d_val
                if pool_pred(q):
                    d_list.append(d_val)
        n_d1 = sum(1 for d_val in d_list if d_val == 1)
        N_r = len(d_list)
        W_r = sum(1.0 / d_val for d_val in d_list)
        rem_copies = max(1, r - 1 - n_d1)
        W_rem = sum(1.0 / d_val for d_val in d_list if d_val > 1)
        N_rem = N_r - n_d1
        c_small = Counter(d_val for d_val in d_list if d_val <= 20)
        top_str = ", ".join(f"{k}:{v}" for k, v in sorted(c_small.items())[:6])
        typ = "FRESH" if v_r == 0 else f"r^{v_r+1}"
        print(f"{r:4d} {typ:>5} {n_d1:4d} {N_r:6d} {W_r:8.4f} {W_rem/rem_copies:8.4f} {N_rem/rem_copies:8.2f}  {top_str}")


def main():
    # Pool E: Winning Split #1 (give_8=True)
    E_primes = {7, 13, 19, 29, 37, 43, 53, 61, 71, 79, 89, 101, 107, 113}
    def pred_E_split1(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        mp = max_prime_factor(q)
        if mp <= 3:
            return (q % 2 == 0)
        return mp in E_primes

    # Pool E: Conservation-Optimal Even-Only (all even q with P+(q) in E_even_primes)
    E_even_primes = {2, 3, 7, 13, 19, 29, 37, 43, 47, 59, 67, 73, 83, 97, 101}
    def pred_E_even(q: int) -> bool:
        if q <= 2 or (q % 2 != 0) or not is_prime(2 * q + 1):
            return False
        return max_prime_factor(q) in E_even_primes

    # Pool O: Conservation-Optimal (all odd + even with P+(q) not in E_even_primes)
    def pred_O_cons(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        if q % 2 == 1:
            return True
        return max_prime_factor(q) not in E_even_primes

    # Pool O_no7: Q \ {2, 3} (avoiding p=5 AND p=7!)
    def pred_O_no7(q: int) -> bool:
        return q >= 5 and is_prime(2 * q + 1)

    primes_test = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

    # 1. Pool E Split 1 at M = 982,800 (B=2, L=2^3 * 3^3 * 5^2 * 7 * 13 = 982,800 -> wait 8*27*25*7*13 = 491,400; 2^4*3^3*5^2*7*13 = 982,800)
    analyze_fresh_prime_copy_kill_budget(
        "Pool E Split1 (B=2, L=982800)",
        B=2, pp_L={2: 4, 3: 3, 5: 2, 7: 1, 13: 1},
        pool_pred=pred_E_split1, primes_to_test=primes_test
    )

    # What if B has grown by 1-2 steps? e.g. B = 2*19, or B = 2*19*29, or B = 2*19*29*37!
    analyze_fresh_prime_copy_kill_budget(
        "Pool E Split1 (B=2*19, L=982800)",
        B=2*19, pp_L={2: 4, 3: 3, 5: 2, 7: 1, 13: 1},
        pool_pred=pred_E_split1, primes_to_test=primes_test
    )
    analyze_fresh_prime_copy_kill_budget(
        "Pool E Split1 (B=2*19*29, L=982800)",
        B=2*19*29, pp_L={2: 4, 3: 3, 5: 2, 7: 1, 13: 1},
        pool_pred=pred_E_split1, primes_to_test=primes_test
    )
    analyze_fresh_prime_copy_kill_budget(
        "Pool E Split1 (B=2*19*29*37, L=982800)",
        B=2*19*29*37, pp_L={2: 4, 3: 3, 5: 2, 7: 1, 13: 1},
        pool_pred=pred_E_split1, primes_to_test=primes_test
    )

    # 2. Pool E Even-Only
    analyze_fresh_prime_copy_kill_budget(
        "Pool E Even-Only (B=2, L=982800)",
        B=2, pp_L={2: 4, 3: 3, 5: 2, 7: 1, 13: 1},
        pool_pred=pred_E_even, primes_to_test=primes_test
    )

    # 3. Pool O Conservation-Optimal
    analyze_fresh_prime_copy_kill_budget(
        "Pool O Cons-Opt (B=1, L=2^4*3^3*5^2*7*11=831600)",
        B=1, pp_L={2: 4, 3: 3, 5: 2, 7: 1, 11: 1},
        pool_pred=pred_O_cons, primes_to_test=primes_test
    )

    # 4. Pool O avoiding p=5, 7 (q >= 5)
    analyze_fresh_prime_copy_kill_budget(
        "Pool O no-p5-p7 (B=1, L=2^4*3^3*5^2*7*11=831600)",
        B=1, pp_L={2: 4, 3: 3, 5: 2, 7: 1, 11: 1},
        pool_pred=pred_O_no7, primes_to_test=primes_test
    )


if __name__ == "__main__":
    main()
