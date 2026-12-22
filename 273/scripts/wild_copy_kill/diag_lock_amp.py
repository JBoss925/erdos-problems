"""Check the EXACT amplified S_eff of unused moduli after locking a factor K | M0
at M0 = 982,800 (Pool E) and M0 = 831,600 (Pool O)!
AND check how many d=1 instant-killers appear!"""
import math
from diag_copy_kill import is_prime, get_divisors, max_prime_factor


def check_lock_amplification(name: str, B0: int, pp0: dict[int, int], pool_pred, extra_pp: dict[int, int], locks: list[int]):
    M0 = 1
    for p, e in pp0.items():
        M0 *= p ** e
    # Moduli used at M0: all q | B0 * M0 in pool_pred
    pp_used = dict(pp0)
    tmp = B0
    for p in [2, 3, 5, 7, 11, 13]:
        while tmp % p == 0:
            pp_used[p] = pp_used.get(p, 0) + 1
            tmp //= p
    used_q = {q for q in get_divisors(pp_used) if q > 2 and pool_pred(q)}
    if B0 == 2:
        used_q.add(2)

    # Full candidate universe: divisors of B0 * M0 * extra_pp (Wait: up to P <= 61)
    pp_big = dict(pp_used)
    for p, e in extra_pp.items():
        pp_big[p] = pp_big.get(p, 0) + e
    # Instead of enumerating huge divisor set, generate unused q <= 10^9 by primes!
    # Wait: let's enumerate divisors of a clean moderate universe!
    all_divs = get_divisors(pp_big)
    unused_pool = [q for q in all_divs if q > 2 and q not in used_q and pool_pred(q)]
    print(f"\n=== {name}: B0={B0}, M0={M0:,}, used_at_M0={len(used_q)}, unused_in_universe={len(unused_pool)} ===")
    print(f"{'Lock K':>8} {'M0/K':>9} {'B_new':>7} {'q_eff=1':>7} {'S_rem_eff':>10} {'S_rem_no1':>10} {'max_13471_fill':>14}")
    for K in locks:
        if M0 % K != 0:
            continue
        B_new = B0 * K
        n1 = 0
        s_all = 0.0
        s_no1 = 0.0
        for q in unused_pool:
            qe = q // math.gcd(B_new, q)
            if qe == 1:
                n1 += 1
            else:
                s_no1 += 1.0 / qe
            s_all += 1.0 / qe
        fill = 13471 / (M0 / K)
        print(f"{K:8d} {M0//K:9,d} {B_new:7d} {n1:7d} {s_all:10.4f} {s_no1:10.4f} {fill:13.2%}")


def main():
    E_primes = {7, 13, 19, 29, 37, 43, 53, 61}
    def pred_E_split1(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        mp = max_prime_factor(q)
        if mp <= 3:
            return (q % 2 == 0)
        return mp in E_primes

    E_even_primes = {2, 3, 7, 13, 19, 29, 37, 43, 47, 59}
    def pred_E_even(q: int) -> bool:
        if q <= 2 or (q % 2 != 0) or not is_prime(2 * q + 1):
            return False
        return max_prime_factor(q) in E_even_primes

    def pred_O_cons(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        if q % 2 == 1:
            return True
        return max_prime_factor(q) not in E_even_primes

    # Extra universe: +2^2, +3^1, +5^1, +7^1, +11, +17, +19, +29, +37 (kept modest so D ~ 60k)
    extra_E = {2: 1, 3: 1, 7: 1, 19: 1, 29: 1, 37: 1, 43: 1}
    locks_E = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 24, 25, 26, 27, 28, 30, 35, 36, 39, 42, 45, 48, 52, 54, 56, 60, 63, 65, 70, 72, 78, 84, 90, 91, 104, 105, 108, 112, 117, 120, 126, 144]

    check_lock_amplification(
        "Pool E Split1 (extra: 2,3,7,19,29,37,43)",
        B0=2, pp0={2: 4, 3: 3, 5: 2, 7: 1, 13: 1},
        pool_pred=pred_E_split1, extra_pp=extra_E, locks=locks_E
    )

    check_lock_amplification(
        "Pool E Even-Only (extra: 2,3,7,19,29,37,43)",
        B0=2, pp0={2: 4, 3: 3, 5: 2, 7: 1, 13: 1},
        pool_pred=pred_E_even, extra_pp=extra_E, locks=locks_E
    )

    extra_O = {2: 1, 3: 1, 7: 1, 13: 1, 17: 1, 23: 1, 31: 1}
    locks_O = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 27, 28, 30, 33, 35, 36, 40, 42, 44, 45, 48, 55, 60, 63, 66, 70, 72, 77, 84, 90, 99, 105, 110, 120]
    check_lock_amplification(
        "Pool O Cons-Opt (extra: 2,3,7,13,17,23,31)",
        B0=1, pp0={2: 4, 3: 3, 5: 2, 7: 1, 11: 1},
        pool_pred=pred_O_cons, extra_pp=extra_O, locks=locks_O
    )


if __name__ == "__main__":
    main()
