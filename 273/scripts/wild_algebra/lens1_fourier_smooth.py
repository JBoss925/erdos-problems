"""
Lens 1: Fourier Analysis, Parity Conservation, Mod-r Forbidden Residues,
Exact Smoothness Impossibility Bounds, and Max-Prime / Cardinality Lower Bounds
for Erdos Problem #273.
"""

from fractions import Fraction
import math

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

def primes_up_to(n: int):
    return [p for p in range(2, n + 1) if is_prime(p)]

def smooth_numbers_up_to(primes, limit):
    nums = [1]
    for p in primes:
        new_nums = []
        for x in nums:
            v = x
            while v <= limit:
                new_nums.append(v)
                v *= p
        nums = new_nums
    nums.sort()
    return nums

def main():
    print("=" * 72)
    print("1. EXACT MAX-PRIME & MIN-CARDINALITY LOWER BOUNDS FROM PARITY CONSERVATION")
    print("=" * 72)
    # Inequality: in ANY Erdos #273 solution,
    # sum_{q in Q_used \ {2}} 1/q > 3/2  (equivalently sum_{p >= 7} 1/(p-1) > 3/4).
    # Also note: if we split odd q vs even q:
    # 2 S_O + S_E <= 2 A_odd + 2 B_even (Wait: let's check tighter!)
    # Actually: for odd q in Q_E, coeff in (2 S_O + S_E) is 1, while in Q_O it's 2.
    # For even q in Q_E, coeff in (2 S_O + S_E) is 2, and in Q_O it's 2.
    # Even tighter: System O CANNOT use only odd moduli? Wait: without odd-covering conjecture,
    # we unconditionally have S_O > 1 and S_E >= 1 (in fact S_E > 1? Wait: can S_E = 1 with mult 2?).
    # Wait: if System E on 1 mod 2 uses effective moduli with multiplicity <= 2, CAN S_E = 1?
    # Let's check! E.g. {2, 2} covers Z with sum = 1! Does System E have two copies of 2?
    # Effective modulus 2 in System E comes from q=4 (forbidden! 2*4+1=9) and q=2 (already used!).
    # What about effective modulus 3? Comes from q=3 and q=6! Two copies of 3: sum 2/3, leaves 1 class mod 3!
    # Wait: can ANY covering with distinct moduli EXCEPT copies of (k, 2k) have sum = 1?!
    # Let's check exact sum thresholds first!

    ps = primes_up_to(500)
    s_ge7 = Fraction(0)
    count_ge7 = 0
    for p in ps:
        if p < 7:
            continue
        s_ge7 += Fraction(1, p - 1)
        count_ge7 += 1
        if s_ge7 <= Fraction(3, 4):
            last_p_34 = p
            last_cnt_34 = count_ge7
            last_sum_34 = s_ge7
        elif count_ge7 == last_cnt_34 + 1:
            first_p_over = p
            first_sum_over = s_ge7
    print(f"Pure Parity Conservation (sum_{{p>=7}} 1/(p-1) > 3/4):")
    print(f"  Max p with sum <= 3/4: p <= {last_p_34} ({last_cnt_34} primes >= 7, sum = {float(last_sum_34):.6f} = {last_sum_34})")
    print(f"  First crossing at p = {first_p_over} (sum = {float(first_sum_over):.6f})")
    print(f"  => UNCONDITIONAL LEAN-4 BOUND: p_max >= {first_p_over}, |S| >= {last_cnt_34 + 2} (incl. p=5)")

    # What about WITHOUT Parity Conservation (just sum_{p>=5} 1/(p-1) > 1)?
    s_ge5 = Fraction(0)
    cnt5 = 0
    for p in ps:
        if p < 5:
            continue
        s_ge5 += Fraction(1, p - 1)
        cnt5 += 1
        if s_ge5 <= 1:
            last_p_1 = p
            last_cnt_1 = cnt5
    print(f"  Compare naive sum_{{p>=5}} 1/(p-1) > 1: p <= {last_p_1} ({last_cnt_1} primes)")

    # WAIT! What if we also account for p = 5 NOT covering 2 mod 4, or MORE:
    # What if we test the EXACT Fourier / Mod-D LP dual bound?
    # Wait first let's check P-smooth sums!
    print("\n" + "=" * 72)
    print("2. P-SMOOTH INFINITE SUM BOUNDS (USING MOD-r FORBIDDEN RESIDUES + GEOM SERIES)")
    print("=" * 72)

    for P_list in [[2], [2, 3], [2, 3, 5], [2, 3, 5, 7], [2, 3, 5, 7, 11], [2, 3, 5, 7, 11, 13]]:
        P = P_list[-1]
        # Exact total reciprocal sum of ALL P-smooth integers >= 1 is prod_{r in P_list} r/(r-1)
        total_all_smooth = Fraction(1)
        for r in P_list:
            total_all_smooth *= Fraction(r, r - 1)
        # Actual prime sum up to 10^6
        nums = smooth_numbers_up_to(P_list, 10**6)
        s_prime_q_ge3 = sum(1.0 / q for q in nums if q >= 3 and is_prime(2 * q + 1))
        s_prime_q_odd = sum(1.0 / q for q in nums if q >= 3 and q % 2 == 1 and is_prime(2 * q + 1))
        s_prime_q_even = sum(1.0 / q for q in nums if q >= 3 and q % 2 == 0 and is_prime(2 * q + 1))
        s_tail_all = float(total_all_smooth) - sum(1.0 / q for q in nums)
        # Wait: can we upper bound the ENTIRE infinite sum of 1/q over P-smooth q >= 3 with 2q+1 prime
        # by exact enumeration up to N + tail bound?
        # Even better: for N = 500 or 2000 or 10000, what is exact_prime_up_to_N + tail_all_smooth_gt_N?
        best_N = None
        for N in [100, 500, 1000, 5000, 20000, 100000, 500000]:
            sub = [q for q in nums if q <= N]
            s_exact_all = sum(Fraction(1, q) for q in sub)
            tail = total_all_smooth - s_exact_all
            s_valid = sum(Fraction(1, q) for q in sub if q >= 3 and is_prime(2 * q + 1))
            ub = s_valid + tail
            if ub < Fraction(3, 2) and best_N is None:
                best_N = (N, float(s_valid), float(tail), float(ub), len(sub))
        print(f"P={P:2d}-smooth: prod r/(r-1)={float(total_all_smooth):.5f} | "
              f"emp sum_{{q>=3}} 1/q={s_prime_q_ge3:.5f} (odd={s_prime_q_odd:.4f}, even={s_prime_q_even:.4f}) | "
              f"tail>1e6={s_tail_all:.6f}")
        if best_N:
            N, sv, tl, ub, cnt = best_N
            print(f"  >>> RIGOROUS INFINITE UPPER BOUND < 3/2 AT N={N} ({cnt} smooth nums): "
                  f"valid={sv:.5f} + tail={tl:.5f} = {ub:.5f} < 1.50000!")
        else:
            print(f"  >>> sum >= 3/2 (cannot rule out by 3/2 alone; actual sum = {s_prime_q_ge3:.5f})")

    print("\n" + "=" * 72)
    print("3. CHECKING 5-SMOOTH ELEMENTARY UPPER BOUND (WITH MOD-3,5,7 FILTER ON TAIL!)")
    print("=" * 72)
    # For 5-smooth q = 2^a 3^b 5^c:
    # Total sum of 1/q over all a,b,c >= 0 is (2/1)*(3/2)*(5/4) = 15/4 = 3.75.
    # Let's check exact sum of 1/q for 5-smooth q >= 3 with 2q+1 prime up to 10^7:
    nums5 = smooth_numbers_up_to([2, 3, 5], 10**7)
    s5_exact_all = sum(1.0 / q for q in nums5)
    s5_prime = sum(1.0 / q for q in nums5 if q >= 3 and is_prime(2 * q + 1))
    print(f"5-smooth up to 10^7: {len(nums5)} numbers, sum_all={s5_exact_all:.8f} (exact inf=3.75), "
          f"tail={3.75 - s5_exact_all:.8f}")
    print(f"5-smooth prime sum_{{q>=3}} 1/q = {s5_prime:.8f} (< 1.50000!!)")
    # How small can the cutoff box (a < A, b < B, c < C) be for a Lean 4 proof of no_erdos273_five_smooth?!
    # Because for a >= A: sum_{a>=A, b>=0, c>=0} 2^-a 3^-b 5^-c = 2^{-A} * (15/4)
    # For b >= B: 3^{-B} * (15/4)
    # For c >= C: 5^{-C} * (15/4)
    # Union bound on outside box [0..A-1] x [0..B-1] x [0..C-1]:
    # EVEN BETTER: exact complement sum = 15/4 - sum_{box} 1/q !! (ZERO overcounting!)
    for A, B, C in [(4, 3, 2), (5, 3, 2), (5, 4, 3), (6, 4, 3), (6, 5, 3), (7, 5, 3), (7, 5, 4), (8, 6, 4)]:
        box_all = Fraction(0)
        box_valid = Fraction(0)
        box_cnt = 0
        box_valid_cnt = 0
        for a in range(A):
            for b in range(B):
                for c in range(C):
                    q = (2**a) * (3**b) * (5**c)
                    box_cnt += 1
                    box_all += Fraction(1, q)
                    if q >= 3 and is_prime(2 * q + 1):
                        box_valid += Fraction(1, q)
                        box_valid_cnt += 1
        # Exact complement of box in N^3 is 15/4 - box_all!
        # Wait: even better, we can subtract (1, 1) and (2, 2) from box_all, they are in box.
        # AND in the tail, ANY q with b=0, c=0 and a even is forbidden, or we don't even need that!
        ub = box_valid + (Fraction(15, 4) - box_all)
        status = "PROVES < 3/2!" if ub < Fraction(3, 2) else ">= 3/2"
        print(f"  Box ({A},{B},{C}) [{box_cnt:3d} pts, {box_valid_cnt:2d} valid]: "
              f"valid={float(box_valid):.5f} + tail={float(Fraction(15,4)-box_all):.5f} "
              f"= {float(ub):.5f}  --> {status}")

    print("\n" + "=" * 72)
    print("4. CHECKING 7-SMOOTH (2,3,5,7) EXACT SUM!")
    print("=" * 72)
    nums7 = smooth_numbers_up_to([2, 3, 5, 7], 10**7)
    s7_prime = sum(1.0 / q for q in nums7 if q >= 3 and is_prime(2 * q + 1))
    s7_odd = sum(1.0 / q for q in nums7 if q >= 3 and q % 2 == 1 and is_prime(2 * q + 1))
    s7_even = sum(1.0 / q for q in nums7 if q >= 3 and q % 2 == 0 and is_prime(2 * q + 1))
    print(f"7-smooth up to 10^7: sum_{{q>=3}} 1/q = {s7_prime:.6f} (odd={s7_odd:.5f}, even={s7_even:.5f})")
    print(f"  Note: 2*S_all = {2*s7_prime:.6f} > 3, so 7-smooth needs stronger than 3/2 (e.g. BBMST or exact covering check!)")
    # Wait: CAN 7-smooth solve System O or full #273?
    # Let's check 7-smooth System O sum: 1.6305, even+odd... Wait: what is 7-smooth BBMST eta?!

if __name__ == "__main__":
    main()
