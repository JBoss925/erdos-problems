import json
from hierarchical_bls import is_prime, get_divisors

# 1. Check the EXACT reciprocal sum used by our 465-cong System O!
with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_raw.json") as f:
    raw_O = json.load(f)
qs_O = [q for q, _ in raw_O["congs"]]
S_O_used = sum(1.0 / q for q in qs_O)
S_O_even = sum(1.0 / q for q in qs_O if q % 2 == 0)
S_O_odd = sum(1.0 / q for q in qs_O if q % 2 == 1)
print(f"Saved System O (554 congs): S_O={S_O_used:.5f} (odd={S_O_odd:.5f}, even={S_O_even:.5f})")

# 2. Check how S_even(M) and S_odd(M) grow for M = 2^6 * 3^4 * 5^2 * 7^2 * 11 * 13 * 17 * ...
# Wait: for each fresh prime p, S_new(p) = (1/p) * sum_{d | M_prev, 2*p*d+1 prime} 1/d!
# Even simpler: check S_E_remaining on (1 mod 2) if Q_O is EXCLUDED and we add primes 19, 23, 29, 31, 37, 41, 43, ...!
#Wait: for E on (1 mod 2), S_E = sum_{q even, q not in Q_O} 2/q + sum_{q odd, q not in Q_O} 1/q!
# Let's check for small reserve_E = {2, 6, 8} and {2, 6} and {2, 6, 14} and {2, 8, 14} what S_O(M) and S_E(M) reach!
primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
# Let's track M with {2:5, 3:3, 5:2, 7:2, 11:1, 13:1, 17:1, 19:1, 23:1, 29:1}
pp = {2: 5, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1, 29: 1}
divs = get_divisors(pp)
print(f"Testing M with pp={pp}, D(M)={len(divs):,}")
Q_M = [d for d in divs if d >= 2 and is_prime(2 * d + 1)]
Q_O_set = set(qs_O)
rem_E = [q for q in Q_M if q not in Q_O_set and q != 2]
S_E_rem_even = sum(2.0 / q for q in rem_E if q % 2 == 0)
S_E_rem_odd = sum(1.0 / q for q in rem_E if q % 2 == 1)
print(f"If System O keeps ALL 554 congs, remaining E in pp({len(divs)} divs): |rem_E|={len(rem_E):,}, S_E_eff = {S_E_rem_even + S_E_rem_odd:.5f} (even_2x={S_E_rem_even:.5f}, odd={S_E_rem_odd:.5f})")

# Now test reserving {2, 6, 8} vs {2, 6, 14} vs {2, 6} vs {2, 8, 14} vs {2, 6, 8, 14}:
for res in [{2}, {2, 6}, {2, 8}, {2, 6, 8}, {2, 6, 14}, {2, 8, 14}, {2, 6, 8, 14}]:
    # Suppose System O takes ALL q <= 1000 not in res, and System E gets res + remaining (or split half of >1000)
    # Better: compute TOTAL S_O_avail (Q_M \ res) and S_E_if_O_takes_upto_X!
    qO_all = [q for q in Q_M if q not in res]
    S_O_tot = sum(1.0 / q for q in qO_all)
    # Suppose System O uses everything with all prime factors <= 17 (or <= 19) except res:
    # Actually just check S_E_eff(res + (rem_E))!
    S_res_E = sum((2.0 / q if q % 2 == 0 else 1.0 / q) for q in res if q != 2)
    print(f"  res={str(sorted(res)):18s} | S_O(M_29)={S_O_tot:.4f} | S_E(res + unused_after_554)={S_res_E + S_E_rem_even + S_E_rem_odd:.4f} (res_E alone={S_res_E:.4f})")
