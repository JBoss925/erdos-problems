from hierarchical_bls import is_prime, get_divisors

pp = {2: 6, 3: 4, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 19: 1}
divs = sorted(get_divisors(pp))
Q_all = [q for q in divs if q >= 2 and is_prime(2 * q + 1)]

pp_small = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
Q_small = set(q for q in get_divisors(pp_small) if q >= 2 and is_prime(2 * q + 1))

def eval_partition(name, Q_E_set):
    Q_E = [q for q in Q_all if q in Q_E_set]
    Q_O = [q for q in Q_all if q not in Q_E_set and q != 2]
    # Effective reciprocal sum on Z for System O: sum 1/q
    S_O_all = sum(1.0 / q for q in Q_O)
    S_O_sm = sum(1.0 / q for q in Q_O if q in Q_small)
    # Effective reciprocal sum on (1 mod 2) for System E (excluding q=2):
    # even q = 2k contributes 1/k = 2/q; odd q contributes 1/q!
    S_E_all = sum((2.0 / q if q % 2 == 0 else 1.0 / q) for q in Q_E if q != 2)
    S_E_sm = sum((2.0 / q if q % 2 == 0 else 1.0 / q) for q in Q_E if q != 2 and q in Q_small)
    print(f"{name:32s} | M=831k: S_O={S_O_sm:.4f}, S_E={S_E_sm:.4f} | Full(19): S_O={S_O_all:.4f} ({len(Q_O):4d}), S_E={S_E_all:.4f} ({len(Q_E):4d})")

evens = [q for q in Q_all if q % 2 == 0 and q != 2]
eval_partition("A: E = {2} + (q == 2 mod 4)", {2} | {q for q in evens if q % 4 == 2})
eval_partition("B: E = {2} + (q == 0 mod 4)", {2} | {q for q in evens if q % 4 == 0})
eval_partition("C: E = {2} + even_idx 0,2,4..", {2} | {q for i, q in enumerate(evens) if i % 2 == 0})
eval_partition("D: E = {2} + even_idx 1,3,5..", {2} | {q for i, q in enumerate(evens) if i % 2 == 1})
eval_partition("E: E = {2} + {6} + 1/3 evens", {2, 6} | {q for i, q in enumerate(evens) if i % 3 == 1})
eval_partition("F: E = {2} + {8,14} + 40% ev", {2, 8, 14} | {q for i, q in enumerate(evens) if q > 14 and (i % 5 in (0, 2))})
eval_partition("G: E = {2} + ALL evens!", {2} | set(evens))
eval_partition("H: E = {2,6} + 50% evens>6", {2, 6} | {q for i, q in enumerate(evens) if q > 6 and i % 2 == 1})
eval_partition("I: E = {2,6,14} + 33% ev>14", {2, 6, 14} | {q for i, q in enumerate(evens) if q > 14 and i % 3 == 0})
eval_partition("J: E = {2,8,14,18} + 33% ev", {2, 8, 14, 18} | {q for i, q in enumerate(evens) if q > 18 and i % 3 == 0})
eval_partition("K: E = {2,8} + 45% ev>8", {2, 8} | {q for i, q in enumerate(evens) if q > 8 and i % 9 in (0, 2, 4, 6)})
eval_partition("L: E = {2,6} + 33% ALL>14", {2, 6} | {q for i, q in enumerate(Q_all) if q > 14 and i % 3 == 0})
