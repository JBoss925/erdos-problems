from hierarchical_bls import is_prime, get_divisors

# Let's check S_odd(M) and S_even(M) as we grow M up to p <= 37!
# Wait: instead of enumerating all 2^12 divisors with high powers, use moderate powers first to see exact growth!
def analyze_growth():
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    steps = [2, 13, 3, 2, 7, 17, 5, 19, 23, 29, 31, 37]
    for idx, p in enumerate([None] + steps):
        if p is not None:
            pp[p] = pp.get(p, 0) + 1
        divs = get_divisors(pp)
        if len(divs) > 400_000:
            print(f"Stopping at D={len(divs):,}")
            break
        q_odd = [d for d in divs if d >= 3 and d % 2 == 1 and is_prime(2 * d + 1)]
        q_even = [d for d in divs if d >= 4 and d % 2 == 0 and is_prime(2 * d + 1)]
        S_odd = sum(1.0 / q for q in q_odd)
        S_even_raw = sum(1.0 / q for q in q_even)
        S_all = S_odd + S_even_raw
        # If we split even q into fraction alpha for E (worth 2*alpha*S_even_raw) and (1-alpha) for O:
        # Equalizing S_O = S_odd + (1-alpha)*S_even_raw and S_E = 2*alpha*S_even_raw:
        # 3*alpha*S_even_raw = S_odd + S_even_raw -> alpha = (S_odd + S_even_raw) / (3 * S_even_raw)
        # Equalized S* = (2/3) * S_all (when alpha <= 1)!
        alpha = S_all / (3.0 * S_even_raw) if S_even_raw > 0 else 1.0
        if alpha <= 1.0:
            S_eq = (2.0 / 3.0) * S_all
        else:
            S_eq = min(S_odd, 2.0 * S_even_raw)
        print(f"Step {idx:2d} (+{str(p):>4s}): D={len(divs):7,d} | odd={len(q_odd):5d} ({S_odd:.4f}) | even={len(q_even):6d} (raw {S_even_raw:.4f}, 2x={2*S_even_raw:.4f}) | S_all={S_all:.4f} | EQUALIZED S*={S_eq:.4f} (alpha_E={alpha:.3f})")

analyze_growth()
