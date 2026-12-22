"""
Analyze the Exact Mod-3 Decomposition & Branch-Collapse Architecture for System O
AND the Joint Disjoint Partition (System O + System E) for Erdős Problem #273!

Tests:
1. Smallest covering of '1 mod 3' inside System O using ONLY 3*K_3 (where K_3 = {k >= 2 : 6k+1 prime})!
2. Residual effective density & BBMST eta on '2 mod 3' (the SINGLE remaining branch of System O!)
   after '0 mod 3' is killed by q=3 and '1 mod 3' is killed by S_1 subset of 3*K_3.
3. Residual effective density & BBMST eta on System E ('1 mod 2') after reserving q=2 + small seeds
   for System E, comparing Option 1 (q=6 to System O) vs Option 2 (q=6 to System E)!
"""

import math
from collections import defaultdict

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True

def divisors(n):
    divs = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            divs.append(d)
            if d * d != n:
                divs.append(n // d)
        d += 1
    return sorted(divs)

def find_small_cover(L, allowed_moduli, max_nodes=200000):
    """Exact DFS to find a small covering of Z/L Z using distinct moduli in allowed_moduli (all dividing L)."""
    mods = sorted([m for m in allowed_moduli if L % m == 0])
    # Check reciprocal sum
    if sum(1.0 / m for m in mods) < 1.0 - 1e-12:
        return None
    # Precompute bitmasks for each (m, r)
    # Only for small L <= 720
    full_mask = (1 << L) - 1
    masks = {}
    for m in mods:
        mlist = []
        for r in range(m):
            bit = 0
            for x in range(r, L, m):
                bit |= (1 << x)
            mlist.append(bit)
        masks[m] = mlist

    # Suffix max capacity (upper bound)
    rem_cap = [0] * (len(mods) + 1)
    for i in range(len(mods) - 1, -1, -1):
        rem_cap[i] = rem_cap[i + 1] + (L // mods[i])

    nodes = [0]
    solution = [None]

    def dfs(idx, covered, chosen):
        if covered == full_mask:
            solution[0] = list(chosen)
            return True
        if idx >= len(mods) or nodes[0] >= max_nodes:
            return False
        uncov_cnt = L - covered.bit_count()
        if uncov_cnt > rem_cap[idx]:
            return False
        nodes[0] += 1
        m = mods[idx]
        # Try residues that cover the MOST uncovered elements (and also option to skip m)
        cands = []
        for r, bit in enumerate(masks[m]):
            gain = (bit & ~covered).bit_count()
            if gain > 0:
                cands.append((gain, r, bit))
        cands.sort(reverse=True)
        # Symmetry break on first chosen modulus
        if not chosen and cands:
            cands = cands[:1]
        for gain, r, bit in cands:
            chosen.append((m, r))
            if dfs(idx + 1, covered | bit, chosen):
                return True
            chosen.pop()
        # Option to skip m (only if remaining capacity suffices)
        if uncov_cnt <= rem_cap[idx + 1]:
            if dfs(idx + 1, covered, chosen):
                return True
        return False

    dfs(0, 0, [])
    return solution[0]

def main():
    print("=" * 78)
    print("1. EXACT COVERING OF '1 mod 3' USING ONLY K_3 = {k >= 2 : 6k + 1 prime}!")
    print("=" * 78)
    for L in [12, 18, 24, 36, 60, 72, 90, 120, 180, 360]:
        K3_L = [d for d in divisors(L) if d >= 2 and is_prime(6*d + 1)]
        s = sum(1.0/d for d in K3_L)
        if s >= 1.0:
            sol = find_small_cover(L, K3_L)
            print(f"L={L:3d}: K3_L={K3_L} (sum={s:.4f}) -> COVER FOUND? {sol is not None} (size={len(sol) if sol else '-'})")
            if sol:
                print(f"   EXPLICIT K_3 COVER (mod k -> System O mod q=3k): {[(k, r, 3*k, 3*r+1) for k, r in sol]}")
                print(f"   Primes p = 6k+1 used: {[6*k+1 for k, _ in sol]}")
                break
        else:
            print(f"L={L:3d}: K3_L={K3_L} (sum={s:.4f} < 1)")

    # Also test covering '1 mod 3' WITHOUT using k=2 (q=6) or WITHOUT k=3 (q=9) or WITHOUT k=5 (q=15)!
    print("\n--- Test K_3 covers of L=180 and L=360 EXCLUDING k=5 (q=15) or k=3 (q=9) ---")
    for L in [180, 360]:
        K3_L = [d for d in divisors(L) if d >= 2 and is_prime(6*d + 1)]
        for excl_name, excl in [("excl {5}", {5}), ("excl {5, 10}", {5, 10}), ("excl {2}", {2})]:
            pool = [d for d in K3_L if d not in excl]
            s = sum(1.0/d for d in pool)
            sol = find_small_cover(L, pool) if s >= 1.0 else None
            print(f"L={L:3d} {excl_name:12s}: sum={s:.4f} -> COVER? {sol is not None} (size={len(sol) if sol else '-'})")
            if sol:
                print(f"   Used q=3k: {[3*k for k, _ in sol]}")

    print("\n" + "=" * 78)
    print("2. EXACT COVERING OF SYSTEM E ('1 mod 2') USING ONLY K_E = {k >= 2 : 4k + 1 prime}!")
    print("=" * 78)
    for L in [36, 72, 120, 180, 240, 360, 720]:
        KE_L = [d for d in divisors(L) if d >= 2 and is_prime(4*d + 1)]
        s = sum(1.0/d for d in KE_L)
        print(f"L={L:3d}: |KE_L|={len(KE_L):2d}, KE_L={KE_L[:15]}... sum(1/k)={s:.4f}")
        if s >= 1.0 and L <= 360:
            sol = find_small_cover(L, KE_L, max_nodes=300000)
            print(f"   EXACT K_E COVER FOUND? {sol is not None} (size={len(sol) if sol else '-'})")
            if sol:
                print(f"   Used q=2k: {[2*k for k, _ in sol]}")

    print("\n" + "=" * 78)
    print("3. CHECK SYSTEM E USING EVEN q=2k + UNUSED ODD q (WITH {3, 5, 6, 9, 18, 36} GIVEN TO SYSTEM O!)")
    print("=" * 78)
    # Suppose System O uses the tiny K_3 cover of '1 mod 3' PLUS q=3!
    # Wait: what is the effective pool on '2 mod 3' (System O's ONLY remaining branch!)
    # AND on '1 mod 2' (System E's ONLY remaining branch!)?
    # Let's compute the exact effective reciprocal density on BOTH remaining branches simultaneously!
    L_ref = 2**4 * 3**3 * 5**2 * 7 * 11 * 13 # 10,810,800
    # Actually just take all q <= 2000 in Q_O!
    Q_O = [q for q in range(3, 2001) if is_prime(2*q + 1)]
    # Suppose S_1 = {3} U {3*k for k in L=360 K_3 cover}
    K3_360 = [d for d in divisors(360) if d >= 2 and is_prime(6*d + 1)]
    sol_1mod3 = find_small_cover(360, [d for d in K3_360 if d not in {5, 10}])
    if sol_1mod3 is None:
        sol_1mod3 = find_small_cover(360, K3_360)
    used_O_branch01 = {3} | ({3*k for k, _ in sol_1mod3} if sol_1mod3 else set())
    print(f"Moduli used to kill '0 mod 3' AND '1 mod 3' COMPLETELY ({len(used_O_branch01)} moduli): {sorted(used_O_branch01)}")

    # Now look at what remains in Q_O \ used_O_branch01!
    rem = [q for q in Q_O if q not in used_O_branch01]
    # On '2 mod 3' (System O's ONLY remaining branch!):
    #   - Every 3 | q has effective modulus q/3 (density 3/q!)
    #   - Every 3 !| q has effective modulus q (density 1/q!)
    eff_2mod3_from_3div = sum(3.0/q for q in rem if q % 3 == 0)
    eff_2mod3_from_3ndiv = sum(1.0/q for q in rem if q % 3 != 0)
    print(f"Remaining effective density on '2 mod 3' (q <= 2000):")
    print(f"  from unused 3|q (acts as q/3): {eff_2mod3_from_3div:.4f}")
    print(f"  from all   3!|q (acts as q)  : {eff_2mod3_from_3ndiv:.4f}")
    print(f"  TOTAL effective density on '2 mod 3' = {eff_2mod3_from_3div + eff_2mod3_from_3ndiv:.4f}!!")
    small_eff_2mod3 = sorted([(q // 3 if q % 3 == 0 else q, q) for q in rem])[:30]
    print(f"  Smallest 30 effective moduli (eff_m, actual_q) on '2 mod 3': {small_eff_2mod3}")

    # And check what happens if we ALSO reserve a clean small cover or seed for System E!
    # Wait: in System E ('1 mod 2'), every EVEN q acts as q/2, every ODD q acts as q!
    # Look at small EVEN q NOT in used_O_branch01:
    small_E_even = [q for q in rem if q % 2 == 0][:20]
    print(f"  Smallest 20 EVEN q still available for System E (eff mod q/2): {[(q//2, q) for q in small_E_even]}")

if __name__ == '__main__':
    main()
