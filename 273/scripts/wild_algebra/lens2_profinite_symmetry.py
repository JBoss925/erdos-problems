"""
Lens 2: Profinite Geometry (Z_hat), p-adic Ultrametrics, Automorphism Rigidity,
and Cunningham Doubling-Chain Mirror Constructions for Erdos #273!
"""

import json
import math
from collections import Counter, defaultdict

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

def factorize(n: int):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def main():
    print("=" * 76)
    print("1. VERIFYING PROFINITE AFFINE AUTOMORPHISM RIGIDITY ON KNOWN SYSTEMS")
    print("=" * 76)
    # Toy {2,3,4,6,12}: m_min = 2. Does a reflection x -> b - x preserve it?
    # Take {(2,0),(3,0),(4,1),(6,5),(12,7)}? Check standard {2,3,4,6,12}:
    toy = [(2, 0), (3, 0), (4, 1), (6, 1), (12, 11)] # Wait check coverage
    # Standard: 0 mod 2, 0 mod 3, 1 mod 4, 5 mod 6, 7 mod 12
    toy = [(2, 0), (3, 0), (4, 1), (6, 5), (12, 7)]
    assert all(any((x - r) % m == 0 for m, r in toy) for x in range(12))
    # Check reflections x -> b - x for b in 0..11:
    refl_hits = []
    for b in range(12):
        if all((b - 2 * r) % m == 0 for m, r in toy):
            refl_hits.append(b)
    print(f"  Standard {{2,3,4,6,12}}: reflections fixing it = {refl_hits}")
    # Can a {2,3,4,6,12} system EVER be fixed by x -> b - x (m_min = 2 <= |(-1)-1| = 2)?
    # Let's check: 2r_i = 0 mod m_i => r_i in {0, m_i/2}.
    # Try m=2: r=1 (odd!), m=3: r=0, m=4: r=2, m=6: r=3, m=12: r=6 -> misses 0?
    # Try m=2: r=1, m=3: r=0, m=4: r=0, m=6: r=3? Let's search!
    found_sym = None
    for r2 in [0, 1]:
        for r3 in [0]:
            for r4 in [0, 2]:
                for r6 in [0, 3]:
                    for r12 in [0, 6]:
                        sys = [(2, r2), (3, r3), (4, r4), (6, r6), (12, r12)]
                        if all(any((x - r) % m == 0 for m, r in sys) for x in range(12)):
                            found_sym = sys
    print(f"  Reflection-symmetric {{2,3,4,6,12}} (x -> -x): {found_sym}")
    # Check our verified 432-cong System O (m_min = 3): Theorem proves ZERO reflections!
    with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_verified.json") as f:
        data = json.load(f)
    congs = [(c["q"], c["r"]) for c in data["odd_congs"]]
    # Check how many congruences are even fixed by x -> b - x for best b mod 360:
    best_b, best_cnt = 0, 0
    for b in range(360):
        cnt = sum(1 for q, r in congs if (b - 2 * r) % math.gcd(q, 360) == 0)
        if cnt > best_cnt:
            best_cnt, best_b = cnt, b
    print(f"  System O (432 congs, m_min=3): max fixed by x->b-x (even mod gcd(q,360)) = {best_cnt}/432 at b={best_b}")

    print("\n" + "=" * 76)
    print("2. p-ADIC ULTRAMETRIC GEOMETRY OF VERIFIED SYSTEM O (432 CONGS)")
    print("=" * 76)
    val_dists = defaultdict(Counter)
    for q, r in congs:
        fac = factorize(q)
        for p in [2, 3, 5, 7, 11, 13, 17]:
            val_dists[p][fac.get(p, 0)] += 1
    for p in [2, 3, 5, 7, 11, 13, 17]:
        dist = dict(sorted(val_dists[p].items()))
        mean_v = sum(k * v for k, v in dist.items()) / len(congs)
        print(f"  p={p:2d} (Z_{p} ball radius v_p(q)): mean={mean_v:.3f}, hist={dist}")

    # Analyze CoverTree depth & branching structure (Cantor clopen partition tree!)
    tree = data["odd_tree"]
    depths = []
    arities = Counter()
    def walk(node, d=0):
        if "m" in node or isinstance(node, list) and len(node) == 2 and isinstance(node[0], int):
            depths.append(d)
            return
        if isinstance(node, dict):
            if node.get("type") == "leaf" or "q" in node or "m" in node:
                depths.append(d)
            elif "children" in node:
                ch = node["children"]
                arities[len(ch)] += 1
                for c in ch:
                    walk(c, d + 1)
    walk(tree)
    if depths:
        print(f"  CoverTree Cantor Clopen Partition: {len(depths)} leaves, "
              f"depth min={min(depths)}, max={max(depths)}, mean={sum(depths)/len(depths):.2f}")
        print(f"  Split arity spectrum: {dict(sorted(arities.items()))}")

    print("\n" + "=" * 76)
    print("3. CUNNINGHAM DOUBLING-CHAIN MIRROR ARCHITECTURE (q -> 2q -> 4q -> ...)")
    print("=" * 76)
    # Test our wild idea: partition Q \ {2} by doubling chains q_0 -> 2 q_0 -> 4 q_0 -> ...!
    # Look at ALL chains of length >= 2 inside 29-smooth (q <= 10^5):
    primes29 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    nums = [1]
    for p in primes29:
        nn = []
        for x in nums:
            v = x
            while v <= 100000:
                nn.append(v)
                v *= p
        nums = nn
    Q = sorted(q for q in nums if q >= 3 and is_prime(2 * q + 1))
    Qset = set(Q)

    # Extract maximal doubling chains in Q:
    chains = []
    visited = set()
    for q in Q:
        if q in visited:
            continue
        if q % 2 == 0 and (q // 2) in Qset:
            continue
        ch = [q]
        visited.add(q)
        cur = q
        while (2 * cur) in Qset:
            cur *= 2
            ch.append(cur)
            visited.add(cur)
        chains.append(ch)

    len_hist = Counter(len(c) for c in chains)
    print(f"  29-smooth (q<=1e5): {len(Q)} moduli decompose into {len(chains)} doubling chains!")
    print(f"  Chain length distribution: {dict(sorted(len_hist.items()))}")
    longest = sorted(chains, key=lambda c: (-len(c), c[0]))[:8]
    print(f"  Longest Cunningham doubling chains: {longest}")

    # Now compute the TWIN-CUNNINGHAM POOL Q_twin = {q in Q : 2q in Q}!
    # If we put q in O and 2q in E, THEN System E gets EFFECTIVE MODULUS q (100% IDENTICAL TO O!!)
    # Wait: what if a chain has length >= 3 (e.g. [3, 6] is len 2; [9, 18, 36] is len 3)?
    # For chain [c_0, c_1, c_2, ...]:
    #   Take disjoint adjacent pairs (c_0, c_1), (c_2, c_3), ...
    #   Put c_{2k} in O and c_{2k+1} = 2*c_{2k} in E => EXACT MIRRORED EFFECTIVE MODULI {c_{2k}}!
    mirror_O = []
    mirror_E = []
    leftover_O = []
    leftover_E = []
    for ch in chains:
        idx = 0
        while idx + 1 < len(ch):
            mirror_O.append(ch[idx])
            mirror_E.append(ch[idx + 1])  # acts as ch[idx] in System E!!
            idx += 2
        if idx < len(ch):
            q = ch[idx]
            if q % 2 == 1:
                leftover_O.append(q)
            else:
                leftover_E.append(q)

    s_mirror = sum(1.0 / q for q in mirror_O)
    s_leftO = sum(1.0 / q for q in leftover_O)
    s_leftE = sum(2.0 / q for q in leftover_E)
    print(f"\n  EXACT MIRROR-COUPLED PARTITION ON 29-SMOOTH (q<=1e5):")
    print(f"    Matched mirror pairs (q in O, 2q in E): {len(mirror_O)} pairs, sum 1/q = {s_mirror:.5f}")
    print(f"    (NOTE: every mirror pair gives IDENTICAL effective modulus q to BOTH O and E!!)")
    print(f"    Unmatched odd  -> O: {len(leftover_O)} mods, sum 1/q = {s_leftO:.5f}")
    print(f"    Unmatched even -> E: {len(leftover_E)} mods, sum 2/q = {s_leftE:.5f}")
    print(f"    TOTAL EFFECTIVE DENSITIES: S_O = {s_mirror + s_leftO:.5f}, S_E = {s_mirror + s_leftE:.5f}")
    print(f"    Wait: conservation check 2*S_O + S_E = {2*(s_mirror+s_leftO) + (s_mirror+s_leftE):.5f} "
          f"vs 2*S_all = {2*sum(1/q for q in Q):.5f} (efficiency = {(2*(s_mirror+s_leftO)+(s_mirror+s_leftE))/(2*sum(1/q for q in Q))*100:.2f}%!!)")

    # Wait: notice EVERY mirror pair (q, 2q) has 3 | q (except... wait: check if ANY mirror pair has 3 ∤ q!)
    non3 = [q for q in mirror_O if q % 3 != 0]
    print(f"    Mirror pairs with 3 ∤ q: {non3} (MUST be empty since 2q+1, 4q+1 both prime => 3|q!)")
    # WHOA!! CHECK THAT:
    # Because EVERY mirror pair has 3 | q:
    #   - On 0 mod 3: System O puts q=3, System E puts q=6 (acts as 3)! Both kill 0 mod 3!
    #   - On {1, 2} mod 3: EVERY mirror pair (3k, 6k) acts IDENTICALLY as 3k on BOTH O and E!
    #   - Wait: can a SINGLE covering system of {1, 2} mod 3 be built using ONLY mirror pairs + shared?
    #     No, sum of mirror pairs alone is only ~0.68, so they need the unmatched odd/even moduli!
    #     BUT WAIT: check what S_mirror + S_leftO vs S_mirror + S_leftE is on 53-smooth (q<=10^6)!
    print("    Smallest 15 mirror pairs (q_O, q_E=2q_O):", [(q, 2*q) for q in sorted(mirror_O)[:15]])

if __name__ == "__main__":
    main()
