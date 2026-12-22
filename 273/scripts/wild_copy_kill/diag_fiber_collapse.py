"""Analyze Wild Idea 1B: Multi-Depth Fiber Collapse using small auxiliary covering systems
(with repeated moduli allowed!) on a fresh factor B (like {2,3,6}, {2,3,4,6,12}, {2,3,5,6,10,15,30}, {3,5,15})!
Compare total leaf-killing capacity against Depth-1 Composite Leaf-Killing T_comp(M)!"""
import math
from collections import Counter
from diag_copy_kill import is_prime, get_divisors, max_prime_factor


# Known minimal auxiliary covering systems (multisets of moduli dividing B that cover Z/BZ!):
# Each entry: (name, B, multiset of moduli)
AUX_COVERS = [
    ("single-2", 2, [2, 2]),
    ("single-3", 3, [3, 3, 3]),
    ("aux-6:{2,3,3,6}", 6, [2, 3, 3, 6]),          # 0m2, 1m3, 5m6 -> wait: 0m2={0,2,4}, 1m3={1,4}, 5m6={5}, misses 3!
    # Let's use EXACT verified auxiliary covers!
    ("aux-6:{2,3,6,6}", 6, [2, 3, 6, 6]),          # 0m2={0,2,4}, 1m3={1,4}, 3m6={3}, 5m6={5} -> EXACT! (4 mods)
    ("aux-4:{2,4,4}", 4, [2, 4, 4]),               # 0m2={0,2}, 1m4={1}, 3m4={3} -> EXACT! (3 mods)
    ("aux-6:{2,2}x", 6, [2, 3, 6, 6]),
    ("aux-12:{2,3,4,6,12}", 12, [2, 3, 4, 6, 12]), # Classic distinct: 0m2,0m3,1m4,1m6,11m12 -> EXACT! (5 mods!)
    ("aux-12:{2,4,6,6,12}", 12, [2, 4, 6, 6, 12]), # 0m2, 1m4={1,5,9}, 3m6={3,9}, 11m12, 7m12 -> wait 5m6={5,11} leaves 7!
    ("aux-10:{2,5,5,10,10}", 10, [2, 5, 5, 10, 10]), # 0m2, 1m5={1,6}, 3m5={3,8}, 5m10, 7m10, 9m10 -> wait needs 6 mods!
    ("aux-15:{3,3,5,15,15,15}", 15, [3, 3, 5, 15, 15, 15]), # 0m3,1m3, 2m5={2,7,12}->hits 2, leaves 5,8,11,14 (4 elems: 5m15,8m15,11m15,14m15 -> 4 mods)
]


def verify_aux_cover(B: int, mods: list[int]) -> list[tuple[int, int]] | None:
    """Greedily / backtracking verify if multiset `mods` can cover Z/BZ."""
    mods_s = sorted(mods)
    cov = [0] * B
    res = []

    def dfs(idx: int) -> bool:
        unc = [x for x in range(B) if cov[x] == 0]
        if not unc:
            return True
        if idx == len(mods_s):
            return False
        m = mods_s[idx]
        # Try residues that cover the first uncovered element (symmetry breaking!)
        # Actually try all residues hitting at least one uncovered element, ordered by coverage desc
        u0 = unc[0]
        #Wait: must cover u0 eventually; try all r with hits > 0
        cands = []
        for r in range(m):
            hits = sum(1 for x in range(r, B, m) if cov[x] == 0)
            if hits > 0:
                cands.append((hits, r))
        cands.sort(reverse=True)
        for _, r in cands[:4]:
            for x in range(r, B, m):
                cov[x] += 1
            res.append((m, r))
            if dfs(idx + 1):
                return True
            res.pop()
            for x in range(r, B, m):
                cov[x] -= 1
        return False

    if dfs(0):
        return res
    return None


def analyze_fiber_collapse(name: str, pp_M: dict[int, int], pool_pred):
    """
    At modulus M = prod pp_M, measure:
    1. Depth-1 composite kills T_comp(M) (K = q / gcd(q, M))
    2. Multi-depth auxiliary fiber kills using B = 2*3, 2^2*3, 2*3*5, 2*5, 3*5, etc.
       Notice: for any K = q / gcd(q, M), the pools P(M; K) are STILL 100% DISJOINT!
       Using auxiliary covering {m_1, ..., m_t} of Z/BZ, each fiber u (mod M) can be killed
       by taking 1 unused modulus from P(M; m_i) for each m_i in the multiset!
       WAIT: that means if P(M; 2) has c2 moduli, P(M; 3) has c3, P(M; 4) has c4, P(M; 6) has c6, P(M; 12) has c12,
       can combining them with {2, 3, 4, 6, 12} kill MORE leaves than floor(c2/2) + floor(c3/3) + floor(c4/4) + floor(c6/6) + floor(c12/12)?!
    """
    M = 1
    for p, e in pp_M.items():
        M *= p ** e

    # Count |P(M; K)| for K up to 60!
    # Recall: q in P(M; K) iff q / gcd(q, M) == K!
    # Write M = M_K * M'_K where M_K = prod_{p|K} p^{v_p(M)}. Then q = K * M_K * d with d | M'_K!
    counts = {}
    for K in range(2, 61):
        # Factor K
        primes_K = set()
        tmp = K
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                primes_K.add(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1 if d == 2 else 2
        if tmp > 1:
            primes_K.add(tmp)
        M_K = 1
        pp_rem = {}
        for p, e in pp_M.items():
            if p in primes_K:
                M_K *= p ** e
            else:
                pp_rem[p] = e
        L_K = K * M_K
        c = 0
        for dv in get_divisors(pp_rem):
            q = L_K * dv
            if pool_pred(q):
                c += 1
        if c > 0:
            counts[K] = c

    t_comp = sum(c // K for K, c in counts.items())
    # Now check auxiliary cover {2, 3, 4, 6, 12}:
    # Pure K kills from {2,3,4,6,12}:
    s_pure = sum(counts.get(k, 0) // k for k in [2, 3, 4, 6, 12])
    # Wait: what is the LINEAR PROGRAMMING upper bound on leaf kills from {2,3,4,6,12}?!
    # Every valid covering of Z/BZ has sum(1/m_i) >= 1!
    # SO ANY packing of leaf kills from pools P(M; K) MUST satisfy:
    #   total_kills <= sum_K |P(M; K)| / K !!
    lp_bound = sum(c / K for K, c in counts.items())
    print(f"\n=== {name}: M={M:,} ({pp_M}) ===")
    print(f"  Pure Depth-1 T_comp(K<=60) = {t_comp} | Exact LP ceiling sum |P(M;K)|/K = {lp_bound:.2f}")
    print(f"  Counts for small K: " + ", ".join(f"{K}:{counts.get(K,0)}" for K in [2,3,4,5,6,7,8,9,10,12,15,18,20,24,30]))
    # Notice: if we have |P(M;K)| mod K remainders, auxiliary covers recapture ALL the fractional parts!
    # Wait: EVEN BETTER — what if a modulus q = K * M_K * d has SMALL d (so d | M'_K, NOT d = M'_K)?!
    # Then q does NOT just kill 1 leaf u (mod M) — it kills M'_K / d leaves SIMULTANEOUSLY!!
    # Let's measure the MULTI-LEAF HITTING POWER sum_{q in P(M; K)} (1 / (K * d)) * ... wait:
    # sum_{q in P(M; K)} 1/q = (1 / (K * M_K)) * sum_{d} 1/d!
    # That's just sum 1/q of unused moduli!


def main():
    # First verify our auxiliary covers
    for name, B, mods in [
        ("aux-4:{2,4,4}", 4, [2, 4, 4]),
        ("aux-6:{2,3,6,6}", 6, [2, 3, 6, 6]),
        ("aux-12:{2,3,4,6,12}", 12, [2, 3, 4, 6, 12]),
        ("aux-12:{2,3,4,12,12,12}", 12, [2, 3, 4, 12, 12, 12]),
        ("aux-15:{3,3,5,15,15,15,15}", 15, [3, 3, 5, 15, 15, 15, 15]),
        ("aux-24:{2,3,4,8,12,24}", 24, [2, 3, 4, 8, 12, 24]),
    ]:
        sol = verify_aux_cover(B, mods)
        print(f"Verify {name:28s}: sum(1/m)={sum(1/m for m in mods):.4f} -> {'OK ' + str(sol) if sol else 'FAIL'}")

    E_primes = {7, 13, 19, 29, 37, 43, 53, 61}
    def pred_E_split1(q: int) -> bool:
        if q <= 2 or not is_prime(2 * q + 1):
            return False
        mp = max_prime_factor(q)
        if mp <= 3:
            return (q % 2 == 0)
        return mp in E_primes

    def pred_O_no7(q: int) -> bool:
        return q >= 5 and is_prime(2 * q + 1)

    analyze_fiber_collapse("Pool E Split1 at M0=982800", {2: 4, 3: 3, 5: 2, 7: 1, 13: 1}, pred_E_split1)
    analyze_fiber_collapse("Pool O no-p5-p7 at M=10.8M", {2: 4, 3: 3, 5: 2, 7: 1, 11: 1, 13: 1}, pred_O_no7)
    analyze_fiber_collapse("Pool O no-p5-p7 at M=151.3M", {2: 5, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1}, pred_O_no7)


if __name__ == "__main__":
    main()
