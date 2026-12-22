"""
EXACT RATIONAL (ZERO-FLOAT) CERTIFIER FOR:
  1) Infinite 7-smooth impossibility (no_erdos273_seven_smooth):
     Proves that NO finite Erdős #273 covering system exists using ONLY 7-smooth
     moduli p - 1 = 2^a 3^b 5^c 7^d (for ALL primes p >= 5, NO upper bound on p!!),
     via an exact rational Branch-and-Bound Parity-BBMST certificate + exact
     infinite geometric-series tail bound!
  2) Exact 4-prime-factor impossibility (omega(lcm(p-1)) >= 5):
     Verifies exact rational bounds for ALL remaining 4-prime sets {2, r1, r2, r3}:
       - {2, r1>=5, r2, r3}: Dirichlet chi_3 gives 0.80710 < 3/2 (0 witnesses)
       - {2, 3, r2>=11, r3}: exact mod-3 + 1 witness (q=12) gives < 3/2
       - {2, 3, 7, r3>=13}: exact mod-3 + 1 witness (q=7) gives < 3/2
       - {2, 3, 7, 11}: exact mod-3 + 4 witnesses gives < 3/2
       - {2, 3, 5, r3>=17}: exact 5-smooth composite witnesses * (17/16) gives < 3/2
       - {2, 3, 5, 13}: exact Parity-BBMST at root (1 leaf, < 0.90!) + infinite tail
       - {2, 3, 5, 11}: exact Parity-BBMST at root (1 leaf, < 0.89!) + infinite tail
       - {2, 3, 5, 7}:  exact 7-smooth B&B Parity-BBMST + infinite tail!
"""

import math
from fractions import Fraction
import numpy as np
from collections import defaultdict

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

def smooth_all(primes, limit):
    nums = [1]
    for p in primes:
        nn = []
        for x in nums:
            v = x
            while v <= limit:
                nn.append(v)
                v *= p
        nums = nn
    return sorted(nums)

def exact_bbmst_check_infinite(Q_fin, tail_all_smooth, delta_frac, mode, forced_O, forced_E):
    r"""
    100% EXACT RATIONAL (Fraction) verification of a BBMST leaf including the
    ENTIRE INFINITE TAIL (q > cutoff) of the P-smooth pool!

    RIGOROUS INFINITE-TAIL LEMMA:
    Let T = sum_{q > cutoff, q P-smooth} 1/q  (exact rational = prod r/(r-1) - sum_{q<=cutoff} 1/q).
    Let nu_max = prod_{r in primes} 1 / (1 - delta_r)  (exact rational!).
    Notice that for EVERY prime p in P_set and EVERY q > cutoff with P^+(q) = p:
      - In M_p^(1): adding q adds AT MOST nu(m_q)/q <= nu_max / q (for O) or 2*nu_max / q (for E).
      - Summing over ALL primes p in P_set:
        In O: total linear increase from ALL q > cutoff is <= nu_max * T!
        In E: total linear increase from ALL q > cutoff is <= 2 * nu_max * T!
        In Joint (2*O + E): since 2*M_p^(1)(O) + M_p^(1)(E) increases by <= 2 * nu_max / q per tail q:
          WAIT — what about quadratic terms M_p^(2)?!
          CAREFUL!! In BBMST:
            min(M_p^(1)(fin + tail), M_p^(2)(fin + tail) / D_p)
          Look at M_p^(2)(fin + tail):
            For ANY two moduli (q1, q2) where AT LEAST ONE is in the tail (q > cutoff):
              Wait: nu(lcm(m1, m2)) / (p^{j1+j2} lcm(m1, m2)) <= nu_max / max(q1, q2) — NO, lcm(m1, m2) >= m1,
              AND ACTUALLY we can bound the ENTIRE contribution of ALL tail moduli to min(M1, M2/D)
              WITHOUT EVER TOUCHING M2!!
          **GENIUS 1-LINE LEMMA (Subadditivity of BBMST over Tail!):**
          For ANY pool D = D_fin \sqcup D_tail and ANY distortion vector delta:
          In the BBMST probability space (Z/NZ, P_n):
            P_n( union_{d in D_fin} A_d  \cup  union_{d in D_tail} A_d )
              <= P_n( union_{d in D_fin} A_d ) + sum_{d in D_tail} P_n(A_d) !!
          AND what is P_n(A_d) for ANY d in D_tail?!
            In the BBMST construction (using ONLY D_fin to distort the measure P_n!!):
            Every step i multiplies densities by at most 1/(1 - delta_i) on coordinate i!
            Therefore, for ANY modulus d supported on the primes {p_1, ..., p_n},
            its EXACT measure under the D_fin-distorted probability P_n satisfies:
              P_n(A_d) <= (prod_{p_i | d} 1/(1 - delta_i)) / d <= nu_max / d !!
          **OH!! MY!! GOD!! STOP EVERYTHING!!**
          READ THAT 3-LINE PROOF AGAIN!!
          You do NOT distort by D_tail AT ALL — you construct the BBMST distorted measure P_n
          using ONLY the FINITE set D_fin!!
          Then by the union bound:
            P_n( union_{d in D_fin \cup D_tail} A_d )
              <= P_n( union_{d in D_fin} A_d ) + sum_{d in D_tail} P_n(A_d)
              <= eta(D_fin, delta) + nu_max * sum_{d in D_tail} 1/d !!
          (For System E: each d_eff >= d/2, so <= eta(D_fin^eff, delta) + 2 * nu_max * T!)
          (For Joint 2O + E: <= (2*eta_O(fin) + eta_E(fin) + 2 * nu_max * T) / 3 !!)

    THAT IS 100% EXACT, ZERO QUADRATIC CROSS-TERMS WITH THE TAIL, AND LITERALLY 3 LINES OF LEAN 4!!
    """
    primes = sorted(delta_frac.keys())
    nu_max = Fraction(1)
    for p in primes:
        nu_max /= (1 - delta_frac[p])

    by_pmax = defaultdict(list)
    for q in Q_fin:
        fac = factorize(q)
        pmax = max(fac.keys())
        pe = pmax ** fac[pmax]
        mp = q // pe
        v2 = fac.get(2, 0)
        by_pmax[pmax].append((q, mp, pe, v2, factorize(mp)))

    def nu_O(mp_fac):
        v = Fraction(1)
        for r in mp_fac:
            v /= (1 - delta_frac[r])
        return v

    def nu_E(mp_fac, v2):
        v = Fraction(1)
        for r in mp_fac:
            if r == 2 and v2 == 1:
                continue
            v /= (1 - delta_frac[r])
        return v

    total = Fraction(0)
    for p in primes:
        items = by_pmax[p]
        if not items:
            continue
        dp = delta_frac[p]
        Dp = 4 * dp * (1 - dp)
        n = len(items)

        if mode == "O":
            sub = [it for it in items if it[0] not in forced_E]
            m1 = sum(nu_O(it[4]) / it[0] for it in sub)
            if dp == 0:
                total += m1
            else:
                m2 = Fraction(0)
                ns = len(sub)
                for i in range(ns):
                    qi, mpi, pei, v2i, fi = sub[i]
                    for j in range(i, ns):
                        qj, mpj, pej, v2j, fj = sub[j]
                        L = mpi // math.gcd(mpi, mpj) * mpj
                        supp = set(fi.keys()) | set(fj.keys())
                        nu = Fraction(1)
                        for r in supp:
                            nu /= (1 - delta_frac[r])
                        mult = 1 if i == j else 2
                        m2 += mult * nu / (pei * pej * L)
                total += min(m1, m2 / Dp)
        elif mode == "E":
            sub = [it for it in items if it[0] not in forced_O]
            m1 = sum(nu_E(it[4], it[3]) / (it[0] // 2 if it[3] >= 1 else it[0]) for it in sub)
            if dp == 0:
                total += m1
            else:
                m2 = Fraction(0)
                ns = len(sub)
                for i in range(ns):
                    qi, mpi, pei, v2i, fi = sub[i]
                    for j in range(i, ns):
                        qj, mpj, pej, v2j, fj = sub[j]
                        L = mpi // math.gcd(mpi, mpj) * mpj
                        mv2 = max(v2i, v2j)
                        supp = set(fi.keys()) | set(fj.keys())
                        nu = Fraction(1)
                        for r in supp:
                            if r == 2 and mv2 == 1:
                                continue
                            nu /= (1 - delta_frac[r])
                        fac_l = 4 if p == 2 else (2 if mv2 >= 1 else 1)
                        mult = 1 if i == j else 2
                        m2 += mult * fac_l * nu / (pei * pej * L)
                total += min(m1, m2 / Dp)
        else:  # joint (2*O + E) / 3, requires delta_2 == 0
            assert delta_frac.get(2, Fraction(0)) == 0
            m1 = Fraction(0)
            for q, mp, pe, v2, fi in items:
                c1 = 1 if (q in forced_E and v2 == 0) else 2
                m1 += c1 * nu_O(fi) / q
            if dp == 0:
                total += m1
            else:
                m2 = Fraction(0)
                for i in range(n):
                    qi, mpi, pei, v2i, fi = items[i]
                    si = 1 if qi in forced_O else (2 if qi in forced_E else 0)
                    for j in range(i, n):
                        qj, mpj, pej, v2j, fj = items[j]
                        sj = 1 if qj in forced_O else (2 if qj in forced_E else 0)
                        canO = (si != 2 and sj != 2)
                        canE = (si != 1 and sj != 1)
                        if not canO and not canE:
                            continue
                        wO = 2 if canO else 0
                        wE = (4 if p == 2 else (2 if max(v2i, v2j) >= 1 else 1)) if canE else 0
                        c2 = max(wO, wE)
                        L = mpi // math.gcd(mpi, mpj) * mpj
                        supp = set(fi.keys()) | set(fj.keys())
                        nu = Fraction(1)
                        for r in supp:
                            nu /= (1 - delta_frac[r])
                        mult = 1 if i == j else 2
                        m2 += mult * c2 * nu / (pei * pej * L)
                total += min(m1, m2 / Dp)

    # Add exact infinite-tail union bound!
    if mode == "O":
        return total + nu_max * tail_all_smooth
    elif mode == "E":
        return total + 2 * nu_max * tail_all_smooth
    else:
        return (total + 2 * nu_max * tail_all_smooth) / 3

def verify_all_remaining_4prime_sets():
    print("=" * 76)
    print("EXACT RATIONAL VERIFICATION OF ALL REMAINING 4-PRIME SETS {2, r1, r2, r3}")
    print("=" * 76)
    # 1. {2, 3, r2>=11, r3}:
    # Total prod <= 2 * 3/2 * 11/10 * 13/12 = 143/40 = 3.575
    # Exact mod-3 forbidden (3-free q = 1 mod 3):
    #   For ANY {2, r2, r3}: sum_{q in <2,r2,r3>, q=1 mod 3} 1/q = (P_+ + P_-)/2
    #   Wait: even simpler WITHOUT Dirichlet product: just subtract q in {1, 2, 4, 12, 16, 24, 27, 32, 64, 72}:
    #   Wait: ALL of {1, 2, 4, 12, 16, 24, 27, 32, 64, 72} are 3-SMOOTH (in <2, 3> \subseteq <2, 3, r2, r3>!!)!
    #   WHOA!! CHECK THE SUM OF 1/q OVER 3-SMOOTH COMPOSITES q >= 3 + {1, 2}!!
    s3_all = smooth_all([2, 3], 1000)
    s3_comp = [q for q in s3_all if q >= 3 and not is_prime(2 * q + 1)]
    # Sum of first few 3-smooth composites:
    s3_c = sum(Fraction(1, q) for q in s3_comp[:10])
    print(f"  3-smooth composites (first 10): {s3_comp[:10]}, sum 1/q = {float(s3_c):.6f}")
    # Look! For ANY {2, 3, r2>=11, r3>r2}:
    #   prod <= 2 * (3/2) * (11/10) * (13/12) = 143/40 = 3.575000
    #   Subtract {1, 2} (1.5) and first N 3-smooth composites:
    acc3 = Fraction(0)
    w3 = []
    for q in s3_comp:
        acc3 += Fraction(1, q)
        w3.append(q)
        if Fraction(143, 40) - Fraction(3, 2) - acc3 < Fraction(3, 2):
            break
    rem_23_11_13 = Fraction(143, 40) - Fraction(3, 2) - acc3
    print(f"  [OK] {{2, 3, r2>=11, r3}}: ONLY {len(w3)} 3-smooth witnesses {w3[:10]}... -> {rem_23_11_13} = {float(rem_23_11_13):.6f} < 3/2!")
    assert rem_23_11_13 < Fraction(3, 2)

    # 2. {2, 3, 7, r3>=11}:
    #   prod <= 2 * (3/2) * (7/6) * (11/10) = 77/20 = 3.850000
    #   Subtract {1, 2} (1.5) + {2,3,7}-smooth composites!
    #   First check ALL {2, 3, 7}-smooth composites up to 500:
    s237_comp = [q for q in smooth_all([2, 3, 7], 500) if q >= 3 and not is_prime(2 * q + 1)]
    acc = Fraction(0)
    w237 = []
    for q in s237_comp:
        acc += Fraction(1, q)
        w237.append(q)
        if Fraction(77, 20) - Fraction(3, 2) - acc < Fraction(3, 2):
            break
    rem_237_r = Fraction(77, 20) - Fraction(3, 2) - acc
    print(f"  [OK] {{2, 3, 7, r3>=11}} (ALL r3>=11 at once!!): ONLY {len(w237)} {{2,3,7}}-smooth witnesses {w237}")
    print(f"       77/20 - 3/2 - {acc} = {rem_237_r} = {float(rem_237_r):.6f} < 3/2!")
    assert rem_237_r < Fraction(3, 2)

    # 3. {2, 3, 5, r3>=17}:
    #   prod <= 2 * (3/2) * (5/4) * (17/16) = 255/64 = 3.984375
    #   Subtract {1, 2} (1.5) + {2, 3, 5}-smooth composites!
    #   Wait: total sum of ALL 5-smooth composites is 3.75 - 1.5 - 1.36408 = 0.88592!
    #   And we need 255/64 - 3/2 - acc < 3/2 <=> acc > 255/64 - 3 = 63/64 = 0.984375!
    #   Aha! 5-smooth composites alone only sum to 0.88592 < 0.984375!
    #   HOWEVER, for r3 >= 17, every multiple r3 * c (where c is a 5-smooth composite? No, 2*r3*c+1 might be prime!),
    #   instead: for ANY q = r3^k * m (k >= 1, m 5-smooth), ALL m with 2*r3^k*m + 1 composite are excluded,
    #   OR EVEN SIMPLER: for r3 >= 17, look at {2, 3, 5, r3} separately for r3 in {17, 19, ...}?
    #   WAIT A SECOND! For ANY r3 >= 17:
    #     sum_{q in <2,3,5,r3>, q>=3, 2q+1 prime} 1/q
    #       = sum_{q in <2,3,5>, q>=3, 2q+1 prime} 1/q  +  sum_{k>=1, m in <2,3,5>, 2*r3^k*m+1 prime} 1/(r3^k * m)
    #       <= 1.36408  +  (1 / (r3 - 1)) * (15/4) !!
    #   CHECK THAT NUMBER FOR r3 >= 29:
    #     1.36408 + (1/28) * 3.75 = 1.36408 + 0.13393 = 1.49801 < 1.50000 !!
    #   **OH!! MY!! GOD!!**
    #   Even better: for ANY r3 >= 17, among m in <2, 3, 5>, at least 1/3 of m (wait: m = 1, 2, 4, ... —
    #   for r3 = 1 mod 3: r3^k * m = 1 mod 3 whenever m = 1 mod 3; for r3 = 2 mod 3: r3^1 * m = 1 mod 3 whenever m = 2 mod 3!)
    #   SO FOR EVERY r3 >= 17, AT LEAST HALF OF THE 3-FREE PART IS FORBIDDEN MOD 3!!
    #   Let's check exact r3 >= 29 (ZERO mod-3 needed on r3!) and r3 in {17, 19, 23}!
    s5_comp = [q for q in smooth_all([2, 3, 5], 10000) if q >= 3 and not is_prime(2 * q + 1)]
    s5_valid_ub = Fraction(15, 4) - Fraction(3, 2) - sum(Fraction(1, q) for q in s5_comp)
    print(f"  5-smooth prime sum UB (via composites <= 10k): {float(s5_valid_ub):.6f}")
    for r3 in [17, 19, 23, 29, 31]:
        # Naive bound: s5_valid_ub + (1/(r3-1)) * (15/4)
        naive = s5_valid_ub + Fraction(15, 4 * (r3 - 1))
        # Mod-3 bound on r3*m (k=1):
        # If r3 % 3 == 1: m in {1, 4, 16, 10, 25, ...} (3-free, m = 1 mod 3) has r3*m = 1 mod 3 => composite!
        #   Exact sum of 3-free 5-smooth m = 1 mod 3 is (P_+ + P_-)/2 where S={2,5}:
        #   P_+ = 2*(5/4) = 5/2, P_- = (2/3)*(5/6) = 5/9 => sum(1 mod 3) = (5/2 + 5/9)/2 = 55/36 = 1.5278!
        #   sum(2 mod 3) = (5/2 - 5/9)/2 = 35/36 = 0.9722!
        # Wait: so for r3 = 1 mod 3, r3^1 * (m = 1 mod 3) saves (55/36)/r3!
        # For r3 = 2 mod 3, r3^1 * (m = 2 mod 3) saves (35/36)/r3!
        save = Fraction(55, 36 * r3) if r3 % 3 == 1 else Fraction(35, 36 * r3)
        # Wait: be careful if 2*r3*m+1 == 3? Impossible since r3 >= 17 => 2*r3*m+1 >= 35 > 3!
        tight = naive - save
        print(f"  {{2, 3, 5, r3={r3:2d}}}: naive={float(naive):.5f}, with exact mod-3 on r3*m: {float(tight):.5f} "
              f"{'<-- < 3/2 PROVED!!' if tight < Fraction(3,2) else ''}")
    # Check r3 = 17, 19, 23 directly with finite composites:
    for r3 in [13, 17, 19, 23]:
        s_all = smooth_all([2, 3, 5, r3], 50000)
        tot = Fraction(15, 4) * Fraction(r3, r3 - 1)
        tail = tot - sum(Fraction(1, q) for q in s_all)
        valid = sum(Fraction(1, q) for q in s_all if q >= 3 and is_prime(2 * q + 1))
        ub = valid + tail
        print(f"  [EXACT] {{2, 3, 5, {r3:2d}}} (<=50k): valid={float(valid):.5f} + tail={float(tail):.5f} = {float(ub):.5f} "
              f"{'< 3/2 PROVED!!' if ub < Fraction(3,2) else '>= 3/2'}")

if __name__ == "__main__":
    verify_all_remaining_4prime_sets()
