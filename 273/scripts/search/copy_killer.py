import math
import time
from collections import Counter

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small_primes:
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

def get_divisors(pp: dict) -> list[int]:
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

def crt2(a1: int, m1: int, a2: int, m2: int) -> int:
    # Assumes gcd(m1, m2) == 1
    inv = pow(m1, -1, m2)
    t = ((a2 - a1) * inv) % m2
    return a1 + m1 * t

def cover_subset_with_pool(U_list: list[int], pool_d: list[int], strategy: str = "smart"):
    """
    Try to cover U_list (residues mod M) using divisors from pool_d (each used at most once).
    Returns (remaining_U, chosen_list_of_(d, b), unused_pool_d)
    """
    rem = list(U_list)
    avail = list(pool_d)  # sorted ascending
    chosen = []

    while rem and avail:
        rem_len = len(rem)
        # First check if ANY d in avail covers ALL of rem in one shot!
        # Prefer the LARGEST d (least valuable globally) that covers all of rem!
        full_kill = None
        for idx in range(len(avail) - 1, -1, -1):
            d = avail[idx]
            r0 = rem[0] % d
            if all(u % d == r0 for u in rem):
                full_kill = (idx, d, r0)
                break
        if full_kill is not None:
            idx, d, r0 = full_kill
            chosen.append((d, r0))
            avail.pop(idx)
            rem = []
            break

        if strategy == "smallest":
            # Take smallest d in avail
            d = avail.pop(0)
            counts = Counter(u % d for u in rem)
            best_b, best_c = counts.most_common(1)[0]
            chosen.append((d, best_b))
            rem = [u for u in rem if u % d != best_b]
        elif strategy == "best_cover_large_tie":
            # Evaluate top candidates (or all if len(avail) small)
            # Pick d maximizing best_c, tie-break by LARGEST d (save small d for other copies!)
            best_score = (-1, -1, -1, -1)
            for idx, d in enumerate(avail):
                # Quick upper bound: can't beat rem_len
                counts = Counter(u % d for u in rem)
                b, c = counts.most_common(1)[0]
                if c == 0:
                    continue
                # Score: (c, d) -> cover max elements, prefer largest d on tie!
                sc = (c, d, idx, b)
                if sc > best_score:
                    best_score = sc
            c, d, idx, b = best_score
            if c <= 0:
                break
            avail.pop(idx)
            chosen.append((d, b))
            rem = [u for u in rem if u % d != b]
        elif strategy == "ratio":
            # Prefer high c * (d ** 0.3) so we save super-small d unless they really beat larger d
            best_score = (-1.0, -1, -1, -1)
            for idx, d in enumerate(avail):
                counts = Counter(u % d for u in rem)
                b, c = counts.most_common(1)[0]
                sc = (c * (d ** 0.25), d, idx, b)
                if sc > best_score:
                    best_score = sc
            _, d, idx, b = best_score
            avail.pop(idx)
            chosen.append((d, b))
            rem = [u for u in rem if u % d != b]

    return rem, chosen, avail

def run_copy_killer(schedule: list[int], forbid_q2: bool = True, used_init: set = None, strategy: str = "best_cover_large_tie"):
    M = 1
    pp = {}
    U = [0]
    used_q = set(used_init) if used_init else set()
    congs = []

    print(f"\n=== Copy-Killer (forbid_q2={forbid_q2}, strategy={strategy}) ===")
    for step, p in enumerate(schedule):
        if not U:
            break
        e = pp.get(p, 0)
        pe = p ** e
        pe1 = p ** (e + 1)

        if e == 0:
            # Fresh prime p not dividing M!
            # Pool of d | M such that p*d in Q and not used
            divs = get_divisors(pp)
            pool_d = sorted([d for d in divs if (p * d) >= 2 and (not forbid_q2 or p * d != 2) and (p * d) not in used_q and is_prime(2 * p * d + 1)])

            # Kill copies j = 0, 1, ..., p-1 one by one!
            new_U = []
            avail = list(pool_d)
            killed_copies = 0
            for j in range(p):
                if not avail:
                    # No moduli left -> entire copy j survives
                    for u in U:
                        new_U.append(crt2(u, M, j, p))
                    continue
                # Try to kill copy j!
                rem_j, chosen_j, next_avail = cover_subset_with_pool(U, avail, strategy=strategy)
                if not rem_j:
                    # Copy j COMPLETELY KILLED!!
                    killed_copies += 1
                    avail = next_avail
                    for d, b in chosen_j:
                        q = p * d
                        a = crt2(b, d, j, p)
                        congs.append((q, a))
                        used_q.add(q)
                else:
                    # Could not kill copy j completely.
                    # Still apply chosen_j (using all remaining avail) to shrink copy j!
                    avail = next_avail
                    for d, b in chosen_j:
                        q = p * d
                        a = crt2(b, d, j, p)
                        congs.append((q, a))
                        used_q.add(q)
                    for u in rem_j:
                        new_U.append(crt2(u, M, j, p))
            M *= p
            pp[p] = 1
            U = new_U
            dens = len(U) / M
            print(f"Step {step:2d} (fresh *{p:2d}): pool={len(pool_d):4d}, killed {killed_copies:2d}/{p:2d} copies, |U|={len(U):6d}, M={M:12d}, dens={dens:.6e}, congs={len(congs)}")
        else:
            # Existing prime p^e || M -> p^(e+1) || M*p
            # Partition U by residue r0 = u % pe
            # For each r0 in 0..pe-1, its elements split into p lifts: r = r0 + j*pe (mod pe1)
            # New moduli are q = pe1 * d where d | M / pe.
            # Notice each q = pe1 * d can pick ANY r in 0..pe1-1 AND ANY b in 0..d-1!
            # So the p*pe (or specifically, for each r0 present in U, p) sub-slices compete for pool_d!
            other_pp = {k: v for k, v in pp.items() if k != p}
            other_divs = get_divisors(other_pp)
            pool_d = sorted([d for d in other_divs if (pe1 * d) >= 2 and (not forbid_q2 or pe1 * d != 2) and (pe1 * d) not in used_q and is_prime(2 * pe1 * d + 1)])

            # Group U by r0 = u % pe, and lift each to p slices (r0 + j*pe mod pe1)
            slices = []
            by_r0 = {}
            for u in U:
                by_r0.setdefault(u % pe, []).append(u)
            for r0, ulist in by_r0.items():
                for j in range(p):
                    r_mod_pe1 = r0 + j * pe
                    # For elements u in ulist, their lift is u_lift = u + k*M such that u_lift % pe1 == r_mod_pe1
                    # Actually since gcd(M/pe, pe1) == 1, crt2(u % (M//pe), M//pe, r_mod_pe1, pe1) gives the exact lift!
                    M_other = M // pe
                    lifted = [crt2(u % M_other, M_other, r_mod_pe1, pe1) for u in ulist]
                    slices.append((len(lifted), r_mod_pe1, lifted))
            # Sort slices SMALLEST FIRST so we kill the easiest slices completely first!
            slices.sort(key=lambda x: x[0])

            avail = list(pool_d)
            new_U = []
            killed_slices = 0
            M_other = M // pe
            for sz, r_mod_pe1, lifted in slices:
                if not avail:
                    new_U.extend(lifted)
                    continue
                # Notice all u in lifted share u % pe1 == r_mod_pe1.
                # Covering by d | M_other uses u % d!
                rem_s, chosen_s, next_avail = cover_subset_with_pool(lifted, avail, strategy=strategy)
                if not rem_s:
                    killed_slices += 1
                avail = next_avail
                for d, b in chosen_s:
                    q = pe1 * d
                    a = crt2(b, d, r_mod_pe1, pe1)
                    congs.append((q, a))
                    used_q.add(q)
                new_U.extend(rem_s)

            M *= p
            pp[p] = e + 1
            U = new_U
            dens = len(U) / M
            print(f"Step {step:2d} (power *{p:2d}^{e+1}): pool={len(pool_d):4d}, killed {killed_slices:3d}/{len(slices):3d} slices, |U|={len(U):6d}, M={M:12d}, dens={dens:.6e}, congs={len(congs)}")

        if not U:
            print(f"*** COMPLETELY COVERED IN {len(congs)} CONGRUENCES!! max_q={max(q for q,_ in congs)} ***")
            return True, congs, used_q

    return False, congs, used_q

if __name__ == "__main__":
    sched = [2, 3, 2, 3, 5, 2, 7, 3, 2, 5, 11, 2, 13, 3, 7, 17, 19, 23]
    for strat in ["best_cover_large_tie", "smallest", "ratio"]:
        ok, congs, used = run_copy_killer(sched, forbid_q2=True, strategy=strat)
        if ok:
            print("\nNOW TRYING SYSTEM E WITH REMAINING MODULI...")
            okE, congsE, usedE = run_copy_killer(sched, forbid_q2=False, used_init=used, strategy=strat)
            if okE:
                print("\n========================================================")
                print(f"FULL SOLUTION TO ERDOS #273!! O={len(congs)}, E={len(congsE)}, TOTAL={len(congs)+len(congsE)}")
                print("========================================================")
                break
