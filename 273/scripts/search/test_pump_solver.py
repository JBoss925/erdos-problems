import math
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

def primes_up_to(n: int) -> list[int]:
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i*i::i] = [False] * len(sieve[i*i::i])
    return [i for i, v in enumerate(sieve) if v]

SMALL_PRIMES = primes_up_to(200)

def avail_moduli_for_split(pp: dict, p: int, used_q: set, forbid_q2: bool) -> list[int]:
    """Return unused q in Q of the form p^(e+1) * d where d | M / p^e."""
    e = pp.get(p, 0)
    pe1 = p ** (e + 1)
    other_pp = {k: v for k, v in pp.items() if k != p}
    other_divs = get_divisors(other_pp)
    res = []
    for d in other_divs:
        q = pe1 * d
        if q < 2 or (forbid_q2 and q == 2) or q in used_q:
            continue
        if is_prime(2 * q + 1):
            res.append(q)
    res.sort()
    return res

def kill_leaf(u: int, M: int, pp: dict, used_q: set, forbid_q2: bool, max_steps: int = 40):
    """
    Attempt to completely cover the residue class u (mod M) by pumping one prime p at a time:
    - If some prime p has >= p available moduli, pick the smallest such p -> KILL ALL p LIFTS! DONE!
    - Otherwise, pick a prime p with >= p - 1 available moduli (preferring small p that grows D(M) most,
      i.e., smallest current exponent or fresh prime!) -> kill p-1 lifts, keep 1 surviving lift mod p*M!
    Returns (success, list_of_(q, a), tree_steps)
    """
    cur_u = u
    cur_M = M
    cur_pp = dict(pp)
    local_used = set()
    congs = []
    steps = []

    for step in range(max_steps):
        # First check if ANY prime p can kill all p lifts immediately!
        best_kill = None
        for p in SMALL_PRIMES:
            avail = avail_moduli_for_split(cur_pp, p, used_q | local_used, forbid_q2)
            if len(avail) >= p:
                # Choose smallest p (fewest congruences!)
                best_kill = (p, avail[:p])
                break
        if best_kill is not None:
            p, qs = best_kill
            # Cover cur_u + j * cur_M (mod p * cur_M) for j = 0..p-1 using qs[j]
            branch_congs = []
            for j in range(p):
                lift_u = cur_u + j * cur_M
                q = qs[j]
                a = lift_u % q
                congs.append((q, a))
                branch_congs.append((q, a))
                local_used.add(q)
            steps.append(("kill", p, cur_M, cur_u, branch_congs))
            return True, congs, steps

        # Otherwise, find all primes p with >= p - 1 available moduli to pump 1 -> 1!
        candidates = []
        for p in SMALL_PRIMES:
            if p > 37:
                break
            avail = avail_moduli_for_split(cur_pp, p, used_q | local_used, forbid_q2)
            if len(avail) >= p - 1:
                e = cur_pp.get(p, 0)
                # Divisor growth factor is (e + 2) / (e + 1), cost is p - 1 moduli
                growth = (e + 2) / (e + 1)
                # Score: prefer high growth per modulus spent, and small p!
                score = (growth - 1.0) / (p - 1)
                candidates.append((score, -p, p, avail[:p-1]))
        if not candidates:
            return False, [], []
        candidates.sort(reverse=True)
        _, _, p, qs = candidates[0]
        # Kill lifts j = 0..p-2, survive j = p-1 (arbitrary!)
        branch_congs = []
        for j in range(p - 1):
            lift_u = cur_u + j * cur_M
            q = qs[j]
            a = lift_u % q
            congs.append((q, a))
            branch_congs.append((q, a))
            local_used.add(q)
        steps.append(("pump", p, cur_M, cur_u, branch_congs, p - 1))
        cur_u = cur_u + (p - 1) * cur_M
        cur_M *= p
        cur_pp[p] = cur_pp.get(p, 0) + 1

    return False, [], []

def solve_system(name: str, init_schedule: list[int], global_used_q: set, forbid_q2: bool):
    print(f"\n================ SOLVING {name} (forbid_q2={forbid_q2}) ================")
    M = 1
    pp = {}
    uncovered = [0]
    used_q = set(global_used_q)
    congruences = []

    for p in init_schedule:
        new_unc = []
        for u in uncovered:
            for j in range(p):
                new_unc.append(u + j * M)
        M *= p
        pp[p] = pp.get(p, 0) + 1
        uncovered = new_unc

        divs = get_divisors(pp)
        pe = p ** pp[p]
        new_qs = [q for q in divs if q % pe == 0 and q >= 2 and (not forbid_q2 or q != 2) and q not in used_q and is_prime(2 * q + 1)]
        new_qs.sort()
        for q in new_qs:
            if not uncovered:
                break
            counts = Counter(u % q for u in uncovered)
            best_a, best_c = counts.most_common(1)[0]
            if best_c > 0:
                congruences.append((q, best_a))
                used_q.add(q)
                uncovered = [u for u in uncovered if u % q != best_a]
    print(f"After init schedule {init_schedule}: M={M} ({pp}), initial congs={len(congruences)}, surviving leaves={len(uncovered)}")

    # Now kill each surviving leaf one by one!
    # Bonus: after killing a leaf, check if its congruences also killed any other surviving leaves!
    remaining = list(uncovered)
    killed_count = 0
    while remaining:
        u = remaining.pop(0)
        ok, leaf_congs, steps = kill_leaf(u, M, pp, used_q, forbid_q2, max_steps=60)
        if not ok:
            print(f"FAILED on leaf u={u} (mod {M}) after killing {killed_count} leaves, {len(remaining)} left!")
            return False, congruences, used_q
        for q, a in leaf_congs:
            congruences.append((q, a))
            used_q.add(q)
        killed_count += 1
        # Check if any remaining leaves mod M are ALREADY covered by any (q, a) with q | M? (none, since new q do not divide M)
        if killed_count % 5 == 0 or not remaining:
            max_q = max(q for q, _ in congruences)
            print(f"  Killed leaf #{killed_count} (rem={len(remaining)}), total congs={len(congruences)}, max_p={2*max_q+1}, last_steps={len(steps)}")

    max_q = max(q for q, _ in congruences)
    print(f"SUCCESS for {name}!! Total congruences = {len(congruences)}, max_p = {2*max_q+1} ({(2*max_q+1).bit_length()} bits)")
    return True, congruences, used_q

if __name__ == "__main__":
    # Try tiny init schedule first!
    for sched in [
        [2, 3, 2, 3],           # M=36
        [2, 3, 2, 3, 5],        # M=180
        [2, 3, 2, 3, 5, 2],     # M=360
    ]:
        ok_O, congs_O, used_after_O = solve_system(f"System O (sched={sched})", sched, set(), forbid_q2=True)
        if ok_O:
            ok_E, congs_E, used_after_E = solve_system(f"System E (sched={sched})", sched, used_after_O, forbid_q2=False)
            if ok_E:
                print("\n*** BOOM!! FULL ERDŐS #273 SOLUTION FOUND!! ***")
                print(f"System O: {len(congs_O)} congs, System E: {len(congs_E)} congs, TOTAL: {len(congs_O) + len(congs_E)} congs")
                max_p = max(2*q+1 for q, _ in congs_O + congs_E)
                print(f"Max prime p = {max_p} ({max_p.bit_length()} bits)")
                break
