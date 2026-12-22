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

def run_distortion_solver(schedule: list[int], target_chain: list[tuple[int, int]], forbid_q2: bool = True, used_init: set = None):
    """
    At each step, extend M by p in schedule.
    When assigning each new modulus q = p^(e+1) * d:
    Instead of uniform greedy, weight every uncovered u in U by how close it is to being eliminated!
    Specifically, given an ordered list of target_chain = [(m_1, keep_r_1), (m_2, keep_r_2), ...]:
    we give MASSIVE priority to killing elements that VIOLATE the earliest not-yet-satisfied condition!
    Once ALL elements of U satisfy u % m_k == keep_r_k, that condition is LOCKED IN FOREVER
    (every future lift automatically inherits u % m_k == keep_r_k!!), and we move to k+1!
    """
    M = 1
    pp = {}
    U = [0]
    used_q = set(used_init) if used_init else set()
    congs = []

    print(f"\n=== Distortion-Amplification Solver (forbid_q2={forbid_q2}) ===")
    for step, p in enumerate(schedule):
        if not U:
            break
        # Lift U mod M -> mod M*p
        new_U = []
        for u in U:
            for j in range(p):
                new_U.append(u + j * M)
        M *= p
        pp[p] = pp.get(p, 0) + 1
        U = new_U

        # Find new q | M with p^(pp[p]) | q
        divs = get_divisors(pp)
        pe = p ** pp[p]
        new_qs = sorted([q for q in divs if q % pe == 0 and q >= 2 and (not forbid_q2 or q != 2) and q not in used_q and is_prime(2 * q + 1)])

        # For each new q, pick residue a mod q targeting the active kill-set!
        for q in new_qs:
            if not U:
                break
            # Find the FIRST (m_t, keep_r) in target_chain where M % m_t == 0 and some u in U has u % m_t != keep_r
            # Actually, even better: dynamically choose WHICH residue mod m_t to KEEP (the one with MOST elements, or fixed)!
            # Wait: let's compute the priority tier of each u in U!
            # Tier 0 (highest priority to KILL): violates earliest unsatisfied target (m_t, keep_r)
            active_target = None
            for (m_t, keep_r) in target_chain:
                if M % m_t == 0:
                    if keep_r is None:
                        # Dynamically pick the residue mod m_t with the LARGEST count in U to KEEP, kill all others!
                        c_t = Counter(u % m_t for u in U)
                        if len(c_t) > 1:
                            keep_val = c_t.most_common(1)[0][0]
                            active_target = (m_t, keep_val)
                            break
                    else:
                        if any(u % m_t != keep_r for u in U):
                            active_target = (m_t, keep_r)
                            break

            if active_target is not None:
                m_t, keep_val = active_target
                # Primary score: number of target-violators killed; secondary: total U killed!
                # Wait: if q does NOT hit any violators with big count, still pick max (violators_killed, total_killed)
                viol_counts = Counter()
                tot_counts = Counter()
                for u in U:
                    r = u % q
                    tot_counts[r] += 1
                    if u % m_t != keep_val:
                        viol_counts[r] += 1
                if viol_counts:
                    # Pick r maximizing (viol_counts[r], tot_counts[r])
                    best_a = max(tot_counts.keys(), key=lambda r: (viol_counts[r], tot_counts[r]))
                else:
                    best_a = tot_counts.most_common(1)[0][0]
            else:
                tot_counts = Counter(u % q for u in U)
                best_a = tot_counts.most_common(1)[0][0]

            congs.append((q, best_a))
            used_q.add(q)
            U = [u for u in U if u % q != best_a]

        # Check which prime powers are LOCKED (unique residue in U!)
        locked = []
        for pr, ex in sorted(pp.items()):
            for k in range(ex, 0, -1):
                pk = pr ** k
                if U:
                    r0 = U[0] % pk
                    if all(u % pk == r0 for u in U):
                        locked.append(f"{r0} mod {pk}")
                        break
        dens = len(U) / M
        print(f"Step {step:2d} (*{p:2d}): M={M:12d}, new_Q={len(new_qs):4d}, |U|={len(U):6d}, dens={dens:.3e}, locked=[{', '.join(locked)}]")
        if not U:
            print(f"*** SOLVED!! Total congs={len(congs)}, max_p={2*max(q for q,_ in congs)+1} ***")
            return True, congs, used_q

    return False, congs, used_q

if __name__ == "__main__":
    # Let's test locking 0 mod 2, then 2 mod 3, then 0 mod 4, then mod 9, mod 5, mod 8, mod 7, ...
    # Using keep_r = None lets it dynamically pick the heaviest residue to keep, OR we can fix (2, 0), (3, 2)!
    sched = [2, 3, 2, 3, 5, 2, 7, 2, 3, 5, 11, 2, 13, 3, 7, 17]
    targets_fixed = [
        (2, 0),    # kill ALL odd numbers first!
        (3, 2),    # then kill 1 mod 3 -> ONLY 2 mod 6 survives!
        (4, 0),    # then kill 2 mod 4 -> ONLY 8 mod 12 survives!
        (9, None), # collapse mod 9 -> ONLY 1 class mod 36 survives!
        (5, None), # collapse mod 5 -> ONLY 1 class mod 180 survives!
        (8, None), # collapse mod 8 -> ONLY 1 class mod 360 survives!
        (7, None), # collapse mod 7 -> ONLY 1 class mod 2520 survives!
        (16, None),
        (27, None),
        (25, None),
        (11, None),
        (32, None),
        (13, None),
    ]
    run_distortion_solver(sched, targets_fixed, forbid_q2=True)
