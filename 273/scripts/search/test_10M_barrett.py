"""Test Barrett-accelerated flat BLS at M = 10,810,800 (2^4 * 3^3 * 5^2 * 7 * 11 * 13)
on K_E (4k+1 prime) and System O without q=6!
"""
import time
from test_KE_and_order import solve_flat_custom, solve_sparse_custom
from hierarchical_bls import is_prime, get_divisors
from solve_complete_273 import build_adaptive_cover_tree

def run_test_10M(name, prime_pred, forbid, ext_primes):
    print(f"\n================ {name} at M0 = 10,810,800 ================", flush=True)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1, 13: 1}
    M = 10_810_800
    qs = sorted([q for q in get_divisors(pp) if q >= 2 and q not in forbid and prime_pred(q)])
    U, congs = solve_flat_custom(M, qs, n_workers=8, max_sweeps=80)
    used = set(qs) | set(forbid)
    for p in ext_primes:
        if not U or len(U) * p > 600_000:
            if U:
                print(f"  Stopping before *{p}: N={len(U)*p:,}")
            break
        pp_try = dict(pp)
        pp_try[p] = pp_try.get(p, 0) + 1
        pe = p ** pp_try[p]
        new_qs = sorted([q for q in get_divisors(pp_try) if q % pe == 0 and q >= 2 and q not in used and prime_pred(q)])
        U, M, pp, new_c = solve_sparse_custom(U, M, pp, p, new_qs, n_workers=12, max_sweeps=200)
        congs.extend(new_c)
        used |= {q for q, _ in new_c}
    if not U:
        tree, pruned, nc, lc = build_adaptive_cover_tree(congs)
        S_u = sum(1.0 / q for q, _ in pruned)
        print(f"*** {name} SOLVED!! pruned={len(pruned)}, tree={nc:,}, S={S_u:.4f} ***", flush=True)
        return pruned
    return None

if __name__ == "__main__":
    run_test_10M("System O (forbid {2, 6})", lambda q: is_prime(2 * q + 1), {2, 6}, [3, 2, 7, 2, 17, 5, 23])
    run_test_10M("K_E (4k+1 prime, all even q)", lambda k: is_prime(4 * k + 1), set(), [3, 2, 7, 2, 17, 5, 23])
