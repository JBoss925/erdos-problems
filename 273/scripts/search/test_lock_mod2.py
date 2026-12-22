"""Test Stage-by-Stage Exact Locking (Cascade Distortion) in BLS!

Step 1: At M = 831,600, put weight 500 on (1 mod 2), weight 1 on (0 mod 2).
  Verify if (1 mod 2) hits EXACT ZERO (0) right at M = 831,600 for:
    (a) System O \ {2, 6}
    (b) System O \ {2, 6, 14}
    (c) System O \ {2, 6, 8}
    (d) K_E (4k+1 prime)
Step 2: Once (1 mod 2) = 0, ALL surviving elements satisfy x == 0 (mod 2) -> EVERY future even modulus
  gets a 2x boost! Now put weight 500 on the smaller of (1 mod 3, 2 mod 3) in weighted sparse BLS!
"""
import ctypes
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import is_prime, get_divisors
from test_distortion_bls import solve_weighted_flat


def test_lock_mod2(name, prime_pred, forbid, w_odd=500):
    print(f"\n================ {name} (w_odd={w_odd}) ================", flush=True)
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M = 831_600
    qs = sorted([q for q in get_divisors(pp) if q >= 2 and q not in forbid and prime_pred(q)])
    idx = np.arange(M, dtype=np.uint32)
    bw = np.ones(M, dtype=np.uint32)
    bw[(idx % 2) == 1] = w_odd
    U, congs = solve_weighted_flat(M, qs, bw, n_workers=12, max_sweeps=300)
    n_odd = sum(1 for u in U if u % 2 == 1)
    n_even = len(U) - n_odd
    print(f"  RESULT: n_odd={n_odd}, n_even={n_even} (dens_in_even={n_even/(M//2):.4f})", flush=True)
    return U, congs


if __name__ == "__main__":
    test_lock_mod2("System O \\ {2, 6}", lambda q: is_prime(2*q+1), {2, 6}, w_odd=500)
    test_lock_mod2("System O \\ {2, 6, 14}", lambda q: is_prime(2*q+1), {2, 6, 14}, w_odd=500)
    test_lock_mod2("K_E (4k+1 prime)", lambda k: is_prime(4*k+1), set(), w_odd=500)
