"""
Experiment Suite 6: Direct Test of Coset-Bias Contraction Case C (Equidistributed Rank Wall!)
Tests Testable Prediction #3 of `additive-energy-self-similar-density-increment`:
  On [-R, R] (R = 25, N = 51 and R = 30, N = 61), sweep the rank constraint
    T(r) <= c * r   for c in [2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0, inf]
  BOTH WITHOUT equidistribution (free modular skew) AND WITH mod-{2,3,4} equidistribution!
  Compare minimum achievable 4-APs and harmonic U^2/U^3 spectra!
"""

import time
import numpy as np
from fourier_u3_mirsky_diagnostics import find_exact_4ap_free_perm, compute_u2_u3_exact, next_prime


def run_rank_sweep(R=25, steps=200_000):
    N = 2 * R + 1
    P = next_prime(3 * N + 2)
    print("=" * 92)
    print(f"RANK CAP vs. MOD-{{2,3,4}} EQUIDISTRIBUTION PHASE TRANSITION ON [-{R}, {R}] (N={N})")
    print("=" * 92)
    print(f"{'c_rank':>7} | {'FREE: 4APs':>10} {'rk':>4} {'U2':>6} {'U3':>6} {'mod3':>5} | {'EQUIDIST: 4APs':>14} {'rk':>4} {'eq':>5} {'U2':>6} {'U3':>6}")
    print("-" * 92)
    for c in [2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0, 100.0]:
        # Free (rank only)
        con_free = "rank" if c < 50 else "none"
        best_f = (10**9, None, 0)
        for rep in range(2):
            p, ap, rk, _, _, _ = find_exact_4ap_free_perm(R, constraint=con_free, c_rank=c, max_steps=steps, seed=100 + int(c*10) + rep)
            if (ap + rk) < best_f[0]:
                best_f = (ap, p, rk)
        ap_f, p_f, rk_f = best_f

        # Equidist + rank
        con_eq = "rank_equidist" if c < 50 else "equidist"
        best_e = (10**9, None, 0, 0.0)
        for rep in range(2):
            p, ap, rk, eq, _, _ = find_exact_4ap_free_perm(R, constraint=con_eq, c_rank=c, max_steps=steps, seed=300 + int(c*10) + rep)
            if (ap + rk + eq) < best_e[0]:
                best_e = (ap, p, rk, eq)
        ap_e, p_e, rk_e, eq_e = best_e

        def quick_spec(perm):
            u2m, u3m = 0.0, 0.0
            for s in range(4):
                sl = perm[(s * N) // 4 : ((s + 1) * N) // 4]
                ind = np.zeros(N)
                for x in sl:
                    ind[x + R] = 1.0
                st = compute_u2_u3_exact(ind - np.mean(ind), P)
                u2m = max(u2m, st["u2_norm"])
                u3m = max(u3m, st["u3_norm"])
            # mod-3 bias on first half
            half = perm[:N // 2]
            c3 = [0, 0, 0]
            for x in half:
                c3[x % 3] += 1
            b3 = max(abs(v / len(half) - 1 / 3) for v in c3)
            return u2m, u3m, b3

        u2f, u3f, b3f = quick_spec(p_f)
        u2e, u3e, _ = quick_spec(p_e)
        c_lbl = f"{c:7.1f}" if c < 50 else "    inf"
        print(f"{c_lbl} | {ap_f:10d} {rk_f:4d} {u2f:6.3f} {u3f:6.3f} {b3f:5.3f} | {ap_e:14d} {rk_e:4d} {eq_e:5.1f} {u2e:6.3f} {u3e:6.3f}")


if __name__ == "__main__":
    run_rank_sweep(R=25, steps=180_000)
