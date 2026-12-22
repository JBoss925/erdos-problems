"""
Single razor-sharp shot at breaking limsup T_f(r)/r >= 3.00000 unconditionally!
Extends our winning R=16 minimax vector w=[6,6,3,3,1,1,1,1] (84/87 = 2.96552)
by ONE scale (r=10, w=1 -> sum(wr) = 97) on R=18 (and if fast, r=11 -> sum(wr) = 108)!
"""

import time
from pysat.examples.rc2 import RC2
from wave3_coset_past_300 import build_wcnf_with_vars


if __name__ == "__main__":
    for r_max in [10, 11]:
        sc = list(range(2, r_max + 1))
        w = [6, 6, 3, 3] + [1] * (len(sc) - 4)
        twr = sum(wi * ri for wi, ri in zip(w, sc))
        wcnf, var, cut_var, halo_vars = build_wcnf_with_vars(18, sc, w, halo_mult=3)
        t0 = time.time()
        with RC2(wcnf, solver="cadical195") as rc2:
            model = rc2.compute()
            cost = rc2.cost
        dt = time.time() - t0
        bound = 2.0 + cost / twr
        print(f"  R=18 sc=2..{r_max} w={w} | B={cost}/{twr} => limsup >= {bound:.5f} ({dt:.2f}s)", flush=True)
        if dt > 90.0:
            break
