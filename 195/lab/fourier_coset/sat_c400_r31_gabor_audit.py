"""
Exact Cross-Track Gabor STFT, Fourier U^2, Gowers U^3, Half-Ray Soliton, and Mirsky Poset
Audit of #198's EXACT SAT Multi-Scale Cut Survivors:
  1. c = 4.00, R = 31 (near-extinction linear-rank survivor: R*(4.00) = 32!)
  2. c = 4.50, R = 35 (linear-rank survivor)
  3. g(r) = 2 * r * log2(r + 2), R = 35 (superlinear survivor)
"""

import math
import os
import sys
import numpy as np

sys.path.insert(0, os.path.abspath("195/lab/sat_tworay"))
from attack_c_multiscale_cut import solve_multiscale_cut, inspect_model_ranks
from wave3_soliton_gabor_and_x13_bridge import full_spectral_report, gabor_stft_audit


def audit_sat_model(label, R, g_fn):
    scales = [r for r in range(1, R) if g_fn(r) < 2 * R]
    sat, model, var, _, _, _, tb, ts, _ = solve_multiscale_cut(R, g_fn, scales=scales)
    assert sat and model is not None, f"Expected SAT for {label}"
    seq, max_ratio, _ = inspect_model_ranks(R, model, var, g_fn)
    print(f"\n>>> Solved {label} in {ts:.2f}s (max empirical T(r)/r = {max_ratio:.3f})")
    full_spectral_report(label, seq, R)
    gab = gabor_stft_audit(seq, R, L_win=max(10, (2 * R + 1) // 5))
    print(f"  Gabor & Half-Ray Audit (L={max(10,(2*R+1)//5)}):")
    print(f"    mod-2: glob={gab['glob_q2']:.3f}, sideband={gab['sideband_2']:.3f} (eta={gab['eta_2']:.4f}), max_loc={gab['max_loc_q2']:.3f} | hr_neg={gab['hr_neg_q2']:+.3f}, hr_pos={gab['hr_pos_q2']:+.3f}")
    print(f"    mod-3: glob={gab['glob_q3']:.3f}, sideband={gab['sideband_3']:.3f} (eta={gab['eta_3']:.4f}), max_loc={gab['max_loc_q3']:.3f}")
    # Also print exact 4-slice spatial code to compare against our Whack-a-Mole soliton!
    N = len(seq)
    pos = {x: t for t, x in enumerate(seq)}
    code = "".join(str(min(3, (pos[x] * 4) // N)) for x in range(-R, R + 1))
    print(f"  4-slice spatial code (x=-{R}..+{R}):\n    {code}")


if __name__ == "__main__":
    audit_sat_model("#198 Exact SAT Linear-Rank Survivor (c=4.00, R=31)", 31, lambda r: int(math.floor(4.00 * r)))
    audit_sat_model("#198 Exact SAT Linear-Rank Survivor (c=4.50, R=35)", 35, lambda r: int(math.floor(4.50 * r)))
    audit_sat_model("#198 Exact SAT Superlinear Survivor (2r log2(r+2), R=35)", 35, lambda r: int(math.floor(2.0 * r * math.log2(r + 2))))
