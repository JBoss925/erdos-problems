module

public import Erdos195.CommonCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- The affine grid of step ⌊x/65⌋−i−1 through coefficient 65 at x. -/
def gridPoint (x : ℤ) (i : ℕ) (a : ℤ) : ℤ := x + (x/65 - (i : ℤ) - 1)*(a-65)

/-- Uniform error bounds for replacing the magnitude of a grid point
by its step times the magnitude of the coefficient. -/
private theorem grid_estimates {W : ℕ} {M x : ℤ} (hm : 0 ≤ M)
    (hx : 100000*((W : ℤ)+M+1) < x) {i : ℕ} (hi : i < W) (a : ℤ) :
    (x/65-W)*|a| - (65*W+65) ≤ |gridPoint x i a| ∧
    |gridPoint x i a| ≤ (x/65)*|a| + (65*W+65) := by
  let t := x/65 - (i : ℤ) - 1
  let u := x-65*t
  have h₁ : x/65 - W ≤ t := by unfold t; omega
  have h₂ : t ≤ x/65 := by unfold t; omega
  have ht : 0 < t := by omega
  have hu : |u| ≤ (65*W+65 : ℤ) := by unfold u t; apply abs_le.mpr; omega
  have he : gridPoint x i a = t*a+u := by unfold gridPoint u t; ring
  rw [he]
  have up := abs_add_le (t*a) u
  have low := abs_sub (t*a+u) u
  rw [abs_mul, abs_of_pos ht] at up
  rw [add_sub_cancel_right, abs_mul, abs_of_pos ht] at low
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₁ (abs_nonneg a)]
  · linarith [mul_le_mul_of_nonneg_right h₂ (abs_nonneg a)]

/-- A radial gap between coefficients survives even when the two
coordinates are sampled on different grids in the same window. -/
theorem grid_geometry {W : ℕ} {M x : ℤ} (hm : 0 ≤ M)
    (hx : 100000*((W : ℤ)+M+1) < x) {i j : ℕ} (hi : i < W) (hj : j < W)
    {a b : ℤ} (_ha : |a| ≤ 390) (hb : |b| ≤ 390) (gap : 4*|a| < |b|) :
    4 * |gridPoint x i a| + M < |gridPoint x j b| := by
  have hq : 1000*((W : ℤ)+M+1) < x/65 := by omega
  have h := mul_le_mul_of_nonneg_left (show 4*|a|+1 ≤ |b| by omega)
    (show 0 ≤ x/65 by omega)
  have hb' := mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg W)
  linarith [(grid_estimates hm hx hi a).2, (grid_estimates hm hx hj b).1,
    Int.natCast_nonneg W]

/-- Coefficients outside the record radius give points of strictly
larger magnitude, including on the opposite ray. -/
theorem grid_outside {W : ℕ} {M x : ℤ} (hm : 0 ≤ M)
    (hx : 100000*((W : ℤ)+M+1) < x) {i : ℕ} (hi : i < W)
    {b : ℤ} (hb : 65 < |b|) : x < |gridPoint x i b| := by
  have h : x < (x/65-W)*66 - (65*W+65) := by omega
  have h' := mul_le_mul_of_nonneg_left (show 66 ≤ |b| by omega)
    (show 0 ≤ x/65 - W by omega)
  exact h.trans_le ((sub_le_sub h' le_rfl).trans
    (grid_estimates hm hx hi b).1)

end Erdos195
