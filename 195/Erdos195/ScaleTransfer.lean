module

public import Erdos195.BoundedRatioAndBase3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos195

/-- A strict comparison of real slopes survives flooring after sufficiently
large integer dilations. -/
theorem floor_scale_lt {a b c : ℝ} (hc : 0 < c) (h : c*a < b) :
    ∀ᶠ x : ℤ in Filter.atTop, c * (⌊a*(x : ℝ)⌋ : ℤ) < (⌊b*(x : ℝ)⌋ : ℤ) := by
  obtain ⟨N, hN⟩ := exists_int_gt (1 / (b - c*a))
  filter_upwards [Filter.eventually_ge_atTop N] with x hx
  have hNx : (N : ℝ) ≤ x := by exact_mod_cast hx
  have hg := (div_lt_iff₀ (sub_pos.mpr h)).mp (hN.trans_le hNx)
  linarith [mul_le_mul_of_nonneg_left (Int.floor_le (a*x)) hc.le,
    Int.lt_floor_add_one (b*x)]

/-- The companion comparison with the multiplier on the right. -/
theorem floor_lt_scale {a b c : ℝ} (hc : 0 < c) (h : a < c*b) :
    ∀ᶠ x : ℤ in Filter.atTop, (⌊a*(x : ℝ)⌋ : ℤ) < c * (⌊b*(x : ℝ)⌋ : ℤ) := by
  filter_upwards [floor_scale_lt (inv_pos.mpr hc) ((inv_mul_lt_iff₀ hc).mpr h)] with x hx
  exact (inv_mul_lt_iff₀ hc).mp hx

/-- A property propagating through an open interval of scale factors also
propagates through any fixed number of iterations of an interior factor.
Floor each power separately to keep the accumulated error below one. -/
theorem scale_transfer {P : ℤ → Prop} {u v p : ℝ} (hu : 0 < u) (hp : u < p)
    (hpv : p < v)
    (step : ∀ x y : ℤ, 0 < x → u*x < (y : ℝ) → (y : ℝ) < v*x → P x → P y)
    (k : ℕ) : ∀ᶠ x : ℤ in Filter.atTop, P x → P ⌊p^k * (x : ℝ)⌋ := by
  have hp0 := hu.trans hp
  have hv := hp0.trans hpv
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < p^k := pow_pos hp0 k
    have hlo : u * p^k < p^(k+1) := by
      rw [pow_succ']
      exact mul_lt_mul_of_pos_right hp hk
    have hhi : p^(k+1) < v * p^k := by
      rw [pow_succ']
      exact mul_lt_mul_of_pos_right hpv hk
    filter_upwards [ih, floor_scale_lt hu hlo, floor_lt_scale hv hhi,
      floor_scale_lt zero_lt_one (show (1 : ℝ)*0 < p^k by simpa using hk)]
      with x hx hl hh hx0
    intro hP
    exact step _ _ (by simpa using hx0) hl hh (hx hP)

end Erdos195
