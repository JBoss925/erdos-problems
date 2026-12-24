module

public import Erdos195.PrimeCuts
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos195

/-- Integer threshold for a square-root-of-two gap with additive slack. -/
noncomputable def rootGap (K : ℕ) (x : ℤ) : ℤ := ⌊Real.sqrt 2 * x⌋ + K

theorem root_upper (K : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    1000*rootGap K x ≤ 1415*x + 1000*K := by
  have h : 1000*Real.sqrt 2 ≤ 1415 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have he : (rootGap K x : ℝ) ≤ Real.sqrt 2 * x + K := by
    unfold rootGap
    push_cast
    exact add_le_add_left (Int.floor_le _) _
  have hr : 1000*(rootGap K x : ℝ) ≤ 1415*x + 1000*K := by
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (x : ℝ) by positivity)]
  exact_mod_cast hr

theorem root_lower (K : ℕ) {x : ℤ} (hx : 0 ≤ x) :
    1414*x + 1000*K ≤ 1000*rootGap K x + 1000 := by
  have h : 1414 ≤ 1000*Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hr : 1414*(x : ℝ) + 1000*K ≤ 1000*(rootGap K x : ℝ) + 1000 := by
    unfold rootGap
    push_cast
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (x : ℝ) by positivity),
      Int.lt_floor_add_one (Real.sqrt 2 * x)]
  exact_mod_cast hr

theorem root_comp (K : ℕ) {x y : ℤ} (h : x ≤ rootGap K y + 10) :
    rootGap K x ≤ 2*y + 3*K + 20 := by
  have le : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (x : ℝ) ≤ (rootGap K y : ℝ) + 10 := by exact_mod_cast h
  unfold rootGap at h'
  push_cast at h'
  have aux := mul_le_mul_of_nonneg_left
    (show (x : ℝ) ≤ Real.sqrt 2 * y + K + 10 by linarith [Int.floor_le (Real.sqrt 2 * y)])
    (Real.sqrt_nonneg 2)
  rw [mul_add,mul_add,← mul_assoc,Real.mul_self_sqrt (by norm_num)] at aux
  have hr : (rootGap K x : ℝ) ≤ 2*y + 3*K + 20 := by
    unfold rootGap
    push_cast
    linarith [Int.floor_le (Real.sqrt 2 * x), mul_le_mul_of_nonneg_right le (Nat.cast_nonneg K)]
  exact_mod_cast hr

/-- Choose the intermediate point in the required parity, using the
exact composition bound near the upper end of its permitted interval. -/
theorem root_pair (K : ℕ) {b u : ℤ} (hb : 1000*((K : ℤ)+10) < |b|)
    (hu : 2*|u| ≤ |b|-100*((K:ℤ)+10)+4) :
    ∃ t : ℤ, t%2 = b%2 ∧ 700*|b| ≤ 1000*t ∧ 1000*t ≤ 710*|b| ∧
      rootGap K |u| < t ∧ rootGap K t < |b| := by
  let z := max (7*|b|/10 + 1) (rootGap K |u| + 1)
  let t := z + (b-z)%2
  have ht : z ≤ t ∧ t ≤ z+1 ∧ t%2 = b%2 := by unfold t; omega
  have l := root_upper K (abs_nonneg u)
  have hz : 700*|b| ≤ 1000*t ∧ 1000*t ≤ 710*|b| ∧ rootGap K |u| < t := by
    unfold z at ht
    omega
  refine ⟨t,ht.2.2,hz.1,hz.2.1,hz.2.2,?_⟩
  by_cases h : t ≤ rootGap K |u| + 10
  · have := root_comp K h
    omega
  have := root_upper K (show 0 ≤ t by omega)
  unfold z at ht
  omega

end Erdos195
