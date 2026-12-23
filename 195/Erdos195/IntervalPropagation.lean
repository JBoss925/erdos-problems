module

public import Erdos195.RecordReduction
public import Erdos195.TailRecord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Erdos195

/-- The listing puts x before the entire interval (Ax,Bx). -/
def LeadsInterval (f : ℕ ≃ ℤ) (A B : ℝ) (x : ℤ) : Prop :=
  ∀ b : ℤ, A*x < (b : ℝ) → (b : ℝ) < B*x → f.symm x < f.symm b

/-- A comparison with the fourth point forces the middle step to reverse. -/
theorem leads_of_fourth {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C A B : ℝ} (hr : BoundedRatio f C 0) (hc : 0 < C)
    (ha : 0 < A) (hb : B < 1/2) (hgap : C*(1-2*A) < A)
    {x : ℤ} (hx : 0 < x)
    (last : ∀ b : ℤ, A*x < (b : ℝ) → (b : ℝ) < B*x →
      f.symm x < f.symm (2*x-b)) : LeadsInterval f A B x := by
  intro b lo hi
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hb' := mul_lt_mul_of_pos_right hb hx'
  have hb0 := (mul_pos ha hx').trans lo
  have first : f.symm (2*b-x) < f.symm b := by
    apply hr
    push_cast
    rw [abs_of_neg (by linarith : 2*(b : ℝ)-x < 0), abs_of_pos hb0]
    linarith [mul_lt_mul_of_pos_right hgap hx', mul_lt_mul_of_pos_left lo hc]
  have hne : x ≠ b := by
    intro he
    subst b
    linarith
  rcases lt_or_gt_of_ne (f.symm.injective.ne hne) with h | h
  · exact h
  · exact (lt_asymm (last b lo hi) (closed_three_ap_law hno first h (by ring))).elim

/-- An interval of reversed comparisons propagates to a smaller open range of scales. -/
theorem leads_interval_step {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C A B : ℝ} (hr : BoundedRatio f C 0) (hc : 0 < C)
    (ha : 0 < A) (hb : B < 1/2) (hgap : C*(1-2*A) < A)
    (hab : A < B) (hsmall : C*B+A < 2)
    (x y : ℤ) (hx : 0 < x) (lo : A/(2-B)*x < (y : ℝ))
    (hi : (y : ℝ) < B/(2-A)*x) (lead : LeadsInterval f A B x) :
    LeadsInterval f A B y := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hB : 0 < 2-B := by linarith
  have hA : 0 < 2-A := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hB] at lo
  rw [div_mul_eq_mul_div, lt_div_iff₀ hA] at hi
  have hy : (0 : ℝ) < y := pos_of_mul_pos_left ((mul_pos ha hx').trans lo) hB.le
  have hyx : f.symm y < f.symm x := by
    apply hr
    rw [abs_of_pos hx', abs_of_pos hy, add_zero]
    apply lt_of_mul_lt_mul_right _ hA.le
    linarith [mul_lt_mul_of_pos_left hi hc, mul_lt_mul_of_pos_right hsmall hx']
  apply leads_of_fourth hno hr hc ha hb hgap (by exact_mod_cast hy)
  intro b h₁ h₂
  exact hyx.trans (lead (2*y-b) (by push_cast; linarith) (by push_cast; linarith))

/-- The two strict interval constraints are compatible up to the positive
root of C² - 3C - 2. -/
theorem propagation_parameters {C : ℝ} (hc : 3 < C) (hC : C < (3 + Real.sqrt 17)/2) :
    ∃ A B : ℝ, 0 < A ∧ A < B ∧ B < 1/2 ∧ C*(1-2*A) < A ∧ C*B+A < 2 ∧
      A/(2-B) < B/(2-A) := by
  have h1 : 0 < 2*C+1 := by linarith
  have h2 : 0 < C+1 := by linarith
  have hp : C^2 < 3*C+2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17),
      mul_pos (show 0 < 3 + Real.sqrt 17 - 2*C by linarith)
        (show 0 < 2*C-3 + Real.sqrt 17 by linarith [Real.sqrt_nonneg 17])]
  have hlt : C/(2*C+1) < 2/(C+1) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  obtain ⟨A,hA,hA'⟩ := exists_between hlt
  obtain ⟨B,hB,hB'⟩ := exists_between hA'
  have ha : 0 < A := lt_trans (div_pos (by linarith) h1) hA
  have hb : B < 1/2 := hB'.trans ((div_lt_div_iff₀ h2 (by norm_num)).mpr (by linarith))
  refine ⟨A,B,ha,hB,hb,?_,?_,?_⟩
  · linarith [(div_lt_iff₀ h1).mp hA]
  · linarith [(lt_div_iff₀ h2).mp hB']
  · rw [div_lt_div_iff₀ (by linarith : 0 < 2-B) (by linarith : 0 < 2-A)]
    nlinarith [mul_pos (sub_pos.mpr hB) (show 0 < 2-A-B by linarith)]

end Erdos195
