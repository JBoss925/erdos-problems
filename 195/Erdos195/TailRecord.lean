module

public import Erdos195.BoundedRatioAndBase3
public import Erdos195.ForcedDigraph
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- At the first entry x in a positive tail, every b < x forces an inversion
on one of the first two steps of (2b-x, b, x, 2x-b). -/
theorem tail_record_inversions {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (N : ℤ) :
    ∃ x : ℤ, N ≤ x ∧ ∀ b : ℤ, b < x →
      f.symm b ≤ f.symm (2*b-x) ∨ f.symm x ≤ f.symm b := by
  classical
  have hex : ∃ n : ℕ, N ≤ f n := ⟨f.symm N, by simp⟩
  let n := Nat.find hex
  have hx : N ≤ f n := Nat.find_spec hex
  refine ⟨f n, hx, ?_⟩
  intro b hb
  by_contra! h
  have he := closed_three_ap_law hno h.1 h.2 (by ring)
  rw [f.symm_apply_apply] at he
  apply Nat.find_min hex he
  rw [f.apply_symm_apply]
  omega

/-- No multiplicative bound below the silver ratio, even with additive slack.
Choose b near r*x where r = √2 - 1, so x - 2*b is near r²*x. -/
theorem boundedRatio_lt_silverRatio_with_slack {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C K : ℝ} (hC : C < 1 + Real.sqrt 2) (hbr : BoundedRatio f C K) : False := by
  suffices aux : ∀ D : ℝ, 0 ≤ D → D < 1 + Real.sqrt 2 → BoundedRatio f D K → False by
    apply aux (max C 0) (le_max_right _ _) (max_lt hC (by positivity))
    intro x y h
    exact hbr x y (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) le_rfl) h)
  clear hC hbr C
  intro C hc hC hbr
  let r := Real.sqrt 2 - 1
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr : 0 < r := by unfold r; nlinarith [Real.sqrt_nonneg 2]
  have hr' : r < 1/2 := by unfold r; nlinarith
  have hid : (1 + Real.sqrt 2) * r = 1 := by unfold r; nlinarith
  have hid' : (1 + Real.sqrt 2) * (1 - 2*r) = r := by unfold r; nlinarith
  have hd : 0 < 1 - C*r := by linarith [mul_lt_mul_of_pos_right hC hr]
  have he : 0 < r - C*(1-2*r) := by
    linarith [mul_lt_mul_of_pos_right hC (show 0 < 1-2*r by linarith)]
  obtain ⟨N, hN⟩ := exists_nat_gt (max (K / (1-C*r)) ((K+2*|C|+1)/(r-C*(1-2*r))))
  obtain ⟨x, hx, hinv⟩ := tail_record_inversions hno (N : ℤ)
  have hxn : (N : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := le_trans (by positivity) hxn
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  have ha := (div_lt_iff₀ hd).mp (h₁.trans_le hxn)
  have hb := (div_lt_iff₀ he).mp (h₂.trans_le hxn)
  let b : ℤ := ⌊r*x⌋
  have blo : r*x < (b : ℝ)+1 := Int.lt_floor_add_one _
  have bhi : (b : ℝ) ≤ r*x := Int.floor_le _
  have b0 : 0 ≤ b := Int.floor_nonneg.mpr (mul_nonneg hr.le hx0)
  have bx : 2*(b : ℝ) ≤ x := by linarith [mul_le_mul_of_nonneg_right hr'.le hx0]
  have err : C * (r*x-b) ≤ |C| :=
    calc
      _ ≤ |C| * (r*x-b) := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
      _ = _ := mul_one _
  have hleft : f.symm (2*b-x) < f.symm b := by
    apply hbr
    push_cast
    rw [abs_of_nonpos (by linarith : 2*(b : ℝ)-x ≤ 0), abs_of_nonneg (by exact_mod_cast b0 : (0 : ℝ) ≤ b)]
    linarith
  have hright : f.symm b < f.symm x := by
    apply hbr
    rw [abs_of_nonneg (by exact_mod_cast b0 : (0 : ℝ) ≤ b), abs_of_nonneg hx0]
    linarith [mul_le_mul_of_nonneg_left bhi hc]
  have hne : b ≠ x := fun h => (ne_of_lt hright) (congrArg f.symm h)
  have hbx : b < x := by
    have : 2*b ≤ x := by exact_mod_cast bx
    omega
  exact (hinv b hbx).elim (not_le.mpr hleft) (not_le.mpr hright)

end Erdos195
