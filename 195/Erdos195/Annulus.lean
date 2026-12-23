module

public import Erdos195.GridAlternatives
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- A finite obstruction away from zero. The first point in a positive
window either jumps over 44000 by a factor greater than four or supplies
all record comparisons needed on a grid that avoids zero. -/
theorem annular_inversion {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {q : ℤ} (hq : q ≠ 0) (r : ℤ) :
    ∃ a b : ℤ, 1 ≤ |a| ∧ |a| ≤ 1060000 ∧ |b| ≤ 1060000 ∧ 4*|a| < |b| ∧
      f.symm (q*b+r) < f.symm (q*a+r) := by
  classical
  let p (z : ℤ) := f.symm (q*z+r)
  have pinj : Function.Injective p := fun _ _ h =>
    mul_left_cancel₀ hq (add_right_cancel (f.symm.injective h))
  have hex : ∃ n : ℕ, ∃ z : ℤ, 44000 ≤ z ∧ z ≤ 1060000 ∧ p z = n :=
    ⟨p 44000,44000,by decide,by decide,rfl⟩
  obtain ⟨x,hx,hx',he⟩ := Nat.find_spec hex
  have first (z : ℤ) (h : 44000 ≤ z) (h' : z ≤ 1060000) (ne : x ≠ z) : p x < p z :=
    lt_of_le_of_ne (he.le.trans (Nat.find_min' hex ⟨z,h,h',rfl⟩)) (pinj.ne ne)
  by_cases jump : 176000 < x
  · exact ⟨44000,x,by decide,by decide,by rw [abs_of_pos (by omega : 0 < x)]; omega,
      by norm_num; exact jump.trans_le (le_abs_self x),first _ le_rfl (by decide) (by omega)⟩
  -- Keep the translation between 65 and 129 to avoid zero.
  let i : ℕ := 0
  let m := x/65-1
  let u := x-65*m
  have hm : 675 ≤ m ∧ m ≤ 2707 := by unfold m; omega
  have hu : 65 ≤ u ∧ u ≤ 129 := by unfold u m; omega
  have eq (z : ℤ) : gridPoint x i z = m*z+u := by
    simp [gridPoint,i,m,u]
    ring
  have inside (z : ℤ) (hz : |z| ≤ 390) : |m*z+u| ≤ 1060000 := by
    have h := abs_add_le (m*z) u
    rw [abs_mul,abs_of_pos (by omega : 0 < m),abs_of_pos (by omega : 0 < u)] at h
    nlinarith
  obtain ⟨a,b,ha,hb,alt,ord⟩ := grid_alternative hno hq r x i (by simp [i]; omega)
  rw [eq,eq] at ord
  have gap : 4*|a| < |b| := by
    rcases alt with h | ⟨rfl,lo⟩
    · exact h
    · rw [show m*65+u = x by unfold u; ring] at ord
      have gt : x < m*b+u := by
        unfold u
        nlinarith
      exact (lt_asymm (first _ (by omega) ((le_abs_self _).trans (inside b hb))
        gt.ne) ord).elim
  refine ⟨m*a+u,m*b+u,?_,inside a ha,inside b hb,?_,ord⟩
  · suffices h : 0 < |m*a+u| by omega
    apply abs_pos.mpr
    intro h
    rcases le_or_gt 0 a with ha'|ha' <;> nlinarith
  · have low := abs_sub (m*b+u) u
    have up := abs_add_le (m*a) u
    rw [add_sub_cancel_right,abs_mul,abs_of_pos (by omega : 0 < m),abs_of_pos (by omega : 0 < u)] at low
    rw [abs_mul,abs_of_pos (by omega : 0 < m),abs_of_pos (by omega : 0 < u)] at up
    have := mul_le_mul_of_nonneg_left (show 4*|a|+1 ≤ |b| by omega) (by omega : 0 ≤ m)
    linarith

end Erdos195
