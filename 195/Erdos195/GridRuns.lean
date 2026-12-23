module

public import Erdos195.FirstRun
public import Erdos195.GridGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195


/-- Only the pivot column is constant as the grid step varies. -/
theorem grid_inj (x a : ℤ) (hne : a ≠ 65) :
    Function.Injective (fun i : ℕ => gridPoint x i a) := by
  intro i j h
  have he := mul_right_cancel₀ (sub_ne_zero.mpr hne) (add_left_cancel h)
  omega

/-- A run of grid indices maps to a nonconstant progression in every
nonpivot column. Its diameter is bounded independently of x. -/
theorem grid_run {k W : ℕ} {x a : ℤ} (ha : |a| ≤ 390) (hne : a ≠ 65)
    {P : ℕ → Prop} (run : IndexRun k W P) :
    ∃ A : ℕ → ℤ, NarrowRun k 0 (455*W) A ∧
      ∀ j : ℕ, j < k → ∃ i : ℕ, i < W ∧ P i ∧ A j = gridPoint x i a := by
  obtain ⟨s,d,hd,hw,hP⟩ := run
  let A := fun j : ℕ => gridPoint x (s+j*d) a
  have inW (j : ℕ) (hj : j < k) : s+j*d < W := by nlinarith
  refine ⟨A, ⟨?_,fun i _ => abs_nonneg _,?_⟩, fun j hj =>
    ⟨s+j*d,inW j hj,hP j hj,rfl⟩⟩
  · refine ⟨gridPoint x s a, -(d : ℤ)*(a-65), ?_, ?_⟩
    · exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hd.ne')) (sub_ne_zero.mpr hne)
    · intro i
      unfold A gridPoint
      push_cast
      ring
  · intro i j hi hj
    have hdiff : A i - A j = (a-65)*((↑(s+j*d) : ℤ) - ↑(s+i*d)) := by
      unfold A gridPoint
      ring
    rw [hdiff, abs_mul]
    have hi' := inW i hi
    have hj' := inW j hj
    have ha' := abs_le.mp ha
    exact mul_le_mul (by apply abs_le.mpr; omega) (by apply abs_le.mpr; omega)
      (abs_nonneg _) (by decide)

end Erdos195
