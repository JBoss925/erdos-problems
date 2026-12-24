module

public import Erdos195.StrongBinary
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A late inversion with a fixed ten percent gain within a parity. -/
def BinaryGap (f : ℕ ≃ ℤ) (N K n : ℕ) (r : ℤ) : Prop :=
  ∃ x y : ℤ, x%2 = r%2 ∧ y%2 = r%2 ∧ N < f.symm x ∧ f.symm x ≤ n ∧
    n < f.symm y ∧ 11*|y| + K < 10*|x|

theorem simultaneous_binary_cut {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (N K : ℕ) : ∃ n : ℕ, ∀ r : ℤ, BinaryGap f N K n r := by
  obtain ⟨n,h⟩ := simultaneous_strong_binary_cut hno N K
  refine ⟨n,fun r => ?_⟩
  obtain ⟨x,y,hx,hy,late,early,after,gap⟩ := h r
  exact ⟨x,y,hx,hy,late,early,after,by have := abs_nonneg y; omega⟩

end Erdos195
