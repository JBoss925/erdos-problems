module

public import Erdos195.HalfCut
public import Erdos195.RootThreshold
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A late inversion with a fixed √2 gain within a parity. -/
def RootBinaryGap (f : ℕ ≃ ℤ) (N K n : ℕ) (r : ℤ) : Prop :=
  ∃ x y : ℤ, x%2 = r%2 ∧ y%2 = r%2 ∧ N < f.symm x ∧ f.symm x ≤ n ∧
    n < f.symm y ∧ rootGap K |y| < |x|

/-- The square-root endpoint follows from the stronger 3/2 bound. -/
theorem simultaneous_root_binary_cut {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (N K : ℕ) : ∃ n : ℕ, ∀ r : ℤ, RootBinaryGap f N K n r := by
  obtain ⟨n,h⟩ := simultaneous_half_cut hno N (2*K)
  refine ⟨n,fun r => ?_⟩
  obtain ⟨x,y,hx,hy,late,early,after,gap⟩ := h r
  have := root_upper K (abs_nonneg y)
  exact ⟨x,y,hx,hy,late,early,after,by have := abs_nonneg y; omega⟩

end Erdos195
