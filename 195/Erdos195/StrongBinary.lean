module

public import Erdos195.RootBinary

@[expose] public section

namespace Erdos195

/-- A late inversion with a fixed forty percent gain within a parity. -/
def StrongBinaryGap (f : ℕ ≃ ℤ) (N K n : ℕ) (r : ℤ) : Prop :=
  ∃ x y : ℤ, x%2 = r%2 ∧ y%2 = r%2 ∧ N < f.symm x ∧ f.symm x ≤ n ∧
    n < f.symm y ∧ 7*|y| + K < 5*|x|

theorem simultaneous_strong_binary_cut {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (N K : ℕ) : ∃ n : ℕ, ∀ r : ℤ, StrongBinaryGap f N K n r := by
  obtain ⟨n,h⟩ := simultaneous_root_binary_cut hno N (K+1)
  refine ⟨n,fun r => ?_⟩
  obtain ⟨x,y,hx,hy,late,early,after,gap⟩ := h r
  have := root_lower (K+1) (abs_nonneg y)
  exact ⟨x,y,hx,hy,late,early,after,by have := abs_nonneg y; omega⟩

end Erdos195
