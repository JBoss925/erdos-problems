module

public import Erdos195.StrongSolidDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A failed gap below √2 supplies arbitrarily distant symmetric centers
in every prescribed trailing residue class, with a filled leading interval. -/
theorem residue_center {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ m r : ℤ, 0 < m → r % 2 ≠ a % 2 → ∀ L : ℤ, ∃ t : ℤ,
      L < |t| ∧ PrefixSymmetric f a (2*m*t+r) ∧
      ∀ x : ℤ, x%2 = a%2 → 4*|x| ≤ 11*|2*m*t+r| → f.symm x < f.symm (2*m*t+r) := by
  obtain ⟨a,T,hT,order⟩ := root_parity_precedence hno hQ hPQ miss
  refine ⟨a, ?_⟩
  intro m r hm hr L
  let D : ℤ := 10*(T + P + 10) + 5*|r| + |L| + 1
  have hD : 0 < D ∧ L < D := by
    unfold D
    have := le_abs_self L
    have := abs_nonneg L
    have := abs_nonneg r
    omega
  let s := 2*m*D
  have hs : D ≤ s := by
    unfold s
    nlinarith [hD.1]
  obtain ⟨u,v,hu,_,_,huv,inv⟩ := annular_inversion hno (show s ≠ 0 by omega) r
  have low (z : ℤ) : s*|z| ≤ |s*z+r| + |r| := by
    have h := abs_sub (s*z+r) r
    rwa [add_sub_cancel_right, abs_mul, abs_of_pos (by omega : 0 < s)] at h
  have hi := abs_add_le (s*u) r
  rw [abs_mul,abs_of_pos (by omega : 0 < s)] at hi
  have hu' : s ≤ s*|u| := by nlinarith [show 0 < s by omega]
  have hv' : s*(4*|u|+1) ≤ s*|v| :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have scale : 10*(T + (P : ℤ) + 10) + 5*|r| < s := by
    have := abs_nonneg L
    unfold D at hs
    omega
  have big : 10*(T + (P : ℤ) + 10) < |s*u+r| := by
    have := low u
    have := abs_nonneg r
    omega
  have wide : 4*|s*u+r| ≤ |s*v+r| := by
    nlinarith [low v]
  have par (z : ℤ) : (s*z+r)%2 = r%2 := by
    rw [show s*z+r = 2*(m*D*z)+r by unfold s; ring]
    omega
  refine ⟨D*u, ?_, ?_⟩
  · rw [abs_mul,abs_of_pos hD.1]
    nlinarith [hD.1,hD.2]
  · rw [← mul_assoc (2*m) D u]
    exact root_full_reflection_of_order hno hQ hPQ hT order
      (by rw [par]; exact hr) (by rw [par,par]) big wide inv

end Erdos195
