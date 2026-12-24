module

public import Erdos195.ParityCut
import Mathlib.Algebra.Order.Group.Abs

@[expose] public section

namespace Erdos195

/-- A small anchor on the opposite side of zero shifts the missing
midpoint inward, with a bounded rounding cost for the requested parity. -/
theorem shifted_half_bounds {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L A : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f A.toNat < f.symm z)
    {b : ℤ} (hb : 4*L+10 < |b|) (r : ℤ) (hA : 10 ≤ A) (hL : A ≤ L)
    (far : ∀ z : ℤ, z%2 = r%2 → 3*|b|+A-4 ≤ 2*|z| → f.symm b < f.symm z) :
    ∃ y : ℤ, y%2 = r%2 ∧ |b|-A ≤ 2*|y| ∧ 2*|y| ≤ |b|-A+4 ∧ f.symm b < f.symm y := by
  let t := (|b|-A+1)/2
  let u := t + (r-t)%2
  let y := if 0 ≤ b then u else -u
  have hu : |b|-A ≤ 2*u ∧ 2*u ≤ |b|-A+4 ∧ u%2 = r%2 := by unfold u t; omega
  have hy : y%2 = r%2 ∧ L < |y| ∧ 2*|y| ≤ |b|-A+4 ∧ b ≠ y ∧
      3*|b|+A-4 ≤ 2*|2*b-y| ∧ -A ≤ 2*y-b ∧ 2*y-b ≤ A := by
    have pos : 0 < u := by omega
    unfold y
    split
    · rename_i h
      rw [abs_of_nonneg h] at hb hu ⊢
      rw [abs_of_pos pos,abs_of_pos (by omega : 0 < 2*b-u)]
      omega
    · have h : b < 0 := by omega
      rw [abs_of_neg h] at hb hu ⊢
      rw [abs_neg,abs_of_pos pos,abs_of_neg (by omega : 2*b- -u < 0)]
      omega
  obtain ⟨he,hl,hm,ne,hfar,ha⟩ := hy
  refine ⟨y,he,?_,hm,?_⟩
  · have := le_abs_self u
    unfold y
    split
    · omega
    · rw [abs_neg]; omega
  rcases lt_or_gt_of_ne (f.symm.injective.ne ne) with h|h
  · exact h
  have h₁ := (le_rankGrowth_of_mem_Icc f (r := A.toNat) (x := 2*y-b) (by omega)).trans_lt
    (late y hl)
  exact False.elim <| lt_asymm (far (2*b-y) (by omega) hfar)
    (closed_three_ap_law hno h₁ h (by omega))

/-- A small anchor on the opposite side of zero shifts the missing
midpoint inward, with a bounded rounding cost for the requested parity. -/
theorem shifted_half {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L A : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f A.toNat < f.symm z)
    {b : ℤ} (hb : 4*L+10 < |b|) (r : ℤ) (hA : 10 ≤ A) (hL : A ≤ L)
    (far : ∀ z : ℤ, z%2 = r%2 → 3*|b| ≤ 2*|z| → f.symm b < f.symm z) :
    ∃ y : ℤ, y%2 = r%2 ∧ 2*|y| ≤ |b|-A+4 ∧ f.symm b < f.symm y := by
  obtain ⟨y,he,_,hm,hy⟩ := shifted_half_bounds hno late hb r hA hL
    (fun z hz h => far z hz (by omega))
  exact ⟨y,he,hm,hy⟩

end Erdos195
