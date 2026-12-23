module

public import Erdos195.Record65
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- In any avoiding listing, every affine copy of the integers contains
arbitrarily late inversions with a prescribed multiplicative and additive gap.
The gap is measured in the original coordinates, even for translated copies. -/
theorem late_coset_inversions {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N : ℕ) {C : ℝ} (hc : 1 ≤ C)
    (hC : C < 389 / 97) (K : ℝ) :
    ∃ x y : ℤ, N < f.symm (m*y+r) ∧ f.symm (m*y+r) < f.symm (m*x+r) ∧
      C * |((m*x+r : ℤ) : ℝ)| + K < |((m*y+r : ℤ) : ℝ)| := by
  let M := (Finset.range (N+1)).sup (fun i => (f i).natAbs)
  let L : ℝ := max K M
  have hL : (M : ℝ) ≤ L := le_max_right _ _
  have hL0 : 0 ≤ L := le_trans (Nat.cast_nonneg M) hL
  have hc0 : 0 ≤ C := by linarith
  obtain ⟨g,hg,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hm r
  by_contra hn
  apply boundedRatio_lt_389_div_97_with_slack hg hC
    (K := ((C+1)*|(r : ℝ)|+L)/|(m : ℝ)|)
  intro x y h
  have hm0 : 0 < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
  have gap : C * |((m*x+r : ℤ) : ℝ)| + L < |((m*y+r : ℤ) : ℝ)| := by
    push_cast
    have hx := abs_add_le ((m : ℝ)*x) r
    have hy := abs_sub ((m : ℝ)*y+r) r
    rw [abs_mul] at hx
    rw [add_sub_cancel_right, abs_mul] at hy
    have h' := (div_lt_iff₀ hm0).mp (lt_sub_iff_add_lt'.mpr h)
    linarith [mul_le_mul_of_nonneg_left hx hc0]
  have late : N < f.symm (m*y+r) := by
    by_contra! hle
    have hmax : (f (f.symm (m*y+r))).natAbs ≤ M :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hmax
    have hy : |((m*y+r : ℤ) : ℝ)| ≤ M := by
      have hz : |m*y+r| ≤ (M : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hmax
      exact_mod_cast hz
    linarith [mul_nonneg hc0 (abs_nonneg (((m*x+r : ℤ) : ℝ)))]
  apply (iso x y).mpr
  have hne : m*x+r ≠ m*y+r := by
    intro he
    rw [he] at gap
    linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (((m*y+r : ℤ) : ℝ)))]
  exact lt_of_le_of_ne (le_of_not_gt (fun hgt =>
    hn ⟨x,y,late,hgt,lt_of_le_of_lt (add_le_add le_rfl (le_max_left _ _)) gap⟩))
    (f.symm.injective.ne hne)

end Erdos195
