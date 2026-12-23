module

public import Erdos195.ForcedDigraph
public import Erdos195.BoundedRatioAndBase3
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- A small increase in the ratio lets us eliminate any additive slack and
prescribe a positive tail record. Choose the first sufficiently large entry,
write it as m*n+r, and restrict the listing to the coset mℤ+r. -/
theorem record_reduction {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C K : ℝ} (hbr : BoundedRatio f C K) {D : ℝ} (hD : C < D) (hc : 0 ≤ C)
    (n : ℤ) (hn : 0 < n) :
    ∃ g : ℕ ≃ ℤ, ¬ HasMonotoneAP g 4 ∧ BoundedRatio g D 0 ∧
      ∀ y : ℤ, n < y → g.symm n < g.symm y := by
  classical
  let δ := min 1 (D-C)
  have hδ : 0 < δ := lt_min zero_lt_one (sub_pos.mpr hD)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((C*n + K + n) / δ))
  obtain ⟨hp,hgap⟩ := max_lt_iff.mp hN
  have hex : ∃ i : ℕ, (N : ℤ)*n ≤ f i := ⟨f.symm (N*n), by simp⟩
  let i := Nat.find hex
  let m := f i / n
  let r := f i % n
  have hm : (N : ℤ) ≤ m := (Int.le_ediv_iff_mul_le hn).mpr (Nat.find_spec hex)
  have hm' : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos := hp.trans_le hm'
  have hmz : 0 < m := by exact_mod_cast hmpos
  have hr : (0 : ℝ) ≤ r := by exact_mod_cast Int.emod_nonneg (f i) hn.ne'
  have hrn : (r : ℝ) < n := by exact_mod_cast Int.emod_lt_of_pos (f i) hn
  have heq : m*n + r = f i := by
    rw [mul_comm, add_comm]
    exact Int.emod_add_mul_ediv _ _
  obtain ⟨g, hg, hiso⟩ := exists_equiv_avoiding_of_coset (by omega : 2 ≤ 4) hno hmz.ne' r
  refine ⟨g, hg, ?_, ?_⟩
  · intro x y hxy
    rw [add_zero] at hxy
    -- Nonzero x gains at least D-C, and x = 0 gains at least a unit.
    have hsep : δ ≤ |(y : ℝ)| - C * |(x : ℝ)| := by
      by_cases hx : x = 0
      · simp [hx] at hxy ⊢
        have hy : (0 : ℤ) < |y| := abs_pos.mpr hxy
        exact le_trans (min_le_left _ _) (by exact_mod_cast (show (1 : ℤ) ≤ |y| by omega))
      · have hxpos := abs_pos.mpr hx
        have hx1 : (1 : ℝ) ≤ |(x : ℝ)| := by
          exact_mod_cast (show (1 : ℤ) ≤ |x| by omega)
        exact (min_le_right _ _).trans (by
          linarith [mul_le_mul_of_nonneg_left hx1 (sub_nonneg.mpr hD.le)])
    apply (hiso x y).mpr
    apply hbr
    push_cast
    have hx := abs_add_le ((m : ℝ)*x) r
    rw [abs_mul, abs_of_pos hmpos, abs_of_nonneg hr] at hx
    have hy := abs_sub ((m : ℝ)*y+r) r
    rw [add_sub_cancel_right, abs_mul, abs_of_pos hmpos, abs_of_nonneg hr] at hy
    linarith [mul_le_mul_of_nonneg_left hx hc, mul_le_mul_of_nonneg_left hrn.le hc,
      mul_le_mul_of_nonneg_left hsep hmpos.le, (div_lt_iff₀ hδ).mp (hgap.trans_le hm')]
  · intro y hy
    apply (hiso n y).mpr
    rw [heq, f.symm_apply_apply]
    have hgt : f i < m*y + r := heq ▸ add_lt_add_left (mul_lt_mul_of_pos_left hy hmz) r
    have hle : i ≤ f.symm (m*y+r) := Nat.find_min' hex (by
      rw [f.apply_symm_apply]
      exact le_trans (Nat.find_spec hex) hgt.le)
    exact lt_of_le_of_ne hle (fun h => hgt.ne (by rw [h, f.apply_symm_apply]))

end Erdos195
