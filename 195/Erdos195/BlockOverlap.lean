module

public import Erdos195.RadialPair
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Abs

@[expose] public section
namespace Erdos195

/-- The successor map y ↦ 2y−x sends every point of the first block
into the second one. Its images appear earlier in rank. -/
theorem block_overlap_map {f : ℕ ≃ ℤ} (avoid : OutwardClosure f)
    {x z y : ℤ} {D E : ℕ}
    (recx : OutwardRecord f x) (large : (D : ℤ) < x)
    (late : rankGrowth f D < f.symm x)
    (fit : 2*(D : ℤ)+|3*x-2*z| ≤ E) (inside : |y-2*x| ≤ (D : ℤ)) :
    |(2*y-x)-2*z| ≤ (E : ℤ) ∧ f.symm (2*y-x) < f.symm y := by
  have dist := abs_le.mp inside
  have err := abs_le.mp (show |3*x-2*z| ≤ (E : ℤ)-2*D by omega)
  have early := (le_rankGrowth_of_mem_Icc f (r := D) (x := 2*x-y) (by omega)).trans_lt late
  exact ⟨abs_le.mpr (by omega),avoid x y (by simp only [abs_eq_max_neg]; omega) early (recx y (by omega))⟩

/-- If the record blocks overlap after applying the successor map,
the first crossing of the last threshold precedes every point in all
the blocks, regardless of the number of intermediate records. -/
theorem simultaneous_missing_blocks {f : ℕ ≃ ℤ} (avoid : OutwardClosure f)
    (x : ℕ → ℤ) (D : ℕ → ℕ) (n : ℕ)
    (records : ∀ i ≤ n, OutwardRecord f (x i))
    (large : ∀ i ≤ n, (D i : ℤ) < x i)
    (late : ∀ i ≤ n, rankGrowth f (D i) < f.symm (x i))
    (fit : ∀ i < n, 2*(D i : ℤ)+|3*x i-2*x (i+1)| ≤ D (i+1)) :
    ∃ w : ℤ, 3*x n-2*D n ≤ w ∧ f.symm (x n) < f.symm w ∧
      (∀ z : ℤ, 3*x n-2*D n ≤ z → f.symm w ≤ f.symm z) ∧
      ∀ i ≤ n, ∀ y : ℤ, |y-2*x i| ≤ (D i : ℤ) →
        f.symm w + (n-i) < f.symm y := by
  classical
  let L := 3*x n-2*D n
  have ex : ∃ t : ℕ, L ≤ f t :=
    ⟨f.symm L,by rw [Equiv.apply_symm_apply]⟩
  let w := f (Nat.find ex)
  have high : L ≤ w := Nat.find_spec ex
  have first (z : ℤ) (hz : L ≤ z) : f.symm w ≤ f.symm z := by
    unfold w
    rw [Equiv.symm_apply_apply]
    exact Nat.find_min' ex (by rwa [Equiv.apply_symm_apply])
  have h := large n le_rfl
  refine ⟨w,high,records n le_rfl w (by unfold L at high; omega),first,?_⟩
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro y hy
    have mid := abs_le.mp hy
    have a := (le_rankGrowth_of_mem_Icc f (r := D n) (x := 2*x n-y) (by omega)).trans_lt
      (late n le_rfl)
    have b := records n le_rfl y (by omega)
    have rev := avoid _ _ (by simp only [abs_eq_max_neg]; omega) a b
    have cmp := first (2*y-x n) (by unfold L; omega)
    omega
  | of_succ i hi ih =>
    intro y hy
    obtain ⟨inside,rev⟩ := block_overlap_map avoid (records i (by omega))
      (large i (by omega)) (late i (by omega)) (fit i hi) hy
    have := ih _ inside
    omega

end Erdos195
