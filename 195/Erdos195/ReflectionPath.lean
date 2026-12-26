module

public import Erdos195.FullReflection
public import Erdos195.Annulus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

namespace Erdos195

/-- A translation obtained by composing reflections at earlier centers.
The premise places the input before a small anchor. -/
def Transfers (f : ℕ ≃ ℤ) (a b P D : ℤ) : Prop :=
  ∀ x y : ℤ, x%2 = a%2 → y%2 = a%2 → |x| ≤ 5*P → f.symm y < f.symm x →
    f.symm (y + (if 0 < b then 4*D else -4*D)) < f.symm b

/-- In a family of nearby centers, measure the greatest translation up
to 3P/5. A failure of the height inequality can only occur near the cap. -/
theorem transfer_height (f : ℕ ≃ ℤ) (a : ℤ) (B W : ℕ)
    (b P s : ℕ → ℤ) (size : ∀ i, i ≤ W → 100*(W:ℤ) ≤ P i ∧ P i ≤ ↑(B*W))
    (symm : ∀ i, i ≤ W → PrefixSymmetric f a (b i))
    (early : ∀ i, i ≤ W → ∀ x, x%2 = a%2 → |x| ≤ 5*P i → f.symm x < f.symm (b i)) :
    ∃ h : ℕ → ℕ, (∀ i, i ≤ W → h i ≤ B*W) ∧
      ∀ i j, i ≤ W → j ≤ W → P i = P j → (0 < b i ↔ 0 < b j) →
      b j-b i = (if 0 < b i then 2*(s j-s i) else -2*(s j-s i)) →
      s j-s i ≤ W → f.symm (b i) < f.symm (b j) →
      ((h j:ℤ) < h i ∨ (h j:ℤ) < h i + (s j-s i)) →
      0 < s j-s i ∧ 58*P j ≤ 100*(h i:ℤ) ∧ 100*(h i:ℤ) ≤ 60*P j ∧
      Transfers f a (b i) (P j) (h i) := by
  classical
  let S (i : ℕ) := (Finset.range (B*W+1)).filter fun d : ℕ =>
    5*(d:ℤ) ≤ 3*P i ∧ Transfers f a (b i) (P i) d
  have mem (i : ℕ) (hi : i ≤ W) (d : ℕ) (cap : 5*(d:ℤ) ≤ 3*P i)
      (ok : Transfers f a (b i) (P i) d) : d ∈ S i :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := size i hi; omega),cap,ok⟩
  have zero (i : ℕ) (hi : i ≤ W) : (S i).Nonempty := by
    refine ⟨0,mem i hi 0 (by have := size i hi; omega) ?_⟩
    intro x y hx _ small yx
    simpa using yx.trans (early i hi x hx small)
  let h (i : ℕ) := if hi : i ≤ W then (S i).max' (zero i hi) else 0
  have valid (i : ℕ) (hi : i ≤ W) : h i ∈ S i := by
    simp only [h,dite_eq_left hi]
    exact Finset.max'_mem _ _
  have le (j : ℕ) (hj : j ≤ W) (d : ℕ) (hd : d ∈ S j) : d ≤ h j := by
    simp only [h,dite_eq_left hj]
    exact Finset.le_max' _ _ hd
  refine ⟨h,fun i hi => Nat.le_of_lt_succ (Finset.mem_range.mp
    (Finset.mem_filter.mp (valid i hi)).1),?_⟩
  intro i j hi hj eq sign diff upper lt fail
  obtain ⟨cap,tr⟩ := (Finset.mem_filter.mp (valid i hi)).2
  rw [eq] at cap tr
  have mono : h i ≤ h j := by
    apply le j hj _ (mem j hj _ cap ?_)
    intro x y hx hy small yx
    simp only [← sign]
    exact (tr x y hx hy small yx).trans lt
  have pos : 0 < s j-s i := by omega
  have over : 3*P j < 5*((h i:ℤ)+(s j-s i)) := by
    by_contra! e
    let d := ((h i:ℤ)+(s j-s i)).toNat
    have cast : (d:ℤ) = h i+(s j-s i) := by unfold d; omega
    have g : d ≤ h j := by
      apply le j hj _ (mem j hj _ (by omega) ?_)
      intro x y hx hy small yx
      let z := y + (if 0 < b i then 4*(h i:ℤ) else -4*(h i:ℤ))
      have hz : z%2 = a%2 := by unfold z; split <;> omega
      have e₁ := symm i hi z hz (tr x y hx hy small yx)
      have e₂ := symm j hj _ (by omega : (2*b i-z)%2 = a%2) (e₁.trans lt)
      convert e₂ using 2
      unfold z
      split_ifs at * <;> omega
    omega
  have := size j hj
  exact ⟨pos,by omega,by omega,tr⟩

end Erdos195
