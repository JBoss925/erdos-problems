module

import Mathlib.Data.Fintype.Pi
public import Erdos195.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.HalesJewett
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
namespace Erdos195

/-- A finite set of parameter shifts suffices for every coloring. Retain
the image of the finite word space in the Hales-Jewett proof. -/
theorem bounded_copy (S : Finset (ℤ × ℤ)) (C : Type) [Finite C] :
    ∃ (T : Finset (ℤ × ℤ)) (U : ℕ), ∀ color : ℤ × ℤ → C,
      ∃ (n : ℕ) (b : ℤ × ℤ) (c : C), 0 < n ∧ n ≤ U ∧ ∀ s ∈ S,
        n • s + b ∈ T ∧ color (n • s + b) = c := by
  classical
  obtain ⟨ι,_,hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension S C
  let sum := fun v : ι → S => ∑ i, (v i).val
  refine ⟨Finset.univ.image sum,Fintype.card ι,fun color => ?_⟩
  obtain ⟨l,c,hl⟩ := hj (fun v => color (sum v))
  let I : Finset ι := Finset.univ.filter fun i => l.idxFun i = none
  let b := ∑ i ∈ Iᶜ, ((l.idxFun i).map Subtype.val).getD (0 : ℤ × ℤ)
  refine ⟨I.card,b,c,Finset.card_pos.mpr ⟨l.proper.choose,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,l.proper.choose_spec⟩⟩,Finset.card_le_univ _,?_⟩
  intro x hx
  have eq : sum (l ⟨x,hx⟩) = I.card • x + b := by
    unfold sum
    rw [← Finset.sum_add_sum_compl I]
    congr 1
    · rw [← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro i hi
      rw [l.apply_none _ _ (Finset.mem_filter.mp hi).2]
    · unfold b
      apply Finset.sum_congr rfl
      intro i hi
      simp only [I,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and] at hi
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists.mp hi
      simp [← hy,Option.map_some,Option.getD]
  rw [← eq]
  exact ⟨Finset.mem_image_of_mem sum (Finset.mem_univ _),hl ⟨x,hx⟩⟩

/-- A common integer stride lets a change of anchor and step independently
select a column in each of two distinct rows. -/
theorem grid_offsets (R k : ℕ) :
    ∃ (L : ℤ) (S : Finset (ℤ × ℤ)), 0 < L ∧ (0,0) ∈ S ∧
      ∀ x y : ℤ, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → x ≠ y →
        ∀ i j : ℕ, i < k → j < k → ∃ z ∈ S,
          z.1+x*z.2 = i*L ∧ z.1+y*z.2 = j*L := by
  let L : ℤ := ↑(Nat.factorial (2*R))
  let A := Finset.Icc (-(R : ℤ)) R
  let B := Finset.range k
  let param := fun w : (ℤ × ℤ) × (ℕ × ℕ) =>
    let t := (L / (w.1.1-w.1.2)) * ((w.2.1 : ℤ)-w.2.2)
    ((w.2.1 : ℤ)*L-w.1.1*t,t)
  refine ⟨L,insert (0,0) (((A ×ˢ A) ×ˢ (B ×ˢ B)).image param),?_,Finset.mem_insert_self _ _,?_⟩
  · unfold L; exact_mod_cast Nat.factorial_pos _
  intro x y hx hy ne i j hi hj
  have dvd : x-y ∣ L := by
    apply Int.natAbs_dvd_natAbs.mp
    unfold L
    rw [Int.natAbs_natCast]
    simp only [abs_eq_max_neg] at hx hy
    exact Nat.dvd_factorial (by omega) (by omega)
  have eq := Int.ediv_mul_cancel dvd
  refine ⟨param ((x,y),(i,j)),Finset.mem_insert_of_mem (Finset.mem_image_of_mem param
    (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hx),
      Finset.mem_Icc.mpr (abs_le.mp hy)⟩, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hi,Finset.mem_range.mpr hj⟩⟩)),?_⟩
  dsimp only [param]
  constructor
  · ring
  · linear_combination ((j : ℤ)-i)*eq

end Erdos195
