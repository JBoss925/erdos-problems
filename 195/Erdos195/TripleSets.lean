module

public import Erdos195.ManyInversions
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- Three sets of linear size in one interval, separated in value and
in reverse rank order. Every choice of one point per set works. -/
theorem dense_triple_inversions {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (a : ℤ) (D H : ℕ) (big : 36504*H < D) :
    ∃ X Y Z : Finset ℤ, H < X.card ∧ H < Y.card ∧ H < Z.card ∧
      ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, a ≤ x ∧ x+D ≤ y ∧ y+D ≤ z ∧ z < a+72*D ∧
        f.symm z + H < f.symm y ∧ f.symm y + H < f.symm x := by
  classical
  let I := Finset.Ico a (a+36*((2*D : ℕ) : ℤ))
  let left := fun y : ℤ => I.filter fun x : ℤ => x+↑(2*D : ℕ) ≤ y ∧ f.symm y < f.symm x
  let right := fun y : ℤ => I.filter fun z : ℤ => y+↑(2*D : ℕ) ≤ z ∧ f.symm z < f.symm y
  let S := I.filter fun y => 72*H < (left y).card ∧ 72*H < (right y).card
  have size : 72*H < S.card := many_two_sided_inversions hno a (2*D) (72*H) (by omega)
  let bucket := fun y : ℤ => (y-a)/(D : ℤ)
  have pos : (0 : ℤ) < D := by omega
  have maps (y : ℤ) (hy : y ∈ S) : bucket y ∈ Finset.Ico (0 : ℤ) 72 := by
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1
    exact Finset.mem_Ico.mpr ⟨Int.ediv_nonneg (by omega) pos.le,
      (Int.ediv_lt_iff_lt_mul pos).mpr (by omega)⟩
  obtain ⟨b,_,count⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
    (n := H) (by rw [Int.card_Ico]; simpa using size)
  let Y := S.filter fun y => bucket y = b
  have ne : Y.Nonempty := Finset.card_pos.mp (by change H < Y.card at count; omega)
  have near (y : ℤ) (hy : y ∈ Y) : b*D ≤ y-a ∧ y-a < b*D+D := by
    have eq := (Finset.mem_filter.mp hy).2
    rw [← eq]
    exact ⟨Int.ediv_mul_le _ pos.ne',by
      unfold bucket
      linarith [Int.lt_ediv_add_one_mul_self (y-a) pos]⟩
  obtain ⟨l,hl,low⟩ := Finset.exists_min_image Y f.symm ne
  obtain ⟨u,hu,high⟩ := Finset.exists_max_image Y f.symm ne
  have ls := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.1
  have rs := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2.2
  let X := (left u).filter fun x => f.symm u + H < f.symm x
  let Z := (right l).filter fun z => f.symm z + H < f.symm l
  have nx : H < X.card := by
    have le : ((left u) \ X).card ≤ (Finset.Ioc (f.symm u) (f.symm u+H)).card := by
      apply Finset.card_le_card_of_injOn f.symm _ f.symm.injective.injOn
      intro x hx
      obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp mem).2.2,
        le_of_not_gt (fun h => no (Finset.mem_filter.mpr ⟨mem,h⟩))⟩
    rw [Nat.card_Ioc,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at le
    unfold X
    omega
  have nz : H < Z.card := by
    have le : ((right l) \ Z).card ≤ (Finset.Ico (f.symm l-H) (f.symm l)).card := by
      apply Finset.card_le_card_of_injOn f.symm _ f.symm.injective.injOn
      intro z hz
      obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr
        (le_of_not_gt (fun h => no (Finset.mem_filter.mpr ⟨mem,h⟩))),
        (Finset.mem_filter.mp mem).2.2⟩
    rw [Nat.card_Ico,Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at le
    unfold Z
    omega
  refine ⟨X,Y,Z,nx,count,nz,?_⟩
  intro x hx y hy z hz
  obtain ⟨mx,rx⟩ := Finset.mem_filter.mp hx
  obtain ⟨mz,rz⟩ := Finset.mem_filter.mp hz
  obtain ⟨ix,bx,_⟩ := Finset.mem_filter.mp mx
  obtain ⟨iz,bz,_⟩ := Finset.mem_filter.mp mz
  have := near u hu
  have := near l hl
  have := near y hy
  have := (Finset.mem_Ico.mp iz).2
  exact ⟨(Finset.mem_Ico.mp ix).1,by omega,by omega,by omega,
    rz.trans_le (low y hy),by have := high y hy; omega⟩

end Erdos195
