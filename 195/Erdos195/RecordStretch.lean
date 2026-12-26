module

public import Erdos195.OverlapCount
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- Odd indices and four times a recursively selected set never
contain both i and 2i. The loss is at most one per base-four digit. -/
private theorem no_double_indices (k n : ℕ) (hn : n < 4^k) :
    ∃ S : Finset ℤ, (∀ i ∈ S, 0 < i ∧ i ≤ n) ∧
      (∀ i ∈ S, 2*i ∉ S) ∧ 2*n ≤ 3*S.card + k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    exact ⟨∅,by simp,by simp,by simp; omega⟩
  | succ k ih =>
    rw [pow_succ] at hn
    obtain ⟨S,small,free,size⟩ := ih (n/4) (by omega)
    let A := Finset.range ((n+1)/2)
    let u := fun j : ℕ => 2*(j : ℤ)+1
    let v := fun i : ℤ => 4*i
    have mem (i : ℤ) : i ∈ A.image u ∪ S.image v ↔
        (∃ j : ℕ, j < (n+1)/2 ∧ 2*(j : ℤ)+1 = i) ∨ (∃ j ∈ S, 4*j = i) := by
      simp only [Finset.mem_union,Finset.mem_image,A,u,v,Finset.mem_range]
    refine ⟨A.image u ∪ S.image v,?_,?_,?_⟩
    · intro i hi
      rcases (mem i).mp hi with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
      · omega
      · have := small j hj
        omega
    · intro i hi hi'
      rcases (mem (2*i)).mp hi' with ⟨j,_,eq⟩|⟨j,hj,eq⟩
      · omega
      rcases (mem i).mp hi with ⟨l,_,el⟩|⟨l,hl,el⟩
      · omega
      exact free l hl (by rwa [show 2*l = j by omega])
    · have dis : Disjoint (A.image u) (S.image v) := by
        apply Finset.disjoint_left.mpr
        intro i h h'
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
        obtain ⟨l,_,hl⟩ := Finset.mem_image.mp h'
        unfold u at hj
        unfold v at hl
        omega
      rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (show Function.Injective u by
        intro i j h; unfold u at h; omega),Finset.card_image_of_injective _ (show Function.Injective v by
        intro i j h; unfold v at h; omega)]
      unfold A
      rw [Finset.card_range]
      omega

/-- Two independent four-term tests per selected offset. At least one
exterior value from each test must occur strictly between the records. -/
private theorem record_extensions {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {z x : ℤ} (hz : 0 ≤ z) (zx : z < x) (out : OutwardRecord f z) (cov : CoverRecord f x)
    (i : ℤ) (hi : 0 < i ∧ 2*i < x-z) :
    ∃ l r : ℤ, (l = 2*z-x+i ∨ l = 2*x-z-2*i) ∧
      (r = 2*z-x+2*i ∨ r = 2*x-z-i) ∧
      f.symm z < f.symm l ∧ f.symm l < f.symm x ∧
      f.symm z < f.symm r ∧ f.symm r < f.symm x := by
  have early (y : ℤ) (hy : -x < y ∧ y < x) := cov y (by simp only [abs_eq_max_neg]; omega)
  have late (y : ℤ) (hy : z < y) := out y (Or.inl ⟨hz,hy⟩)
  have one : ∃ l : ℤ, (l = 2*z-x+i ∨ l = 2*x-z-2*i) ∧
      f.symm z < f.symm l ∧ f.symm l < f.symm x := by
    rcases lt_or_gt_of_ne (f.symm.injective.ne (by omega : z ≠ 2*z-x+i)) with h|h
    · exact ⟨_,Or.inl rfl,h,early _ (by omega)⟩
    have hh := closed_three_ap_law hno h (late (x-i) (by omega)) (by omega)
    rw [show 2*(x-i)-z = 2*x-z-2*i by omega] at hh
    exact ⟨_,Or.inr rfl,late _ (by omega),hh.trans (early _ (by omega))⟩
  obtain ⟨l,hl,lo,up⟩ := one
  rcases lt_or_gt_of_ne (f.symm.injective.ne (by omega : 2*x-z-i ≠ x)) with h|h
  · exact ⟨l,_,hl,Or.inr rfl,lo,up,late _ (by omega),h⟩
  have hh := closed_three_ap_backward_law hno (early (z+i) (by omega)) h (by omega)
  rw [show 2*(z+i)-x = 2*z-x+2*i by omega] at hh
  exact ⟨l,_,hl,Or.inl rfl,lo,up,(late _ (by omega)).trans hh,early _ (by omega)⟩

/-- Outward and cover records on the positive ray cost asymptotically
at least five thirds of their distance in rank, without any assumption
on the number or parity of the intervening records. -/
theorem record_rank_stretch {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {z x : ℤ} (hz : 0 ≤ z) (zx : z < x) (out : OutwardRecord f z) (cov : CoverRecord f x)
    (k : ℕ) (hk : (x-z-1).toNat / 2 < 4^k) :
    3*f.symm z + 5*(x-z).toNat ≤ 3*f.symm x + 2*k + 4 := by
  classical
  obtain ⟨S,small,free,size⟩ := no_double_indices _ _ hk
  have range (i : ℤ) (hi : i ∈ S) : 0 < i ∧ 2*i < x-z := by
    have := small i hi
    omega
  choose! l r hl hr lo up lo' up' using
    fun i (hi : i ∈ S) => record_extensions hno hz zx out cov i (range i hi)
  have il : Set.InjOn l S := by
    intro i hi j hj eq
    have := range i hi
    have := range j hj
    have := hl i hi
    have := hl j hj
    omega
  have ir : Set.InjOn r S := by
    intro i hi j hj eq
    have := range i hi
    have := range j hj
    have := hr i hi
    have := hr j hj
    omega
  let I := Finset.Ioo z x
  have dis : Disjoint (S.image l) (S.image r) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hy'
    have := range i hi
    have := range j hj
    have := hl i hi
    have := hr j hj
    rcases (show i = 2*j ∨ j = 2*i by omega) with e|e
    · exact free j hj (e ▸ hi)
    · exact free i hi (e ▸ hj)
  have outside : Disjoint I (S.image l ∪ S.image r) := by
    apply Finset.disjoint_left.mpr
    intro y hy mem
    have := Finset.mem_Ioo.mp hy
    rcases Finset.mem_union.mp mem with h|h
    · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
      have := hl i hi
      have := range i hi
      omega
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
    have := hr i hi
    have := range i hi
    omega
  have count : (I ∪ (S.image l ∪ S.image r)).card ≤
      (Finset.Ioo (f.symm z) (f.symm x)).card := by
    apply Finset.card_le_card_of_injOn f.symm _ f.symm.injective.injOn
    intro y hy
    apply Finset.mem_Ioo.mpr
    rcases Finset.mem_union.mp hy with orig|ext
    · obtain ⟨zy,yx⟩ := Finset.mem_Ioo.mp orig
      exact ⟨out _ (Or.inl ⟨hz,zy⟩),cov _ (by simp only [abs_eq_max_neg]; omega)⟩
    rcases Finset.mem_union.mp ext with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact ⟨lo i hi,up i hi⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨lo' i hi,up' i hi⟩
  unfold I at count
  rw [Finset.card_union_of_disjoint outside,Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injOn il,Finset.card_image_of_injOn ir,Int.card_Ioo,Nat.card_Ioo] at count
  have := out x (Or.inl ⟨hz,zx⟩)
  omega

end Erdos195
