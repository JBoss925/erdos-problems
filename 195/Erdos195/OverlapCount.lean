module

public import Erdos195.RecordOverlap

@[expose] public section

namespace Erdos195

/-- Count all consequences of overlapping records between two positive-ray
endpoints. Each cover record contributes one new rank to the left of z,
and each outward record contributes one new rank to the right of x. -/
theorem record_overlap_count {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {z x : ℤ} (hz : 0 ≤ z) (zx : z < x) (out : OutwardRecord f z) (cov : CoverRecord f x)
    (S T : Finset ℤ)
    (hs : ∀ y ∈ S, z < y ∧ y ≤ x ∧ y%2 = z%2 ∧ CoverRecord f y)
    (ht : ∀ y ∈ T, z ≤ y ∧ y < x ∧ y%2 = x%2 ∧ OutwardRecord f y) :
    f.symm z + (x-z).toNat + S.card + T.card ≤ f.symm x := by
  classical
  let L := fun y : ℤ => z-(y-z)/2
  let R := fun y : ℤ => x+(x-y)/2
  let I := Finset.Ioo z x
  have inside (u : ℤ) (hu : z < u) (ux : u < x) :
      f.symm z < f.symm u ∧ f.symm u < f.symm x :=
    ⟨out _ (Or.inl ⟨hz, hu⟩), cov _ (by simp only [abs_eq_max_neg]; omega)⟩
  have left (y : ℤ) (hy : y ∈ S) :
      L y < z ∧ f.symm z < f.symm (L y) ∧ f.symm (L y) < f.symm x := by
    obtain ⟨zy,yx,par,recY⟩ := hs y hy
    have eq : y = z+2*((y-z)/2) := by omega
    have h := record_overlap hno (d := (y-z)/2) (Or.inl ⟨hz,by omega⟩) out
      (by rw [← eq]; exact recY) (L y) (by simp [L])
    rw [← eq] at h
    have le : f.symm y ≤ f.symm x := by
      rcases yx.eq_or_lt with rfl|lt
      · exact le_rfl
      · exact (inside y zy lt).2.le
    exact ⟨by unfold L; omega,h.1,h.2.trans_le le⟩
  have right (y : ℤ) (hy : y ∈ T) :
      x < R y ∧ f.symm z < f.symm (R y) ∧ f.symm (R y) < f.symm x := by
    obtain ⟨zy,yx,par,recY⟩ := ht y hy
    have eq : x = y+2*((x-y)/2) := by omega
    have h := record_overlap hno (d := (x-y)/2) (Or.inl ⟨by omega,by omega⟩) recY
      (by rw [← eq]; exact cov) (R y) (by
        have e : R y = y+3*((x-y)/2) := by unfold R; omega
        simp [e])
    rw [← eq] at h
    have le : f.symm z ≤ f.symm y := by
      rcases zy.eq_or_lt with rfl|lt
      · exact le_rfl
      · exact (inside y lt yx).1.le
    exact ⟨by unfold R; omega,le.trans_lt h.1,h.2⟩
  have injL : Set.InjOn L S := by
    intro y hy w hw eq
    have := hs y hy
    have := hs w hw
    unfold L at eq
    omega
  have injR : Set.InjOn R T := by
    intro y hy w hw eq
    have := ht y hy
    have := ht w hw
    unfold R at eq
    omega
  have disL : Disjoint I (S.image L) := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    exact (left u hu).1.asymm (Finset.mem_Ioo.mp hy).1
  have disR : Disjoint (I ∪ S.image L) (T.image R) := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    have ux := (right u hu).1
    rcases Finset.mem_union.mp hy with mem|mem
    · exact ux.asymm (Finset.mem_Ioo.mp mem).2
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp mem
    have := (left v hv).1
    omega
  have count : (I ∪ S.image L ∪ T.image R).card ≤ (Finset.Ioo (f.symm z) (f.symm x)).card := by
    apply Finset.card_le_card_of_injOn f.symm _ f.symm.injective.injOn
    intro y hy
    apply Finset.mem_Ioo.mpr
    rcases Finset.mem_union.mp hy with mem|mem
    · rcases Finset.mem_union.mp mem with orig|l
      · exact inside y (Finset.mem_Ioo.mp orig).1 (Finset.mem_Ioo.mp orig).2
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp l
      exact (left v hv).2
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp mem
    exact (right v hv).2
  rw [Finset.card_union_of_disjoint disR,Finset.card_union_of_disjoint disL,
    Finset.card_image_of_injOn injL,Finset.card_image_of_injOn injR,Nat.card_Ioo] at count
  unfold I at count
  rw [Int.card_Ioo] at count
  have := out x (Or.inl ⟨hz,zx⟩)
  omega

end Erdos195
