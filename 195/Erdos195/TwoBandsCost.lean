module

public import Erdos195.TripleScale

@[expose] public section
namespace Erdos195

/-- Fourth terms in one band either pay at the large cut or supply third
terms at the smaller cut. Each third term is charged at most twice. -/
private theorem single_band_cost {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {L U k : ℕ} (low : 5*U ≤ 6*L) (inside : 2*U ≤ k) (out : k ≤ 3*L)
    (wide : L+3 ≤ U) (early : ∀ x : ℤ, L < x.natAbs → rankGrowth f 2 < f.symm x) :
    ∃ D : Finset ℤ, (∀ y ∈ D, 3*L < y.natAbs ∧ y.natAbs < 3*U ∧ f.symm y ≤ rankGrowth f k) ∧
      6*U ≤ D.card + 2*(farCover f U).card + 6*L + 12 := by
  let I := Finset.Icc (3*(L : ℤ)+3) (3*(U : ℤ)-4)
  let J := Finset.Icc (4-3*(U : ℤ)) (-3*(L : ℤ)-3)
  let S := I ∪ J
  have dis : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have := Finset.mem_Icc.mp hy
    have := Finset.mem_Icc.mp hz
    omega
  have size : S.card + 6*L + 12 = 6*U := by
    unfold S
    rw [Finset.card_union_of_disjoint dis]
    simp only [I,J,Int.card_Icc]
    omega
  have geom (y : ℤ) (hy : y ∈ S) : 3*L+3 ≤ y.natAbs ∧ y.natAbs+4 ≤ 3*U := by
    simp only [S,I,J,Finset.mem_union,Finset.mem_Icc] at hy
    omega
  let d := fun y : ℤ => if y < 0 then -((y.natAbs / 3 : ℕ) : ℤ) else ((y.natAbs / 3 : ℕ) : ℤ)
  let t := fun y => y - d y
  let c := fun y : ℤ => y.natAbs % 2
  let P := fun y => f.symm y ≤ rankGrowth f k
  let D := S.filter P
  let A := S.filter (fun y => ¬ P y)
  have forced (y : ℤ) (hy : y ∈ A) : t y ∈ farCover f U := by
    obtain ⟨hs,late⟩ := Finset.mem_filter.mp hy
    obtain ⟨lo,hi⟩ := geom y hs
    let a := y - 3*d y
    let b := y - 2*d y
    have facts : a.natAbs ≤ 2 ∧ L < b.natAbs ∧ b.natAbs ≤ U ∧
        5*U < 3*(t y).natAbs ∧ (t y).natAbs ≤ k := by
      unfold a b t d
      split <;> omega
    obtain ⟨ha,hb,hb',ht,ht'⟩ := facts
    have ab := (le_rankGrowth_of_mem_Icc f (r := 2) (x := a) (by omega)).trans_lt (early b hb)
    have bb := le_rankGrowth_of_mem_Icc f (r := U) (x := b) (by omega)
    have tt := le_rankGrowth_of_mem_Icc f (r := k) (x := t y) (by omega)
    refine (far_mem f _ _).mpr ⟨?_,ht⟩
    by_contra! e
    have free := (fourFree_symm_iff f).mpr hno a b ab
    rw [show 2*b-a = t y by unfold a b t; omega, show 3*b-2*a = y by unfold a b; omega] at free
    exact free (bb.trans_lt e) (tt.trans_lt (lt_of_not_ge late))
  have inj : Set.InjOn (fun y => (t y,c y)) ↑A := by
    intro x hx y hy eq
    have := geom x (Finset.mem_filter.mp hx).1
    have := geom y (Finset.mem_filter.mp hy).1
    have et : t x = t y := congrArg Prod.fst eq
    have ec : c x = c y := congrArg Prod.snd eq
    unfold c at ec
    unfold t d at et
    split at et <;> split at et <;> omega
  have sub : A.image (fun y => (t y,c y)) ⊆ (farCover f U) ×ˢ Finset.range 2 := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨forced y hy,Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_image_iff.mpr inj,Finset.card_product,Finset.card_range] at cap
  have count : D.card + A.card = S.card := Finset.card_filter_add_card_filter_not P
  refine ⟨D,?_,by omega⟩
  intro y hy
  obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hy
  have := geom y hs
  exact ⟨by omega,by omega,hp⟩

/-- At each sufficiently large scale, apply the one-band count twice.
The exterior terms are disjoint because the bands meet only at a boundary. -/
theorem bands_cost {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ N : ℕ, ∀ m ≥ N, 216*m ≤ rankGrowth f (75*m) + 2*(farCover f (30*m)).card +
      2*(farCover f (36*m)).card + 36 := by
  let S := Finset.range (rankGrowth f 2 + 1)
  let M := S.sup (fun i => (f i).natAbs)
  refine ⟨M+1,fun m hm => ?_⟩
  have early (x : ℤ) (hx : 25*m < x.natAbs) : rankGrowth f 2 < f.symm x := by
    by_contra! e
    have mem : f.symm x ∈ S := Finset.mem_range.mpr (by omega)
    have le : (f (f.symm x)).natAbs ≤ M := Finset.le_sup (f := fun i => (f i).natAbs) mem
    rw [f.apply_symm_apply] at le
    omega
  obtain ⟨D,hd,sizeD⟩ := single_band_cost hno (L := 25*m) (U := 30*m) (k := 75*m)
    (by omega) (by omega) (by omega) (by omega) early
  obtain ⟨E,he,sizeE⟩ := single_band_cost hno (L := 30*m) (U := 36*m) (k := 75*m)
    (by omega) (by omega) (by omega) (by omega) (fun x hx => early x (by omega))
  have dis : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro y hy hz
    exact (hd y hy).2.1.not_ge (he y hz).1.le
  have cost := cover_extra f (75*m) (D ∪ E) id Function.injective_id (by
    intro y hy
    rcases Finset.mem_union.mp hy with h|h
    · have := hd y h
      exact ⟨by change 75*m < y.natAbs; omega,this.2.2⟩
    · have := he y h
      exact ⟨by change 75*m < y.natAbs; omega,this.2.2⟩)
  rw [Finset.card_union_of_disjoint dis] at cost
  omega

end Erdos195
