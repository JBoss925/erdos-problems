module

public import Erdos195.ChildReflection
public import Erdos195.Consensus

@[expose] public section
namespace Erdos195

/-- More than twice the dissent allowance suffices to transmit reflection. -/
theorem consensus_reflects {n k : ℕ} {F : Fin n → (ℕ ≃ ℤ)} {g : ℕ ≃ ℤ}
    (iso : ∀ x y : ℤ, g.symm x < g.symm y ↔ consensusBefore F k x y)
    (S : Finset (Fin n)) (many : 2*k < S.card) (ref : ∀ i ∈ S, ReflectOdds (F i)) :
    ReflectOdds g := by
  intro b x odd h
  by_contra fail
  have ne : 2*b ≠ 4*b-x := by omega
  have back := (iso _ _).mp (lt_of_le_of_ne (le_of_not_gt fail) (g.symm.injective.ne ne))
  have front := (iso _ _).mp h
  have sub : S ⊆ dissenters F x (2*b) ∪ dissenters F (2*b) (4*b-x) := by
    intro i hi
    simp only [dissenters, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_iff_not_imp_left.mpr fun e => (ref i hi b x odd (lt_of_not_ge e)).le
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  unfold consensusBefore at front back
  omega

/-- The same triple occurs in at least n-2k voters. Its center is late
even in voters that disagree on the triple. -/
theorem shared_child_triple {n k : ℕ} (size : 3*k+2 ≤ n) (F : Fin n → (ℕ ≃ ℤ))
    (agree : ∀ x y : ℤ, x ≠ y → consensusBefore F k x y ∨ consensusBefore F k y x)
    (S : Finset (Fin n)) (many : 2*k < S.card) (ref : ∀ i ∈ S, ReflectOdds (F i))
    {c : ℤ} (hc : c = 1 ∨ c = 3) (N : ℕ) :
    ∃ x y : ℤ, x%4 = 4-c ∧ y%4 = c ∧ (∀ i, N < (F i).symm x) ∧
      ∃ T : Finset (Fin n), n-2*k ≤ T.card ∧
        ∀ i ∈ T, (F i).symm y < (F i).symm x ∧ (F i).symm x < (F i).symm (2*x-y) := by
  obtain ⟨g,iso⟩ := consensus_listing size F agree
  let B (i : Fin n) := (Finset.range (N+1)).sup fun m => g.symm (F i m)
  obtain ⟨x,y,late,hx,hy,a,b⟩ := reflected_child_triple
    (consensus_reflects iso S many ref) hc (Finset.univ.sup B)
  refine ⟨x,y,hx,hy,?_,Finset.univ \ (dissenters F y x ∪ dissenters F x (2*x-y)),?_,?_⟩
  · intro i
    by_contra! early
    have le : g.symm (F i ((F i).symm x)) ≤ B i :=
      Finset.le_sup (f := fun m => g.symm (F i m)) (Finset.mem_range.mpr (Nat.lt_succ_of_le early))
    rw [Equiv.apply_symm_apply] at le
    exact late.not_ge (le.trans (Finset.le_sup (f := B) (Finset.mem_univ i)))
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have u := (iso _ _).mp a
    have v := (iso _ _).mp b
    unfold consensusBefore at u v
    have := Finset.card_union_le (dissenters F y x) (dissenters F x (2*x-y))
    omega
  · intro i hi
    simpa [dissenters] using hi

end Erdos195
