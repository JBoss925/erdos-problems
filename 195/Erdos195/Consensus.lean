module

public import Erdos195.DisjointSteps

@[expose] public section
namespace Erdos195

/-- Voters who fail to put x strictly before y. -/
def dissenters {n : ℕ} (F : Fin n → (ℕ ≃ ℤ)) (x y : ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i => (F i).symm y ≤ (F i).symm x

/-- All but at most k voters put x before y. -/
def consensusBefore {n : ℕ} (F : Fin n → (ℕ ≃ ℤ)) (k : ℕ) (x y : ℤ) : Prop :=
  (dissenters F x y).card ≤ k

/-- Any three consensus comparisons have at least two common supporters.
The comparisons need not be on the same set of points. -/
theorem consensus_three {n k : ℕ} (size : 3*k+2 ≤ n) {F : Fin n → (ℕ ≃ ℤ)}
    {a b c d e f : ℤ} (ab : consensusBefore F k a b)
    (cd : consensusBefore F k c d) (ef : consensusBefore F k e f) :
    let supports := fun i => (F i).symm a < (F i).symm b ∧
      (F i).symm c < (F i).symm d ∧ (F i).symm e < (F i).symm f
    ∃ i j, i ≠ j ∧ supports i ∧ supports j := by
  intro supports
  let U := dissenters F a b ∪ dissenters F c d ∪ dissenters F e f
  have bound : U.card ≤ 3*k := by
    unfold consensusBefore at ab cd ef
    have := Finset.card_union_le (dissenters F a b) (dissenters F c d)
    have h := Finset.card_union_le (dissenters F a b ∪ dissenters F c d) (dissenters F e f)
    unfold U
    omega
  have many : 1 < (Finset.univ \ U).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ,Fintype.card_fin]
    omega
  have good (i : Fin n) (hi : i ∈ Finset.univ \ U) : supports i := by
    simpa [U,dissenters,supports,and_assoc] using hi
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp many
  exact ⟨i,j,ne,good i hi,good j hj⟩

/-- Near-unanimity prevents directed triangles. Finiteness of the family
also prevents the consensus from accumulating infinitely many predecessors. -/
theorem consensus_listing {n k : ℕ} (size : 3*k+2 ≤ n) (F : Fin n → (ℕ ≃ ℤ))
    (agree : ∀ x y : ℤ, x ≠ y → consensusBefore F k x y ∨ consensusBefore F k y x) :
    ∃ f : ℕ ≃ ℤ, ∀ x y : ℤ, f.symm x < f.symm y ↔ consensusBefore F k x y := by
  have hit {x y : ℤ} (h : consensusBefore F k x y) : ∃ i, (F i).symm x < (F i).symm y := by
    obtain ⟨i,_,_,hi,_⟩ := consensus_three size h h h
    exact ⟨i,hi.1⟩
  have ord : StrictZOrder (consensusBefore F k) := by
    constructor
    · intro x h
      obtain ⟨i,hi⟩ := hit h
      exact lt_irrefl _ hi
    · intro x y z h g
      have no : ¬ consensusBefore F k z x := by
        intro back
        obtain ⟨i,_,_,⟨a,b,c⟩,_⟩ := consensus_three size h g back
        exact (a.trans b).asymm c
      have ne : x ≠ z := by
        rintro rfl
        obtain ⟨i,_,_,⟨a,b,_⟩,_⟩ := consensus_three size h g h
        exact a.asymm b
      exact (agree x z ne).resolve_right no
    · intro x y
      exact or_iff_not_imp_left.mpr (agree x y)
  apply ord.listing
  intro x
  have finite (i : Fin n) : {y : ℤ | (F i).symm y < (F i).symm x}.Finite :=
    (Set.finite_Iio ((F i).symm x)).preimage (F i).symm.injective.injOn
  exact (Set.finite_iUnion finite).subset fun _ h => Set.mem_iUnion.mpr (hit h)

/-- Fuse finitely many listings with pairwise disjoint bad lengths.
In particular five voters suffice if every pair splits at worst four to one. -/
theorem consensus_fusion {n k : ℕ} (size : 3*k+2 ≤ n) (F : Fin n → (ℕ ≃ ℤ))
    (agree : ∀ x y : ℤ, x ≠ y → consensusBefore F k x y ∨ consensusBefore F k y x)
    (disj : ∀ L i j, BadLength (F i) L → BadLength (F j) L → i = j) :
    ∃ f : ℕ ≃ ℤ, (∀ x y : ℤ, f.symm x < f.symm y ↔ consensusBefore F k x y) ∧
      ¬ HasMonotoneAP f 4 := by
  obtain ⟨f,iso⟩ := consensus_listing size F agree
  refine ⟨f,iso,?_⟩
  intro ap
  obtain ⟨a,d,_,h,g,t⟩ := (hasMonotoneAP_four_iff f).mp ap
  obtain ⟨i,j,ne,u,v⟩ := consensus_three size ((iso _ _).mp h)
    ((iso _ _).mp g) ((iso _ _).mp t)
  exact ne (disj d.natAbs i j ⟨a,d,rfl,u⟩ ⟨a,d,rfl,v⟩)

/-- Answer three is equivalent to the five-voter problem. Repetition of
a genuine avoiding listing is allowed in the forward direction. -/
theorem answer_three_iff_consensus :
    Erdos195Answer 3 ↔ ∃ F : Fin 5 → (ℕ ≃ ℤ),
      (∀ x y : ℤ, x ≠ y → consensusBefore F 1 x y ∨ consensusBefore F 1 y x) ∧
      ∀ L i j, BadLength (F i) L → BadLength (F j) L → i = j := by
  rw [erdos195Answer_three_iff]
  constructor
  · rintro ⟨f,avoid⟩
    have good {x y : ℤ} (h : f.symm x < f.symm y) :
        consensusBefore (fun _ : Fin 5 => f) 1 x y := by
      simp [consensusBefore,dissenters,h.not_ge]
    refine ⟨fun _ => f,?_,?_⟩
    · intro x y ne
      exact (lt_or_gt_of_ne (f.symm.injective.ne ne)).imp good good
    · rintro L i j ⟨a,d,_,h,g,t⟩ _
      have ne : d ≠ 0 := by rintro rfl; simp at h
      exact False.elim (avoid ((hasMonotoneAP_four_iff f).mpr ⟨a,d,ne,h,g,t⟩))
  · rintro ⟨F,agree,disj⟩
    obtain ⟨f,_,free⟩ := consensus_fusion (by decide : 3*1+2 ≤ 5) F agree disj
    exact ⟨f,free⟩

end Erdos195
