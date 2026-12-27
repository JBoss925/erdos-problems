module

public import Erdos195.Windows
import Erdos195.FourBands

@[expose] public section
namespace Erdos195

/-- Any prescribed subset of a finite interval can occupy its first positions.
Use a 3-free order inside the subset and its reverse on the complement. -/
theorem arbitrary_first_block (R : ℕ) (S : Set ℤ) :
    ∃ p : ℤ → ℕ,
      (∀ x y : ℤ, x.natAbs ≤ R → y.natAbs ≤ R → p x = p y → x = y) ∧
      (∀ x y : ℤ, x.natAbs ≤ R → y.natAbs ≤ R → x ∈ S → y ∉ S → p x < p y) ∧
      ∀ a b c d : ℤ, a.natAbs ≤ R → b.natAbs ≤ R → c.natAbs ≤ R → d.natAbs ≤ R →
        c = 2*b-a → d = 3*b-2*a → p a < p b → p b < p c → p c < p d → False := by
  classical
  obtain ⟨M,q,_,bd,inj,free⟩ := band_order (2*R)
  let u := fun x : ℤ => q (x+R)
  let p := fun x : ℤ => (if x ∈ S then u x else 2*M-u x).toNat
  have bound (x : ℤ) (hx : x.natAbs ≤ R) : 0 ≤ u x ∧ u x < M :=
    bd (x+R) (by omega) (by omega)
  have one (x y : ℤ) (hx : x.natAbs ≤ R) (hy : y.natAbs ≤ R) (e : u x = u y) : x = y := by
    have := inj (x+R) (y+R) (by omega) (by omega) (by omega) (by omega) e
    omega
  have step (x y : ℤ) (hx : x.natAbs ≤ R) (hy : y.natAbs ≤ R) (lt : p x < p y) :
      (y ∈ S → x ∈ S ∧ u x < u y) ∧ (x ∉ S → y ∉ S ∧ u y < u x) := by
    have := bound x hx
    have := bound y hy
    unfold p at lt
    constructor
    · intro hy'
      rw [ite_eq_left hy'] at lt
      split at lt
      · exact ⟨by assumption, by omega⟩
      · omega
    · intro hx'
      rw [ite_eq_right hx'] at lt
      split at lt
      · omega
      · exact ⟨by assumption, by omega⟩
  have tri (x y z : ℤ) (hx : x.natAbs ≤ R) (hy : y.natAbs ≤ R) (hz : z.natAbs ≤ R)
      (ap : x+z = 2*y) : u x < u y → u y < u z → False :=
    free (x+R) (y+R) (z+R) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  refine ⟨p,?_,?_,?_⟩
  · intro x y hx hy e
    have := bound x hx
    have := bound y hy
    apply one x y hx hy
    unfold p at e
    split_ifs at e <;> omega
  · intro x y hx hy h k
    have := bound x hx
    have := bound y hy
    simp only [p,h,k,↓reduceIte]
    omega
  intro a b c d ha hb hc hd e g ab bc cd
  have i := step a b ha hb ab
  have j := step b c hb hc bc
  have k := step c d hc hd cd
  by_cases h : c ∈ S
  · exact tri a b c ha hb hc (by omega) (i.1 (j.1 h).1).2 (j.1 h).2
  by_cases l : b ∈ S
  · have ne : u b ≠ u c := fun eq => h ((one b c hb hc eq) ▸ l)
    have f := tri a b c ha hb hc (by omega) (i.1 l).2
    have g' := tri d c b hd hc hb (by omega) (k.2 h).2
    exact (lt_or_gt_of_ne ne).elim f g'
  exact tri d c b hd hc hb (by omega) (k.2 h).2 (j.2 l).2

/-- For each fixed inner radius, every larger window meets the sharp deadline
there. The outer budget is still allowed to depend on the window. -/
theorem one_deadline_fits (k R : ℕ) :
    FitsWindow (fun r => if r ≤ k then 2*k else 2*R) R := by
  obtain ⟨p,inj,first,free⟩ := arbitrary_first_block R {x | x.natAbs ≤ k}
  let I := Finset.Icc (-(R : ℤ)) R
  let A := fun x => I.filter fun y => p y ≤ p x
  let q := fun x => (A x).card - 1
  have mem (x : ℤ) (hx : x.natAbs ≤ R) : x ∈ A x :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),le_rfl⟩
  have strict (x y : ℤ) (hx : x.natAbs ≤ R) (hy : y.natAbs ≤ R) (h : p x < p y) :
      q x < q y := by
    have pos := Finset.card_pos.mpr ⟨x,mem x hx⟩
    have sub : A x ⊂ A y := by
      refine ⟨Finset.monotone_filter_right _ (fun z _ hz => le_trans hz h.le), ?_⟩
      intro e
      exact h.not_ge (Finset.mem_filter.mp (e (mem y hy))).2
    have := Finset.card_lt_card sub
    unfold q
    omega
  let B := fun r => if r ≤ k then 2*k else 2*R
  have bd (x : ℤ) (hx : x.natAbs ≤ R) : q x ≤ B x.natAbs := by
    unfold B q
    split
    · rename_i hk
      have sub : A x ⊆ Finset.Icc (-(k : ℤ)) k := by
        intro y hy
        obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hy
        have := Finset.mem_Icc.mp hi
        have yk : y.natAbs ≤ k := by
          by_contra e
          exact hp.not_gt (first x y hx (by omega) hk e)
        exact Finset.mem_Icc.mpr (by omega)
      have size := Finset.card_le_card sub
      rw [Int.card_Icc] at size
      omega
    · have size := Finset.card_le_card (show A x ⊆ I from Finset.filter_subset _ _)
      simp only [I,Int.card_Icc] at size
      omega
  let w := fun x : ℤ => min (q x) (B x.natAbs)
  have eq (x : ℤ) (hx : x.natAbs ≤ R) : w x = q x := min_eq_left (bd x hx)
  have lift (x y : ℤ) (hx : x.natAbs ≤ R) (hy : y.natAbs ≤ R) (h : w x < w y) :
      p x < p y := by
    rw [eq x hx, eq y hy] at h
    rcases lt_trichotomy (p x) (p y) with l|e|g
    · exact l
    · exact False.elim (h.ne (congrArg q (inj x y hx hy e)))
    · exact False.elim (h.asymm (strict y x hy hx g))
  refine ⟨fun x => ⟨w x,Nat.lt_succ_of_le (min_le_right _ _)⟩,?_,?_⟩
  · intro x y hx hy e
    change w x = w y at e
    rw [eq x hx, eq y hy] at e
    exact inj x y hx hy (by
      rcases lt_trichotomy (p x) (p y) with l|e'|g
      · exact False.elim ((strict x y hx hy l).ne e)
      · exact e'
      · exact False.elim ((strict y x hy hx g).ne e.symm))
  · intro a b c d ha hb hc hd e g ab bc cd
    exact free a b c d ha hb hc hd e g (lift a b ha hb ab) (lift b c hb hc bc)
      (lift c d hc hd cd)

end Erdos195
