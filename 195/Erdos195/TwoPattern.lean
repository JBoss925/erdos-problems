module

public import Erdos195.AllDrops

@[expose] public section
namespace Erdos195

/-- Put the four special points first in the original 3-free order.
Only 420 can coincide with a nonzero multiple of four or six. -/
private def promoted (x : ℤ) : Prop := x = 0 ∨ x = 420 ∨ x = 490 ∨ x = 735

/-- The seven steps 420/i (1 ≤ i ≤ 7) all admit drops despite sharing
the same outward record. In fact two fixed index triples cover every
signed step that fits. Only steps 70 and 105 need the second triple. -/
theorem two_pattern_model (R : ℕ) (hR : 3780 ≤ R) :
    ∃ p : ℤ → ℕ, p 0 = 0 ∧ p 0 < p 420 ∧
      (∀ x, |x| ≤ (R : ℤ) → x ≠ 0 → x ≠ 420 → p 420 < p x) ∧
      (∀ x y, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → p x = p y → x = y) ∧
      (∀ x y z w, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → |z| ≤ (R : ℤ) → |w| ≤ (R : ℤ) →
        x+z = 2*y → y+w = 2*z → p x < p y → p y < p z → p z < p w → False) ∧
      ∀ d : ℤ, d ≠ 0 → 9*|d| ≤ (R : ℤ) →
        if d = 70 ∨ d = 105 then p (7*d) < p (3*d) ∧ p (3*d) < p (2*d)
        else p (9*d) < p (6*d) ∧ p (6*d) < p (4*d) := by
  classical
  obtain ⟨q,h0,inj,no,_⟩ := all_drops_model R
  have turn (d : ℤ) (hd : d ≠ 0) (bd : 3*|d| ≤ (R : ℤ)) :
      q (2*d) < q d ∧ q (2*d) < q (3*d) := by
    have z : |(0 : ℤ)| ≤ (R : ℤ) := by simp
    have a : |d| ≤ (R : ℤ) := by omega
    have b : |2*d| ≤ (R : ℤ) := by simp only [abs_eq_max_neg] at bd ⊢; omega
    have c : |3*d| ≤ (R : ℤ) := by simp only [abs_eq_max_neg] at bd ⊢; omega
    have first : q 0 < q d := by
      have ne : q 0 ≠ q d := fun e => hd (inj _ _ z a e).symm
      omega
    have down : q (2*d) < q d := lt_of_le_of_ne (le_of_not_gt (no 0 d _ z a b (by omega) first))
      (fun eq => by have := inj _ _ b a eq; omega)
    exact ⟨down,lt_of_le_of_ne (le_of_not_gt (fun e => no _ _ _ c b a (by omega) e down))
      (fun eq => by have := inj _ _ b c eq; omega)⟩
  have flip (x y z : ℤ) (h : 0 ≤ x ∧ x < y ∧ y < z ∧ z ≤ 735 ∧ x+z = 2*y) :
      (q x < q y → q z < q y) ∧ (q y < q x → q y < q z) := by
    have a : |x| ≤ (R : ℤ) := by rw [abs_eq_max_neg]; omega
    have b : |y| ≤ (R : ℤ) := by rw [abs_eq_max_neg]; omega
    have c : |z| ≤ (R : ℤ) := by rw [abs_eq_max_neg]; omega
    have ne : q y ≠ q z := fun e => h.2.2.1.ne (inj _ _ b c e)
    exact ⟨fun e => lt_of_le_of_ne (le_of_not_gt (no x y z a b c h.2.2.2.2 e)) ne.symm,
      fun e => lt_of_le_of_ne (le_of_not_gt fun f => no z y x c b a (by omega) f e) ne⟩
  have lock (d : ℤ) (hd : 0 < d) (bd : d ≤ 105) : q (6*d) < q (7*d) := by
    apply (flip (5*d) _ _ (by omega)).2
    apply (flip (4*d) _ _ (by omega)).1
    apply (flip (3*d) _ _ (by omega)).2
    apply (flip (2*d) _ _ (by omega)).1
    exact (turn d (by omega) (by rw [abs_eq_max_neg]; omega)).2
  have l : q 420 < q 490 := lock 70 (by decide) (by decide)
  have r : q 420 < q 735 :=
    (turn 210 (by decide) (by rw [abs_eq_max_neg]; omega)).2.trans
      (lock 105 (by decide) (by decide))
  let M := (Finset.Icc (-(R : ℤ)) R).sup q
  let p := fun x => if promoted x then q x else 2*M+1-q x
  have bd (x : ℤ) (hx : |x| ≤ (R : ℤ)) : q x ≤ M :=
    Finset.le_sup (f := q) (Finset.mem_Icc.mpr (abs_le.mp hx))
  have step (x y : ℤ) (hx : |x| ≤ (R : ℤ)) (hy : |y| ≤ (R : ℤ)) (lt : p x < p y) :
      (promoted y → promoted x ∧ q x < q y) ∧ (¬ promoted x → ¬ promoted y ∧ q y < q x) := by
    have := bd x hx
    have := bd y hy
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
  have zero : p 0 = 0 := by simp [p,promoted,h0]
  have record : p 420 = q 420 := by simp [p,promoted]
  have sz : |(420 : ℤ)| ≤ (R : ℤ) := by rw [abs_eq_max_neg]; omega
  refine ⟨p,zero,?_,?_,?_,?_,?_⟩
  · have ne : q 0 ≠ q 420 := fun e => by have := inj 0 _ (by simp) sz e; omega
    omega
  · intro x hx hne neq
    rw [record]
    unfold p
    split
    · rename_i hs
      unfold promoted at hs
      rcases hs with e|e|rfl|rfl
      · exact (hne e).elim
      · exact (neq e).elim
      · exact l
      · exact r
    · have := bd _ sz
      have := bd _ hx
      omega
  · intro x y hx hy e
    have := bd x hx
    have := bd y hy
    apply inj _ _ hx hy
    unfold p at e
    split_ifs at e <;> omega
  · intro a b c d ha hb hc hd e g ab bc cd
    have i := step a b ha hb ab
    have j := step b c hb hc bc
    have k := step c d hc hd cd
    by_cases h : promoted c
    · exact no a b c ha hb hc e (i.1 (j.1 h).1).2 (j.1 h).2
    by_cases m : promoted b
    · have ne : q b ≠ q c := fun eq => h ((inj b c hb hc eq) ▸ m)
      have f := no a b c ha hb hc e (i.1 m).2
      have g' := no d c b hd hc hb (by omega) (k.2 h).2
      exact (lt_or_gt_of_ne ne).elim f g'
    exact no d c b hd hc hb (by omega) (k.2 h).2 (j.2 m).2
  · intro d hd size
    rw [abs_eq_max_neg] at size
    have cap (x : ℤ) (hx : -9*max d (-d) ≤ x ∧ x ≤ 9*max d (-d)) : q x ≤ M :=
      bd x (by rw [abs_eq_max_neg]; omega)
    split
    · rename_i ex
      have h7 : promoted (7*d) := by unfold promoted; omega
      have h3 : ¬ promoted (3*d) := by unfold promoted; omega
      have h2 : ¬ promoted (2*d) := by unfold promoted; omega
      have := cap (7*d) (by omega)
      have := cap (3*d) (by omega)
      have := cap (2*d) (by omega)
      have := (turn d hd (by rw [abs_eq_max_neg]; omega)).2
      unfold p
      rw [ite_eq_left h7,ite_eq_right h3,ite_eq_right h2]
      omega
    · rename_i ex
      have h9 : ¬ promoted (9*d) := by unfold promoted; omega
      have h6 : ¬ promoted (6*d) := by unfold promoted; omega
      have h4 : ¬ promoted (4*d) := by unfold promoted; omega
      have := cap (9*d) (by omega)
      have := cap (6*d) (by omega)
      have := cap (4*d) (by omega)
      have a := (turn (3*d) (by omega) (by rw [abs_eq_max_neg]; omega)).2
      have b := (turn (2*d) (by omega) (by rw [abs_eq_max_neg]; omega)).2
      rw [show 2*(3*d) = 6*d by omega,show 3*(3*d) = 9*d by omega] at a
      rw [show 2*(2*d) = 4*d by omega,show 3*(2*d) = 6*d by omega] at b
      unfold p
      rw [ite_eq_right h9,ite_eq_right h6,ite_eq_right h4]
      omega

end Erdos195
