module

public import Erdos195.DisjointSteps
public import Erdos195.Windows
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- The window can move, and the ranks within it can be compressed. -/
def LocalBudget (f : ℕ ≃ ℤ) (B : ℕ → ℕ) (R : ℕ) : Prop :=
  ∃ (t : ℤ) (p : ∀ x : ℤ, Fin (B x.natAbs+1)), ∀ x y : ℤ,
    x.natAbs ≤ R → y.natAbs ≤ R →
    ((p x).val < (p y).val ↔ f.symm (t+x) < f.symm (t+y))

private theorem budget_forces_length {f : ℕ ≃ ℤ} {B : ℕ → ℕ} {R : ℕ}
    (no : ¬ FitsWindow B R) (fit : LocalBudget f B R) :
    ∃ L ∈ Finset.Icc 1 (2*R/3), BadLength f L := by
  obtain ⟨t,p,iso⟩ := fit
  have inj (x y : ℤ) (hx : x.natAbs ≤ R) (hy : y.natAbs ≤ R)
      (eq : (p x).val = (p y).val) : x = y := by
    apply add_left_cancel (a := t)
    apply f.symm.injective
    exact le_antisymm (le_of_not_gt fun h => eq.not_gt ((iso _ _ hy hx).mpr h))
      (le_of_not_gt fun h => eq.not_lt ((iso _ _ hx hy).mpr h))
  have h := fun free => no ⟨p,inj,free⟩
  change ¬ (∀ a b c d : ℤ, a.natAbs ≤ R → b.natAbs ≤ R → c.natAbs ≤ R → d.natAbs ≤ R →
    c = 2*b-a → d = 3*b-2*a → (p a).val < (p b).val → (p b).val < (p c).val →
      (p c).val < (p d).val → False) at h
  push Not at h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,e,g,x,y,z⟩ := h
  have u := (iso a b ha hb).mp x
  have v := (iso b c hb hc).mp y
  have w := (iso c d hc hd).mp z.1
  have ne : a ≠ b := fun eq => u.ne (by rw [eq])
  refine ⟨(b-a).natAbs,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,t+a,b-a,rfl,?_⟩
  rw [show t+a+(b-a) = t+b by omega,show t+a+2*(b-a) = t+c by omega,
      show t+a+3*(b-a) = t+d by omega]
  exact ⟨u,v,w⟩

/-- A compactness criterion for disjoint failure lengths. More
than floor(2R/3) successful budget tests force an avoiding window, even
when their translations and compressed ranks all differ. -/
theorem answer_three_iff_fusion :
    Erdos195Answer 3 ↔ ∃ (B : ℕ → ℕ) (F : ℕ → (ℕ ≃ ℤ)), Monotone B ∧
      (∀ L i j, BadLength (F i) L → BadLength (F j) L → i = j) ∧
      ∀ R : ℕ, ∃ I : Finset ℕ, 2*R/3 < I.card ∧ ∀ i ∈ I, LocalBudget (F i) B R := by
  constructor
  · intro ans
    obtain ⟨f,avoid⟩ := erdos195Answer_three_iff.mp ans
    refine ⟨rankGrowth f,fun _ => f,rankGrowth_mono f,?_,?_⟩
    · rintro L i j ⟨a,d,_,u,v,w⟩ _
      have ne : d ≠ 0 := by rintro rfl; simp at u
      exact False.elim (avoid ((hasMonotoneAP_four_iff f).mpr ⟨a,d,ne,u,v,w⟩))
    · intro R
      refine ⟨Finset.range (2*R/3+1),by simp,?_⟩
      intro i _
      refine ⟨0,fun x => ⟨f.symm x,Nat.lt_succ_of_le
        (le_rankGrowth_of_mem_Icc f (by omega))⟩,?_⟩
      intro x y _ _
      simp
  · rintro ⟨B,F,mono,disj,good⟩
    refine answer_three_iff_windows.mpr ⟨B,mono,?_⟩
    intro R
    obtain ⟨I,card,fit⟩ := good R
    by_contra no
    choose! L hL bad using fun i hi => budget_forces_length no (fit i hi)
    have bound := Finset.card_le_card_of_injOn (s := I) (t := Finset.Icc 1 (2*R/3)) L
      (fun i h => hL i h) (fun i hi j hj eq => disj _ i j (bad i hi) (eq.symm ▸ bad j hj))
    rw [Nat.card_Icc] at bound
    omega

end Erdos195
