module

public import Erdos195.AllDrops
public import Erdos195.RecordWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- Put 0 and 1 first and reverse the remaining centered 3-free order.
The only possible 2+2 crossing starts with 0,1, and 3 precedes 2.
All signed steps now use the common triple 4,6,9. -/
theorem shared_469_model (R : ℕ) (hR : 3 ≤ R) :
    ∃ p : ℤ → ℕ, p 0 = 0 ∧ p 1 = 1 ∧ p 1 < p 3 ∧ p 3 < p 2 ∧
      (∀ x y, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → p x = p y → x = y) ∧
      (∀ x y z w, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → |z| ≤ (R : ℤ) → |w| ≤ (R : ℤ) →
        x+z = 2*y → y+w = 2*z → p x < p y → p y < p z → p z < p w → False) ∧
      ∀ d : ℤ, d ≠ 0 → 9*|d| ≤ (R : ℤ) → p (9*d) < p (6*d) ∧ p (6*d) < p (4*d) := by
  obtain ⟨q,h0,inj,no,_⟩ := all_drops_model R
  let M := (Finset.Icc (-(R : ℤ)) R).sup q
  let p := fun x => if x = 0 then 0 else if x = 1 then 1 else M-q x+2
  have bd (x : ℤ) (hx : |x| ≤ (R : ℤ)) : q x ≤ M :=
    Finset.le_sup (f := q) (Finset.mem_Icc.mpr (abs_le.mp hx))
  have high (x : ℤ) (a : x ≠ 0) (b : x ≠ 1) : 1 < p x := by
    simp [p,a,b]
  have turn (x : ℤ) (hx : x ≠ 0) (size : 3*|x| ≤ (R : ℤ)) : q (2*x) < q (3*x) := by
    have z : |(0 : ℤ)| ≤ (R : ℤ) := by simp
    have b : |x| ≤ (R : ℤ) := by omega
    have c : |2*x| ≤ (R : ℤ) := by simp only [abs_eq_max_neg] at size ⊢; omega
    have d : |3*x| ≤ (R : ℤ) := by simp only [abs_eq_max_neg] at size ⊢; omega
    have h : q 0 < q x := by
      have ne : q 0 ≠ q x := fun e => hx (inj _ _ z b e).symm
      omega
    have l : q (2*x) < q x := lt_of_le_of_ne (le_of_not_gt (no 0 x _ z b c (by omega) h))
      (fun eq => by have := inj _ _ c b eq; omega)
    exact lt_of_le_of_ne (le_of_not_gt (fun g => no _ _ _ d c b (by omega) g l))
      (fun eq => by have := inj _ _ c d eq; omega)
  have rev (x : ℤ) (hne : x ≠ 0) (size : 3*|x| ≤ (R : ℤ)) : p (3*x) < p (2*x) := by
    have h := turn x hne size
    have := bd (3*x) (by simp only [abs_eq_max_neg] at size ⊢; omega)
    unfold p
    split_ifs <;> omega
  have r32 : p 3 < p 2 := by simpa using rev 1 (by decide) (by simp; omega)
  have p0 : p 0 = 0 := rfl
  have p1 : p 1 = 1 := rfl
  refine ⟨p,p0,p1,?_,r32,?_,?_,?_⟩
  · rw [p1]; exact high 3 (by decide) (by decide)
  · intro x y hx hy eq
    have := bd x hx
    have := bd y hy
    have := inj x y hx hy
    unfold p at eq
    split_ifs at eq <;> omega
  · intro x y z w hx hy hz hw e g xy yz zw
    have yl : 1 < p y := by
      by_contra! small
      have sep (u : ℤ) (hu : p u ≤ 1) : u = 0 ∨ u = 1 := by
        by_contra! ne
        exact hu.not_gt (high u ne.1 ne.2)
      have x0 := sep x (by omega)
      have y1 := sep y small
      rcases x0 with rfl|rfl <;> rcases y1 with rfl|rfl <;> try omega
      have hz3 : z = 2 := by omega
      have hw3 : w = 3 := by omega
      subst z w
      omega
    have cmp (u v : ℤ) (hu : |u| ≤ (R : ℤ)) (hv : |v| ≤ (R : ℤ))
        (a : 1 < p u) (b : p u < p v) : q v < q u := by
      have := bd u hu
      have := bd v hv
      unfold p at a b
      split_ifs at a b <;> omega
    exact no w z y hw hz hy (by omega) (cmp z w hz hw (yl.trans yz) zw) (cmp y z hy hz yl yz)
  · intro d hd size
    have a := rev (3*d) (by omega) (by simp only [abs_eq_max_neg] at size ⊢; omega)
    have b := rev (2*d) (by omega) (by simp only [abs_eq_max_neg] at size ⊢; omega)
    rw [show 3*(3*d) = 9*d by omega,show 2*(3*d) = 6*d by omega] at a
    rw [show 3*(2*d) = 6*d by omega,show 2*(2*d) = 4*d by omega] at b
    exact ⟨a,b⟩

end Erdos195
