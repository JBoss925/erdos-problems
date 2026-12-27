module

public import Erdos195.NineRays
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Erdos195

/-- Put even numbers first, recursively using the same order after
division by two. At radius one use the order 0, -1, 1. -/
private theorem centered_order (R : ℕ) :
    ∃ (M : ℕ) (p : ℤ → ℕ), p 0 = 0 ∧
      (∀ x, |x| ≤ (R : ℤ) → p x < M) ∧
      (∀ x y, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → p x = p y → x = y) ∧
      (∀ x y z, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → |z| ≤ (R : ℤ) →
        x+z = 2*y → p x < p y → p y < p z → False) := by
  induction R with
  | zero =>
    refine ⟨1,fun _ => 0,rfl,by simp,?_,by simp⟩
    simp
  | succ R ih =>
    by_cases r : R = 0
    · subst R
      refine ⟨3,fun x => if x = 0 then 0 else if x < 0 then 1 else 2,rfl,?_,?_,?_⟩
      all_goals
        simp only [abs_eq_max_neg]
        intros
        split_ifs at * <;> omega
    obtain ⟨M,p,h,b,inj,no⟩ := ih
    let q := fun x : ℤ => p (x/2) + if x%2 = 0 then 0 else M
    have half (x : ℤ) (hx : |x| ≤ ((R+1 : ℕ) : ℤ)) : |x/2| ≤ (R : ℤ) := by
      rw [abs_eq_max_neg] at hx ⊢
      omega
    refine ⟨2*M,q,by simp [q,h],?_,?_,?_⟩
    · intro x hx
      have := b _ (half x hx)
      unfold q
      split <;> omega
    · intro x y hx hy e
      have := b _ (half x hx)
      have := b _ (half y hy)
      have := inj _ _ (half x hx) (half y hy)
      unfold q at e
      split_ifs at e <;> omega
    · intro x y z hx hy hz ap xy yz
      have := b _ (half x hx)
      have := b _ (half y hy)
      have := b _ (half z hz)
      have recur := no _ _ _ (half x hx) (half y hy) (half z hz)
      unfold q at xy yz
      apply recur <;> split_ifs at xy yz <;> omega

/-- In every finite window all signed scales can simultaneously use the
very same indices 1,2,4, even while avoiding every monotone triple. -/
theorem all_drops_model (R : ℕ) :
    ∃ p : ℤ → ℕ, p 0 = 0 ∧
      (∀ x y, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → p x = p y → x = y) ∧
      (∀ x y z, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → |z| ≤ (R : ℤ) →
        x+z = 2*y → p x < p y → p y < p z → False) ∧
      ∀ d : ℤ, d ≠ 0 → 4*|d| ≤ (R : ℤ) → p (4*d) < p (2*d) ∧ p (2*d) < p d := by
  obtain ⟨_,p,h,_,inj,no⟩ := centered_order R
  refine ⟨p,h,inj,no,?_⟩
  have down (d : ℤ) (hd : d ≠ 0) (bd : 2*|d| ≤ (R : ℤ)) : p (2*d) < p d := by
    have z : |(0 : ℤ)| ≤ (R : ℤ) := by simp
    have m : |d| ≤ (R : ℤ) := by omega
    have e : |2*d| ≤ (R : ℤ) := by rw [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)]; exact bd
    have first : p 0 < p d := by
      have ne : p 0 ≠ p d := fun eq => hd (inj _ _ z m eq).symm
      omega
    exact lt_of_le_of_ne (le_of_not_gt (no 0 d _ z m e (by omega) first))
      (fun eq => by have := inj _ _ e m eq; omega)
  intro d hd bd
  refine ⟨?_,down d hd (by omega)⟩
  rw [show 4*d = 2*(2*d) by omega]
  exact down _ (by omega) (by simp only [abs_eq_max_neg] at bd ⊢; omega)

end Erdos195
