module

public import Erdos195.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- An early first term and a late fourth term reverse the middle edge. -/
theorem reverse_middle {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    {x y : ℤ} (early : p (2*x-y) < p x) (late : p y < p (2*y-x)) :
    p y < p x := by
  have h := free (2*x-y) x early
  rw [show 2*x-(2*x-y) = y by omega,show 3*x-2*(2*x-y) = 2*y-x by omega] at h
  apply lt_of_le_of_ne (le_of_not_gt fun e => h e late)
  intro eq
  have := inj eq
  exact early.ne (congrArg p (by omega))

/-- Even an infinite nonempty family must contain a point from which
no reversed middle edge stays in the family. -/
theorem middle_sink {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    {S : Set ℤ} (ne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, p (2*x-y) < p x → p (2*y-x) ≤ p y := by
  classical
  obtain ⟨a,ha⟩ := ne
  have ex : ∃ n, ∃ x ∈ S, p x = n := ⟨_,a,ha,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.find_spec ex
  refine ⟨x,hx,?_⟩
  intro y hy early
  have le : p x ≤ p y := e.trans_le (Nat.find_min' ex ⟨y,hy,rfl⟩)
  exact le_of_not_gt fun late => le.not_gt (reverse_middle inj free early late)

/-- Each doubling edge closes a progression with the same initial anchor.
The last edge back to d uses the second anchor (2^(n+1)-1)d.
Coefficients are relative to the first anchor. -/
theorem doubling_cycle {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (d : ℤ) (n : ℕ)
    (early : ∀ i : ℕ, i < n → p 0 < p (2^i*d))
    (close : p (2*(2^n*d)-d) < p (2^n*d)) :
    (∃ i : ℕ, i < n ∧ p (3*(2^i*d)) ≤ p (2*(2^i*d))) ∨
      p (2*d-2^n*d) ≤ p d := by
  by_contra! bad
  have back := reverse_middle inj free close bad.2
  have chain (i : ℕ) (hi : i ≤ n) : p (2^i*d) ≤ p d := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : p (2*(2^i*d)-2*(2^i*d)) < p (2^i*d) := by
        rw [sub_self]
        exact early i hi
      have l : p (2*(2^i*d)) < p (2*(2*(2^i*d))-2^i*d) := by
        rw [show 2*(2*(2^i*d))-2^i*d = 3*(2^i*d) by ring]
        exact bad.1 i hi
      rw [show (2 : ℤ)^(i+1)*d = 2*(2^i*d) by rw [pow_succ]; ring]
      exact (reverse_middle inj free e l).le.trans (ih (by omega))
  exact back.not_ge (chain n le_rfl)

/-- The cycle 1 → 2 → 4 → 1 on a seven-step grid uses only six
comparisons. No internal order of the three middle points is assumed. -/
theorem seven_cycle {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (a d : ℤ) (e₁ : p a < p (a+d)) (e₂ : p a < p (a+2*d))
    (e₄ : p (a+7*d) < p (a+4*d)) :
    p (a+3*d) < p (a+2*d) ∨ p (a+6*d) < p (a+4*d) ∨ p (a-2*d) < p (a+d) := by
  have turn (x y : ℤ) (h : p (2*x-y) < p x) (ne : x ≠ y)
      (late : p y ≤ p (2*y-x)) : p y < p x :=
    reverse_middle inj free h (lt_of_le_of_ne late (inj.ne (by omega)))
  have nd : d ≠ 0 := fun e => e₁.ne (congrArg p (by omega))
  by_contra! fail
  have h₁ := turn (a+d) (a+2*d) (by rwa [show 2*(a+d)-(a+2*d) = a by omega])
    (by omega) (by rw [show 2*(a+2*d)-(a+d) = a+3*d by omega]; exact fail.1)
  have h₂ := turn (a+2*d) (a+4*d) (by rwa [show 2*(a+2*d)-(a+4*d) = a by omega])
    (by omega) (by rw [show 2*(a+4*d)-(a+2*d) = a+6*d by omega]; exact fail.2.1)
  have h₄ := turn (a+4*d) (a+d) (by rwa [show 2*(a+4*d)-(a+d) = a+7*d by omega])
    (by omega) (by rw [show 2*(a+d)-(a+4*d) = a-2*d by omega]; exact fail.2.2)
  exact h₄.asymm (h₂.trans h₁)

end Erdos195
