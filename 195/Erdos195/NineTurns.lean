module

public import Erdos195.Basic

@[expose] public section
namespace Erdos195

private def Turn (a b c : ℕ) : Prop := (a < b ∧ c < b) ∨ (b < a ∧ b < c)

private theorem nine_turns (p : ℤ → ℕ) (h : ∀ a b c : ℤ, 3 ≤ a → a < b → b < c →
    c ≤ 11 → a+c = 2*b → Turn (p a) (p b) (p c))
    (e : p 9 < p 4) (f : p 11 < p 6) (g : p 8 < p 3) (j : p 11 < p 5) : False := by
  have t0 := h 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t1 := h 3 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t2 := h 3 7 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t3 := h 4 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t4 := h 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t5 := h 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t6 := h 5 8 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t7 := h 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t8 := h 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t9 := h 7 9 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t10 := h 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have t11 := h 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  clear h
  unfold Turn at *
  grind only

/-- On an affine grid, separating the early and late groups forces a monotone
triple among the nine middle points, regardless of their internal ordering. -/
theorem nine_middle_triple {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ a b : ℤ, -2 ≤ a → a ≤ 1 → 3 ≤ b → b ≤ 6 → p a < p b)
    (late : ∀ c d : ℤ, 8 ≤ c → c ≤ 11 → 13 ≤ d → d ≤ 17 → p c < p d) :
    ∃ a b c : ℤ, 3 ≤ a ∧ a < b ∧ b < c ∧ c ≤ 11 ∧ a+c = 2*b ∧
      (p a < p b ∧ p b < p c ∨ p c < p b ∧ p b < p a) := by
  by_contra! h
  have rev (a b c d : ℤ) (ha : -2 ≤ a ∧ a ≤ 1) (hb : 3 ≤ b ∧ b ≤ 6)
      (hc : 8 ≤ c ∧ c ≤ 11) (hd : 13 ≤ d ∧ d ≤ 17)
      (e : 2*b-a = c) (g : 3*b-2*a = d) : p c < p b := by
    have no := free a b (early a b ha.1 ha.2 hb.1 hb.2)
    rw [e,g] at no
    exact lt_of_le_of_ne (le_of_not_gt fun bc => no bc (late c d hc.1 hc.2 hd.1 hd.2))
      (fun eq => by have := inj eq; omega)
  apply nine_turns p _ (rev (-1) 4 9 14 (by decide) (by decide) (by decide) (by decide) rfl rfl)
    (rev 1 6 11 16 (by decide) (by decide) (by decide) (by decide) rfl rfl)
    (rev (-2) 3 8 13 (by decide) (by decide) (by decide) (by decide) rfl rfl)
    (rev (-1) 5 11 17 (by decide) (by decide) (by decide) (by decide) rfl rfl)
  intro a b c ha ab bc hc ap
  have := h a b c ha ab bc hc ap
  have nab : p a ≠ p b := fun e => ab.ne (inj e)
  have nbc : p b ≠ p c := fun e => bc.ne (inj e)
  unfold Turn
  grind

end Erdos195
