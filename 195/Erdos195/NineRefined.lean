module

public import Erdos195.MiddleCycle
public import Erdos195.NineTurns

@[expose] public section
namespace Erdos195

/-- Four early points and four late points force one of ten oriented
triples. All nonconsecutive options run backwards with step two or three. -/
theorem nine_oriented {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ a b : ℤ, -2 ≤ a → a ≤ 1 → 3 ≤ b → b ≤ 6 → p a < p b)
    (late : ∀ c d : ℤ, 8 ≤ c → c ≤ 11 → 13 ≤ d → d ≤ 16 → p c < p d) :
    let T := fun a b c => p a < p b ∧ p b < p c
    T 5 6 7 ∨ T 9 7 5 ∨ T 9 6 3 ∨ T 11 8 5 ∨ T 8 7 6 ∨ T 7 8 9 ∨
      T 10 8 6 ∨ T 11 9 7 ∨ T 7 5 3 ∨ T 8 6 4 := by
  have rev (x y : ℤ) (hx : 3 ≤ x ∧ x ≤ 6) (hy : 8 ≤ y ∧ y ≤ 11)
      (he : -2 ≤ 2*x-y ∧ 2*x-y ≤ 1) (hl : 13 ≤ 2*y-x ∧ 2*y-x ≤ 16) : p y < p x :=
    reverse_middle inj free (early _ _ he.1 he.2 hx.1 hx.2) (late _ _ hy.1 hy.2 hl.1 hl.2)
  have a := rev 3 8 (by decide) (by decide) (by decide) (by decide)
  have b := rev 4 9 (by decide) (by decide) (by decide) (by decide)
  have c := rev 5 10 (by decide) (by decide) (by decide) (by decide)
  have d := rev 5 9 (by decide) (by decide) (by decide) (by decide)
  have e := rev 6 11 (by decide) (by decide) (by decide) (by decide)
  have g : p 3 < p 5 → p 5 < p 7 → False :=
    free 1 3 (early 1 3 (by decide) (by decide) (by decide) (by decide))
  have h : p 7 < p 9 → p 9 < p 11 → False := fun i j =>
    free 7 9 i j (late 11 13 (by decide) (by decide) (by decide) (by decide))
  clear early late rev free
  dsimp only
  grind only [Function.Injective]

end Erdos195
