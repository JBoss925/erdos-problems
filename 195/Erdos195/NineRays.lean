module

public import Erdos195.Bilateral

@[expose] public section
namespace Erdos195

/-- If one side escapes, the first two positions on that side must
interleave with the opposite side in a prescribed direction. -/
theorem nine_cross {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (h1 : p 0 < p 1) (h2 : p 0 < p 2) (h3 : p 0 < p 3) (no : ¬ RayDrop p 9) :
    p 2 < p 1 ∧ p 1 < p (-2) ∧ p 2 < p 4 := by
  obtain ⟨h21,_,h54,h64⟩ := nine_missing inj free h1 h2 h3 no
  have up (i j k : ℤ) (h : 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ 9)
      (drop : p j < p i) : p j < p k :=
    lt_of_le_of_ne (le_of_not_gt fun e => no ⟨i,j,k,h.1,h.2.1,h.2.2.1,h.2.2.2,e,drop⟩)
      (inj.ne h.2.2.1.ne)
  have h14 : p 1 < p 4 := lt_of_le_of_ne
    (le_of_not_gt fun e => h54.asymm (up 1 4 5 (by decide) e)) (inj.ne (by decide))
  refine ⟨h21,lt_of_le_of_ne (le_of_not_gt ?_) (inj.ne (by decide)),h21.trans h14⟩
  intro e
  have h74 : p 7 < p 4 := lt_of_le_of_ne (le_of_not_gt (free (-2) 1 e h14))
    (inj.ne (by decide))
  exact free 5 6 (up 4 5 6 (by decide) h54) (up 4 6 7 (by decide) h64)
    (up 4 7 8 (by decide) h74)

/-- Only six comparisons at the center are needed. Every sufficiently
large step at any fixed center satisfies them in an integer listing. -/
theorem nine_either_ray {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, 1 ≤ |i| → |i| ≤ 3 → p 0 < p i) :
    RayDrop p 9 ∨ RayDrop (fun j => p (-j)) 9 := by
  have neg : FourFree (fun j => p (-j)) := by
    intro a b ab bc cd
    apply free (-a) (-b) ab
    · rwa [show 2*(-b)-(-a) = -(2*b-a) by omega]
    · rwa [show 2*(-b)-(-a) = -(2*b-a) by omega,
        show 3*(-b)-2*(-a) = -(3*b-2*a) by omega]
  by_contra! h
  obtain ⟨l,m,_⟩ := nine_cross inj free (early 1 (by decide) (by decide))
    (early 2 (by decide) (by decide)) (early 3 (by decide) (by decide)) h.1
  obtain ⟨r,s,_⟩ := nine_cross (p := fun j => p (-j))
    (fun _ _ e => neg_injective (inj e)) neg
    (early (-1) (by decide) (by decide)) (early (-2) (by decide) (by decide))
    (early (-3) (by decide) (by decide)) h.2
  exact (l.trans m).asymm (r.trans s)

/-- A failure at one scale forces success at the doubled scale. -/
theorem nine_doubled {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, 1 ≤ i → i ≤ 6 → p 0 < p i) :
    RayDrop p 9 ∨ RayDrop (fun j => p (2*j)) 9 := by
  have twice : FourFree (fun j => p (2*j)) := by
    intro a b ab bc cd
    apply free (2*a) (2*b) ab
    · rwa [show 2*(2*b)-2*a = 2*(2*b-a) by omega]
    · rwa [show 2*(2*b)-2*a = 2*(2*b-a) by omega,
        show 3*(2*b)-2*(2*a) = 2*(3*b-2*a) by omega]
  by_contra! h
  have lt := (nine_cross inj free (early 1 (by decide) (by decide))
    (early 2 (by decide) (by decide)) (early 3 (by decide) (by decide)) h.1).2.2
  have gt := (nine_missing (p := fun j => p (2*j))
    (fun _ _ e => by have := inj e; omega) twice
    (early 2 (by decide) (by decide)) (early 4 (by decide) (by decide))
    (early 6 (by decide) (by decide)) h.2).1
  exact lt.asymm gt

end Erdos195
