module

public import Erdos195.Bilateral

@[expose] public section
namespace Erdos195

/-- If one side escapes, the first two positions on that side must
interleave with the opposite side in a prescribed direction. -/
theorem nine_cross_local {p : ℤ → ℕ} (inj : NineDistinct p) (free : NineFree p)
    (h1 : p 0 < p 1) (h2 : p 0 < p 2) (h3 : p 0 < p 3) (no : ¬ RayDrop p 9) :
    p 2 < p 1 ∧ p 1 < p (-2) ∧ p 2 < p 4 := by
  obtain ⟨h21,_,h54,h64⟩ := nine_missing_local inj free h1 h2 h3 no
  have up := ray_drop_step (n := 9) (p := p) (fun i j _ _ _ =>
    inj i j (by rw [abs_eq_max_neg]; omega) (by rw [abs_eq_max_neg]; omega) (by omega)) no
  have h14 : p 1 < p 4 := lt_of_le_of_ne
    (le_of_not_gt fun e => h54.asymm (up 1 4 5 (by decide) e)) (inj _ _ (by decide) (by decide) (by decide))
  refine ⟨h21,lt_of_le_of_ne (le_of_not_gt ?_) (inj _ _ (by decide) (by decide) (by decide)),h21.trans h14⟩
  intro e
  have h74 : p 7 < p 4 := lt_of_le_of_ne (le_of_not_gt (free (-2) 1 (by decide) (by decide) e h14))
    (inj _ _ (by decide) (by decide) (by decide))
  exact free 5 6 (by decide) (by decide) (up 4 5 6 (by decide) h54) (up 4 6 7 (by decide) h64)
    (up 4 7 8 (by decide) h74)

/-- Only six comparisons at the center are needed. Every sufficiently
large step at any fixed center satisfies them in an integer listing. -/
theorem nine_either_ray_local {p : ℤ → ℕ} (inj : NineDistinct p) (free : NineFree p)
    (early : ∀ i : ℤ, 1 ≤ |i| → |i| ≤ 3 → p 0 < p i) :
    RayDrop p 9 ∨ RayDrop (fun j => p (-j)) 9 := by
  have neg : NineFree (fun j => p (-j)) := by
    intro a b ha hd ab bc cd
    apply free (-a) (-b) (by simpa) (by rw [show 3*(-b)-2*(-a) = -(3*b-2*a) by omega,abs_neg]; exact hd) ab
    · rwa [show 2*(-b)-(-a) = -(2*b-a) by omega]
    · rwa [show 2*(-b)-(-a) = -(2*b-a) by omega,
        show 3*(-b)-2*(-a) = -(3*b-2*a) by omega]
  by_contra! h
  obtain ⟨l,m,_⟩ := nine_cross_local inj free (early 1 (by decide) (by decide))
    (early 2 (by decide) (by decide)) (early 3 (by decide) (by decide)) h.1
  obtain ⟨r,s,_⟩ := nine_cross_local (p := fun j => p (-j))
    (fun i j hi hj ne => inj (-i) (-j) (by simpa) (by simpa) (by omega)) neg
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
  have lt := (nine_cross_local (p := p) (fun _ _ _ _ => inj.ne) (fun a b _ _ => free a b) (early 1 (by decide) (by decide))
    (early 2 (by decide) (by decide)) (early 3 (by decide) (by decide)) h.1).2.2
  have gt := (nine_missing (p := fun j => p (2*j))
    (fun _ _ e => by have := inj e; omega) twice
    (early 2 (by decide) (by decide)) (early 4 (by decide) (by decide))
    (early 6 (by decide) (by decide)) h.2).1
  exact lt.asymm gt

/-- Simultaneous reflection and doubling constraints on every sufficiently
large grid through every anchor in a prescribed bounded interval. -/
theorem nine_all_large_steps {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (H : ℕ) :
    ∃ L : ℕ, ∀ a d : ℤ, |a| ≤ (H : ℤ) → (L : ℤ) < |d| →
      let p := fun j : ℤ => f.symm (a+j*d)
      RayDrop p 9 ∨ (RayDrop (fun j => p (-j)) 9 ∧ RayDrop (fun j => p (2*j)) 9) := by
  obtain ⟨R,far⟩ := escape_prefix f (rankGrowth f H)
  refine ⟨R+H,?_⟩
  intro a d ha hd p
  obtain ⟨inj,free⟩ := grid_free hno a d (by intro e; rw [e,abs_zero] at hd; omega)
  have early (i : ℤ) (hi : 1 ≤ |i|) : p 0 < p i := by
    have le := mul_le_mul_of_nonneg_right hi (abs_nonneg d)
    rw [one_mul,← abs_mul] at le
    have tri := abs_sub (a+i*d) a
    rw [add_sub_cancel_left] at tri
    unfold p
    rw [zero_mul,add_zero]
    exact (le_rankGrowth_of_mem_Icc f (abs_le.mp ha)).trans_lt (far _ (by omega))
  by_cases h : RayDrop p 9
  · exact Or.inl h
  exact Or.inr ⟨(nine_either_ray_local (p := p) (fun _ _ _ _ => inj.ne)
    (fun i j _ _ => free i j) (fun i hi _ => early i hi)).resolve_left h,
    (nine_doubled inj free (fun i hi _ => early i (hi.trans (le_abs_self i)))).resolve_left h⟩

end Erdos195
