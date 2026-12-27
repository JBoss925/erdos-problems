module

public import Erdos195.NineRays
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- A drop in the first nine points from a shared origin, with signed step d. -/
def ScaleDrop (p : ℤ → ℕ) (d : ℤ) : Prop := RayDrop (fun j => p (j*d)) 9

def BothDrop (p : ℤ → ℕ) (d : ℤ) : Prop := ScaleDrop p d ∧ ScaleDrop p (-d)

/-- The entries needed from a failed scale, expressed in the original coordinates. -/
structure MissOrder (p : ℤ → ℕ) (d : ℤ) : Prop where
  near : p (2*d) < p d
  cross : p (2*d) < p (-d)
  back : p d < p (-2*d)
  four : p (2*d) < p (4*d)
  eight : p (2*d) < p (8*d)
  six : p (6*d) < p (3*d)
  seven : p (8*d) < p (7*d)

/-- Only a finite nine-position check is needed for each failed scale. -/
def GridSafe (p : ℤ → ℕ) (d : ℤ) : Prop :=
  let q := fun j : ℤ => p (j*d)
  NineDistinct q ∧ NineFree q ∧ ∀ i : ℤ, 1 ≤ i → i ≤ 3 → q 0 < q i

theorem missing_order_local {p : ℤ → ℕ} {d : ℤ} (safe : GridSafe p d)
    (no : ¬ ScaleDrop p d) : MissOrder p d := by
  let q := fun j : ℤ => p (j*d)
  obtain ⟨iq,fq,first⟩ := safe
  have h1 := first 1 (by decide) (by decide)
  have h2 := first 2 (by decide) (by decide)
  have h3 := first 3 (by decide) (by decide)
  obtain ⟨h21,hm,h54,h64⟩ := nine_missing_local iq fq h1 h2 h3 no
  obtain ⟨_,hb,h24⟩ := nine_cross_local (p := q) iq fq h1 h2 h3 no
  have up := ray_drop_step (n := 9) (p := q) (fun i j _ lt _ =>
    iq i j (by rw [abs_eq_max_neg]; omega) (by rw [abs_eq_max_neg]; omega) lt.ne) no
  have h63 : q 6 < q 3 := lt_of_le_of_ne
    (le_of_not_gt fun e => fq 0 3 (by decide) (by decide) h3 e (up 4 6 9 (by decide) h64)) (iq _ _ (by decide) (by decide) (by decide))
  have h87 : q 8 < q 7 := lt_of_le_of_ne
    (le_of_not_gt (fq 5 6 (by decide) (by decide) (up 4 5 6 (by decide) h54) (up 4 6 7 (by decide) h64)))
    (iq _ _ (by decide) (by decide) (by decide))
  exact ⟨by simpa [q] using h21, by simpa [q] using hm, by simpa [q] using hb,
    h24,up 1 2 8 (by decide) h21,h63,h87⟩

theorem grid_safe {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i) {d : ℤ} (hd : d ≠ 0)
    : GridSafe p d := by
  let q := fun j : ℤ => p (j*d)
  have iq : Function.Injective q := fun _ _ e => mul_right_cancel₀ hd (inj e)
  have fq : FourFree q := by
    intro i j ij jk kl
    apply free (i*d) (j*d) ij
    · rwa [show 2*(j*d)-i*d = (2*j-i)*d by ring]
    · rwa [show 2*(j*d)-i*d = (2*j-i)*d by ring,
        show 3*(j*d)-2*(i*d) = (3*j-2*i)*d by ring]
  have first (i : ℤ) (hi : i ≠ 0) : q 0 < q i := by
    simpa only [q,zero_mul] using early _ (mul_ne_zero hi hd)
  exact ⟨fun _ _ _ _ => iq.ne,fun i j _ _ => fq i j,fun i hi _ => first i (by omega)⟩

theorem missing_order {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i) {d : ℤ} (hd : d ≠ 0)
    (no : ¬ ScaleDrop p d) : MissOrder p d := by
  exact missing_order_local (grid_safe inj free early hd) no

/-- The failures force a strict cycle through 2d, 8d and -4d. -/
theorem alternating_cycle {p : ℤ → ℕ} {d : ℤ}
    (a : MissOrder p d) (b : MissOrder p (-(2*d))) (c : MissOrder p (4*d)) : False := by
  have i := a.eight
  have j := b.cross
  have k := c.cross
  rw [show 2* -(2*d) = -(4*d) by omega, neg_neg] at j
  rw [show 2*(4*d) = 8*d by omega] at k
  exact i.asymm (k.trans j)

/-- A pair of alternating failures already forces the fourth term of
(-4,2,8,14) to arrive early, giving a specific descending triple. -/
theorem alternating_reversal {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    {d : ℤ} (hd : d ≠ 0) (a : MissOrder p d) (b : MissOrder p (-(2*d))) :
    p (14*d) < p (8*d) ∧ p (8*d) < p (7*d) := by
  have j := b.cross
  rw [show 2* -(2*d) = -(4*d) by omega, neg_neg] at j
  have h := free (-(4*d)) (2*d) j
  rw [show 2*(2*d)- -(4*d) = 8*d by omega,
    show 3*(2*d)-2* -(4*d) = 14*d by omega] at h
  exact ⟨lt_of_le_of_ne (le_of_not_gt (h a.eight)) (inj.ne (by omega)),a.seven⟩

theorem two_three_drop {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i) {d : ℤ} (hd : d ≠ 0) :
    ScaleDrop p (2*d) ∨ ScaleDrop p (3*d) := by
  by_contra! h
  have i := (missing_order inj free early (by omega) h.1).six
  have j := (missing_order inj free early (by omega) h.2).four
  rw [show 6*(2*d) = 4*(3*d) by omega,show 3*(2*d) = 2*(3*d) by omega] at i
  exact i.asymm j

theorem two_four_seven_drop {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i) {d : ℤ} (hd : d ≠ 0) :
    ScaleDrop p (2*d) ∨ ScaleDrop p (-(4*d)) ∨ ScaleDrop p (7*d) := by
  by_contra! h
  have i := missing_order inj free early (by omega) h.1
  have j := missing_order inj free early (by omega) h.2.1
  rw [show 4*d = 2*(2*d) by omega] at j
  obtain ⟨l,r⟩ := alternating_reversal inj free (by omega) i j
  have t := (missing_order inj free early (by omega) h.2.2).four
  rw [show 2*(7*d) = 7*(2*d) by omega,show 4*(7*d) = 14*(2*d) by omega] at t
  exact t.asymm (l.trans r)

private theorem following_sign {p : ℤ → ℕ} {d : ℤ}
    (pos : GridSafe p (2*d)) (neg : GridSafe p (-(2*d)))
    (a : MissOrder p d) (bad : ¬ BothDrop p (2*d)) : MissOrder p (-(2*d)) := by
  apply missing_order_local neg
  intro e
  have j := (missing_order_local pos (fun h => bad ⟨h,e⟩)).near
  rw [show 2*(2*d) = 4*d by omega] at j
  exact a.four.asymm j

/-- Only the six signed grids are tested. -/
theorem dyadic_bilateral_local {p : ℤ → ℕ}
    (safe : ∀ t : ℤ, |t| = 1 ∨ |t| = 2 ∨ |t| = 4 → GridSafe p t) :
    BothDrop p 1 ∨ BothDrop p 2 ∨ BothDrop p 4 := by
  by_contra! h
  have run (t : ℤ) (ht : |t| = 1) (fail : ¬ ScaleDrop p t) : False := by
    have alt (s : ℤ) (hs : |s| = 2 ∨ |s| = 4) : ¬ BothDrop p s := by
      intro e
      have cases : s = 2 ∨ s = -2 ∨ s = 4 ∨ s = -4 := by rw [abs_eq_max_neg] at hs; omega
      rcases cases with rfl|rfl|rfl|rfl
      · exact h.2.1 e
      · exact h.2.1 ⟨by simpa using e.2,e.1⟩
      · exact h.2.2 e
      · exact h.2.2 ⟨by simpa using e.2,e.1⟩
    have a := missing_order_local (safe t (.inl ht)) fail
    have m := following_sign (safe _ (by simp [abs_mul,ht]))
      (safe _ (by simp [abs_mul,ht])) a (alt _ (by simp [abs_mul,ht]))
    have z := following_sign (safe _ (by simp [abs_mul,ht]))
      (safe _ (by simp [abs_mul,ht])) m (alt _ (by simp [abs_mul,ht]))
    rw [show -(2* -(2*t)) = 4*t by omega] at z
    exact alternating_cycle a m z
  exact h.1 ⟨Classical.byContradiction fun e => run 1 (by decide) e,Classical.byContradiction fun e => run (-1) (by decide) e⟩

theorem dyadic_bilateral {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i) {d : ℤ} (hd : d ≠ 0) :
    BothDrop p d ∨ BothDrop p (2*d) ∨ BothDrop p (4*d) := by
  let q := fun j : ℤ => p (j*d)
  have safe (t : ℤ) (ht : |t| = 1 ∨ |t| = 2 ∨ |t| = 4) : GridSafe q t := by
    have nz : t ≠ 0 := by intro e; simp [e] at ht
    simpa only [GridSafe,q,mul_assoc] using grid_safe inj free early (mul_ne_zero nz hd)
  simpa only [BothDrop,ScaleDrop,q,mul_assoc,neg_mul,one_mul] using dyadic_bilateral_local safe

end Erdos195
