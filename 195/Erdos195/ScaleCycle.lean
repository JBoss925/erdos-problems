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

theorem missing_order {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i) {d : ℤ} (hd : d ≠ 0)
    (no : ¬ ScaleDrop p d) : MissOrder p d := by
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
  have h1 := first 1 (by decide)
  have h2 := first 2 (by decide)
  have h3 := first 3 (by decide)
  obtain ⟨h21,hm,h54,h64⟩ := nine_missing iq fq h1 h2 h3 no
  obtain ⟨_,hb,h24⟩ := nine_cross_local (p := q) (fun _ _ _ _ => iq.ne)
    (fun i j _ _ => fq i j) h1 h2 h3 no
  have up := ray_drop_step (n := 9) (p := q) (fun _ _ _ lt _ => iq.ne lt.ne) no
  have h63 : q 6 < q 3 := lt_of_le_of_ne
    (le_of_not_gt fun e => fq 0 3 h3 e (up 4 6 9 (by decide) h64)) (iq.ne (by decide))
  have h87 : q 8 < q 7 := lt_of_le_of_ne
    (le_of_not_gt (fq 5 6 (up 4 5 6 (by decide) h54) (up 4 6 7 (by decide) h64)))
    (iq.ne (by decide))
  exact ⟨by simpa [q] using h21, by simpa [q] using hm, by simpa [q] using hb,
    h24,up 1 2 8 (by decide) h21,h63,h87⟩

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

private theorem following_sign {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i) {d : ℤ} (hd : d ≠ 0)
    (a : MissOrder p d) (bad : ¬ BothDrop p (2*d)) : MissOrder p (-(2*d)) := by
  apply missing_order inj free early (by omega)
  intro e
  have j := (missing_order inj free early (show 2*d ≠ 0 by omega)
    (fun h => bad ⟨h,e⟩)).near
  rw [show 2*(2*d) = 4*d by omega] at j
  exact a.four.asymm j

/-- In every three consecutive dyadic scales one scale works on both sides. -/
theorem dyadic_bilateral {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i) {d : ℤ} (hd : d ≠ 0) :
    BothDrop p d ∨ BothDrop p (2*d) ∨ BothDrop p (4*d) := by
  by_contra! h
  have run (t : ℤ) (ht : t ≠ 0) (fail : ¬ ScaleDrop p t)
      (b : ¬ BothDrop p (2*t)) (c : ¬ BothDrop p (4*t)) : False := by
    have a := missing_order inj free early ht fail
    have m := following_sign inj free early ht a b
    have z := following_sign inj free early (by omega) m
      (by rw [show 2* -(2*t) = -(4*t) by omega]; intro e; exact c ⟨by simpa using e.2,e.1⟩)
    rw [show -(2* -(2*t)) = 4*t by omega] at z
    exact alternating_cycle a m z
  by_cases pos : ScaleDrop p d
  · refine run (-d) (by omega) (fun neg => h.1 ⟨pos,neg⟩) ?_ ?_
    · rw [show 2* -d = -(2*d) by omega]
      exact fun e => h.2.1 ⟨by simpa using e.2,e.1⟩
    · rw [show 4* -d = -(4*d) by omega]
      exact fun e => h.2.2 ⟨by simpa using e.2,e.1⟩
  exact run d hd pos h.2.1 h.2.2

end Erdos195
