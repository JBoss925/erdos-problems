module

public import Erdos195.Basic

@[expose] public section
namespace Erdos195

/-- A monotone triple among 6h, 7h, ..., 13h, read in rank order.
The sign of the index step records which way the triple goes. -/
def BandTriple (f : ℕ ≃ ℤ) (h : ℤ) : Prop :=
  ∃ i d : ℤ, 6 ≤ i ∧ i ≤ 13 ∧ 6 ≤ i+2*d ∧ i+2*d ≤ 13 ∧ 1 ≤ |d| ∧ |d| ≤ 3 ∧
    f.symm (i*h) < f.symm ((i+d)*h) ∧ f.symm ((i+d)*h) < f.symm ((i+2*d)*h)

/-- The two reversals forced by 0,3,6,9 and 1,4,7,10 require a
monotone triple in the next eight points. No other ranks are used. -/
theorem two_reversals_band_triple {f : ℕ ≃ ℤ} {h : ℤ} (nz : h ≠ 0)
    (first : f.symm (9*h) < f.symm (6*h)) (second : f.symm (10*h) < f.symm (7*h)) :
    BandTriple f h := by
  let p (i : ℤ) := f.symm (i*h)
  have inj : Function.Injective p :=
    fun _ _ e => mul_right_cancel₀ nz (f.symm.injective e)
  change p 9 < p 6 at first
  change p 10 < p 7 at second
  by_contra no
  have flip (i j k : ℤ) (hi : 6 ≤ i ∧ i ≤ 13) (hk : 6 ≤ k ∧ k ≤ 13)
      (ap : 2*j = i+k) (ne : j ≠ k) (lt : p i < p j) : p k < p j := by
    by_contra! rev
    apply no
    refine ⟨i,j-i,hi.1,hi.2,by omega,by omega,?_,?_,?_⟩
    · simp only [abs_eq_max_neg]; omega
    · simp only [abs_eq_max_neg]; omega
    · rw [show i+(j-i) = j by omega,show i+2*(j-i) = k by omega]
      exact ⟨lt,lt_of_le_of_ne rev (inj.ne ne)⟩
  have trough (i j k : ℤ) (hi : 6 ≤ i ∧ i ≤ 13) (hk : 6 ≤ k ∧ k ≤ 13)
      (ap : 2*j = i+k) (ne : j ≠ k) (lt : p j < p i) : p j < p k := by
    by_contra! rev
    have l := lt_of_le_of_ne rev (inj.ne ne.symm)
    exact lt.asymm (flip k j i hk hi (by omega) (by omega) l)
  rcases lt_or_gt_of_ne (inj.ne (by decide : (9:ℤ) ≠ 10)) with left | right
  · have a := trough 7 10 13 (by decide) (by decide) (by decide) (by decide) second
    have b := flip 9 10 11 (by decide) (by decide) (by decide) (by decide) left
    have c := trough 7 9 11 (by decide) (by decide) (by decide) (by decide) (left.trans second)
    have e := flip 9 11 13 (by decide) (by decide) (by decide) (by decide) c
    exact a.asymm (e.trans b)
  · have a := trough 6 9 12 (by decide) (by decide) (by decide) (by decide) first
    have b := flip 10 9 8 (by decide) (by decide) (by decide) (by decide) right
    have c := trough 12 10 8 (by decide) (by decide) (by decide) (by decide) (right.trans a)
    have e := flip 10 8 6 (by decide) (by decide) (by decide) (by decide) c
    exact first.asymm (e.trans b)

/-- Two complete radial cuts, at B/5 and B, force a triple in the next
band on every eligible grid on either ray. -/
theorem consecutive_cuts_band_triple {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    {B h : ℤ} (small : 5*|h| < B) (large : B ≤ 6*|h|)
    (inner : ∀ x y : ℤ, 5*|x| < B → B ≤ 5*|y| → f.symm x < f.symm y)
    (outer : ∀ x y : ℤ, |x| < B → B ≤ |y| → f.symm x < f.symm y) :
    BandTriple f h := by
  have nz : h ≠ 0 := by intro e; rw [e,abs_zero] at small large; omega
  have p := abs_pos.mpr nz
  have rev (x y : ℤ) (l : f.symm x < f.symm y) (r : f.symm y < f.symm (2*y-x)) :
      f.symm (3*y-2*x) < f.symm (2*y-x) := by
    have ne : x ≠ y := f.symm.injective.ne_iff.mp l.ne
    exact lt_of_le_of_ne (le_of_not_gt ((fourFree_symm_iff f).mpr avoid x y l r))
      (f.symm.injective.ne (by omega))
  apply two_reversals_band_triple nz
  · have a := inner 0 (3*h) (by rw [abs_zero]; omega) (by simp only [abs_eq_max_neg] at *; omega)
    have b := outer (3*h) (6*h) (by simp only [abs_eq_max_neg] at *; omega) (by simp only [abs_eq_max_neg] at *; omega)
    have u := rev 0 (3*h) a (by rw [show 2*(3*h)-0 = 6*h by omega]; exact b)
    rwa [show 3*(3*h)-2*0 = 9*h by omega,show 2*(3*h)-0 = 6*h by omega] at u
  · have a := inner h (4*h) small (by simp only [abs_eq_max_neg] at *; omega)
    have b := outer (4*h) (7*h) (by simp only [abs_eq_max_neg] at *; omega) (by simp only [abs_eq_max_neg] at *; omega)
    have u := rev h (4*h) a (by rw [show 2*(4*h)-h = 7*h by omega]; exact b)
    rwa [show 3*(4*h)-2*h = 10*h by omega,show 2*(4*h)-h = 7*h by omega] at u

end Erdos195
