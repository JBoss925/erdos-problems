module

public import Erdos195.RadialPair

@[expose] public section
namespace Erdos195

/-- On the grid t+i*d the inward progressions 7654 and 7531
force 6 before 3. The two outside comparisons complete 0369. -/
theorem three_grid_collision {p : ℤ → ℕ} (inj : Function.Injective p)
    (free : FourFree p) (t d : ℤ) (pos : 0 < d)
    (left : p t < p (t+3*d)) (right : p (t+6*d) < p (t+9*d))
    (a : p (t+7*d) < p (t+6*d)) (b : p (t+5*d) < p (t+4*d))
    (c : p (t+7*d) < p (t+5*d)) (e : p (t+3*d) < p (t+d)) : False := by
  have turn (x y z w : ℤ) (l : p x < p y) (r : p z < p w)
      (u : 2*y-x = z) (v : 3*y-2*x = w) (ne : y ≠ z) : p z < p y := by
    have h := free x y l
    rw [u,v] at h
    exact lt_of_le_of_ne (le_of_not_gt (fun q => h q r)) (inj.ne ne.symm)
  have s := turn _ _ _ _ a b (by omega) (by omega) (by omega)
  have h := turn _ _ _ _ c e (by omega) (by omega) (by omega)
  exact (turn _ _ _ _ left right (by omega) (by omega) (by omega)).asymm (h.trans s)

/-- A complete radial cut puts every point inside radius B before
every point of magnitude at least B. -/
def CompleteRadius (f : ℕ ≃ ℤ) (B : ℤ) : Prop :=
  ∀ x y : ℤ, |x| < B → B ≤ |y| → f.symm x < f.symm y

/-- Every sufficiently wide band between complete cuts has an outward
comparison contradicting both descending magnitude and the prescribed
centered digit priorities. Only the first two priorities are used.
The stride may be chosen anywhere in the stated interval. -/
theorem two_cut_dissent {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    {B C d : ℤ} (start : 4 ≤ B) (inner : CompleteRadius f B) (outer : CompleteRadius f C)
    (odd : d%2 = 1) (wide : 7*d ≤ C-B) (reach : C-B+4 ≤ 9*d) (large : 4 ≤ d)
    (pref : ℕ → ℤ) (bits : ∀ n, pref n = 0 ∨ pref n = 1) :
    ∃ x y : ℤ, B ≤ y ∧ x < C ∧ f.symm y < f.symm x ∧
      ((x-y = d ∧ centeredDigit 0 x = pref 0) ∨
       (x-y = 2*d ∧ centeredDigit 1 x = pref 1)) := by
  let u := (2*pref 1-pref 0)%4
  -- Pick a residue with both desired digits at index 7.
  let t := B-1-((B-1+7*d-u)%4)
  have bounds : B-4 ≤ t ∧ t < B := by unfold t; omega
  have code : (t+7*d)%4 = u := by
    unfold t u
    omega
  have h0 := bits 0
  have h1 := bits 1
  have dig : centeredDigit 0 (t+7*d) = pref 0 ∧ centeredDigit 0 (t+5*d) = pref 0 ∧
      centeredDigit 1 (t+7*d) = pref 1 ∧ centeredDigit 1 (t+3*d) = pref 1 := by
    unfold centeredDigit
    norm_num
    unfold u at code
    omega
  have left := inner t (t+3*d) (by rw [abs_of_nonneg (by omega : 0 ≤ t)]; omega)
    (by rw [abs_of_nonneg (by omega : 0 ≤ t+3*d)]; omega)
  have right := outer (t+6*d) (t+9*d)
    (by rw [abs_of_nonneg (by omega : 0 ≤ t+6*d)]; omega)
    (by rw [abs_of_nonneg (by omega : 0 ≤ t+9*d)]; omega)
  by_contra no
  have agree (x y : ℤ) (lo : B ≤ y) (hi : x < C)
      (h : (x-y = d ∧ centeredDigit 0 x = pref 0) ∨
           (x-y = 2*d ∧ centeredDigit 1 x = pref 1)) : f.symm x < f.symm y :=
    lt_of_le_of_ne (le_of_not_gt fun r => no ⟨x,y,lo,hi,r,h⟩) (f.symm.injective.ne (by omega))
  exact three_grid_collision f.symm.injective ((fourFree_symm_iff f).mpr avoid) t d
    (by omega) left right
    (agree _ _ (by omega) (by omega) (.inl ⟨by omega,dig.1⟩))
    (agree _ _ (by omega) (by omega) (.inl ⟨by omega,dig.2.1⟩))
    (agree _ _ (by omega) (by omega) (.inr ⟨by omega,dig.2.2.1⟩))
    (agree _ _ (by omega) (by omega) (.inr ⟨by omega,dig.2.2.2⟩))

end Erdos195
