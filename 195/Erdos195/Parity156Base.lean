module

public import Erdos195.ParityCut
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A late inversion with a fixed 56 percent gain within a parity. -/
def Parity156Gap (f : ℕ ≃ ℤ) (N K n : ℕ) (r : ℤ) : Prop :=
  ∃ x y : ℤ, x%2 = r%2 ∧ y%2 = r%2 ∧ N < f.symm x ∧ f.symm x ≤ n ∧
    n < f.symm y ∧ 39*|y|+K < 25*|x|

theorem parity156_binary_both {f : ℕ ≃ ℤ} {N K n : ℕ} {a b : ℤ} (h : a%2 ≠ b%2)
    (ha : Parity156Gap f N K n a) (hb : Parity156Gap f N K n b) :
    ∃ t, ∀ r, Parity156Gap f N K t r := by
  refine ⟨n,fun r => ?_⟩
  by_cases he : r%2 = a%2
  · unfold Parity156Gap at *
    rw [he]
    exact ha
  · unfold Parity156Gap at *
    rw [show r%2 = b%2 by omega]
    exact hb

theorem parity156_binary_record_gap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {b : ℤ} (hb : 2*L+20 < |b|)
    (hr : ∀ z : ℤ, z%2 = b%2 → |b| < |z| → f.symm b < f.symm z) :
    Parity156Gap f N K (f.symm b) b := by
  obtain ⟨y,he,hy,hby⟩ := parity_half hno late (by omega : 2*L+4 < |b|) b (by omega)
    (fun z hz h => hr z hz (by omega))
  exact ⟨b,y,rfl,he,hN b (by omega),le_rfl,hby,by omega⟩

/-- While one parity carries an inversion, the other cannot cross a
scaled unvisited magnitude without creating simultaneous inversions.
The first crossing of that magnitude in the second parity is a record. -/
theorem parity156_binary_cross {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {s r u v : ℤ} (hs : N < f.symm s)
    (hp : s%2 ≠ u%2) (hr : r%2 = s%2) (hv : v%2 = u%2)
    (h₁ : 39*|r|+K < 25*|s|) (h₂ : 39*|u|+K < 25*|v|) (hu : 2*L+20 < |u|)
    (hsu : f.symm s < f.symm u) (hsv : f.symm s < f.symm v)
    (hvr : f.symm v < f.symm r) : ∃ t, ∀ a, Parity156Gap f N K t a := by
  classical
  let P (i : ℕ) := (f i)%2 = u%2 ∧ 39*|u|+K < 25*|f i|
  have hex : ∃ i, P i := ⟨f.symm v,by simpa [P] using And.intro hv h₂⟩
  let i := Nat.find hex
  obtain ⟨hi,hbig⟩ : P i := Nat.find_spec hex
  have hiv : i ≤ f.symm v := Nat.find_min' hex (by simpa [P] using And.intro hv h₂)
  rcases le_or_gt i (f.symm s) with h|h
  · exact parity156_binary_both hp
      ⟨s,r,rfl,hr,hs,le_rfl,hsv.trans hvr,h₁⟩
      ⟨f i,u,hi,rfl,hN _ (by omega),by simpa using h,hsu,hbig⟩
  · have hr' : ∀ z : ℤ, z%2 = (f i)%2 → |f i| < |z| → f.symm (f i) < f.symm z := by
      intro z hz h
      rw [f.symm_apply_apply]
      have hle : i ≤ f.symm z := Nat.find_min' hex (by
        unfold P; rw [f.apply_symm_apply]; omega)
      exact lt_of_le_of_ne hle (fun he => by
        have eq := congrArg f he
        rw [f.apply_symm_apply] at eq
        rw [eq] at h
        omega)
    have g := parity156_binary_record_gap hno late hN hL (by omega) hr'
    rw [f.symm_apply_apply] at g
    exact parity156_binary_both (a := s) (b := f i) (by omega)
      ⟨s,r,rfl,hr,hs,h.le,hiv.trans_lt hvr,h₁⟩ g

/-- Two crossed rank inequalities, each pointing from a large value of
one parity to a small value of the other parity, suffice. -/
theorem parity156_binary_rectangle {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {s r u v : ℤ}
    (hp : s%2 ≠ u%2) (hr : r%2 = s%2) (hv : v%2 = u%2)
    (h₁ : 39*|r|+K < 25*|s|) (h₂ : 39*|u|+K < 25*|v|) (hu : 2*L+20 < |u|)
    (hrg : 2*L+20 < |r|) (hsu : f.symm s < f.symm u)
    (hvr : f.symm v < f.symm r) : ∃ t, ∀ a, Parity156Gap f N K t a := by
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show s ≠ v by omega)) with h|h
  · exact parity156_binary_cross hno late hN hL (hN s (by omega)) hp hr hv h₁ h₂ hu hsu h hvr
  · exact parity156_binary_cross hno late hN hL (hN v (by omega)) (by omega : v%2 ≠ r%2)
      hv.symm hr.symm h₂ h₁ hrg hvr h hsu

end Erdos195
