module

public import Erdos195.Parity156Base
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- At a record of the lagging parity B, let P be the larger previous
maximum. If the other parity A has no gap, all its values satisfying 39|z|+K < 25P
have appeared. An A point opposite b then gives crossed inequalities. -/
theorem parity156_binary_small_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 10000*((K : ℤ)+10) ≤ L) {b P : ℤ} (hP : 10000*(L+10) < P) (hb : 30*(L+10) < |b|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → 39*|z|+K < 25*P → f.symm z < f.symm b)
    (hmid : 19*P ≤ 100*|b|) (hsmall : 100*|b| ≤ 39*P) :
    ∃ t, ∀ a, Parity156Gap f N K t a := by
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
  have he : a%2 = b%2 := by unfold a; omega
  let w := min (63*P/100) (110*P/100-2*|b|)
  let z := w - ((w-b-1)%2)
  let x := if 0 ≤ b then -z else z
  have hz : w-1 ≤ z ∧ z ≤ w ∧ z%2 ≠ b%2 := by unfold z; omega
  have hw : 0 < z ∧ 39*z+K < 25*P ∧ 100*(2*|b|+z) ≤ 110*P ∧
      101*P-200 ≤ 100*(2*|b|+z) ∧ 1000*|b| ≤ 355*(2*|b|+z) := by
    unfold w at hz
    omega
  have hpar := hz.2.2
  clear hz
  have hx : |x| = z ∧ x%2 ≠ b%2 ∧ |2*b-x| = 2*|b|+z ∧ |3*b-2*x| = 3*|b|+2*z := by
    unfold x
    split
    · rw [abs_of_neg (show -z < 0 by omega), abs_of_nonneg (show 0 ≤ b by omega),
        abs_of_pos (show 0 < 2*b- -z by omega), abs_of_pos (show 0 < 3*b-2* -z by omega)]
      omega
    · rw [abs_of_pos (show 0 < z by omega), abs_of_neg (show b < 0 by omega),
        abs_of_neg (show 2*b-z < 0 by omega), abs_of_neg (show 3*b-2*z < 0 by omega)]
      omega
  let v := 524*(2*|b|+z)/1000
  let y := v - ((v-b-1)%2)
  have hy : 524*(2*|b|+z)-2000 ≤ 1000*y ∧ 1000*y ≤ 524*(2*|b|+z) ∧ y%2 ≠ b%2 := by
    unfold y v; omega
  have hy0 : |y| = y := abs_of_pos (by omega)
  have hy1 : |2*y-a| = 2*y-a := abs_of_pos (by omega)
  have hy2 : |3*y-2*a| = 3*y-2*a := abs_of_pos (by omega)
  have hxb := hfill x hx.2.1 (by omega)
  have h₁ := anchor_forces hno late ha (by omega : L < |y|) (hfill y hy.2.2 (by omega)) hprev (by omega)
  have hby : f.symm b < f.symm (2*b-x) := by
    apply lt_of_le_of_ne _ (f.symm.injective.ne (by omega))
    exact le_of_not_gt (fun h => by have := hprev _ h; omega)
  have h₂ : f.symm (3*b-2*x) < f.symm (2*b-x) := by
    rw [show 3*b-2*x = 2*(2*b-x)-b by ring]
    exact closed_three_ap_law hno hxb hby rfl
  exact parity156_binary_rectangle hno late hN (by omega : (K : ℤ) ≤ L) (s := 3*b-2*x) (u := 2*b-x)
    (v := 3*y-2*a) (r := 2*y-a) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h₂ h₁

/-- A point near the outer boundary and a missing reflection force
crossed comparisons, even if the reflecting center is tiny. -/
theorem parity156_tiny_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 10000*((K : ℤ)+10) ≤ L) {b P x : ℤ} (hP : 10000*(L+10) < P)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → 39*|z|+K < 25*P → f.symm z < f.symm b)
    (ht : 1000*|b| ≤ 96*P) (hu : 808*P ≤ 1000*|2*b-x| ∧ 1000*|2*b-x| ≤ 1192*P)
    (hs : 17*P ≤ 10*|3*b-2*x|)
    (hp : x%2 ≠ b%2)
    (hxb : f.symm x < f.symm b) (hby : f.symm b < f.symm (2*b-x)) :
    ∃ t, ∀ a, Parity156Gap f N K t a := by
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
  have he : a%2 = b%2 := by unfold a; omega
  let v := max (101*P/200) (524*|2*b-x|/1000)
  let y := v - ((v-b-1)%2)
  have hy : v-1 ≤ y ∧ y ≤ v ∧ y%2 ≠ b%2 := by unfold y; omega
  have hv : v = max (101*P/200) (524*|2*b-x|/1000) := rfl
  have hy0 : |y| = y := abs_of_pos (by omega)
  have hy1 : |2*y-a| = 2*y-a := abs_of_pos (by omega)
  have hy2 : |3*y-2*a| = 3*y-2*a := abs_of_pos (by omega)
  have h₁ := anchor_forces hno late ha (by omega : L < |y|) (hfill y hy.2.2 (by omega)) hprev (by omega)
  have h₂ : f.symm (3*b-2*x) < f.symm (2*b-x) := by
    rw [show 3*b-2*x = 2*(2*b-x)-b by ring]
    exact closed_three_ap_law hno hxb hby rfl
  have hs' : 2*|2*b-x| ≤ |3*b-2*x|+|b| := by
    have h := abs_add_le (3*b-2*x) b
    rw [show 3*b-2*x+b = 2*(2*b-x) by ring,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)] at h
    exact h
  exact parity156_binary_rectangle hno late hN (by omega : (K : ℤ) ≤ L) (s := 3*b-2*x) (u := 2*b-x)
    (v := 3*y-2*a) (r := 2*y-a) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h₂ h₁

end Erdos195
