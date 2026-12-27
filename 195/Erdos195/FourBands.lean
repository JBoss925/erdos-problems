module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Recursively put even offsets before odd ones, dividing by two
inside each part. Only a finite interval is being ordered. -/
private theorem band_order (n : ℕ) :
    ∃ (B : ℤ) (p : ℤ → ℤ), 0 < B ∧
      (∀ x, 0 ≤ x → x ≤ (n : ℤ) → 0 ≤ p x ∧ p x < B) ∧
      (∀ x y, 0 ≤ x → x ≤ (n : ℤ) → 0 ≤ y → y ≤ (n : ℤ) → p x = p y → x = y) ∧
      (∀ x y z, 0 ≤ x → x ≤ (n : ℤ) → 0 ≤ y → y ≤ (n : ℤ) →
        0 ≤ z → z ≤ (n : ℤ) → x+z = 2*y → p x < p y → p y < p z → False) := by
  induction n with
  | zero => exact ⟨1,fun _ => 0,by decide,by simp,by intros; omega,by simp⟩
  | succ n ih =>
    obtain ⟨B,p,hb,bound,inj,free⟩ := ih
    let r := fun x : ℤ => p (x/2) + if x%2 = 0 then 0 else B
    have half (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ ↑(n+1 : ℕ)) := bound (x/2) (by omega) (by omega)
    refine ⟨2*B,r,by omega,?_,?_,?_⟩
    · intro x lo hi
      have := half x lo hi
      unfold r
      split <;> omega
    · intro x y l h l' h' eq
      have := half x l h
      have := half y l' h'
      have e := inj (x/2) (y/2) (by omega) (by omega) (by omega) (by omega)
      unfold r at eq
      split_ifs at eq <;> omega
    intro x y z lx hx ly hy lz hz ap xy yz
    have := half x lx hx
    have := half y ly hy
    have := half z lz hz
    have h := free (x/2) (y/2) (z/2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    unfold r at xy yz
    apply h <;> split_ifs at xy yz <;> omega

/-- A point of one of four finite bands, written as (row, offset). -/
def InBand (n : ℕ) (v : ℤ × ℤ) : Prop :=
  0 ≤ v.1 ∧ v.1 ≤ 3 ∧ 0 ≤ v.2 ∧ v.2 ≤ (n : ℤ)

/-- The separated bands have unambiguous integer coordinates. -/
theorem band_embedding {n : ℕ} {L : ℤ} (gap : 2*(n : ℤ) < L)
    {x y : ℤ × ℤ} (hx : InBand n x) (hy : InBand n y)
    (eq : x.1*L+x.2 = y.1*L+y.2) : x = y := by
  unfold InBand at *
  have pos : 0 < L := by omega
  rcases lt_trichotomy x.1 y.1 with lt|same|gt
  · have := mul_le_mul_of_nonneg_right (show x.1+1 ≤ y.1 by omega) pos.le
    exfalso
    linarith
  · rw [same] at eq
    exact Prod.ext same (add_left_cancel eq)
  have := mul_le_mul_of_nonneg_right (show y.1+1 ≤ x.1 by omega) pos.le
  exfalso
  linarith

/-- Priority of the four rows in the order 1,2,4,3, starting the index at zero. -/
def bandPriority (i : ℤ) : ℤ := if i < 2 then i else 5-i

private theorem band_ap {n : ℕ} {L : ℤ} (gap : 2*(n : ℤ) < L)
    {x y z : ℤ × ℤ} (hx : InBand n x) (hy : InBand n y) (hz : InBand n z)
    (ap : (x.1*L+x.2)+(z.1*L+z.2) = 2*(y.1*L+y.2)) :
    x.1+z.1 = 2*y.1 ∧ x.2+z.2 = 2*y.2 := by
  unfold InBand at *
  have pos : 0 < L := by omega
  rcases lt_trichotomy (x.1+z.1) (2*y.1) with lt|eq|gt
  · have h := mul_le_mul_of_nonneg_right (show x.1+z.1+1 ≤ 2*y.1 by omega) pos.le
    exfalso
    linarith
  · exact ⟨eq,by linarith [congrArg (· * L) eq]⟩
  have h := mul_le_mul_of_nonneg_right (show 2*y.1+1 ≤ x.1+z.1 by omega) pos.le
  exfalso
  linarith

/-- The full row order and every overlap contained in the four bands
are consistent with local 4-AP avoidance, for arbitrarily wide bands.
The finite ranks are not an enumeration of all integers. -/
theorem four_band_model (n : ℕ) (L : ℤ) (gap : 2*(n : ℤ) < L) :
    ∃ p : ℤ × ℤ → ℤ,
      (∀ x y, InBand n x → InBand n y → p x = p y → x = y) ∧
      (∀ x y, InBand n x → InBand n y → bandPriority x.1 < bandPriority y.1 → p x < p y) ∧
      ∀ x y z w, InBand n x → InBand n y → InBand n z → InBand n w →
        (x.1*L+x.2)+(z.1*L+z.2) = 2*(y.1*L+y.2) →
        (y.1*L+y.2)+(w.1*L+w.2) = 2*(z.1*L+z.2) →
        p x < p y → p y < p z → p z < p w → False := by
  obtain ⟨B,r,hb,bound,inj,free⟩ := band_order n
  let p := fun x : ℤ × ℤ => bandPriority x.1*B + r x.2
  have order (x y : ℤ × ℤ) (hx : InBand n x) (hy : InBand n y)
      (lt : bandPriority x.1 < bandPriority y.1) : p x < p y := by
    have h := mul_le_mul_of_nonneg_right
      (show bandPriority x.1+1 ≤ bandPriority y.1 by omega) hb.le
    unfold p
    linarith [(bound _ hx.2.2.1 hx.2.2.2).2,(bound _ hy.2.2.1 hy.2.2.2).1]
  refine ⟨p,?_,order,?_⟩
  · intro x y hx hy eq
    have he : bandPriority x.1 = bandPriority y.1 :=
      le_antisymm (le_of_not_gt fun h => eq.symm.not_lt (order _ _ hy hx h))
        (le_of_not_gt fun h => eq.not_lt (order _ _ hx hy h))
    unfold p at eq
    rw [he] at eq
    apply Prod.ext _ (inj _ _ hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2 (add_left_cancel eq))
    unfold bandPriority at he
    unfold InBand at *
    split_ifs at he <;> omega
  intro x y z w hx hy hz hw h1 h2 xy yz zw
  obtain ⟨a,b⟩ := band_ap gap hx hy hz h1
  have c := (band_ap gap hy hz hw h2).1
  have u := le_of_not_gt fun h => xy.asymm (order _ _ hy hx h)
  have v := le_of_not_gt fun h => yz.asymm (order _ _ hz hy h)
  have t := le_of_not_gt fun h => zw.asymm (order _ _ hw hz h)
  have same : x.1 = y.1 ∧ y.1 = z.1 := by
    unfold InBand at *
    unfold bandPriority at u v t
    split_ifs at u v t <;> omega
  unfold p at xy yz
  rw [same.1] at xy
  rw [← same.2] at yz
  exact free _ _ _ hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2 hz.2.2.1 hz.2.2.2 b
    (lt_of_add_lt_add_left xy) (lt_of_add_lt_add_left yz)

end Erdos195
