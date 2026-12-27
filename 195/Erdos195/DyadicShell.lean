module

public import Erdos195.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- Center the level-n digit around zero, so the entire interval
−2^(n−1) ≤ x < 2^(n−1) has digit zero. -/
def centeredDigit (n : ℕ) (x : ℤ) : ℤ :=
  ((2*x+2^n)/(2^(n+1)))%2

theorem centeredDigit_flip {n : ℕ} {d q : ℤ} (odd : q%2 = 1)
    (hd : d = 2^n*q) (x : ℤ) :
    centeredDigit n (x+d) = 1 - centeredDigit n x := by
  have nz : (2 : ℤ)^(n+1) ≠ 0 := by positivity
  unfold centeredDigit
  rw [show 2*(x+d)+2^n = 2*x+2^n+2^(n+1)*q by rw [hd,pow_succ]; ring,
      Int.add_mul_ediv_left _ _ nz]
  omega

/-- In a shell-increasing progression, compare adjacent terms at the
centered digit corresponding to the valuation of the step. Flipping the
preferred digit at each boundary excludes two pairs. A singleton followed
by three terms can cross a second boundary only when the first term has
centered digit zero and the second shell prefers zero. -/
theorem dyadic_shell_obstruction {B : ℕ → ℤ} {m : ℤ → ℕ} {pref : ℕ → ℕ → ℤ}
    {n : ℕ} {a d q : ℤ}
    (pos : ∀ j, 0 < B j) (grow : ∀ j, 8 * B j ≤ B (j+1))
    (large : ∀ j, (2:ℤ)^n ≤ 2*B j →
      (3*|d| + B j < B (j+1) ∨ B (j+1)+B j ≤ |d|))
    (up : ∀ x, |x| < B (m x+1)) (lo : ∀ x, 0 < m x → B (m x) ≤ |x|)
    (flip : ∀ j, pref (j+1) n = 1-pref j n)
    (zero : ∀ j, 2*B j < (2:ℤ)^n → (2:ℤ)^n < 2*B (j+1) → pref j n = 0)
    (odd : q%2=1) (hd : d=2^n*q)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ 2 →
      m (a+i*d) ≤ m (a+(i+1)*d) ∧
      (m (a+i*d) = m (a+(i+1)*d) → centeredDigit n (a+i*d) = pref (m (a+i*d)) n)) :
    False := by
  have mono : Monotone B := monotone_nat_of_le_succ fun j => by
    have := pos j
    have := grow j
    omega
  let b := a+d
  let c := b+d
  let e := c+d
  have ab := h 0 (by decide) (by decide)
  have bc := h 1 (by decide) (by decide)
  have ce := h 2 (by decide) (by decide)
  rw [zero_mul,add_zero,zero_add,one_mul] at ab
  rw [one_mul,show a+(1+1)*d = c by unfold c b; ring] at bc
  rw [show a+2*d = c by unfold c b; ring,
      show a+(2+1)*d = e by unfold e c b; ring] at ce
  change m a ≤ m b ∧ (m a = m b → centeredDigit n a = pref (m a) n) at ab
  change m b ≤ m c ∧ (m b = m c → centeredDigit n b = pref (m b) n) at bc
  have db : centeredDigit n b = 1-centeredDigit n a := centeredDigit_flip odd hd a
  have dc : centeredDigit n c = 1-centeredDigit n b := centeredDigit_flip odd hd b
  have last : m b < m e := by
    by_contra! le
    have same : m b = m c := by omega
    have u := bc.2 same
    have v := ce.2 (by omega)
    rw [← same] at v
    omega
  have dist : |d| ≤ |b| + |a| := by simpa [b] using abs_sub b a
  have ceBound : |e| ≤ |b| + 2*|d| := by
    have h1 : |c| ≤ |b|+|d| := abs_add_le b d
    have h2 : |e| ≤ |c|+|d| := abs_add_le c d
    omega
  have outer : B (m b+1) ≤ |e| := (mono last).trans (lo e (by omega))
  have inner : |a| < B (m b+1) := (up a).trans_le (mono (by omega))
  have ub := up b
  have next : m e = m b+1 := by
    by_contra ne
    have far : B (m b+1+1) ≤ |e| := (mono (show m b+1+1 ≤ m e by omega)).trans
      (lo e (by omega))
    have := grow (m b+1)
    omega
  have strict : m a < m b := by
    by_contra! bad
    have equal : m a = m b := by omega
    have u := ab.2 equal
    rw [equal] at u
    have v : m b < m c := by
      by_contra! rev
      have := bc.2 (by omega)
      omega
    have w := ce.2 (by omega)
    rw [show m c = m b+1 by omega,flip] at w
    omega
  have small : |a| < B (m b) := (up a).trans_le (mono strict)
  have low : 2*B (m b) < (2:ℤ)^n := by
    by_contra! bad
    have : |b| ≤ |a|+|d| := abs_add_le a d
    rcases large (m b) bad with t|t <;> omega
  have high : (2:ℤ)^n < 2*B (m b+1) := by
    have qp : 0 < |q| := abs_pos.mpr (by omega : q ≠ 0)
    have qpos : 1 ≤ |q| := by omega
    have ne : 0 < (2:ℤ)^n := by positivity
    have dp : (2:ℤ)^n ≤ |d| := by
      rw [hd,Int.abs_eq_natAbs,Int.natAbs_mul,Nat.cast_mul,Int.natCast_natAbs,
          Int.natCast_natAbs,abs_of_pos ne]
      exact le_mul_of_one_le_right ne.le qpos
    omega
  have first : centeredDigit n a = 0 := by
    have := le_abs_self a
    have := neg_le_abs a
    unfold centeredDigit
    rw [pow_succ,Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    decide
  have prefer := zero _ low high
  by_cases mid : m b = m c
  · have := bc.2 mid
    omega
  · have w := ce.2 (by omega)
    rw [show m c = m b+1 by omega,flip] at w
    omega

end Erdos195
