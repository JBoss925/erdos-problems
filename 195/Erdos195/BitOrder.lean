module

public import Erdos195.InfinitePred
public import Erdos195.FlagBarriersAndTwinNoGo
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

private def digit (x : ℤ) (n : ℕ) := (x / (2 : ℤ)^n) % 2

private theorem digit_eq {x y : ℤ} {n : ℕ} (dvd : (2 : ℤ)^n ∣ y-x) :
    digit x n = digit y n ↔ (2 : ℤ)^(n+1) ∣ y-x := by
  obtain ⟨u,h⟩ := dvd
  have hy : y = x + 2^n*u := by omega
  have nz : (2 : ℤ)^n ≠ 0 := by positivity
  unfold digit
  rw [h,hy,pow_succ,mul_dvd_mul_iff_left nz,Int.add_mul_ediv_left _ _ nz]
  omega

private theorem dual_of_digit {x y : ℤ} {n : ℕ} (dvd : (2 : ℤ)^n ∣ y-x)
    (lt : digit x n < digit y n) : lt2IntDual x y := by
  have ne : x ≠ y := by rintro rfl; exact lt_irrefl _ lt
  have low := (padicValInt_dvd_iff (p := 2) n (y-x)).mp dvd
  have high : ¬ (2 : ℤ)^(n+1) ∣ y-x := fun d => lt.ne ((digit_eq dvd).mpr d)
  rw [show (2 : ℤ) = ↑(2 : ℕ) by rfl, padicValInt_dvd_iff] at high
  have eq : padicValInt 2 (y-x) = n := by omega
  refine ⟨ne,?_⟩
  rw [eq]
  exact lt

/-- Low-bit-first comparison is a strict total order on all signed integers. -/
theorem lt2IntDual_strict : StrictZOrder lt2IntDual := by
  refine ⟨fun _ h => h.1 rfl, ?_, ?_⟩
  · intro x y z xy yz
    let i := padicValInt 2 (y-x)
    let j := padicValInt 2 (z-y)
    have a : (2 : ℤ)^i ∣ y-x := padicValInt_dvd (p := 2) _
    have b : (2 : ℤ)^j ∣ z-y := padicValInt_dvd (p := 2) _
    have u : digit x i < digit y i := xy.2
    have v : digit y j < digit z j := yz.2
    have sum : z-x = z-y + (y-x) := by omega
    rcases lt_trichotomy i j with h|h|h
    · have step := (pow_dvd_pow (2 : ℤ) h.le).trans b
      have eq := (digit_eq step).mpr ((pow_dvd_pow (2 : ℤ) h).trans b)
      exact dual_of_digit (sum.symm ▸ dvd_add step a) (u.trans_eq eq)
    · rw [h] at u
      unfold digit at u v
      omega
    · have step := (pow_dvd_pow (2 : ℤ) h.le).trans a
      have eq := (digit_eq step).mpr ((pow_dvd_pow (2 : ℤ) h).trans a)
      exact dual_of_digit (sum.symm ▸ dvd_add b step) (eq.trans_lt v)
  · intro x y
    by_cases e : x = y
    · exact .inl e
    let n := padicValInt 2 (y-x)
    have d : (2 : ℤ)^n ∣ y-x := padicValInt_dvd (p := 2) _
    rcases lt_trichotomy (digit x n) (digit y n) with h|h|h
    · exact .inr (.inl (dual_of_digit d h))
    · have bad := (padicValInt_dvd_iff (p := 2) (n+1) (y-x)).mp ((digit_eq d).mp h)
      unfold n at bad
      omega
    · exact .inr (.inr (dual_of_digit (by rw [← neg_sub y x]; exact dvd_neg.mpr d) h))

/-- Any higher valuation follows a nonzero integer in the reverse order.
This includes the case where the second integer is zero. -/
theorem lt2IntColex_of_dvd {x y : ℤ} (hx : x ≠ 0)
    (hy : (2:ℤ)^(padicValInt 2 x + 1) ∣ y) : lt2IntColex x y := by
  let n := padicValInt 2 x
  have dx : (2 : ℤ)^n ∣ x := padicValInt_dvd (p := 2) _
  have dy : (2 : ℤ)^n ∣ y := (pow_dvd_pow (2 : ℤ) (Nat.le_succ n)).trans hy
  apply dual_of_digit (dvd_sub dx dy)
  have e : digit 0 n = digit y n := (digit_eq (by simpa using dy)).mpr (by simpa using hy)
  have ne : digit 0 n ≠ digit x n := by
    intro eq
    have bad : (2 : ℤ)^(n+1) ∣ x := by simpa using (digit_eq (by simpa using dx)).mp eq
    have := (padicValInt_dvd_iff (p := 2) (n+1) x).mp bad
    unfold n at this
    omega
  rw [← e]
  unfold digit at ne ⊢
  rw [Int.zero_ediv] at ne ⊢
  omega

/-- Moving closer to −1 in the binary tree moves earlier in colex order. -/
theorem lt2IntColex_toward_neg_one {x y : ℤ} (hx : x+1 ≠ 0)
    (hy : (2:ℤ)^(padicValInt 2 (x+1) + 1) ∣ y+1) : lt2IntColex y x := by
  let n := padicValInt 2 (x+1)
  have dx : (2 : ℤ)^n ∣ x+1 := padicValInt_dvd (p := 2) _
  have dy : (2 : ℤ)^n ∣ y+1 := (pow_dvd_pow (2 : ℤ) (Nat.le_succ n)).trans hy
  apply dual_of_digit (n := n) (by simpa using dvd_sub dy dx)
  have eq : digit (-1) n = digit y n :=
    (digit_eq (by simpa using dy)).mpr (by simpa using hy)
  have ne : digit (-1) n ≠ digit x n := by
    intro e
    have bad : (2 : ℤ)^(n+1) ∣ x+1 := by simpa using (digit_eq (by simpa using dx)).mp e
    have := (padicValInt_dvd_iff (p := 2) (n+1) (x+1)).mp bad
    unfold n at this
    omega
  have one : digit (-1) n = 1 := by
    have pos : 0 < (2 : ℤ)^n := by positivity
    unfold digit
    rw [show (-1 : ℤ)/2^n = -1 from (Int.ediv_eq_iff_of_pos pos).mpr (by constructor <;> omega)]
    decide
  rw [one] at eq ne
  unfold digit at eq ne ⊢
  omega

end Erdos195
