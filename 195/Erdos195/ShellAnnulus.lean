module

public import Erdos195.DyadicShell
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos195

private theorem shell_rise {f : ℕ ≃ ℤ} {m : ℤ → ℕ} {pref : ℕ → ℕ → ℤ}
    (order : ∀ (n : ℕ) (x d q : ℤ), q%2 = 1 → d = 2^n*q →
      f.symm x < f.symm (x+d) → m x ≤ m (x+d) ∧
        (m x = m (x+d) → centeredDigit n x = pref (m x) n))
    {n : ℕ} {x d q : ℤ} (odd : q%2=1) (hd : d=2^n*q) (dp : 0 < d)
    (le : m x ≤ m (x+d))
    (bit : m x = m (x+d) → centeredDigit n x = pref (m x) n) :
    f.symm x < f.symm (x+d) := by
  by_contra! bad
  have rev := lt_of_le_of_ne bad (f.symm.injective.ne (by omega))
  have h := order n (x+d) (-d) (-q) (by omega) (by rw [hd]; ring) (by simpa using rev)
  rw [add_neg_cancel_right] at h
  have e := le_antisymm le h.1
  have a := h.2 e.symm
  rw [centeredDigit_flip odd hd,e.symm] at a
  have := bit e
  omega

/-- The step exclusion has a complementary obstruction. For low enough
2-adic valuation, every step between a third of the next boundary and
the boundary itself produces an increasing progression. -/
theorem shell_annulus {B : ℕ → ℤ} {m : ℤ → ℕ} {pref : ℕ → ℕ → ℤ}
    {f : ℕ ≃ ℤ} {n j : ℕ} {d q : ℤ}
    (pos : ∀ i, 0 < B i) (grow : ∀ i, 8 * B i ≤ B (i+1))
    (up : ∀ x, |x| < B (m x+1)) (lo : ∀ x, 0 < m x → B (m x) ≤ |x|)
    (flip : ∀ i, pref (i+1) n = 1-pref i n)
    (bits : ∀ i, pref i n = 0 ∨ pref i n = 1)
    (order : ∀ (k : ℕ) (x d q : ℤ), q%2 = 1 → d = 2^k*q →
      f.symm x < f.symm (x+d) → m x ≤ m (x+d) ∧
        (m x = m (x+d) → centeredDigit k x = pref (m x) k))
    (hj : 0 < j) (small : (2:ℤ)^n < B j)
    (odd : q%2=1) (hd : d=2^n*q) (low : B (j+1) ≤ 3*d) (high : d < B (j+1)) :
    ∃ a : ℤ, (a = 0 ∨ a = 2^n ∨ a = -(2^n)) ∧
      f.symm a < f.symm (a+d) ∧ f.symm (a+d) < f.symm (a+2*d) ∧
      f.symm (a+2*d) < f.symm (a+3*d) := by
  have mono : Monotone B := monotone_nat_of_le_succ fun i => by
    have := pos i
    have := grow i
    omega
  have up' {x : ℤ} {i : ℕ} (ip : 0 < i) (h : |x| < B i) : m x < i := by
    by_contra! bad
    exact h.not_ge ((mono bad).trans (lo x (ip.trans_le bad)))
  have lo' {x : ℤ} {i : ℕ} (h : B i ≤ |x|) : i ≤ m x := by
    by_contra! bad
    exact (up x).not_ge ((mono bad).trans h)
  have g := grow j
  have g' : 8 * B (j+1) ≤ B (j+1).succ := grow (j+1)
  have p := pos j
  have D : 0 < (2:ℤ)^n := by positivity
  have dp : 0 < d := by omega
  have z : centeredDigit n 0 = 0 := by
    unfold centeredDigit
    rw [pow_succ,Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    decide
  obtain ⟨a,shape,digit,mid,last⟩ :
      ∃ a : ℤ, (a = 0 ∨ a = 2^n ∨ a = -(2^n)) ∧ centeredDigit n a = pref (j+1) n ∧
        a+d < B (j+1) ∧ B (j+1) ≤ a+3*d := by
    rcases bits (j+1) with h|h
    · exact ⟨0,.inl rfl,z.trans h.symm,by omega,by omega⟩
    by_cases u : d+2^n < B (j+1)
    · have w := centeredDigit_flip (n := n) (q := 1) (d := 2^n) (by decide) (by ring) 0
      rw [zero_add,z] at w
      exact ⟨2^n,.inr (.inl rfl),by omega,by omega,by omega⟩
    · have w := centeredDigit_flip (n := n) (q := -1) (d := -(2^n)) (by decide) (by ring) 0
      rw [zero_add,z] at w
      exact ⟨-(2^n),.inr (.inr rfl),by omega,by omega,by omega⟩
  have start : m a < j := up' hj (by
    rcases shape with rfl|rfl|rfl
    · rw [abs_zero]; exact p
    · rwa [abs_of_pos D]
    · rwa [abs_neg,abs_of_pos D])
  have b : m (a+d) = j := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (up' (by omega) (by rw [abs_of_pos (by omega)]; exact mid))
    · exact lo' (by rw [abs_of_pos (by omega)]; omega)
  have c : j ≤ m (a+d+d) ∧ m (a+d+d) ≤ j+1 := by
    refine ⟨lo' (by rw [abs_of_pos (by omega)]; omega),?_⟩
    exact Nat.le_of_lt_succ (up' (by omega) (by rw [abs_of_pos (by omega)]; omega))
  have e : m (a+d+d+d) = j+1 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (up' (by omega) (by rw [abs_of_pos (by omega)]; omega))
    · exact lo' (by rw [abs_of_pos (by omega)]; omega)
  refine ⟨a,shape,?_,?_,?_⟩
  · exact shell_rise order odd hd dp (by omega) (by omega)
  · rw [show a+2*d = a+d+d by omega]
    apply shell_rise order odd hd dp (by omega)
    rw [centeredDigit_flip odd hd,b,digit,flip]
    omega
  · rw [show a+2*d = a+d+d by omega,show a+3*d = a+d+d+d by omega]
    apply shell_rise order odd hd dp (by omega)
    intro eq
    rw [eq,e,centeredDigit_flip odd hd,centeredDigit_flip odd hd,digit]
    omega

end Erdos195
