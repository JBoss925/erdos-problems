module

public import Erdos195.CrossingGain
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Color translated centers by the coefficient of the dilation.
The offsets distinguish all centers in the window. On any monochromatic
progression the centers themselves form an arithmetic progression. -/
theorem annular_colors {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (W : ℕ) (t r : ℤ)
    (ht : (W : ℤ) < t) (A : ℕ → ℤ) (ha : ∀ i, |A i| ≤ 1060000) :
    let b (i : ℕ) := 2*t*A i+2*i+r
    ∃ c : ℕ → Fin 2120001, (∀ i j, c i = c j → A i = A j) ∧
      (∀ i j, i ≤ W → j ≤ W → f.symm (b i) = f.symm (b j) → i = j) ∧
      AvoidsMonoFourOn (fun i => f.symm (b i)) c W := by
  intro b
  let c (i : ℕ) : Fin 2120001 :=
    ⟨(A i+1060000).toNat,by have := abs_le.mp (ha i); omega⟩
  have coeff (i j : ℕ) (eq : c i = c j) : A i = A j := by
    have e := congrArg Fin.val eq
    have hi := abs_le.mp (ha i)
    have hj := abs_le.mp (ha j)
    simp only [c] at e
    omega
  refine ⟨c,coeff,?_,?_⟩
  · intro i j hi hj eq
    have e := f.symm.injective eq
    unfold b at e
    have pos : 0 ≤ 2*t := by omega
    rcases lt_trichotomy (A i) (A j) with h|h|h
    · have step := mul_le_mul_of_nonneg_left (show A i + 1 ≤ A j by omega) pos
      linarith
    · rw [h] at e
      omega
    · have step := mul_le_mul_of_nonneg_left (show A j + 1 ≤ A i by omega) pos
      linarith
  intro a d hd _ same h
  have expand (i : ℕ) (hi : i < 4) : b (a+i*d) = b a + i*(2*(d : ℤ)) := by
    unfold b
    rw [coeff _ _ (same i hi)]
    push_cast
    ring
  apply hno
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  rcases h with h|h
  · refine ⟨b a,2*d,by omega,?_⟩
    intro i hi
    rw [← expand i (by omega),← expand (i+1) hi]
    exact h i hi
  · refine ⟨b a+3*(2*(d : ℤ)),-(2*(d : ℤ)),by omega,?_⟩
    intro i hi
    have e := h (2-i) (by omega)
    dsimp only at e
    rw [expand (2-i+1) (by omega),expand (2-i) (by omega)] at e
    have sub : ((2-i : ℕ) : ℤ) = 2-i := by omega
    convert e using 2 <;> simp only [Nat.cast_add,Nat.cast_one,sub] <;> ring

end Erdos195
