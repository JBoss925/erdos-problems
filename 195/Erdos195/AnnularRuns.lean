module

public import Erdos195.Annulus
public import Erdos195.CosetCutTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Vary the center of a dilated window. A progression of centers has
the same inversion coefficients, so the two endpoint runs are parallel. -/
theorem annular_pairs (L : ℕ) (hL : 0 < L) :
    ∃ W : ℕ, ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ q r t : ℤ, q ≠ 0 → 0 < t →
      ∃ a b : ℤ, 1 ≤ |a| ∧ |a| ≤ 1060000 ∧ |b| ≤ 1060000 ∧ 4*|a| < |b| ∧
        IndexRun L W (fun i => f.symm (q*(t*b+i)+r) < f.symm (q*(t*a+i)+r)) := by
  classical
  obtain ⟨W,hW⟩ := van_der_waerden L hL (2120001*2120001) (by decide)
  refine ⟨W,?_⟩
  intro f hno q r t hq ht
  choose a b ha₀ ha hb hg hi using fun i : ℕ =>
    annular_inversion hno (mul_ne_zero hq ht.ne') (q*i+r)
  let c (i : ℕ) : Fin (2120001*2120001) :=
    ⟨(a i+1060000).toNat*2120001+(b i+1060000).toNat, by
      have := abs_le.mp (ha i)
      have := abs_le.mp (hb i)
      omega⟩
  obtain ⟨s,d,hd,hs,hc⟩ := hW c
  refine ⟨a s,b s,ha₀ s,ha s,hb s,hg s,s,d,hd,hs,?_⟩
  intro j hj
  have he := congrArg Fin.val (hc j hj)
  dsimp [c] at he
  have ha₁ := abs_le.mp (ha s)
  have hb₁ := abs_le.mp (hb s)
  have ha₂ := abs_le.mp (ha (s+j*d))
  have hb₂ := abs_le.mp (hb (s+j*d))
  have ea : a (s+j*d) = a s := by omega
  have eb : b (s+j*d) = b s := by omega
  have h := hi (s+j*d)
  rw [ea,eb] at h
  simpa only [mul_add, mul_assoc, add_assoc] using h

/-- Uniform estimates for two different indices of the witness. -/
theorem annular_bounds {W i j : ℕ} {a b t : ℤ}
    (hi : i < W) (hj : j < W) (ht : 12*(W : ℤ) < t)
    (ha₀ : 1 ≤ |a|) (hb : |b| ≤ 1060000) (gap : 4*|a| < |b|) :
    t < 2*|t*a+i| ∧ |t*b+j| ≤ 1060001*t ∧
      4*|t*a+i| + (t - 6*W) < |t*b+j| := by
  have ht0 : 0 < t := by omega
  have lower (z : ℤ) (n : ℕ) : t*|z| ≤ |t*z+n|+n := by
    have h := abs_sub (t*z+n) n
    rwa [add_sub_cancel_right,abs_mul,abs_of_pos ht0,abs_of_nonneg (Int.natCast_nonneg n)] at h
  have upper (z : ℤ) (n : ℕ) : |t*z+n| ≤ t*|z|+n := by
    have h := abs_add_le (t*z) (n : ℤ)
    rwa [abs_mul,abs_of_pos ht0,abs_of_nonneg (Int.natCast_nonneg n)] at h
  have h₁ := mul_le_mul_of_nonneg_left ha₀ ht0.le
  have h₂ := mul_le_mul_of_nonneg_left hb ht0.le
  have h₃ := mul_le_mul_of_nonneg_left (show 4*|a|+1 ≤ |b| by omega) ht0.le
  have hi' : (i : ℤ) < W := by exact_mod_cast hi
  have hj' : (j : ℤ) < W := by exact_mod_cast hj
  refine ⟨?_,?_,?_⟩
  · linarith [lower a i]
  · linarith [upper b j]
  · linarith [upper a i,lower b j]

end Erdos195
