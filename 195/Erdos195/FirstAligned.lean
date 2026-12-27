module

public import Erdos195.Obstructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Take the first cut completing a far k-run with bounded stride.
If every shift of the next two rows meets the cut, color each shift
by an offending row and column. A monochromatic progression of shifts
would complete a far run strictly earlier, at most doubling the stride
of that progression. -/
theorem first_run_blocks (k : ℕ) (hk : 0 < k) :
    ∃ W : ℤ, 0 < W ∧ ∀ (p : ℤ → ℕ), Function.Injective p → ∀ L : ℤ, 0 ≤ L →
      ∃ t e j : ℤ, 0 < e ∧ e ≤ W ∧ 0 ≤ j ∧ j ≤ W ∧
        L+100*(k : ℤ)*e+100*j < t ∧ ∃ v : ℕ, ∀ i : ℕ, i < k →
          p (t+i*e) ≤ v ∧ v < p (2*t+j+i*e) ∧ v < p (3*t+2*j+i*e) := by
  classical
  obtain ⟨V,vdw⟩ := van_der_waerden k hk (2*k) (by omega)
  let W := 2*(V : ℤ)+1
  have hw : 1 ≤ W := by unfold W; omega
  refine ⟨W,by omega,?_⟩
  intro p inj L hL
  let M := L+100*(k : ℤ)*W+100*W+1
  let P := fun v : ℕ => ∃ t e : ℤ, M ≤ t ∧ 0 < e ∧ e ≤ W ∧
    ∀ i : ℕ, i < k → p (t+i*e) ≤ v
  have ex : ∃ v, P v := by
    refine ⟨(Finset.range k).sup (fun i => p (M+i*1)),M,1,le_rfl,by omega,hw,?_⟩
    intro i hi
    exact Finset.le_sup (f := fun i : ℕ => p (M+i*1)) (Finset.mem_range.mpr hi)
  let v := Nat.find ex
  obtain ⟨t,e,mt,he,ew,early⟩ := Nat.find_spec ex
  have impossible (b d : ℤ) (mb : M ≤ b) (hd : 0 < d) (dw : d ≤ W)
      (low : ∀ i : ℕ, i < k → p (b+i*d) < v) : False := by
    have pos := low 0 hk
    apply Nat.find_min ex (show v-1 < Nat.find ex by change v-1 < v; omega)
    exact ⟨b,d,mb,hd,dw,fun i hi => Nat.le_sub_one_of_lt (low i hi)⟩
  have pivot : ∃ i : ℕ, i < k ∧ p (t+i*e) = v := by
    by_contra! none
    exact impossible t e mt he ew (fun i hi => lt_of_le_of_ne (early i hi) (none i hi))
  obtain ⟨l,hl,piv⟩ := pivot
  have kw := mul_le_mul_of_nonneg_left ew (Int.natCast_nonneg k)
  have ke : 0 < (k : ℤ)*e := mul_pos (by omega) he
  have far : (k : ℤ)*e < t := by unfold M at mt; linarith
  have strict (y : ℤ) (hy : 2*t ≤ y) (h : p y ≤ v) : p y < v := by
    apply lt_of_le_of_ne h
    intro eq
    have same := inj (eq.trans piv.symm)
    have := mul_lt_mul_of_pos_right (show (l : ℤ) < k by omega) he
    omega
  have goal : ∃ j : ℕ, j < V ∧ ∀ i : ℕ, i < k →
      v < p (2*t+j+i*e) ∧ v < p (3*t+2*j+i*e) := by
    by_contra! fail
    let base := fun c : Fin (2*k) =>
      if c.val < k then 2*t+c.val*e else 3*t+(↑(c.val-k : ℕ) : ℤ)*e
    let slope := fun c : Fin (2*k) => if c.val < k then (1 : ℤ) else 2
    have bad (j : ℕ) : ∃ c : Fin (2*k), j < V → p (base c+slope c*j) < v := by
      by_cases hj : j < V
      · obtain ⟨i,hi,broken⟩ := fail j hj
        have nn : 0 ≤ (i : ℤ)*e := mul_nonneg (by omega) he.le
        by_cases h : p (2*t+j+i*e) ≤ v
        · refine ⟨⟨i,by omega⟩,fun _ => ?_⟩
          simp only [base,slope,hi,ite_true,one_mul]
          rw [show 2*t+i*e+j = 2*t+j+i*e by ring]
          exact strict _ (by omega) h
        · refine ⟨⟨k+i,by omega⟩,fun _ => ?_⟩
          simp only [base,slope,ite_eq_right (show ¬ k+i < k by omega),Nat.add_sub_cancel_left]
          rw [show 3*t+i*e+2*j = 3*t+2*j+i*e by ring]
          exact strict _ (by omega) (broken (lt_of_not_ge h))
      exact ⟨⟨0,by omega⟩,fun h => (hj h).elim⟩
    choose c low using bad
    obtain ⟨a,d,hd,bound,mono⟩ := vdw c
    have sl : slope (c a) = 1 ∨ slope (c a) = 2 := by unfold slope; split <;> simp
    have bd : 2*t ≤ base (c a) := by
      unfold base
      split
      · have := mul_nonneg (Int.natCast_nonneg (c a).val) he.le; omega
      · have := mul_nonneg (Int.natCast_nonneg ((c a).val-k)) he.le; omega
    have dv : d < V := by nlinarith
    apply impossible (base (c a)+slope (c a)*a) (slope (c a)*d)
    · rcases sl with h|h <;> rw [h] <;> omega
    · rcases sl with h|h <;> rw [h] <;> omega
    · unfold W
      rcases sl with h|h <;> rw [h] <;> omega
    intro i hi
    have h := low (a+i*d) (by nlinarith)
    rw [mono i hi] at h
    convert h using 2
    push_cast
    ring
  obtain ⟨j,hj,late⟩ := goal
  have jw : (j : ℤ) ≤ W := by unfold W; omega
  exact ⟨t,e,j,he,ew,by omega,jw,by unfold M at mt; linarith,v,
    fun i hi => ⟨early i hi,late i hi⟩⟩

end Erdos195
