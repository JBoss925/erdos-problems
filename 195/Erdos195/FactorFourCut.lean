module

public import Erdos195.GridAlternatives
public import Erdos195.CutExtraction
public import Erdos195.CosetCutTransfer

@[expose] public section

namespace Erdos195

/-- In any coset a single late cut separates two genuine length-k progressions.
Every earlier point exceeds four times every later point in magnitude,
with arbitrary additive slack. The diameter bound in coset coordinates
depends only on k. -/
theorem factor_four_cut (k : ℕ) (hk : 2 ≤ k) :
    ∃ D : ℤ, ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ q r : ℤ, q ≠ 0 → ∀ (N : ℕ) (K : ℤ),
      ∃ t : ℕ, ∃ A B : ℕ → ℤ, SeparatedRuns f q r N K k t A B ∧
        ∀ i j : ℕ, i < k → j < k →
          |A i-A j| ≤ |q| * D ∧ |B i-B j| ≤ |q| * D := by
  obtain ⟨L,hL,extract⟩ := extract_cut k hk
  obtain ⟨W,hW,alts⟩ := grid_alternatives L (by omega)
  let D := 455*(W : ℤ)
  refine ⟨D,?_⟩
  intro f hno q r hq N K
  obtain ⟨M,hm,lift⟩ := lift_separated_runs f q r hq N K
  let T := 100000*((W : ℤ)+(M+D)+1)+1
  obtain ⟨m,x,orient,hx,seed,first⟩ := oriented_first_run f q r k hk T D (by unfold D; omega)
  have hm0 : m ≠ 0 := by rcases orient with rfl|rfl <;> simp [hq]
  have habs : |m| = |q| := by rcases orient with rfl|rfl <;> simp
  let p := fun z : ℤ => f.symm (m*z+r)
  have hp : Function.Injective p := fun _ _ h =>
    mul_left_cancel₀ hm0 (add_right_cancel (f.symm.injective h))
  obtain ⟨a,b,ha,hb,alt,run⟩ := alts hno m r x hm0 (by unfold T D at hx; omega)
  obtain ⟨t,A,B,hA,hB,cross⟩ :=
    extract W p x T M hp hm (by unfold T D at hx; omega) hx seed first a b ha hb alt run
  refine ⟨t,_,_,lift k m orient t A B hA.1 hB.1 cross,?_⟩
  intro i j hi hj
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub,
    abs_mul,abs_mul,habs]
  exact ⟨mul_le_mul_of_nonneg_left (hA.2.2 i j hi hj) (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hB.2.2 i j hi hj) (abs_nonneg _)⟩

end Erdos195
