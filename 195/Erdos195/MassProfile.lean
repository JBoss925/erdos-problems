module

public import Erdos195.InfinitePred
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos195

/-- A four-point chain in which no step multiplies mass by more than C.
Both signs of the common difference are allowed. -/
def MassChain (C : ℝ) (w : ℤ → ℝ) : Prop :=
  ∃ a d : ℤ, d ≠ 0 ∧ w (a+d) ≤ C*w a ∧ w (a+2*d) ≤ C*w (a+d) ∧
    w (a+3*d) ≤ C*w (a+2*d)

/-- A positive summable mass can be sorted even with ties. -/
theorem mass_listing {w : ℤ → ℝ} (pos : ∀ x, 0 < w x) (sum : Summable w) :
    ∃ f : ℕ ≃ ℤ, ∀ x y : ℤ, f.symm x < f.symm y → w y ≤ w x := by
  let r := fun x y : ℤ => w y < w x ∨ (w y = w x ∧ y < x)
  have ord : StrictZOrder r := by
    constructor
    · intro x
      simp [r]
    · intro x y z
      unfold r
      grind only
    · intro x y
      unfold r
      grind only
  have fin (x : ℤ) : {y : ℤ | r y x}.Finite := by
    have h := (tendsto_order.mp sum.tendsto_cofinite_zero).2 _ (pos x)
    apply (Filter.eventually_cofinite.mp h).subset
    intro y hy
    exact not_lt.mpr (hy.elim le_of_lt fun e => e.1.le)
  obtain ⟨f,iso⟩ := ord.listing fin
  exact ⟨f,fun x y h => ((iso x y).mp h).elim le_of_lt fun e => e.1.le⟩

/-- Encode a listing by positive summable weights with a prescribed
multiplicative gap between distinct ranks. -/
theorem geometric_mass_encoding (f : ℕ ≃ ℤ) {C : ℝ} (hc : 1 ≤ C) :
    ∃ w : ℤ → ℝ, (∀ x, 0 < w x) ∧ Summable w ∧
      ∀ x y : ℤ, x ≠ y → w y ≤ C*w x → f.symm x < f.symm y := by
  let q := (C+1)⁻¹
  have cp : 0 < C+1 := by linarith
  have qp : 0 < q := inv_pos.mpr cp
  have qs : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let w := fun x => q^(f.symm x)
  refine ⟨w,fun x => pow_pos qp _,(summable_geometric_of_lt_one qp.le qs).comp_injective
    f.symm.injective,?_⟩
  have rise (x y : ℤ) (ne : x ≠ y) (bound : w y ≤ C*w x) : f.symm x < f.symm y := by
    by_contra! le
    have lt := lt_of_le_of_ne le (f.symm.injective.ne ne.symm)
    have h : w x ≤ w y*q := by
      unfold w
      rw [← pow_succ]
      exact pow_le_pow_of_le_one qp.le qs.le lt
    have e : (C+1)*q = 1 := mul_inv_cancel₀ cp.ne'
    have u := mul_le_mul_of_nonneg_left h cp.le
    rw [← mul_left_comm, e, mul_one] at u
    have : 0 < w x := pow_pos qp _
    linarith
  exact rise

/-- If a listing counterexample exists, the failure can have any fixed
multiplicative margin. Exponential weights make distinct ranks far apart. -/
theorem geometric_mass_escape {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hc : 1 ≤ C) :
    ∃ w : ℤ → ℝ, (∀ x, 0 < w x) ∧ Summable w ∧ ¬ MassChain C w := by
  obtain ⟨w,pos,sum,rise⟩ := geometric_mass_encoding f hc
  refine ⟨w,pos,sum,?_⟩
  rintro ⟨a,d,hd,h,k,l⟩
  exact avoid ((hasMonotoneAP_four_iff f).mpr
    ⟨a,d,hd,rise _ _ (by omega) h,rise _ _ (by omega) k,rise _ _ (by omega) l⟩)

/-- Exact analytic reformulation, including arbitrary fixed slack. -/
theorem answer_four_iff_mass {C : ℝ} (hc : 1 ≤ C) :
    Erdos195Answer 4 ↔
      ∀ w : ℤ → ℝ, (∀ x, 0 < w x) → Summable w → MassChain C w := by
  rw [erdos195Answer_four_iff]
  constructor
  · intro ans w pos sum
    obtain ⟨f,mono⟩ := mass_listing pos sum
    obtain ⟨a,d,hd,h,k,l⟩ := (hasMonotoneAP_four_iff f).mp (ans f)
    have step (x y : ℤ) (e : f.symm x < f.symm y) :=
      (mono x y e).trans (le_mul_of_one_le_left (pos x).le hc)
    exact ⟨a,d,hd,step _ _ h,step _ _ k,step _ _ l⟩
  · intro ans f
    by_contra avoid
    obtain ⟨w,pos,sum,bad⟩ := geometric_mass_escape avoid hc
    exact bad (ans w pos sum)

end Erdos195
