module

public import Erdos195.ExactSpacing
public import Erdos195.RecordWindows
public import Erdos195.Thirteen
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- The last point in the centered interval of its own radius, with
the opposite endpoint allowed to be missing. -/
def CoverRecord (f : ℕ ≃ ℤ) (x : ℤ) : Prop :=
  ∀ y : ℤ, |y| < |x| → f.symm y < f.symm x

/-- When an outward record and a cover record are two steps apart on
one ray, all three other points of the five-term progression have
ranks strictly between the two records. -/
theorem record_overlap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {z d : ℤ} (ray : (0 ≤ z ∧ 0 < d) ∨ (z < 0 ∧ d < 0))
    (out : OutwardRecord f z) (cov : CoverRecord f (z+2*d)) :
    ∀ y ∈ ({z-d,z+d,z+3*d} : Finset ℤ),
      f.symm z < f.symm y ∧ f.symm y < f.symm (z+2*d) := by
  have left := out (z+d) (by omega)
  have right := cov (z+d) (by simp only [abs_eq_max_neg]; omega)
  have pre := closed_three_ap_backward_law hno left right (by omega)
  have post := closed_three_ap_law hno left right (by omega)
  rw [show 2*z-(z+d) = z-d by omega] at pre
  rw [show 2*(z+2*d)-(z+d) = z+3*d by omega] at post
  intro y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨pre,cov _ (by simp only [abs_eq_max_neg]; omega)⟩
  · exact ⟨left,right⟩
  · exact ⟨out _ (by omega),post⟩

/-- Cross-cut exclusion with a variable width. The inner radius already
covered at the outward record and the outer radius reached just before
the cover record bound both extensions of their common midpoint. -/
theorem record_overlap_bounds {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {z x A B : ℤ} (ray : (0 ≤ z ∧ z < x) ∨ (x < z ∧ z < 0))
    (par : z%2 = x%2) (out : OutwardRecord f z) (cov : CoverRecord f x)
    (inner : ∀ y : ℤ, |y| ≤ A → f.symm y ≤ f.symm z)
    (outer : ∀ y : ℤ, f.symm y < f.symm x → |y| ≤ B) :
    2*A < |3*z-x| ∧ |3*x-z| ≤ 2*B ∧ f.symm z + 4 ≤ f.symm x := by
  let d := (x-z)/2
  have eq : x = z+2*d := by unfold d; omega
  have h := record_overlap hno (z := z) (d := d) (by omega) out (eq ▸ cov)
  rw [← eq] at h
  obtain ⟨p,_⟩ := h (z-d) (by simp)
  obtain ⟨_,q⟩ := h (z+3*d) (by simp)
  have hp : A < |z-d| := lt_of_not_ge (fun he => p.not_ge (inner _ he))
  have hq := outer _ q
  have card : 3 ≤ (Finset.Ioo (f.symm z) (f.symm x)).card := by
    have le : ({z-d,z+d,z+3*d} : Finset ℤ).card ≤
        (Finset.Ioo (f.symm z) (f.symm x)).card := by
      apply Finset.card_le_card_of_injOn f.symm _ f.symm.injective.injOn
      exact fun y hy => Finset.mem_Ioo.mpr (h y hy)
    simpa [show z-d ≠ z+d by omega,show z-d ≠ z+3*d by omega,
      show z+d ≠ z+3*d by omega] using le
  rw [Nat.card_Ioo] at card
  simp only [abs_eq_max_neg] at hp hq ⊢
  omega

/-- A record forbids a whole same-parity interval of future cover records
around its triple. The exclusion width grows beyond any fixed constant. -/
theorem no_cover_record_near_triple {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (H : ℕ) : ∃ L : ℕ, ∀ z : ℤ, (L : ℤ) < |z| → OutwardRecord f z →
      ∀ x : ℤ, x%2 = z%2 → |3*z-x| ≤ 2*(H : ℤ) → ¬ CoverRecord f x := by
  obtain ⟨T,late⟩ := escape_prefix f (rankGrowth f H)
  refine ⟨max T H,?_⟩
  intro z hz out x par close cov
  obtain ⟨B,far⟩ := escape_prefix f (f.symm x)
  have ray : (0 ≤ z ∧ z < x) ∨ (x < z ∧ z < 0) := by
    simp only [abs_eq_max_neg] at hz close
    omega
  have bound := record_overlap_bounds hno ray par.symm out cov (A := H) (B := B)
    (fun y hy => (le_rankGrowth_of_mem_Icc f (abs_le.mp hy)).trans (late z (by omega)).le)
    (fun y hy => le_of_not_gt (fun he => hy.asymm (far y he)))
  exact close.not_gt bound.1

/-- No thirteen-term progression along a ray can consist entirely of
outward records and cover records, even with the two types interleaved. -/
theorem nonrecord_on_thirteen {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (a d : ℤ) (ray : (0 ≤ a ∧ 0 < d) ∨ (a < 0 ∧ d < 0)) :
    ∃ j : ℕ, 0 < j ∧ j < 12 ∧ ¬ OutwardRecord f (a+j*d) ∧ ¬ CoverRecord f (a+j*d) := by
  obtain ⟨i,j,k,ij,jk,hk,kj,ji⟩ := decreasing_triple_on_thirteen hno a d (by omega)
  have step (u v : ℕ) (uv : u < v) :
      (0 ≤ a+u*d ∧ a+u*d < a+v*d) ∨ (a+v*d < a+u*d ∧ a+u*d < 0) := by
    have lt : (u : ℤ) < v := by omega
    rcases ray with pos|neg
    · exact Or.inl ⟨add_nonneg pos.1 (mul_nonneg (by omega) pos.2.le),
        add_lt_add_right (mul_lt_mul_of_pos_right lt pos.2) _⟩
    · exact Or.inr ⟨add_lt_add_right (mul_lt_mul_of_neg_right lt neg.2) _,
        add_neg_of_neg_of_nonpos neg.1 (mul_nonpos_of_nonneg_of_nonpos (by omega) neg.2.le)⟩
  refine ⟨j,by omega,by omega,fun out => kj.asymm (out (a+k*d) (by have := step j k jk; omega)),?_⟩
  intro cov
  exact ji.asymm (cov _ (by have := step i j ij; simp only [abs_eq_max_neg]; omega))

end Erdos195
