module

public import Erdos195.TwoBandGrid
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section
namespace Erdos195

/-- Every affine grid in an avoiding order has an inversion between
two of the three prescribed regions. Only the sampled comparisons matter. -/
theorem affine_band_inversion {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    (a h : ℤ) (ne : h ≠ 0) :
    ∃ x y : ℤ, PairGrid.Separated x y ∧ f.symm (a+y*h) < f.symm (a+x*h) := by
  let T := fun x : ℤ => a+x*h
  let p := fun x => f.symm (T x)
  have inj : Function.Injective p := fun _ _ e =>
    mul_right_cancel₀ ne (add_left_cancel (f.symm.injective e))
  have free : FourFree p := by
    intro x y l m r
    apply (fourFree_symm_iff f).mpr avoid (T x) (T y) l
    · rwa [show 2*T y-T x = T (2*y-x) by unfold T; ring]
    · rwa [show 2*T y-T x = T (2*y-x) by unfold T; ring,
        show 3*T y-2*T x = T (3*y-2*x) by unfold T; ring]
  by_contra! no
  apply two_band_grid p inj free
  intro x y sep
  have xy : x ≠ y := by
    unfold PairGrid.Separated at sep
    rintro rfl
    omega
  exact lt_of_le_of_ne (no x y sep) (inj.ne xy)

/-- The radial cut assumptions may leave a full stride of uncertainty
at each boundary. No assumptions on the internal orders are needed. -/
theorem two_radial_cuts {f : ℕ ≃ ℤ} {a h : ℤ} (pos : 0 < h)
    (inner : RadialSeparation f a (6*h) (7*h))
    (outer : RadialSeparation f a (30*h) (31*h)) : HasMonotoneAP f 4 := by
  by_contra avoid
  obtain ⟨x,y,sep,rev⟩ := affine_band_inversion avoid a h pos.ne'
  have mag (x : ℤ) : |a+x*h-a| = |x| * h := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos pos]
  apply rev.asymm
  rcases sep with ⟨l,r,_⟩|⟨_,l,r,_⟩
  · apply inner <;> rw [mag]
    · exact mul_le_mul_of_nonneg_right l pos.le
    · exact mul_le_mul_of_nonneg_right r pos.le
  · apply outer <;> rw [mag]
    · exact mul_le_mul_of_nonneg_right l pos.le
    · exact mul_le_mul_of_nonneg_right r pos.le

/-- An integer stride fits both cuts whenever the two rounded intervals
overlap. The margins give the asymptotic ratio range (30/7,31/6). -/
theorem two_cut_ratio {f : ℕ ≃ ℤ} {a B C : ℤ}
    (far : 900 < C)
    (lo : 30*(B+6) < 7*C) (hi : 6*(C+30) < 31*B)
    (inner : RadialSeparation f a (B-1) B)
    (outer : RadialSeparation f a (C-1) C) : HasMonotoneAP f 4 := by
  let h := max ((B+6)/7) ((C+30)/31)
  apply two_radial_cuts (a := a) (h := h) (by unfold h; omega)
  · intro x y l u
    apply inner x y <;> unfold h at * <;> omega
  · intro x y l u
    apply outer x y <;> unfold h at * <;> omega

/-- Two complete prefixes of radii B and 5B already suffice. -/
theorem two_cut_five {f : ℕ ≃ ℤ} {a B : ℤ} (large : 180 < B)
    (inner : RadialSeparation f a (B-1) B)
    (outer : RadialSeparation f a (5*B-1) (5*B)) : HasMonotoneAP f 4 :=
  two_cut_ratio (B := B) (C := 5*B) (by omega) (by omega) (by omega) inner outer

end Erdos195
