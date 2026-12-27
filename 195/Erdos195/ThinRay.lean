module

public import Erdos195.TailParityRigidity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- Full parity separation on a half-ray. If one point is too far out
for direct separation, reflect the other across it. -/
theorem threeAPFree_ray_full_parity {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn U R) {K : ℤ} (ray : ∀ z : ℤ, K ≤ z → z ∈ U) :
    (∀ e o : ℤ, K ≤ e → K ≤ o → e % 2 = 0 → o % 2 ≠ 0 → R e o) ∨
    (∀ e o : ℤ, K ≤ e → K ≤ o → e % 2 = 0 → o % 2 ≠ 0 → R o e) := by
  have reflect (a b : ℤ) (ha : K ≤ a) (hb : K ≤ b) (ab : b < a)
      (next : R a (2*a-b)) : R a b := by
    rcases hR.trichot a (ray _ ha) b (ray _ hb) with eq|h|h
    · omega
    · exact h
    · exfalso
      apply hR.no_3AP b (a-b) (by omega) (ray _ hb) (ray _ (by omega)) (ray _ (by omega))
      rw [show b+(a-b) = a by omega, show b+2*(a-b) = 2*a-b by omega]
      exact ⟨h,next⟩
  rcases threeAPFree_ray_either_parity hR ray with even|odd
  · left
    intro e o he ho ev od
    by_cases b : K ≤ 2*o-e
    · exact even e o he ho b ev od
    · exact reflect e o he ho (by omega) (even e _ he (by omega) (by omega) ev (by omega))
  · right
    intro e o he ho ev od
    by_cases b : K ≤ 2*e-o
    · exact odd e o he ho b ev od
    · exact reflect o e ho he (by omega) (odd _ o (by omega) ho (by omega) (by omega) od)

/-- On the ray through two distinct points, all later translates of the
earlier-ranked point by even multiples of the spacing also precede the other. -/
theorem threeAPFree_ray_pair {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn U R) {K : ℤ} (ray : ∀ z : ℤ, K ≤ z → z ∈ U)
    {x y : ℤ} (hx : K ≤ x) (hy : K ≤ y) (hxy : R x y)
    (n : ℤ) (hn : 0 ≤ n) : R (x+2*n*|y-x|) y := by
  have ne : x ≠ y := fun eq => hR.irrefl y (ray _ hy) (eq ▸ hxy)
  let d := |y-x|
  let a := min x y
  have dp : 0 < d := abs_pos.mpr (by omega)
  let f := fun i : ℤ => a+i*d
  have mem (i : ℤ) (hi : 0 ≤ i) : f i ∈ U := by
    apply ray
    have := Int.mul_nonneg hi dp.le
    unfold f a
    omega
  have sub : ThreeAPFreeOrderOn (Set.Ici 0) (fun i j => R (f i) (f j)) := by
    refine ⟨fun i hi => hR.irrefl _ (mem i hi),
      fun i hi j hj k hk => hR.trans _ (mem i hi) _ (mem j hj) _ (mem k hk),?_,?_⟩
    · intro i hi j hj
      exact (hR.trichot _ (mem i hi) _ (mem j hj)).imp
        (fun eq => mul_right_cancel₀ dp.ne' (add_left_cancel eq)) id
    · intro i s hs hi hj hk
      have e1 : f i+s*d = f (i+s) := by unfold f; ring
      have e2 : f i+2*(s*d) = f (i+2*s) := by unfold f; ring
      have h := hR.no_3AP (f i) (s*d) (mul_ne_zero hs dp.ne') (mem i hi)
        (e1.symm ▸ mem _ hj) (e2.symm ▸ mem _ hk)
      rwa [e1,e2] at h
  have parity := threeAPFree_ray_full_parity sub (K := 0) (fun _ h => h)
  have f0 : f 0 = a := by simp [f]
  have f1 : f 1 = a+d := by simp [f]
  rcases lt_or_gt_of_ne ne with lt|gt
  · have e0 : f 0 = x := f0.trans (min_eq_left lt.le)
    have e1 : f 1 = y := by rw [f1]; unfold d a; rw [min_eq_left lt.le, abs_of_pos (by omega : 0 < y-x)]; omega
    rcases parity with h|h
    · have e : x+2*n*|y-x| = f (2*n) := by unfold f a d; rw [min_eq_left lt.le]
      rw [e,← e1]
      exact h _ _ (by omega) (by omega) (by omega) (by omega)
    · have bad : R (f 1) (f 0) := h 0 1 (by decide) (by decide) (by decide) (by decide)
      rw [e0,e1] at bad
      exact False.elim (hR.irrefl x (ray _ hx) (hR.trans _ (ray _ hx) _ (ray _ hy)
        _ (ray _ hx) hxy bad))
  · have e0 : f 0 = y := f0.trans (min_eq_right gt.le)
    have e1 : f 1 = x := by rw [f1]; unfold d a; rw [min_eq_right gt.le, abs_of_neg (by omega : y-x < 0)]; omega
    rcases parity with h|h
    · have bad : R (f 0) (f 1) := h 0 1 (by decide) (by decide) (by decide) (by decide)
      rw [e0,e1] at bad
      exact False.elim (hR.irrefl x (ray _ hx) (hR.trans _ (ray _ hx) _ (ray _ hy)
        _ (ray _ hx) hxy bad))
    · have e : x+2*n*|y-x| = f (1+2*n) := by
        change x+2*n*d = a+(1+2*n)*d
        have eq := f1.symm.trans e1
        rw [add_mul,one_mul,← add_assoc,eq]
      rw [e,← e0]
      exact h _ _ (by omega) (by omega) (by omega) (by omega)

/-- Every point with any predecessor on a three-free ray already has
infinitely many predecessors within the same ray. -/
theorem threeAPFree_ray_infinite_pred {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn U R) {K : ℤ} (ray : ∀ z : ℤ, K ≤ z → z ∈ U)
    {x y : ℤ} (hx : K ≤ x) (hy : K ≤ y) (hxy : R x y) :
    {z : ℤ | K ≤ z ∧ R z y}.Infinite := by
  have ne : x ≠ y := fun eq => hR.irrefl y (ray _ hy) (eq ▸ hxy)
  have dp : 1 ≤ |y-x| := by have := abs_pos.mpr (by omega : y-x ≠ 0); omega
  intro finite
  obtain ⟨u,hu⟩ := finite.bddAbove
  let n := |u-x|+1
  have hn : 0 ≤ n := by unfold n; have := abs_nonneg (u-x); omega
  have large := le_mul_of_one_le_right (show 0 ≤ 2*n by omega) dp
  have h := hu (show x+2*n*|y-x| ∈ {z : ℤ | K ≤ z ∧ R z y} from
    ⟨by omega,threeAPFree_ray_pair hR ray hx hy hxy n hn⟩)
  have := le_abs_self (u-x)
  unfold n at *
  omega

/-- There is at most one point with finitely many predecessors on a
three-free ray. If it exists it is the first point. -/
theorem threeAPFree_ray_finite_pred_unique {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn U R) {K : ℤ} (ray : ∀ z : ℤ, K ≤ z → z ∈ U)
    {x y : ℤ} (hx : K ≤ x) (hy : K ≤ y)
    (fx : {z : ℤ | K ≤ z ∧ R z x}.Finite) (fy : {z : ℤ | K ≤ z ∧ R z y}.Finite) :
    x = y := by
  rcases hR.trichot x (ray _ hx) y (ray _ hy) with e|h|h
  · exact e
  · exact False.elim (threeAPFree_ray_infinite_pred hR ray hx hy h fy)
  · exact False.elim (threeAPFree_ray_infinite_pred hR ray hy hx h fx)

end Erdos195
