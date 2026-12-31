module

public import Erdos195.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos195

/-- The normalized radial grid, with cuts at magnitudes 3, 14 and 70. -/
def bandIndex (x : ℤ) : ℕ :=
  if |x| < 3 then 1 else if |x| < 14 then 2
  else if |x| < 70 then 3 else 4

/-- Points in the boundary layer between the two radii may go anywhere. -/
def RadialSeparation (f : ℕ ≃ ℤ) (a L U : ℤ) : Prop :=
  ∀ x y : ℤ, |x-a| ≤ L → U ≤ |y-a| → f.symm x < f.symm y

/-- Dilation by h embeds the grid, even with boundary layers of width
h−1 and an arbitrary common center a. -/
theorem band_grid_lift
    (grid : ∀ p : ℤ → ℕ, Function.Injective p → FourFree p →
      (∀ x y : ℤ, bandIndex x < bandIndex y → p x < p y) → False)
    {f : ℕ ≃ ℤ} {a h : ℤ} (pos : 0 < h)
    (c₁ : RadialSeparation f a (2*h) (3*h))
    (c₂ : RadialSeparation f a (13*h) (14*h))
    (c₃ : RadialSeparation f a (69*h) (70*h)) :
    HasMonotoneAP f 4 := by
  by_contra avoid
  let T (x : ℤ) := a+x*h
  let p (x : ℤ) := f.symm (T x)
  have inj : Function.Injective p := fun _ _ e =>
    mul_right_cancel₀ pos.ne' (add_left_cancel (f.symm.injective e))
  have free : FourFree p := by
    intro x y l m r
    apply (fourFree_symm_iff f).mpr avoid (T x) (T y) l
    · rwa [show 2*T y-T x = T (2*y-x) by unfold T; ring]
    · rwa [show 2*T y-T x = T (2*y-x) by unfold T; ring,
        show 3*T y-2*T x = T (3*y-2*x) by unfold T; ring]
  have mag (x : ℤ) : |T x-a| = |x| * h := by
    unfold T
    rw [add_sub_cancel_left,abs_mul,abs_of_pos pos]
  apply grid p inj free
  intro x y e
  have step (b : ℤ) (l : |x| < b) (r : b ≤ |y|)
      (c : RadialSeparation f a ((b-1)*h) (b*h)) : p x < p y := by
    apply c
    · rw [mag]
      exact mul_le_mul_of_nonneg_right (by omega) pos.le
    · rw [mag]
      exact mul_le_mul_of_nonneg_right r pos.le
  have ex : (|x| < 3 ∧ 3 ≤ |y|) ∨
      (|x| < 14 ∧ 14 ≤ |y|) ∨ (|x| < 70 ∧ 70 ≤ |y|) := by
    unfold bandIndex at e
    split_ifs at e <;> omega
  rcases ex with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact step _ l r c₁
  · exact step _ l r c₂
  · exact step _ l r c₃

/-- Three consecutive power-five cuts suffice, with additive slack r
on both sides of every boundary. The grid uses stride 9r. -/
theorem band_grid_slack
    (grid : ∀ p : ℤ → ℕ, Function.Injective p → FourFree p →
      (∀ x y : ℤ, bandIndex x < bandIndex y → p x < p y) → False)
    {f : ℕ ≃ ℤ} {a r : ℤ} (pos : 0 < r)
    (cuts : ∀ j : ℕ, j < 3 →
      RadialSeparation f a (5^(j+2)*r-r) (5^(j+2)*r+r)) :
    HasMonotoneAP f 4 := by
  apply band_grid_lift grid (a := a) (h := 9*r) (by omega)
  · intro x y l u
    apply cuts 0 (by decide) x y <;> norm_num <;> omega
  · intro x y l u
    apply cuts 1 (by decide) x y <;> norm_num <;> omega
  · intro x y l u
    apply cuts 2 (by decide) x y <;> norm_num <;> omega

/-- If all sufficiently large power-five cuts survive, the normalized
grid can be placed beyond the exceptional scales. -/
theorem band_grid_eventual
    (grid : ∀ p : ℤ → ℕ, Function.Injective p → FourFree p →
      (∀ x y : ℤ, bandIndex x < bandIndex y → p x < p y) → False)
    {f : ℕ ≃ ℤ} (N : ℕ)
    (cuts : ∀ n : ℕ, N ≤ n → ∀ x y : ℤ, |x| < 5^(n+1) → 5^(n+1) ≤ |y| →
      f.symm x < f.symm y) : HasMonotoneAP f 4 := by
  have pos : 0 < (5:ℤ)^N := by positivity
  apply band_grid_slack grid (a := 0) pos
  intro j _ x y l u
  rw [sub_zero] at l u
  apply cuts (j+1+N) (by omega) x y <;>
    rw [show j+1+N+1 = j+2+N by omega,pow_add] <;> omega

end Erdos195
