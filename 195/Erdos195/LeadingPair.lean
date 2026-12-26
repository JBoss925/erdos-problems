module

public import Erdos195.ReflectedCover
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- Under failure of a sub-root-two gap every sufficiently complete initial
segment already displays an arbitrarily large inversion in the fixed
direction from the leading parity to the trailing one. -/
theorem leading_pair {g : ℕ ≃ ℤ} (hg : ¬ HasMonotoneAP g 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap g N K n P Q) :
    ∃ a : ℤ, ∀ C : ℕ, ∃ L : ℕ, ∀ R : ℕ, L ≤ R → ∀ E : ℤ → Prop,
      (∀ x, |x| ≤ (R : ℤ) → E x) →
      (∀ x y, E x → ¬ E y → g.symm x < g.symm y) →
      (∃ x, ¬ E x) →
      ∃ z x : ℤ, E z ∧ ¬ E x ∧ z%2 = a%2 ∧ x%2 ≠ a%2 ∧ (C : ℤ)*|x| < |z| := by
  classical
  obtain ⟨a,T,hT,ord⟩ := root_parity_precedence hg hQ hPQ miss
  have before (x y : ℤ) (hx : x%2 = a%2) (hy : y%2 ≠ a%2)
      (big : T < |y|) (gap : (P : ℤ)*|x| + K < |y|) : g.symm x < g.symm y :=
    ord y hy big x hx (gap.trans_le (le_mul_of_one_le_left (abs_nonneg _) (by omega)))
  refine ⟨a, fun C => ?_⟩
  let B := C*(2*P+4)
  let D := P*(B+2)+B+2
  obtain ⟨L,hL⟩ := everywhere_superlinear_cover_of_no_crossGap hg hQ hPQ miss (2*D+1)
  refine ⟨L+T.toNat+1, ?_⟩
  intro R hR E full cut hole
  have ex : ∃ t : ℕ, ∃ x : ℤ, x.natAbs = t ∧ ¬ E x := by
    obtain ⟨x,hx⟩ := hole
    exact ⟨_,x,rfl,hx⟩
  obtain ⟨u,hu,out⟩ := Nat.find_spec ex
  have far : (R : ℤ) < |u| := lt_of_not_ge (fun h => out (full u h))
  let r := Nat.find ex - 1
  have hr : L ≤ r ∧ T < (r : ℤ) ∧ |u| ≤ 2*(r : ℤ) ∧ 1 ≤ r := by
    rw [abs_eq_max_neg] at far
    rw [abs_eq_max_neg]
    unfold r
    omega
  have inner : ∃ x : ℤ, ¬ E x ∧ x%2 ≠ a%2 ∧ |x| ≤ (2*(P : ℤ)+4)*r := by
    by_cases h : u%2 = a%2
    · let x : ℤ := 2*(P : ℤ)*r + 2*r + (a+1)%2
      have hx : x%2 ≠ a%2 := by unfold x; rw [mul_assoc]; omega
      have pos : 0 ≤ (P : ℤ)*r := by positivity
      have lo : 2*(P : ℤ)*r + 2*r ≤ x ∧ x ≤ 2*(P : ℤ)*r + 2*r + 1 := by
        unfold x
        omega
      have ax : |x| = x := abs_of_nonneg (by nlinarith)
      refine ⟨x,fun e => (cut _ _ e out).asymm (before u x h hx ?_ ?_),hx,?_⟩
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hr.2.2.1 (Int.natCast_nonneg P)]
      · nlinarith
    · exact ⟨u,out,h,by nlinarith [Int.natCast_nonneg P]⟩
  obtain ⟨x,hx,xp,xs⟩ := inner
  have outer : ∃ w : ℤ, E w ∧ ((D*r : ℕ) : ℤ) < |w| := by
    by_contra! small
    apply (hL r hr.1).not_ge
    have bound : rankGrowth g r ≤ 2*(D*r)+1 := by
      apply Finset.sup_le
      intro z hz
      have mem := Finset.mem_Icc.mp hz
      have ez : E z := by
        by_contra hn
        have := Nat.find_min' ex (m := z.natAbs) ⟨z,rfl,hn⟩
        unfold r at mem
        omega
      apply rank_le_of_prefix_abs_le
      intro w hw
      exact small w (of_not_not fun hn => (cut z w ez hn).asymm hw)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  obtain ⟨w,ew,hw⟩ := outer
  have xc : (C : ℤ)*|x| ≤ (B : ℤ)*r := by
    unfold B
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left xs (by omega)
  have wo : (P : ℤ)*((B : ℤ)*r+2*r) + (B : ℤ)*r + 2*r < |w| := by
    unfold D at hw
    push_cast at hw
    linarith
  have pp : 0 ≤ (P : ℤ)*((B : ℤ)*r+2*r) := by positivity
  have bp : 0 ≤ (B : ℤ)*r := by positivity
  by_cases wp : w%2 = a%2
  · refine ⟨w,x,ew,hx,wp,xp,?_⟩
    omega
  let z : ℤ := (B : ℤ)*r+1+(a-((B : ℤ)*r+1))%2
  have zp : z%2 = a%2 := by unfold z; omega
  have zs : (B : ℤ)*r < |z| ∧ |z| ≤ (B : ℤ)*r+2*r := by
    have pos : 0 ≤ (B : ℤ)*r := by positivity
    unfold z
    rw [abs_eq_max_neg]
    omega
  refine ⟨z,x,?_,hx,zp,xp,by omega⟩
  by_contra hn
  exact (cut _ _ ew hn).asymm (before z w zp wp (by omega)
    (by have := mul_le_mul_of_nonneg_left zs.2 (Int.natCast_nonneg P); omega))

end Erdos195
