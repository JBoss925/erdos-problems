module

public import Erdos195.ProjectionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

open Finset

/-- Swap an independent coordinate with the i-th component of a tuple.
A function invariant under that replacement factors out of the average. -/
private theorem coordinate_average {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (i : ι) (g : Fin (m i) → ℝ) (h : (∀ j, Fin (m j)) → ℝ)
    (hh : ∀ x a, h (Function.update x i a) = h x) :
    (m i : ℝ) * (∑ x : ∀ j, Fin (m j), g (x i) * h x) =
      (∑ a, g a) * ∑ x, h x := by
  let X := ∀ j, Fin (m j)
  let swap : X × Fin (m i) → X × Fin (m i) :=
    fun z => (Function.update z.1 i z.2, z.1 i)
  have hs : Function.Involutive swap := by
    rintro ⟨x,a⟩
    simp [swap, Function.update_idem]
  let e := hs.toPerm
  have eq := Equiv.sum_comp e (fun z => g (z.1 i) * h z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at eq
  change (∑ x : X, ∑ a : Fin (m i),
    g (Function.update x i a i) * h (Function.update x i a)) =
      ∑ x : X, ∑ _a : Fin (m i), g (x i) * h x at eq
  simp only [Function.update_self, hh, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at eq
  simpa only [mul_assoc, ← mul_sum] using eq.symm

/-- A coordinate takes a given value on exactly a 1/m fraction of the
box, also when weighted by a function of the other coordinates. -/
private theorem centered_orthogonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (i : ι) (hi : 0 < m i) (a : Fin (m i))
    (h : (∀ j, Fin (m j)) → ℝ)
    (hh : ∀ x b, h (Function.update x i b) = h x) :
    ∑ x : ∀ j, Fin (m j), (1/(m i : ℝ) - (if x i = a then 1 else 0)) * h x = 0 := by
  let g (z : Fin (m i)) := 1/(m i : ℝ) - (if z = a then 1 else 0)
  have pos : (0 : ℝ) < m i := by exact_mod_cast hi
  have hg : ∑ z, g z = 0 := by
    simp [g, sum_sub_distrib, mul_inv_cancel₀ pos.ne']
  have e := coordinate_average m i g h hh
  rw [hg, zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_left pos.ne'

/-- A centered point indicator has variance at most its point mass. -/
private theorem centered_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (i : ι) (hi : 0 < m i) (a : Fin (m i)) :
    ∑ x : ∀ j, Fin (m j), (1/(m i : ℝ) - (if x i = a then 1 else 0))^2 ≤
      (Fintype.card (∀ j, Fin (m j)) : ℝ) * (1/(m i : ℝ)) := by
  let X := ∀ j, Fin (m j)
  let w := 1/(m i : ℝ)
  let f (x : X) := w - (if x i = a then 1 else 0)
  have hz : ∑ x : X, f x = 0 := by
    simpa only [mul_one] using centered_orthogonal m i hi a (fun _ => 1) (by intros; rfl)
  have le (x : X) : f x ^ 2 ≤ w + (2*w-1)*f x := by
    unfold f
    split <;> nlinarith [sq_nonneg w]
  calc
    _ ≤ ∑ x : X, (w + (2*w-1)*f x) := sum_le_sum (fun x _ => le x)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, hz]; simp [X, w]

private theorem box_variance {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (a : ∀ i, Fin (m i)) (J : Finset ι) :
    ∑ x : ∀ j, Fin (m j), (∑ i ∈ J, (1/(m i : ℝ) - (if x i = a i then 1 else 0)))^2 ≤
      (Fintype.card (∀ j, Fin (m j)) : ℝ) * ∑ i ∈ J, 1/(m i : ℝ) := by
  let X := ∀ j, Fin (m j)
  let f (i : ι) (x : X) := 1/(m i : ℝ) - (if x i = a i then 1 else 0)
  change (∑ x : X, (∑ i ∈ J, f i x)^2) ≤ _
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    let g (x : X) := ∑ j ∈ J, f j x
    have eq : ∑ x : X, f i x * g x = 0 := by
      apply centered_orthogonal m i (hm i) (a i) g
      intro x b
      apply sum_congr rfl
      intro j hj
      have hne : j ≠ i := by rintro rfl; contradiction
      simp [f, Function.update_of_ne hne]
    have hb := centered_bound m i (hm i) (a i)
    change (∑ x : X, (f i x)^2) ≤ _ at hb
    simp only [sum_insert hi]
    have hsq (x : X) : (f i x + g x)^2 = f i x ^ 2 + 2 * (f i x * g x) + g x ^ 2 := by ring
    change (∑ x : X, (f i x+g x)^2) ≤ _
    simp only [hsq, sum_add_distrib, ← mul_sum, eq]
    change (∑ x : X, (g x)^2) ≤ _ at ih
    linarith

/-- Except on coordinates of total reciprocal mass at most four times
the inverse density, every fiber contains at least half its fair share. -/
theorem dense_fibers {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (S : Finset (∀ i, Fin (m i)))
    (C : ℝ) (hC : 0 < C) (hd : (Fintype.card (∀ i, Fin (m i)) : ℝ) ≤ C * S.card) :
    ∃ loss : ι → ℝ, (∀ i, 0 ≤ loss i) ∧ (∑ i, loss i) ≤ 4*C ∧
      ∀ i, loss i < 1/(m i : ℝ) → ∀ a : Fin (m i),
        (S.card : ℝ) ≤ (2 : ℝ) * (m i : ℝ) * (S.filter (fun x => x i = a)).card := by
  classical
  let X := ∀ j, Fin (m j)
  let w (i : ι) := 1/(m i : ℝ)
  let small (i : ι) (a : Fin (m i)) :=
    (2 : ℝ) * (m i : ℝ) * (S.filter (fun x => x i = a)).card < S.card
  let bad (i : ι) := ∃ a, small i a
  let J := univ.filter bad
  have choice (i : ι) : ∃ a, bad i → small i a := by
    by_cases h : bad i
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨⟨0, hm i⟩, fun hb => (h hb).elim⟩
  choose a ha using choice
  refine ⟨fun i => if bad i then w i else 0, fun i => ?_, ?_, ?_⟩
  · by_cases hb : bad i <;> simp [hb, w]
  · rw [← sum_filter]
    let f (i : ι) (x : X) := w i - (if x i = a i then 1 else 0)
    let Y (x : X) := ∑ i ∈ J, f i x
    let M := ∑ i ∈ J, w i
    change M ≤ 4*C
    by_cases hM : 0 < M
    · have lower : (S.card : ℝ)*M ≤ 2*∑ x ∈ S, Y x := by
        unfold Y M
        rw [sum_comm (s := S), mul_sum, mul_sum]
        apply sum_le_sum
        intro i hi
        have hlt := ha i (mem_filter.mp hi).2
        unfold small at hlt
        have hi' : (0 : ℝ) < m i := by exact_mod_cast hm i
        have hl : 2 * ((S.filter (fun x => x i = a i)).card : ℝ) < (S.card : ℝ) / m i :=
          (lt_div_iff₀ hi').mpr (by linarith)
        unfold f
        rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        unfold w
        rw [← mul_div_assoc, mul_one]
        linarith
      have sqle (x : X) : 4*M*Y x ≤ M^2 + 4*Y x^2 := by
        nlinarith [sq_nonneg (M-2*Y x)]
      have s := sum_le_sum (s := S) (fun x _ => sqle x)
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at s
      have hsq : (S.card : ℝ)*M^2 ≤ 4*∑ x ∈ S, Y x^2 := by
        linarith [mul_le_mul_of_nonneg_left lower hM.le]
      have upper : ∑ x ∈ S, Y x^2 ≤ (Fintype.card X : ℝ)*M :=
        (sum_le_univ_sum_of_nonneg (fun x => sq_nonneg (Y x))).trans (box_variance m hm a J)
      have : Nonempty X := ⟨fun i => ⟨0, hm i⟩⟩
      have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast (Fintype.card_pos (α := X))
      have hs : (0 : ℝ) < S.card := pos_of_mul_pos_right (hn.trans_le hd) hC.le
      apply le_of_mul_le_mul_right _ (mul_pos hs hM)
      linarith [mul_le_mul_of_nonneg_right hd hM.le]
    · exact (le_of_not_gt hM).trans (by positivity)
  · intro i h b
    by_contra! hn
    have hb : bad i := ⟨b,hn⟩
    simp only [hb, ↓reduceIte] at h
    exact lt_irrefl _ h

end Erdos195
