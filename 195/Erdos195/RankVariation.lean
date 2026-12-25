module

public import Erdos195.CrossingAverage
public import Erdos195.RankCost
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace Erdos195

open Finset

private theorem edge_paid (g : ℕ → ℕ) {k s t : ℕ} (st : s ≤ t)
    (h : (g s ≤ k ∧ k < g t) ∨ (g t ≤ k ∧ k < g s)) :
    1 ≤ ∑ j ∈ Ico s t, edgeCost g k j := by
  induction t, st using Nat.le_induction with
  | base => omega
  | succ t st ih =>
    rw [← sum_Ico_consecutive _ st (Nat.le_succ t),show Ico t (t+1) = {t} by ext; simp,sum_singleton]
    by_cases e : min (g t) (g (t+1)) ≤ k ∧ k < max (g t) (g (t+1))
    · simp [edgeCost,e]
    · exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem crossings_cost {p g : ℕ → ℕ} (inv : ∀ x, g (p x) = x)
    {T a b r : ℕ} (h : Crossings p T a b r) (k : ℕ) (hk : k ∈ Ico a b) :
    r ≤ ∑ j ∈ range T, edgeCost g k j := by
  obtain ⟨x,times,ord,alt⟩ := h
  have aux (i : ℕ) (hi : i ≤ r) : i ≤ ∑ j ∈ range (p (x i)), edgeCost g k j := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have step := ord i hi
      have pay := edge_paid g (k := k) step.le (by
        rw [inv,inv]
        have := mem_Ico.mp hk
        rcases alt i hi with h|h <;> omega)
      have e := sum_Ico_consecutive (edgeCost g k) (Nat.zero_le _) step.le
      simp only [Nat.Ico_zero_eq_range] at e
      rw [← e]
      exact Nat.add_le_add (ih (by omega)) pay
  exact (aux r le_rfl).trans (sum_le_sum_of_subset (range_mono (times r le_rfl).le))

/-- A rank map with bounded inverse speed and no monotone four-term
progression cannot be bounded by any linear function. -/
theorem rank_variation (p : ℕ → ℕ) (inj : Function.Injective p) (avoid : AvoidsFour p)
    (hd : ∀ x y : ℕ, x ≤ y + 8*((p x-p y)+(p y-p x))) (C D : ℕ) :
    ∃ x, C*x+D < p x := by
  by_contra! lin
  obtain ⟨g,inv,cost⟩ := rank_cost p hd
  obtain ⟨W,hW,avg⟩ := crossing_average (16*(C+D+1)+1) (by omega)
  let T := C*W+D+1
  have h := avg p inj avoid T (fun k => ∑ t ∈ range T, edgeCost g k t)
    (fun _ _ _ h => crossings_cost inv h) 0 (by
      intro x _ hx
      unfold T
      have := Nat.mul_le_mul_left C (show x ≤ W by omega)
      have := lin x
      omega)
  have bound := h.trans (Nat.mul_le_mul_left 2 (cost T 0 (0+W)))
  unfold T at bound
  nlinarith [Nat.mul_le_mul_left D hW]

end Erdos195
