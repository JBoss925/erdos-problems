module

public import Erdos195.CrossingGain
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos195

open Finset

private theorem partition_cost (c : ℕ → ℕ) (a w m : ℕ) :
    (∑ i ∈ range m, ∑ k ∈ Ico (a+i*w) (a+(i+1)*w), c k) =
      ∑ k ∈ Ico a (a+m*w), c k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    exact sum_Ico_consecutive c (by omega) (by rw [Nat.succ_mul]; omega)

/-- Each extra crossing buys enough to pay for one more level of
subdivision, even if only one child gains a crossing. -/
private theorem step_average (R m r t w : ℕ) (hr : r ≤ R) (ht : t < R*m)
    (cost : ℕ → ℕ)
    (low : ∀ i < m, w*(2*R*m*r+(R-r)*t) ≤ 2*R*m*cost i)
    (gain : r < R → ∃ i < m, w*(2*R*m*(r+1)+(R-(r+1))*t) ≤ 2*R*m*cost i) :
    m*w*(2*R*m*r+(R-r)*(t+1)) ≤ 2*R*m*(∑ i ∈ range m, cost i) := by
  let B := w*(2*R*m*r+(R-r)*t)
  let D := w*((R-r)*m)
  have total : m*B+D ≤ ∑ i ∈ range m, 2*R*m*cost i := by
    by_cases h : r < R
    · obtain ⟨j,hj,big⟩ := gain h
      have boost : B+D ≤ 2*R*m*cost j := by
        unfold B D
        rw [← mul_add]
        apply le_trans _ big
        apply Nat.mul_le_mul_left
        have sub : R-r = (R-(r+1))+1 := by omega
        have lim := Nat.mul_le_mul_right m (Nat.sub_le R r)
        rw [sub] at lim ⊢
        nlinarith
      calc
        m*B+D = ∑ i ∈ range m, (B + if i = j then D else 0) := by
          simp [sum_add_distrib,hj]
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          split
          · subst i; exact boost
          · simpa using low i (mem_range.mp hi)
    · have eq : D = 0 := by simp [D,show R-r = 0 by omega]
      rw [eq,add_zero]
      simpa using (sum_le_sum (s := range m) (f := fun _ => B)
        (g := fun i => 2*R*m*cost i) fun i hi => low i (mem_range.mp hi))
  rw [← mul_sum] at total
  apply le_trans _ total
  unfold B D
  exact le_of_eq (by ring)

/-- Subdividing an interval repeatedly forces a high average crossing
count. The cost c k may be any bound on traversals of the unit gap at k. -/
theorem crossing_average (R : ℕ) (hR : 0 < R) :
    ∃ W : ℕ, 0 < W ∧ ∀ (p : ℕ → ℕ), Function.Injective p → AvoidsFour p →
    ∀ (T : ℕ) (c : ℕ → ℕ),
      (∀ a b r, Crossings p T a b r → ∀ k ∈ Ico a b, r ≤ c k) →
      ∀ a : ℕ, (∀ x, a ≤ x → x ≤ a+W → p x < T) →
      W*R ≤ 2*(∑ k ∈ Ico a (a+W), c k) := by
  obtain ⟨m,hm,step⟩ := crossing_gain R
  refine ⟨m^(R*m),by positivity,?_⟩
  intro p inj avoid T c bound
  have aux (t : ℕ) (ht : t ≤ R*m) (a r : ℕ) (hr : r ≤ R)
      (all : ∀ x, a ≤ x → x ≤ a+m^t → p x < T)
      (cross : Crossings p T a (a+m^t) r) :
      m^t*(2*R*m*r+(R-r)*t) ≤ 2*R*m*(∑ k ∈ Ico a (a+m^t), c k) := by
    induction t generalizing a r with
    | zero =>
      have := bound _ _ _ cross a (mem_Ico.mpr ⟨le_rfl,by simp⟩)
      simpa using Nat.mul_le_mul_left (2*R*m) this
    | succ t ih =>
      rw [pow_succ'] at all cross ⊢
      rw [← partition_cost]
      have sub (i : ℕ) (hi : i < m) (x : ℕ) (lo : a+i*m^t ≤ x)
          (up : x ≤ a+i*m^t+m^t) : p x < T := by
        have h := Nat.mul_le_mul_right (m^t) hi
        rw [Nat.succ_mul] at h
        exact all x (by omega) (by omega)
      apply step_average R m r t (m^t) hr ht
      · intro i hi
        rw [Nat.succ_mul i,← add_assoc a]
        apply ih (by omega) _ r hr (sub i hi)
        obtain ⟨x,times,ord,hx⟩ := cross
        refine ⟨x,times,ord,?_⟩
        intro j hj
        have h := Nat.mul_le_mul_right (m^t) hi
        rw [Nat.succ_mul] at h
        rcases hx j hj with h'|h' <;> omega
      · intro lt
        obtain ⟨i,hi,g⟩ := step inj avoid lt (by positivity : 0 < m^t) all cross
        refine ⟨i,hi,?_⟩
        rw [Nat.succ_mul i,← add_assoc a] at g ⊢
        exact ih (by omega) _ _ lt (sub i hi) g
  intro a all
  have h := aux (R*m) le_rfl a 0 (by omega) all
    ⟨fun _ => a,fun _ _ => all a le_rfl (by omega),by simp,by simp⟩
  simp only [mul_zero,zero_add,Nat.sub_zero] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R*m by positivity)
  exact le_trans (le_of_eq (by ring)) (h.trans (le_of_eq (by ring)))

end Erdos195
