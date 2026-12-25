module

public import Erdos195.PrimeCuts
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace Erdos195

/-- The step from time t to t+1 crosses the edge from k to k+1, in either direction. -/
def edgeCost (g : ℕ → ℕ) (k t : ℕ) : ℕ :=
  if min (g t) (g (t+1)) ≤ k ∧ k < max (g t) (g (t+1)) then 1 else 0

/-- Interpolate the observed values at their prescribed ranks by taking
the least of the upper bounds supplied by the rank distances. Each time
step then crosses at most eight edges in any chosen interval. -/
theorem rank_cost (p : ℕ → ℕ)
    (hd : ∀ x y : ℕ, x ≤ y + 8*((p x-p y)+(p y-p x))) :
    ∃ g : ℕ → ℕ, (∀ x, g (p x) = x) ∧ ∀ T a b : ℕ,
      (∑ k ∈ Finset.Ico a b, ∑ t ∈ Finset.range T, edgeCost g k t) ≤ 8*T := by
  classical
  let cost (t x : ℕ) := x + 8*((t-p x)+(p x-t))
  have ex (t : ℕ) : ∃ n, ∃ x, cost t x = n := ⟨_,0,rfl⟩
  let g (t : ℕ) := Nat.find (ex t)
  have upper (t x : ℕ) : g t ≤ cost t x := Nat.find_min' (ex t) ⟨x,rfl⟩
  have witness (t : ℕ) : ∃ x, cost t x = g t := Nat.find_spec (ex t)
  refine ⟨g,?_,?_⟩
  · intro x
    obtain ⟨y,hy⟩ := witness (p x)
    exact le_antisymm (by simpa [cost] using upper (p x) x) (hy ▸ hd x y)
  intro T a b
  have step (t : ℕ) : max (g t) (g (t+1)) - min (g t) (g (t+1)) ≤ 8 := by
    obtain ⟨x,hx⟩ := witness t
    obtain ⟨y,hy⟩ := witness (t+1)
    have h := upper t y
    have h' := upper (t+1) x
    unfold cost at hx hy h h'
    omega
  have bound (t : ℕ) : (∑ k ∈ Finset.Ico a b, edgeCost g k t) ≤ 8 := by
    unfold edgeCost
    rw [Finset.sum_boole, Nat.cast_id]
    have card := Finset.card_le_card (show
        (Finset.Ico a b).filter (fun k => min (g t) (g (t+1)) ≤ k ∧ k < max (g t) (g (t+1))) ⊆
          Finset.Ico (min (g t) (g (t+1))) (max (g t) (g (t+1))) from
      fun _ hk => Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
    rw [Nat.card_Ico] at card
    exact card.trans (step t)
  rw [Finset.sum_comm]
  exact (Finset.sum_le_card_nsmul _ _ 8 (fun t _ => bound t)).trans (by simp [Nat.mul_comm])

end Erdos195
