module

public import Erdos195.PrimeCuts
import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

namespace Erdos195

/-- If each admissible modulus can absorb arbitrarily large primes,
there is a single infinite prime set whose finite products all divide
admissible moduli. No closure under divisors is required of R. -/
theorem product_chain (R : ℕ → Prop) (h1 : R 1)
    (hstep : ∀ M : ℕ, 0 < M → R M → ∀ B : ℕ,
      ∃ p : Nat.Primes, B < p.val ∧ R (M*p.val)) :
    ∃ P : Set Nat.Primes, P.Infinite ∧ ∀ S : Finset Nat.Primes, ↑S ⊆ P →
      ∃ M : ℕ, 0 < M ∧ R M ∧ (∏ p ∈ S, p.val) ∣ M := by
  classical
  let A := {M : ℕ // 0 < M ∧ R M}
  choose p large valid using fun (a : A) (n : ℕ) => hstep a.val a.property.1 a.property.2 n
  let m : ℕ → A := Nat.rec ⟨1, Nat.one_pos, h1⟩ fun n a =>
    ⟨a.val * (p a n).val, Nat.mul_pos a.property.1 (p a n).property.pos, valid a n⟩
  have step (n : ℕ) : (m (n+1)).val = (m n).val * (p (m n) n).val := rfl
  have chain {i j : ℕ} (h : i ≤ j) : (m i).val ∣ (m j).val := by
    induction h with
    | refl => exact dvd_refl _
    | @step j _ ih => rw [step]; exact dvd_mul_of_dvd_left ih _
  let P : Set Nat.Primes := {q | ∃ i, q.val ∣ (m i).val}
  have inf : P.Infinite := by
    apply Set.Infinite.of_image (fun q : Nat.Primes => q.val)
    apply Set.infinite_of_forall_exists_gt
    intro n
    refine ⟨(p (m n) n).val, ⟨p (m n) n, ⟨n+1, ?_⟩, rfl⟩, large (m n) n⟩
    rw [step]
    exact dvd_mul_left _ _
  refine ⟨P, inf, ?_⟩
  intro S hS
  have aux : ∃ i : ℕ, (∏ q ∈ S, q.val) ∣ (m i).val := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert q S hq ih =>
      obtain ⟨i, hi⟩ := ih (fun r hr => hS (Finset.mem_insert_of_mem hr))
      obtain ⟨j, hj⟩ := hS (Finset.mem_insert_self q S)
      refine ⟨max i j, ?_⟩
      rw [Finset.prod_insert hq]
      have cop : (∏ r ∈ S, r.val).Coprime q.val := by
        apply Nat.Coprime.prod_left
        intro r hr
        exact (Nat.coprime_primes r.property q.property).mpr
          (fun he => hq (Subtype.ext he ▸ hr))
      exact cop.symm.mul_dvd_of_dvd_of_dvd (hj.trans (chain (le_max_right _ _)))
        (hi.trans (chain (le_max_left _ _)))
  obtain ⟨i, hi⟩ := aux
  exact ⟨(m i).val, (m i).property.1, (m i).property.2, hi⟩

end Erdos195
