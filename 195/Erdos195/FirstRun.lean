module

public import Erdos195.CommonCut

@[expose] public section

namespace Erdos195

/-- A nonconstant arithmetic progression whose first k terms stay outside
the central interval and have diameter at most D. -/
def NarrowRun (k : ℕ) (T D : ℤ) (A : ℕ → ℤ) : Prop :=
  (∃ z d : ℤ, d ≠ 0 ∧ ∀ i : ℕ, A i = z + i*d) ∧
  (∀ i : ℕ, i < k → T ≤ |A i|) ∧
  ∀ i j : ℕ, i < k → j < k → |A i - A j| ≤ D

/-- The first cut completing a narrow run has a pivot x at its last
rank. Each point of that run has magnitude at least |x| - D, and no
qualifying run lies strictly before x. No injectivity assumption is needed. -/
theorem first_run (p : ℤ → ℕ) (k : ℕ) (hk : 2 ≤ k) (T D : ℤ)
    (hD : (k : ℤ) ≤ D) :
    ∃ x : ℤ, T ≤ |x| ∧
      (∃ A : ℕ → ℤ, NarrowRun k T D A ∧
        ∀ i : ℕ, i < k → p (A i) ≤ p x ∧ |x| ≤ |A i| + D) ∧
      ∀ B : ℕ → ℤ, NarrowRun k T D B → ¬ (∀ i : ℕ, i < k → p (B i) < p x) := by
  classical
  let P (n : ℕ) := ∃ A : ℕ → ℤ, NarrowRun k T D A ∧
    ∀ i : ℕ, i < k → p (A i) ≤ n
  have hex : ∃ n, P n := by
    let A := fun i : ℕ => T + i
    refine ⟨(Finset.range k).sup (fun i => p (A i)), A, ?_, ?_⟩
    · refine ⟨⟨T, 1, by decide, fun i => by simp [A]⟩, ?_, ?_⟩
      · intro i _
        exact le_trans (by unfold A; omega : T ≤ A i) (le_abs_self _)
      · intro i j hi hj
        apply abs_le.mpr
        unfold A
        omega
    · intro i hi
      exact Finset.le_sup (f := fun j => p (A j)) (Finset.mem_range.mpr hi)
  let n := Nat.find hex
  have before : ∀ B : ℕ → ℤ, NarrowRun k T D B →
      ¬ (∀ i : ℕ, i < k → p (B i) < n) := by
    intro B hB h
    have h0 := h 0 (by omega)
    apply Nat.find_min hex (show n-1 < n by omega)
    exact ⟨B, hB, fun i hi => Nat.le_sub_one_of_lt (h i hi)⟩
  obtain ⟨A,hA,ha⟩ := (show P n from Nat.find_spec hex)
  obtain ⟨j,hj,he⟩ : ∃ j, j < k ∧ p (A j) = n := by
    by_contra! hn
    exact before A hA (fun i hi => lt_of_le_of_ne (ha i hi) (hn i hi))
  refine ⟨A j, hA.2.1 j hj, ⟨A,hA,?_⟩, by rw [he]; exact before⟩
  intro i hi
  have h := abs_add_le (A i) (A j - A i)
  rw [add_sub_cancel] at h
  exact ⟨by rw [he]; exact ha i hi, h.trans (add_le_add le_rfl (hA.2.2 j i hj hi))⟩

end Erdos195
