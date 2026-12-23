module

public import Erdos195.CommonCut
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- All members of an index run lie inside the certified window. -/
theorem index_run_affine {k L : ℕ} {P : ℕ → Prop} (h : IndexRun k L P) :
    ∃ s d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → s+i*d < L ∧ P (s+i*d) := by
  obtain ⟨s,d,hd,hs,hp⟩ := h
  exact ⟨s,d,hd,fun i hi => ⟨by nlinarith, hp i hi⟩⟩

/-- From sufficiently many inverted pairs, extract two runs separated by
one rank cut. The two runs may use different start indices and steps. -/
theorem pair_cut (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : ℕ, k ≤ L ∧ ∀ a b : ℕ → ℕ, Function.Injective b →
      (∀ i : ℕ, i < L → b i < a i) →
      ∃ t : ℕ, IndexRun k L (fun i => b i ≤ t) ∧ IndexRun k L (fun i => t < a i) := by
  obtain ⟨L,hL⟩ := split_index_runs k hk
  have hsize : k ≤ L := by
    obtain ⟨_,_,⟨s,d,hd,hs,_⟩,_⟩ := hL id Function.injective_id
    nlinarith
  refine ⟨L,hsize,?_⟩
  intro a b hb h
  obtain ⟨j,_,early,⟨s,d,hd,hs,late⟩⟩ := hL b hb
  refine ⟨b j,early,s,d,hd,hs,?_⟩
  intro i hi
  exact (late i hi).trans (h _ (by nlinarith))

end Erdos195
