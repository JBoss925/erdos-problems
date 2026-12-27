module

public import Erdos195.Basic

@[expose] public section
namespace Erdos195

/-- Five offsets per distance make the fourth term injective and the third at most two-to-one,
regardless of how the listing orients each initial pair. -/
theorem pair_family_five {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (k : ℕ) :
    ∃ t u : ℕ → ℤ, (∃ c : ℕ → Bool, Set.InjOn (fun i => (t i,c i)) ↑(Finset.range (5*(k-4-3*k/5)))) ∧
      Set.InjOn u ↑(Finset.range (5*(k-4-3*k/5))) ∧
      ∀ i ∈ Finset.range (5*(k-4-3*k/5)), 5*k < 3*(t i).natAbs ∧
        3*k < (u i).natAbs ∧ (u i).natAbs ≤ 5*k ∧
        (f.symm (t i) ≤ rankGrowth f k ∨ f.symm (u i) ≤ rankGrowth f (3*k)) := by
  let d := fun i : ℕ => ((3*k/5 + 1 + i/5 : ℕ) : ℤ)
  let j := fun i : ℕ => ((i%5 : ℕ) : ℤ)
  let P := fun i => f.symm (-d i) < f.symm (d i+j i)
  let t := fun i => if P i then 3*d i+2*j i else -(3*d i+j i)
  let u := fun i => if P i then 5*d i+3*j i else -(5*d i+2*j i)
  have pos (i : ℕ) : 0 < d i := by unfold d; omega
  have jr (i : ℕ) : 0 ≤ j i ∧ j i ≤ 4 := by unfold j; omega
  have unique {a b : ℕ} (eq : d a = d b) (ej : j a = j b) : a = b := by
    unfold d at eq
    unfold j at ej
    omega
  refine ⟨t,u,?_,?_,?_⟩
  · refine ⟨fun i => decide (j i < 3), ?_⟩
    intro a _ b _ e
    have eq : t a = t b := congrArg Prod.fst e
    have same : decide (j a < 3) = decide (j b < 3) := congrArg Prod.snd e
    have cut : j a < 3 ↔ j b < 3 := by simpa using same
    have := pos a
    have := pos b
    have := jr a
    have := jr b
    unfold t at eq
    split at eq <;> split at eq <;> apply unique <;> omega
  · intro a _ b _ eq
    have := pos a
    have := pos b
    have := jr a
    have := jr b
    unfold u at eq
    split at eq <;> split at eq <;> apply unique <;> omega
  intro i hi
  rw [Finset.mem_range] at hi
  have ds : 3*(k : ℤ) < 5*d i ∧ d i+4 ≤ (k : ℤ) := by unfold d; omega
  have := jr i
  have ht : 5*k < 3*(t i).natAbs ∧ (t i).natAbs ≤ 3*k := by
    unfold t
    split <;> omega
  have hu : 3*k < (u i).natAbs ∧ (u i).natAbs ≤ 5*k := by
    unfold u
    split <;> omega
  refine ⟨ht.1,hu.1,hu.2,?_⟩
  have endRank := le_rankGrowth_of_mem_Icc f (r := 3*k) (x := t i) (by omega)
  by_contra! bad
  have step (a b : ℤ) (ab : f.symm a < f.symm b) (hb : -(k : ℤ) ≤ b ∧ b ≤ k)
      (et : t i = 2*b-a) (eu : u i = 3*b-2*a) : False := by
    have free := (fourFree_symm_iff f).mpr hno a b ab
    rw [← et, ← eu] at free
    exact free ((le_rankGrowth_of_mem_Icc f hb).trans_lt bad.1) (endRank.trans_lt bad.2)
  by_cases h : P i
  · apply step (-d i) (d i+j i) h (by omega)
    · rw [show t i = 3*d i+2*j i from ite_eq_left h]
      omega
    · rw [show u i = 5*d i+3*j i from ite_eq_left h]
      omega
  · have rev : f.symm (d i+j i) < f.symm (-d i) := by
      have ne : f.symm (-d i) ≠ f.symm (d i+j i) := fun e => by
        have := f.symm.injective e
        omega
      unfold P at h
      omega
    apply step (d i+j i) (-d i) rev (by omega)
    · rw [show t i = -(3*d i+j i) from ite_eq_right h]
      omega
    · rw [show u i = -(5*d i+2*j i) from ite_eq_right h]
      omega

end Erdos195
