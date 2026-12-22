module

public import Erdos558.Basic

/-!
# Erdős Problem #558 — Elementary Exact Families

Exact multicolor bipartite Ramsey numbers for the two base infinite families:
- Single color (`k = 1`): `R_1(K_{s,t}) = s + t` for all `s, t ≥ 1`.
- Single edge (`s = t = 1`): `R_k(K_{1,1}) = 2` for all `k ≥ 1`.

## Main results

- `Erdos558.ramseyProp_one_color`
- `Erdos558.isBipartiteRamsey_one_color`
- `Erdos558.ramseyProp_one_one`
- `Erdos558.hasAvoidingColoring_one_one_one`
- `Erdos558.isBipartiteRamsey_one_one`
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-! ### Single color: `R_1(K_{s,t}) = s + t` -/

theorem ramseyProp_one_color (s t : ℕ) : RamseyProp 1 s t (s + t) := by
  intro C
  refine ⟨0, (completeBipartiteGraph_isContained_iff (C.labelGraph 0) s t).mpr ?_⟩
  refine ⟨Finset.univ.image (Fin.castAdd t), Finset.univ.image (Fin.natAdd s), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (Fin.castAdd_injective s t),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ (Fin.natAdd_injective t s),
      Finset.card_univ, Fintype.card_fin]
  · intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, -, rfl⟩
    rw [EdgeLabeling.labelGraph_adj]
    refine ⟨?_, Subsingleton.elim _ _⟩
    intro hEq
    have hval : i.val = s + j.val := congrArg Fin.val hEq
    omega

theorem add_le_of_ramseyProp_one_color {s t m : ℕ} (h : RamseyProp 1 s t m) : s + t ≤ m := by
  let C : TopEdgeLabeling (Fin m) (Fin 1) := mkTopEdgeLabeling (fun _ _ => 0) (fun _ _ _ => rfl)
  obtain ⟨_, ⟨f⟩⟩ := h C
  have hcard := Fintype.card_le_of_injective f f.injective
  simpa [Fintype.card_sum, Fintype.card_fin] using hcard

/-- Exact 1-color bipartite Ramsey number: `R_1(K_{s,t}) = s + t` for all `s, t ≥ 1`. -/
theorem isBipartiteRamsey_one_color {s t : ℕ} (_hs : 1 ≤ s) (_ht : 1 ≤ t) :
    IsBipartiteRamsey 1 s t (s + t) :=
  ⟨ramseyProp_one_color s t, fun _ hm => add_le_of_ramseyProp_one_color hm⟩

/-! ### Single edge: `R_k(K_{1,1}) = 2` -/

theorem ramseyProp_one_one (k : ℕ) : RamseyProp k 1 1 2 := by
  intro C
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨C ⟨s(0, 1), h01⟩,
    (completeBipartiteGraph_isContained_iff (C.labelGraph _) 1 1).mpr ?_⟩
  refine ⟨{0}, {1}, Finset.card_singleton 0, Finset.card_singleton 1, ?_⟩
  intro a ha b hb
  rw [Finset.mem_singleton] at ha hb
  subst ha; subst hb
  rw [EdgeLabeling.labelGraph_adj]
  exact ⟨h01, rfl⟩

theorem hasAvoidingColoring_one_one_one {k : ℕ} (hk : 1 ≤ k) :
    HasAvoidingColoring k 1 1 1 := by
  let i₀ : Fin k := ⟨0, hk⟩
  refine ⟨mkTopEdgeLabeling (fun _ _ => i₀) (fun _ _ _ => rfl), fun i hCopy => ?_⟩
  obtain ⟨A, B, hA, hB, hAdj⟩ := (completeBipartiteGraph_isContained_iff _ 1 1).mp hCopy
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB
  have hadj := hAdj a (Finset.mem_singleton_self a) b (Finset.mem_singleton_self b)
  rw [mkTopEdgeLabeling_labelGraph_adj] at hadj
  exact hadj.1 (Subsingleton.elim a b)

/-- Exact `k`-color Ramsey number of `K_{1,1}` (`K_2`): `R_k(K_{1,1}) = 2` for all `k ≥ 1`. -/
theorem isBipartiteRamsey_one_one {k : ℕ} (hk : 1 ≤ k) :
    IsBipartiteRamsey k 1 1 2 :=
  (isBipartiteRamsey_iff_ramseyProp_and_avoiding_pred (by omega : 1 ≤ 2)).mpr
    ⟨ramseyProp_one_one k, hasAvoidingColoring_one_one_one hk⟩

end Erdos558
