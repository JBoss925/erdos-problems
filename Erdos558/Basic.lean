module

public import Erdos558.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Bounds.Basic

/-!
# Erdős Problem #558 — Shared Structural API

Core definitions, characterizations, transport lemmas, monotonicity/symmetry results, degree/edge
counting identities for `TopEdgeLabeling`, and the Turán decoupling lemma used across all proof
modules.

## Main declarations

- **Unfolding & bounds:** `HasAvoidingColoring`, `not_ramseyProp_iff`, `isBipartiteRamsey_iff`,
  `isBipartiteRamsey_iff_avoiding`, `isBipartiteRamsey_iff_ramseyProp_and_not_pred`,
  `isBipartiteRamsey_iff_ramseyProp_and_avoiding_pred`, `ramsey_le_of_ramseyProp`,
  `lt_ramsey_of_hasAvoidingColoring`, `succ_le_ramsey_of_hasAvoidingColoring`,
  `isBipartiteRamsey_unique`.
- **Finset / common-neighbor characterizations of `K_{s,t} ⊑ G`:**
  `disjoint_of_forall_adj`, `completeBipartiteGraph_isContained_iff`,
  `copy_completeBipartiteGraph_iff`, `completeBipartiteGraph_one_isContained_iff`,
  `neighborFinset_inter_eq_filter`, `completeBipartiteGraph_two_isContained_iff`,
  `not_completeBipartiteGraph_two_isContained_iff`.
- **Coloring builders & equivalence transport:**
  `mkTopEdgeLabeling`, `mkTopEdgeLabeling_get`, `mkTopEdgeLabeling_labelGraph_adj`,
  `HasAvoidingColoringOn`, `hasAvoidingColoring_of_equiv`, `hasAvoidingColoring_of_card_eq`,
  `hasAvoidingColoring_of_symm_fn`.
- **Symmetry & monotonicity:**
  `completeBipartiteGraph_symm_iso`, `completeBipartiteGraph_isContained_symm`,
  `ramseyProp_symm`, `hasAvoidingColoring_symm`, `isBipartiteRamsey_symm`,
  `ramseyProp_mono_m`, `hasAvoidingColoring_anti_m`, `ramseyProp_mono_s`, `ramseyProp_mono_t`,
  `ramseyProp_mono_k`, `hasAvoidingColoring_mono_k`, `hasAvoidingColoring_of_card_le`.
- **Counting & Turán decoupling:**
  `sum_card_edgeFinset_labelGraph`, `sum_degree_labelGraph`, `ramseyProp_of_turan`.
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-! ### Unfolding predicates -/

/-- `HasAvoidingColoring k s t m` asserts the existence of a `k`-edge-coloring of `K_m` with
no monochromatic copy of `K_{s,t}`. This is the lower-bound witness predicate showing
`R_k(K_{s,t}) > m` (i.e., `m + 1 ≤ R_k(K_{s,t})`). -/
def HasAvoidingColoring (k s t m : ℕ) : Prop :=
  ∃ C : TopEdgeLabeling (Fin m) (Fin k),
    ∀ i : Fin k, ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i

theorem not_ramseyProp_iff (k s t m : ℕ) :
    ¬ RamseyProp k s t m ↔ HasAvoidingColoring k s t m := by
  simp only [RamseyProp, HasAvoidingColoring, not_forall, not_exists]

theorem isBipartiteRamsey_iff (k s t n : ℕ) :
    IsBipartiteRamsey k s t n ↔
      RamseyProp k s t n ∧ ∀ m, RamseyProp k s t m → n ≤ m :=
  Iff.rfl

theorem isBipartiteRamsey_iff_avoiding (k s t n : ℕ) :
    IsBipartiteRamsey k s t n ↔
      RamseyProp k s t n ∧ ∀ m < n, HasAvoidingColoring k s t m := by
  rw [isBipartiteRamsey_iff]
  constructor
  · rintro ⟨hn, hmin⟩
    refine ⟨hn, fun m hm => (not_ramseyProp_iff k s t m).mp ?_⟩
    intro hrm
    exact Nat.not_le_of_gt hm (hmin m hrm)
  · rintro ⟨hn, havoid⟩
    refine ⟨hn, fun m hrm => ?_⟩
    by_contra hlt
    have hm : m < n := Nat.lt_of_not_ge hlt
    exact (not_ramseyProp_iff k s t m).mpr (havoid m hm) hrm

theorem ramsey_le_of_ramseyProp {k s t R m : ℕ}
    (hR : IsBipartiteRamsey k s t R) (hm : RamseyProp k s t m) : R ≤ m :=
  hR.2 hm

/-! ### Finset and common-neighbor characterizations of `K_{s,t} ⊑ G` -/

/-- Because a simple graph is loopless, any two vertex sets with all edges between them
present in `G` are automatically disjoint. -/
theorem disjoint_of_forall_adj {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (h : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) : Disjoint A B :=
  Finset.disjoint_left.mpr fun a haA haB => G.loopless.irrefl a (h a haA a haB)

/-- `G` contains a copy of `K_{s,t}` iff there exist vertex sets `A, B : Finset V` of
cardinalities `s` and `t` with every pair `(a, b) ∈ A × B` adjacent in `G`. Disjointness
of `A` and `B` is automatic from `G.loopless`. -/
theorem completeBipartiteGraph_isContained_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (s t : ℕ) :
    completeBipartiteGraph (Fin s) (Fin t) ⊑ G ↔
      ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  constructor
  · rintro ⟨f⟩
    refine ⟨Finset.univ.image (f.toHom ∘ Sum.inl),
      Finset.univ.image (f.toHom ∘ Sum.inr), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (f.injective.comp Sum.inl_injective),
        Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_image_of_injective _ (f.injective.comp Sum.inr_injective),
        Finset.card_univ, Fintype.card_fin]
    · intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨j, -, rfl⟩
      exact f.toHom.map_rel (Or.inl ⟨rfl, rfl⟩)
  · rintro ⟨A, B, hA, hB, hAdj⟩
    have hDisj : Disjoint A B := disjoint_of_forall_adj hAdj
    let eA : Fin s ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
    let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
    let g : Fin s ⊕ Fin t → V := Sum.elim (fun i => (eA i : V)) (fun j => (eB j : V))
    have hg_inj : Function.Injective g := by
      rintro (i₁ | j₁) (i₂ | j₂) h
      · simp only [g, Sum.elim_inl] at h
        exact congrArg Sum.inl (eA.injective (Subtype.ext h))
      · simp only [g, Sum.elim_inl, Sum.elim_inr] at h
        exact absurd (h ▸ (eB j₂).2) (Finset.disjoint_left.mp hDisj (eA i₁).2)
      · simp only [g, Sum.elim_inl, Sum.elim_inr] at h
        exact absurd (h.symm ▸ (eB j₁).2) (Finset.disjoint_left.mp hDisj (eA i₂).2)
      · simp only [g, Sum.elim_inr] at h
        exact congrArg Sum.inr (eB.injective (Subtype.ext h))
    refine ⟨Copy.mk ⟨g, ?_⟩ hg_inj⟩
    rintro (i | j) (i' | j') hrel
    · simp [completeBipartiteGraph] at hrel
    · exact hAdj _ (eA i).2 _ (eB j').2
    · exact (hAdj _ (eA i').2 _ (eB j).2).symm
    · simp [completeBipartiteGraph] at hrel

/-- Common-neighbor characterization of `K_{s,t} ⊑ G`: `G` contains `K_{s,t}` iff there is an
`s`-element subset `A : Finset V` with at least `t` common neighbors in `G`. -/
theorem copy_completeBipartiteGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : ℕ) :
    completeBipartiteGraph (Fin s) (Fin t) ⊑ G ↔
      ∃ A : Finset V, A.card = s ∧
        t ≤ (Finset.univ.filter fun w => ∀ a ∈ A, G.Adj a w).card := by
  rw [completeBipartiteGraph_isContained_iff]
  constructor
  · rintro ⟨A, B, hA, hB, hAdj⟩
    refine ⟨A, hA, ?_⟩
    rw [← hB]
    exact Finset.card_le_card fun b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun a ha => hAdj a ha b hb⟩
  · rintro ⟨A, hA, hcard⟩
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨A, B, hA, hBcard, fun a ha b hb => (Finset.mem_filter.mp (hBsub hb)).2 a ha⟩

/-- Specialization of `copy_completeBipartiteGraph_iff` to stars `K_{1,t}`:
`K_{1,t} ⊑ G` iff some vertex has degree at least `t`. -/
theorem completeBipartiteGraph_one_isContained_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin t) ⊑ G ↔ ∃ u : V, t ≤ G.degree u := by
  rw [copy_completeBipartiteGraph_iff]
  constructor
  · rintro ⟨A, hA, hcard⟩
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hA
    refine ⟨u, ?_⟩
    have hEq : (Finset.univ.filter fun w => ∀ a ∈ ({u} : Finset V), G.Adj a w) =
        G.neighborFinset u := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hEq, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact hcard
  · rintro ⟨u, hdeg⟩
    refine ⟨{u}, Finset.card_singleton u, ?_⟩
    have hEq : (Finset.univ.filter fun w => ∀ a ∈ ({u} : Finset V), G.Adj a w) =
        G.neighborFinset u := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hEq, SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg

theorem neighborFinset_inter_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.neighborFinset u ∩ G.neighborFinset v =
      Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w := by
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-- Specialization of `copy_completeBipartiteGraph_iff` to `K_{2,t}`:
`K_{2,t} ⊑ G` iff two distinct vertices have at least `t` common neighbors. -/
theorem completeBipartiteGraph_two_isContained_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    completeBipartiteGraph (Fin 2) (Fin t) ⊑ G ↔
      ∃ u v : V, u ≠ v ∧ t ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
  rw [copy_completeBipartiteGraph_iff]
  constructor
  · rintro ⟨A, hA, hcard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hA
    refine ⟨u, v, huv, ?_⟩
    have hEq : (Finset.univ.filter fun w => ∀ a ∈ ({u, v} : Finset V), G.Adj a w) =
        G.neighborFinset u ∩ G.neighborFinset v := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hEq] at hcard
    exact hcard
  · rintro ⟨u, v, huv, hcard⟩
    refine ⟨{u, v}, Finset.card_pair huv, ?_⟩
    have hEq : (Finset.univ.filter fun w => ∀ a ∈ ({u, v} : Finset V), G.Adj a w) =
        G.neighborFinset u ∩ G.neighborFinset v := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hEq]
    exact hcard

theorem not_completeBipartiteGraph_two_isContained_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    ¬ completeBipartiteGraph (Fin 2) (Fin t) ⊑ G ↔
      ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card < t := by
  rw [completeBipartiteGraph_two_isContained_iff]
  simp only [not_exists, not_and, Nat.not_le]

/-! ### Coloring builders and equivalence transport -/

/-- Construct a `TopEdgeLabeling V K` directly from a symmetric function `c : V → V → K`. -/
def mkTopEdgeLabeling {V K : Type*} (c : V → V → K)
    (hc : ∀ u v, u ≠ v → c u v = c v u) : TopEdgeLabeling V K :=
  EdgeLabeling.mk (fun u v _ => c u v) (fun u v h => (hc u v h).symm)

@[simp]
theorem mkTopEdgeLabeling_get {V K : Type*} (c : V → V → K)
    (hc : ∀ u v, u ≠ v → c u v = c v u) (u v : V) (h : (⊤ : SimpleGraph V).Adj u v) :
    (mkTopEdgeLabeling c hc).get u v h = c u v :=
  rfl

@[simp]
theorem mkTopEdgeLabeling_labelGraph_adj {V K : Type*} (c : V → V → K)
    (hc : ∀ u v, u ≠ v → c u v = c v u) (i : K) (u v : V) :
    ((mkTopEdgeLabeling c hc).labelGraph i).Adj u v ↔ u ≠ v ∧ c u v = i := by
  rw [EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨h, hEq⟩
    exact ⟨h, hEq⟩
  · rintro ⟨h, hEq⟩
    exact ⟨h, hEq⟩

/-- Existence of a `K`-coloring of `K_V` with no monochromatic copy of `K_{s,t}`, for
arbitrary vertex type `V` and color type `K`. -/
def HasAvoidingColoringOn (V K : Type*) (s t : ℕ) : Prop :=
  ∃ C : TopEdgeLabeling V K,
    ∀ i : K, ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i

/-- Transport an avoiding coloring along vertex and color equivalences `V ≃ Fin m` and
`K ≃ Fin k`. -/
theorem hasAvoidingColoring_of_equiv {V K : Type*} {k s t m : ℕ}
    (eV : V ≃ Fin m) (eK : K ≃ Fin k) (h : HasAvoidingColoringOn V K s t) :
    HasAvoidingColoring k s t m := by
  obtain ⟨C, hC⟩ := h
  let C' : TopEdgeLabeling (Fin m) (Fin k) := (C.pullback eV.symm.toEmbedding).compRight eK
  refine ⟨C', fun i hCopy => ?_⟩
  apply hC (eK.symm i)
  have hIso : C'.labelGraph i ≃g C.labelGraph (eK.symm i) :=
    { toEquiv := eV.symm
      map_rel_iff' := by
        intro u v
        simp only [C', EdgeLabeling.labelGraph_adj, EdgeLabeling.compRight_apply,
          TopEdgeLabeling.pullback, EdgeLabeling.pullback_apply, SimpleGraph.top_adj]
        constructor
        · rintro ⟨huv, hEq⟩
          refine ⟨fun h => huv (congrArg eV.symm h), ?_⟩
          have h1 : eK (C ⟨s(eV.symm u, eV.symm v), huv⟩) = i := by
            rw [hEq, eK.apply_symm_apply]
          exact h1
        · rintro ⟨huv, hEq⟩
          refine ⟨eV.symm.injective.ne huv, ?_⟩
          exact eK.injective (hEq.trans (eK.apply_symm_apply i).symm) }
  exact (isContained_congr_right hIso).mp hCopy

/-- Transport an avoiding coloring on any `Fintype` vertex set of size `m` and color set of
size `k` to `HasAvoidingColoring k s t m`. -/
theorem hasAvoidingColoring_of_card_eq {V K : Type*} [Fintype V] [Fintype K] {k s t m : ℕ}
    (hV : Fintype.card V = m) (hK : Fintype.card K = k)
    (h : HasAvoidingColoringOn V K s t) : HasAvoidingColoring k s t m :=
  hasAvoidingColoring_of_equiv (Fintype.equivFinOfCardEq hV) (Fintype.equivFinOfCardEq hK) h

/-- One-step lower-bound helper from a symmetric coloring function `c : V → V → K`. -/
theorem hasAvoidingColoring_of_symm_fn {V K : Type*} [Fintype V] [Fintype K] {k s t m : ℕ}
    (hV : Fintype.card V = m) (hK : Fintype.card K = k)
    (c : V → V → K) (hc : ∀ u v, u ≠ v → c u v = c v u)
    (hfree : ∀ i : K, ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ (mkTopEdgeLabeling c hc).labelGraph i) :
    HasAvoidingColoring k s t m :=
  hasAvoidingColoring_of_card_eq hV hK ⟨mkTopEdgeLabeling c hc, hfree⟩

/-! ### Symmetry and monotonicity -/

/-- Canonical graph isomorphism `K_{V,W} ≃g K_{W,V}`. -/
def completeBipartiteGraph_symm_iso (V W : Type*) :
    completeBipartiteGraph V W ≃g completeBipartiteGraph W V where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    rintro (v₁ | w₁) (v₂ | w₂) <;> simp [completeBipartiteGraph]

theorem completeBipartiteGraph_isContained_symm {V : Type*} {G : SimpleGraph V} (s t : ℕ) :
    completeBipartiteGraph (Fin s) (Fin t) ⊑ G ↔
      completeBipartiteGraph (Fin t) (Fin s) ⊑ G :=
  isContained_congr_left (completeBipartiteGraph_symm_iso (Fin s) (Fin t))

theorem ramseyProp_symm (k s t m : ℕ) :
    RamseyProp k s t m ↔ RamseyProp k t s m := by
  simp only [RamseyProp, completeBipartiteGraph_isContained_symm]

theorem hasAvoidingColoring_symm (k s t m : ℕ) :
    HasAvoidingColoring k s t m ↔ HasAvoidingColoring k t s m := by
  simp only [HasAvoidingColoring, completeBipartiteGraph_isContained_symm]

theorem isBipartiteRamsey_symm (k s t n : ℕ) :
    IsBipartiteRamsey k s t n ↔ IsBipartiteRamsey k t s n := by
  simp only [isBipartiteRamsey_iff_isLeast_ramseyProp, ramseyProp_symm]

/-- Monotonicity of `RamseyProp` in the vertex count `m`. -/
theorem ramseyProp_mono_m {k s t m m' : ℕ} (h : m ≤ m') (hm : RamseyProp k s t m) :
    RamseyProp k s t m' := by
  intro C
  let emb : Fin m ↪ Fin m' := Fin.castLEEmb h
  obtain ⟨i, ⟨f⟩⟩ := hm (C.pullback emb)
  refine ⟨i, ⟨Copy.mk ⟨emb ∘ f, ?_⟩ (emb.injective.comp f.injective)⟩⟩
  intro x y hxy
  have hadj := f.toHom.map_rel hxy
  rw [EdgeLabeling.labelGraph_adj] at hadj ⊢
  obtain ⟨hne, hEq⟩ := hadj
  exact ⟨emb.injective.ne hne, hEq⟩

theorem hasAvoidingColoring_anti_m {k s t m m' : ℕ} (h : m ≤ m')
    (hm' : HasAvoidingColoring k s t m') : HasAvoidingColoring k s t m := by
  rw [← not_ramseyProp_iff] at hm' ⊢
  exact fun hm => hm' (ramseyProp_mono_m h hm)

/-- `K_{s,t} ⊑ K_{s',t}` whenever `s ≤ s'`. -/
theorem completeBipartiteGraph_isContained_of_le_left {s s' t : ℕ} (h : s ≤ s') :
    completeBipartiteGraph (Fin s) (Fin t) ⊑ completeBipartiteGraph (Fin s') (Fin t) := by
  refine ⟨Copy.mk ⟨Sum.map (Fin.castLE h) id, ?_⟩ ?_⟩
  · rintro (a₁ | b₁) (a₂ | b₂) hrel <;> simp [completeBipartiteGraph] at hrel ⊢
  · exact (Fin.castLE_injective h).sumMap Function.injective_id

/-- Monotonicity of `RamseyProp` in `s` (contravariant: larger `s'` implies smaller `s`). -/
theorem ramseyProp_mono_s {k s s' t m : ℕ} (h : s ≤ s') (h' : RamseyProp k s' t m) :
    RamseyProp k s t m := by
  intro C
  obtain ⟨i, hi⟩ := h' C
  exact ⟨i, (completeBipartiteGraph_isContained_of_le_left h).trans hi⟩

/-- Monotonicity of `RamseyProp` in `t` (contravariant: larger `t'` implies smaller `t`). -/
theorem ramseyProp_mono_t {k s t t' m : ℕ} (h : t ≤ t') (h' : RamseyProp k s t' m) :
    RamseyProp k s t m := by
  rw [ramseyProp_symm] at h' ⊢
  exact ramseyProp_mono_s h h'

/-- Monotonicity of `RamseyProp` in the number of colors `k` (for `s, t ≥ 1`): forcing a
monochromatic `K_{s,t}` under `k'` colors implies forcing one under `k ≤ k'` colors. -/
theorem ramseyProp_mono_k {k k' s t m : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (h : k ≤ k')
    (h' : RamseyProp k' s t m) : RamseyProp k s t m := by
  intro C
  let C' : TopEdgeLabeling (Fin m) (Fin k') := C.compRight (Fin.castLE h)
  obtain ⟨i', hi'⟩ := h' C'
  by_cases hik : i'.val < k
  · let i : Fin k := ⟨i'.val, hik⟩
    refine ⟨i, hi'.mono_right ?_⟩
    intro u v huv
    rw [EdgeLabeling.labelGraph_adj] at huv ⊢
    obtain ⟨hne, hEq⟩ := huv
    refine ⟨hne, ?_⟩
    exact Fin.castLE_injective h (by simpa [C', i, Fin.ext_iff] using hEq)
  · exfalso
    obtain ⟨f⟩ := hi'
    have hadj := f.toHom.map_rel (a := Sum.inl ⟨0, hs⟩) (b := Sum.inr ⟨0, ht⟩) (Or.inl ⟨rfl, rfl⟩)
    rw [EdgeLabeling.labelGraph_adj] at hadj
    obtain ⟨hne, hEq⟩ := hadj
    have hlt : i'.val < k := by
      have hval : (C ⟨s(f (Sum.inl ⟨0, hs⟩), f (Sum.inr ⟨0, ht⟩)), hne⟩).val = i'.val := by
        simpa [C', Fin.ext_iff] using hEq
      rw [← hval]
      exact (C _).isLt
    exact hik hlt

theorem hasAvoidingColoring_mono_k {k k' s t m : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (h : k ≤ k')
    (hk : HasAvoidingColoring k s t m) : HasAvoidingColoring k' s t m := by
  rw [← not_ramseyProp_iff] at hk ⊢
  exact fun hk' => hk (ramseyProp_mono_k hs ht h hk')

theorem hasAvoidingColoring_of_card_le {V K : Type*} [Fintype V] [Fintype K] {k s t m : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hV : Fintype.card V = m) (hK : Fintype.card K ≤ k)
    (h : HasAvoidingColoringOn V K s t) : HasAvoidingColoring k s t m :=
  hasAvoidingColoring_mono_k hs ht hK (hasAvoidingColoring_of_card_eq hV rfl h)

/-! ### Refined `IsBipartiteRamsey` characterizations and bound bridges -/

theorem lt_ramsey_of_hasAvoidingColoring {k s t R m : ℕ}
    (hR : IsBipartiteRamsey k s t R) (hm : HasAvoidingColoring k s t m) : m < R := by
  by_contra h
  have hle : R ≤ m := Nat.le_of_not_lt h
  exact (not_ramseyProp_iff k s t m).mpr hm (ramseyProp_mono_m hle hR.1)

theorem succ_le_ramsey_of_hasAvoidingColoring {k s t R m : ℕ}
    (hR : IsBipartiteRamsey k s t R) (hm : HasAvoidingColoring k s t m) : m + 1 ≤ R :=
  lt_ramsey_of_hasAvoidingColoring hR hm

theorem isBipartiteRamsey_unique {k s t R₁ R₂ : ℕ}
    (h₁ : IsBipartiteRamsey k s t R₁) (h₂ : IsBipartiteRamsey k s t R₂) : R₁ = R₂ :=
  h₁.unique h₂

/-- Because `RamseyProp` is upward-closed in `m`, `IsBipartiteRamsey k s t n` for `n ≥ 1`
reduces to checking `RamseyProp k s t n` and `¬ RamseyProp k s t (n - 1)`. -/
theorem isBipartiteRamsey_iff_ramseyProp_and_not_pred {k s t n : ℕ} (hn : 1 ≤ n) :
    IsBipartiteRamsey k s t n ↔ RamseyProp k s t n ∧ ¬ RamseyProp k s t (n - 1) := by
  rw [isBipartiteRamsey_iff]
  constructor
  · rintro ⟨hRn, hmin⟩
    refine ⟨hRn, fun hpred => ?_⟩
    have hle : n ≤ n - 1 := hmin (n - 1) hpred
    omega
  · rintro ⟨hRn, hnot⟩
    refine ⟨hRn, fun m hRm => ?_⟩
    by_contra hlt
    have hm : m ≤ n - 1 := by omega
    exact hnot (ramseyProp_mono_m hm hRm)

theorem isBipartiteRamsey_iff_ramseyProp_and_avoiding_pred {k s t n : ℕ} (hn : 1 ≤ n) :
    IsBipartiteRamsey k s t n ↔ RamseyProp k s t n ∧ HasAvoidingColoring k s t (n - 1) := by
  rw [isBipartiteRamsey_iff_ramseyProp_and_not_pred hn, not_ramseyProp_iff]

/-! ### Edge/degree counting identities and Turán decoupling -/

/-- The color classes of a `TopEdgeLabeling V K` partition all `(card V).choose 2` edges
of the complete graph on `V`. -/
theorem sum_card_edgeFinset_labelGraph {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (C : TopEdgeLabeling V K) :
    ∑ i : K, (C.labelGraph i).edgeFinset.card = (Fintype.card V).choose 2 := by
  have hDisj : (Set.univ : Set K).PairwiseDisjoint (fun i => (C.labelGraph i).edgeFinset) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hei hej
    rw [SimpleGraph.mem_edgeFinset] at hei hej
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj] at hei hej
      obtain ⟨_, hEq1⟩ := hei
      obtain ⟨_, hEq2⟩ := hej
      exact hij (hEq1.symm.trans hEq2)
  have hBiUnion : Finset.univ.biUnion (fun i : K => (C.labelGraph i).edgeFinset) =
      (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, EdgeLabeling.labelGraph_adj, SimpleGraph.top_adj]
      constructor
      · rintro ⟨_, hne, _⟩
        exact hne
      · intro hne
        exact ⟨C ⟨s(u, v), hne⟩, hne, rfl⟩
  rw [← Finset.card_biUnion (by simpa [Set.PairwiseDisjoint] using hDisj), hBiUnion,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- At every vertex `v`, the degrees in the color classes of a `TopEdgeLabeling V K` sum to
`Fintype.card V - 1`. -/
theorem sum_degree_labelGraph {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (C : TopEdgeLabeling V K) (v : V) :
    ∑ i : K, (C.labelGraph i).degree v = Fintype.card V - 1 := by
  have hDisj : (Set.univ : Set K).PairwiseDisjoint (fun i => (C.labelGraph i).neighborFinset v) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwi hwj
    rw [SimpleGraph.mem_neighborFinset, EdgeLabeling.labelGraph_adj] at hwi hwj
    obtain ⟨hne, hEq1⟩ := hwi
    obtain ⟨_, hEq2⟩ := hwj
    exact hij (hEq1.symm.trans hEq2)
  have hBiUnion : Finset.univ.biUnion (fun i : K => (C.labelGraph i).neighborFinset v) =
      Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
      EdgeLabeling.labelGraph_adj, SimpleGraph.top_adj, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨_, hvw, _⟩
      exact hvw.symm
    · intro hwv
      exact ⟨C ⟨s(v, w), hwv.symm⟩, hwv.symm, rfl⟩
  have hSum : ∑ i : K, (C.labelGraph i).degree v =
      ∑ i : K, ((C.labelGraph i).neighborFinset v).card := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree]
  rw [hSum, ← Finset.card_biUnion (by simpa [Set.PairwiseDisjoint] using hDisj), hBiUnion,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- **Turán Decoupling Lemma:** if every `K_{s,t}`-free graph on `Fin m` has at most `E` edges
and `k * E < m.choose 2`, then every `k`-coloring of `K_m` contains a monochromatic `K_{s,t}`. -/
theorem ramseyProp_of_turan {k s t m E : ℕ}
    (hTuran : ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ G → G.edgeFinset.card ≤ E)
    (hEdge : k * E < m.choose 2) :
    RamseyProp k s t m := by
  by_contra hNot
  rw [not_ramseyProp_iff] at hNot
  obtain ⟨C, hfree⟩ := hNot
  have hSumEq : ∑ i : Fin k, (C.labelGraph i).edgeFinset.card = m.choose 2 := by
    simpa [Fintype.card_fin] using sum_card_edgeFinset_labelGraph C
  have hSumLe : ∑ i : Fin k, (C.labelGraph i).edgeFinset.card ≤ k * E := by
    calc
      ∑ i : Fin k, (C.labelGraph i).edgeFinset.card
          ≤ ∑ _i : Fin k, E := Finset.sum_le_sum fun i _ => hTuran (C.labelGraph i) (hfree i)
      _ = k * E := by simp
  omega

end Erdos558
