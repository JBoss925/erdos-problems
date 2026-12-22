module

public import Erdos558.Basic

/-!
# Erdős Problem #558 — Certified Frontier Lower Bounds

This module provides kernel-checked Lean 4 certificates (using pure `decide`, never
`native_decide`) for new computational frontier lower bounds on multicolor bipartite
Ramsey numbers `R_k(K_{s,t})`.

## Main declarations

- **Symmetric Generalized Hadamard (GH) Coloring Lemma:**
  - `hasAvoidingColoring_of_symmGH` (general finite abelian group `(G, add, sub)`)
  - `hasAvoidingColoring_of_symmGH_fin` (specialized to `Z_k = Fin k` with modular arithmetic)
  - `hasAvoidingColoring_of_symmGH_klein4` (specialized to `Z_2 × Z_2` on `Fin 4` via XOR)
- **New frontier record `R_3(K_{2,5}) ≥ 37`** (narrowing `R_3(K_{2,5}) ∈ [37, 40]` via a
  `12 × 12` symmetric `GH(Z_3, 4)` matrix on `K_36`):
  - `hasAvoidingColoring_3_2_5_36 : HasAvoidingColoring 3 2 5 36`
  - `ramsey_3_K25_ge_37 : IsBipartiteRamsey 3 2 5 R → 37 ≤ R`
  - `hasAvoidingColoring_3_2_5_34 : HasAvoidingColoring 3 2 5 34`
  - `ramsey_3_K25_ge_35 : IsBipartiteRamsey 3 2 5 R → 35 ≤ R`
- **New frontier record `R_4(K_{2,4}) ≥ 49`** (narrowing `R_4(K_{2,4}) ∈ [49, 53]` via a
  `12 × 12` symmetric `GH(Z_2 × Z_2, 3)` matrix on `K_48`):
  - `hasAvoidingColoring_4_2_4_48 : HasAvoidingColoring 4 2 4 48`
  - `ramsey_4_K24_ge_49 : IsBipartiteRamsey 4 2 4 R → 49 ≤ R`
- **New frontier record `R_5(K_{2,3}) ≥ 51`** (narrowing `R_5(K_{2,3}) ∈ [51, 56]` via a
  `10 × 10` symmetric `GH(Z_5, 2)` matrix on `K_50`):
  - `hasAvoidingColoring_5_2_3_50 : HasAvoidingColoring 5 2 3 50`
  - `ramsey_5_K23_ge_51 : IsBipartiteRamsey 5 2 3 R → 51 ≤ R`
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-! ### 1. Generic `Fin n` counting bridge & Symmetric GH Coloring Lemma -/

theorem card_filter_fin_eq_countP {n : ℕ} (Q : Fin n → Bool) :
    (Finset.univ.filter fun x : Fin n => Q x = true).card = (List.finRange n).countP Q := by
  have hEq : (Finset.univ.filter fun x : Fin n => Q x = true) =
      ((List.finRange n).filter Q).toFinset := by
    ext x
    simp
  rw [hEq, List.toFinset_card_of_nodup ((List.nodup_finRange n).filter Q),
    List.countP_eq_length_filter]

/-- **Symmetric Generalized Hadamard (GH) Coloring Lemma:**
Given any finite type `G` of cardinality `k` with commutative left-cancellative addition `add`
and difference `sub` satisfying `add a (add b v) = add a' (add b' v) → sub a a' = sub b' b`,
and any symmetric matrix `F : Fin m → Fin m → G` such that every pair of distinct rows `i ≠ j`
attains each difference `d : G` at most `L` times, the symmetric edge-coloring
`((x, y), (x', y')) ↦ add (F x x') (add y y')` of `K_{m * k}` on `Fin m × G` uses `k` colors
and contains no monochromatic `K_{2, L + 1}`. -/
theorem hasAvoidingColoring_of_symmGH {G : Type*} [Fintype G] [DecidableEq G] {m k L : ℕ}
    (hG : Fintype.card G = k)
    (add sub : G → G → G)
    (hadd_comm : ∀ a b, add a b = add b a)
    (hadd_left_cancel : ∀ a b c, add a b = add a c → b = c)
    (hsub_eq : ∀ a a' b b' v, add a (add b v) = add a' (add b' v) → sub a a' = sub b' b)
    (F : Fin m → Fin m → G)
    (hF_symm : ∀ i j, F i j = F j i)
    (hF_diff : ∀ i j : Fin m, i ≠ j → ∀ d : G,
      (List.finRange m).countP (fun u => decide (sub (F i u) (F j u) = d)) ≤ L) :
    HasAvoidingColoring k 2 (L + 1) (m * k) := by
  let col : Fin m × G → Fin m × G → G := fun u v => add (F u.1 v.1) (add u.2 v.2)
  have hsymm : ∀ u v : Fin m × G, u ≠ v → col u v = col v u := by
    intro u v _
    dsimp only [col]
    rw [hF_symm u.1 v.1, hadd_comm u.2 v.2]
  have hV : Fintype.card (Fin m × G) = m * k := by
    rw [Fintype.card_prod, Fintype.card_fin, hG]
  refine hasAvoidingColoring_of_symm_fn hV hG col hsymm ?_
  intro c
  let H := (mkTopEdgeLabeling col hsymm).labelGraph c
  rw [not_completeBipartiteGraph_two_isContained_iff]
  intro u₁ u₂ hu12
  rcases u₁ with ⟨x₁, y₁⟩
  rcases u₂ with ⟨x₂, y₂⟩
  let S := H.neighborFinset (x₁, y₁) ∩ H.neighborFinset (x₂, y₂)
  change S.card < L + 1
  by_cases hx : x₁ = x₂
  · -- Same first coordinate forces `y₁ ≠ y₂`, giving 0 common neighbors
    subst hx
    have hy : y₁ ≠ y₂ := fun h => hu12 (Prod.ext rfl h)
    have hEmpty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨u, v⟩ hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨h1, h2⟩ := hw
      rw [mkTopEdgeLabeling_labelGraph_adj] at h1 h2
      have heq : add (F x₁ u) (add y₁ v) = add (F x₁ u) (add y₂ v) := h1.2.trans h2.2.symm
      have hadd_eq : add y₁ v = add y₂ v := hadd_left_cancel _ _ _ heq
      rw [hadd_comm y₁ v, hadd_comm y₂ v] at hadd_eq
      exact hy (hadd_left_cancel _ _ _ hadd_eq)
    rw [hEmpty, Finset.card_empty]
    exact Nat.succ_pos L
  · -- Distinct first coordinates: `Prod.fst` injects `S` into `{u | sub (F x₁ u) (F x₂ u) = sub y₂ y₁}`
    have hinj : Set.InjOn (Prod.fst : Fin m × G → Fin m) (S : Set _) := by
      rintro ⟨u, v₁⟩ hw₁ ⟨u', v₂⟩ hw₂ hfst
      dsimp only at hfst
      subst hfst
      rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
      have h1 := hw₁.1
      have h2 := hw₂.1
      rw [mkTopEdgeLabeling_labelGraph_adj] at h1 h2
      have heq : add (F x₁ u) (add y₁ v₁) = add (F x₁ u) (add y₁ v₂) := h1.2.trans h2.2.symm
      exact Prod.ext rfl (hadd_left_cancel _ _ _ (hadd_left_cancel _ _ _ heq))
    have hsub_set : S.image Prod.fst ⊆
        Finset.univ.filter (fun u : Fin m => decide (sub (F x₁ u) (F x₂ u) = sub y₂ y₁) = true) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨u', v⟩, hw, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [decide_eq_true_iff]
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨h1, h2⟩ := hw
      rw [mkTopEdgeLabeling_labelGraph_adj] at h1 h2
      exact hsub_eq (F x₁ u') (F x₂ u') y₁ y₂ v (h1.2.trans h2.2.symm)
    have hle : S.card ≤ L := by
      calc
        S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter
              (fun u : Fin m => decide (sub (F x₁ u) (F x₂ u) = sub y₂ y₁) = true)).card :=
            Finset.card_le_card hsub_set
        _ = (List.finRange m).countP
              (fun u => decide (sub (F x₁ u) (F x₂ u) = sub y₂ y₁)) :=
            card_filter_fin_eq_countP _
        _ ≤ L := hF_diff x₁ x₂ hx (sub y₂ y₁)
    exact Nat.lt_succ_of_le hle

/-- Modular addition on `Fin k`. -/
def modAdd {k : ℕ} (hk : 0 < k) (a b : Fin k) : Fin k :=
  ⟨(a.val + b.val) % k, Nat.mod_lt _ hk⟩

/-- Modular subtraction on `Fin k`. -/
def modSub {k : ℕ} (hk : 0 < k) (a b : Fin k) : Fin k :=
  ⟨(a.val + k - b.val) % k, Nat.mod_lt _ hk⟩

/-- Specialization of `hasAvoidingColoring_of_symmGH` to the cyclic group `Z_k` (`Fin k`). -/
theorem hasAvoidingColoring_of_symmGH_fin {m k L : ℕ} (hk : 0 < k)
    (F : Fin m → Fin m → Fin k)
    (hF_symm : ∀ i j, F i j = F j i)
    (hF_diff : ∀ i j : Fin m, i ≠ j → ∀ d : Fin k,
      (List.finRange m).countP (fun u => decide (modSub hk (F i u) (F j u) = d)) ≤ L) :
    HasAvoidingColoring k 2 (L + 1) (m * k) := by
  refine hasAvoidingColoring_of_symmGH (Fintype.card_fin k) (modAdd hk) (modSub hk)
    ?_ ?_ ?_ F hF_symm hF_diff
  · intro a b
    ext
    simp only [modAdd]
    rw [Nat.add_comm]
  · intro a b c h
    have hval := congrArg Fin.val h
    simp only [modAdd] at hval
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    ext
    have hcancel : ∀ x : ℕ, x < k → ((a.val + x) % k + (k - a.val)) % k = x := by
      intro x hx
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : a.val + x + (k - a.val) = x + k := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    calc
      b.val = ((a.val + b.val) % k + (k - a.val)) % k := (hcancel b.val hb).symm
      _ = ((a.val + c.val) % k + (k - a.val)) % k := by rw [hval]
      _ = c.val := hcancel c.val hc
  · intro a a' b b' v h
    have hval := congrArg Fin.val h
    simp only [modAdd] at hval
    ext
    simp only [modSub]
    have ha := a.isLt
    have ha' := a'.isLt
    have hb := b.isLt
    have hb' := b'.isLt
    have hv := v.isLt
    have hmod : (a.val + b.val + v.val) % k = (a'.val + b'.val + v.val) % k := by
      have h1 : (a.val + (b.val + v.val) % k) % k = (a.val + (b.val + v.val)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : (a'.val + (b'.val + v.val) % k) % k = (a'.val + (b'.val + v.val)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h2] at hval
      simpa [Nat.add_assoc] using hval
    have hsub1 : (a.val + b.val) % k = (a'.val + b'.val) % k := by
      have hdrop : ∀ x : ℕ, ((x + v.val) % k + (k - v.val)) % k = x % k := by
        intro x
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x + v.val + (k - v.val) = x + k := by omega
        rw [this, Nat.add_mod_right]
      calc
        (a.val + b.val) % k = ((a.val + b.val + v.val) % k + (k - v.val)) % k :=
            (hdrop (a.val + b.val)).symm
        _ = ((a'.val + b'.val + v.val) % k + (k - v.val)) % k := by rw [hmod]
        _ = (a'.val + b'.val) % k := hdrop (a'.val + b'.val)
    have hL : ((a.val + b.val) % k + (k - a'.val) + (k - b.val)) % k = (a.val + k - a'.val) % k := by
      have hstep : ((a.val + b.val) % k + (k - a'.val) + (k - b.val)) % k =
          (a.val + b.val + (k - a'.val) + (k - b.val)) % k := by
        rw [Nat.add_assoc ((a.val + b.val) % k), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          ← Nat.add_assoc]
      rw [hstep]
      have : a.val + b.val + (k - a'.val) + (k - b.val) = (a.val + k - a'.val) + k := by omega
      rw [this, Nat.add_mod_right]
    have hR : ((a'.val + b'.val) % k + (k - a'.val) + (k - b.val)) % k = (b'.val + k - b.val) % k := by
      have hstep : ((a'.val + b'.val) % k + (k - a'.val) + (k - b.val)) % k =
          (a'.val + b'.val + (k - a'.val) + (k - b.val)) % k := by
        rw [Nat.add_assoc ((a'.val + b'.val) % k), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          ← Nat.add_assoc]
      rw [hstep]
      have : a'.val + b'.val + (k - a'.val) + (k - b.val) = (b'.val + k - b.val) + k := by omega
      rw [this, Nat.add_mod_right]
    calc
      (a.val + k - a'.val) % k
          = ((a.val + b.val) % k + (k - a'.val) + (k - b.val)) % k := hL.symm
      _ = ((a'.val + b'.val) % k + (k - a'.val) + (k - b.val)) % k := by rw [hsub1]
      _ = (b'.val + k - b.val) % k := hR

/-! ### 2. Certified `12 × 12` Symmetric `GH(Z_3, 4)` witness proving `R_3(K_{2,5}) ≥ 37` -/

/-- Explicit `12 × 12` symmetric generalized Hadamard matrix `GH(Z_3, 4)` over `Fin 3`
(`data/GH_3_4_order12.txt`). Every pair of distinct rows hits each difference `d ∈ Z_3`
exactly `4` times. -/
def gh34Row : Fin 12 → List (Fin 3)
  | ⟨0, _⟩  => [0, 1, 0, 2, 1, 0, 1, 1, 2, 0, 1, 2]
  | ⟨1, _⟩  => [1, 2, 2, 1, 2, 0, 1, 0, 2, 1, 0, 2]
  | ⟨2, _⟩  => [0, 2, 1, 2, 1, 1, 1, 0, 1, 2, 0, 0]
  | ⟨3, _⟩  => [2, 1, 2, 2, 2, 1, 1, 2, 2, 2, 2, 1]
  | ⟨4, _⟩  => [1, 2, 1, 2, 0, 2, 0, 1, 2, 2, 2, 2]
  | ⟨5, _⟩  => [0, 0, 1, 1, 2, 2, 1, 2, 0, 2, 1, 2]
  | ⟨6, _⟩  => [1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1]
  | ⟨7, _⟩  => [1, 0, 0, 2, 1, 2, 1, 0, 0, 1, 2, 1]
  | ⟨8, _⟩  => [2, 2, 1, 2, 2, 0, 0, 0, 0, 0, 1, 1]
  | ⟨9, _⟩  => [0, 1, 2, 2, 2, 2, 0, 1, 0, 1, 0, 0]
  | ⟨10, _⟩ => [1, 0, 0, 2, 2, 1, 0, 2, 1, 0, 0, 2]
  | ⟨11, _⟩ => [2, 2, 0, 1, 2, 2, 1, 1, 1, 0, 2, 0]

/-- Entry `(i, j)` of the `12 × 12` symmetric `GH(Z_3, 4)` matrix. -/
def gh34Mat (i j : Fin 12) : Fin 3 :=
  (gh34Row i).getD j.val 0

theorem gh34Mat_symm : ∀ i j : Fin 12, gh34Mat i j = gh34Mat j i := by
  decide

theorem gh34Mat_diff_le :
    ∀ i j : Fin 12, i ≠ j → ∀ d : Fin 3,
      (List.finRange 12).countP
        (fun u => decide (modSub (by decide : 0 < 3) (gh34Mat i u) (gh34Mat j u) = d)) ≤ 4 := by
  decide

/-- **Certified frontier witness `HasAvoidingColoring 3 2 5 36`:**
the `12 × 12` symmetric `GH(Z_3, 4)` coloring of `K_36` on `Fin 12 × Fin 3` contains no
monochromatic `K_{2,5}` (every color class has `210` edges and maximum codegree `4`). -/
theorem hasAvoidingColoring_3_2_5_36 : HasAvoidingColoring 3 2 5 36 :=
  hasAvoidingColoring_of_symmGH_fin (by decide : 0 < 3) gh34Mat gh34Mat_symm gh34Mat_diff_le

/-- **New frontier lower bound:** `R_3(K_{2,5}) ≥ 37` (narrowing `R_3(K_{2,5})` to `[37, 40]`). -/
theorem ramsey_3_K25_ge_37 {R : ℕ} (hR : IsBipartiteRamsey 3 2 5 R) : 37 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_3_2_5_36

/-- Corollary: `HasAvoidingColoring 3 2 5 34` (subsumed by `hasAvoidingColoring_3_2_5_36`). -/
theorem hasAvoidingColoring_3_2_5_34 : HasAvoidingColoring 3 2 5 34 :=
  hasAvoidingColoring_anti_m (by decide : 34 ≤ 36) hasAvoidingColoring_3_2_5_36

/-- Corollary: `R_3(K_{2,5}) ≥ 35` (subsumed by `ramsey_3_K25_ge_37`). -/
theorem ramsey_3_K25_ge_35 {R : ℕ} (hR : IsBipartiteRamsey 3 2 5 R) : 35 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_3_2_5_34

/-! ### 3. Certified `12 × 12` Symmetric `GH(Z_2 × Z_2, 3)` witness proving `R_4(K_{2,4}) ≥ 49` -/

/-- Klein four-group (`Z_2 × Z_2`) operation on `Fin 4` via bitwise XOR. -/
def xor4 (a b : Fin 4) : Fin 4 :=
  ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem xor4_comm : ∀ a b : Fin 4, xor4 a b = xor4 b a := by decide
theorem xor4_assoc : ∀ a b c : Fin 4, xor4 (xor4 a b) c = xor4 a (xor4 b c) := by decide
theorem xor4_self : ∀ a : Fin 4, xor4 a a = 0 := by decide
theorem xor4_zero_left : ∀ a : Fin 4, xor4 0 a = a := by decide
theorem xor4_zero_right : ∀ a : Fin 4, xor4 a 0 = a := by decide

/-- Specialization of `hasAvoidingColoring_of_symmGH` to the Klein four-group `Z_2 × Z_2` on `Fin 4`. -/
theorem hasAvoidingColoring_of_symmGH_klein4 {m L : ℕ}
    (F : Fin m → Fin m → Fin 4)
    (hF_symm : ∀ i j, F i j = F j i)
    (hF_diff : ∀ i j : Fin m, i ≠ j → ∀ d : Fin 4,
      (List.finRange m).countP (fun u => decide (xor4 (F i u) (F j u) = d)) ≤ L) :
    HasAvoidingColoring 4 2 (L + 1) (m * 4) := by
  refine hasAvoidingColoring_of_symmGH (Fintype.card_fin 4) xor4 xor4
    xor4_comm ?_ ?_ F hF_symm hF_diff
  · intro a b c h
    calc
      b = xor4 0 b := (xor4_zero_left b).symm
      _ = xor4 (xor4 a a) b := by rw [xor4_self]
      _ = xor4 a (xor4 a b) := xor4_assoc a a b
      _ = xor4 a (xor4 a c) := by rw [h]
      _ = xor4 (xor4 a a) c := (xor4_assoc a a c).symm
      _ = xor4 0 c := by rw [xor4_self]
      _ = c := xor4_zero_left c
  · intro a a' b b' v h
    have hv : xor4 a b = xor4 a' b' := by
      have h1 := congrArg (fun z => xor4 z v) h
      simp only [xor4_assoc, xor4_self, xor4_zero_right] at h1
      exact h1
    have h4 : ∀ x x' y y' : Fin 4, xor4 x y = xor4 x' y' → xor4 x x' = xor4 y' y := by decide
    exact h4 a a' b b' hv

/-- Explicit `12 × 12` symmetric generalized Hadamard matrix `GH(Z_2 × Z_2, 3)` over `Fin 4`
(`data/FOUND_R4_K24_K48_GH_Z2xZ2_matrix.txt`). Every pair of distinct rows hits each XOR
difference `d ∈ Z_2 × Z_2` exactly `3` times. -/
def gh43Row : Fin 12 → List (Fin 4)
  | ⟨0, _⟩  => [3, 0, 0, 3, 0, 0, 0, 3, 2, 0, 1, 3]
  | ⟨1, _⟩  => [0, 1, 3, 0, 2, 2, 0, 1, 3, 0, 1, 2]
  | ⟨2, _⟩  => [0, 3, 0, 2, 3, 2, 1, 2, 0, 2, 1, 3]
  | ⟨3, _⟩  => [3, 0, 2, 0, 0, 2, 3, 2, 1, 2, 0, 2]
  | ⟨4, _⟩  => [0, 2, 3, 0, 0, 0, 1, 3, 0, 1, 0, 1]
  | ⟨5, _⟩  => [0, 2, 2, 2, 0, 1, 2, 0, 2, 3, 1, 2]
  | ⟨6, _⟩  => [0, 0, 1, 3, 1, 2, 2, 0, 0, 0, 0, 0]
  | ⟨7, _⟩  => [3, 1, 2, 2, 3, 0, 0, 1, 0, 3, 0, 0]
  | ⟨8, _⟩  => [2, 3, 0, 1, 0, 2, 0, 0, 3, 3, 0, 1]
  | ⟨9, _⟩  => [0, 0, 2, 2, 1, 3, 0, 3, 3, 2, 2, 1]
  | ⟨10, _⟩ => [1, 1, 1, 0, 0, 1, 0, 0, 0, 2, 2, 3]
  | ⟨11, _⟩ => [3, 2, 3, 2, 1, 2, 0, 0, 1, 1, 3, 3]

/-- Entry `(i, j)` of the `12 × 12` symmetric `GH(Z_2 × Z_2, 3)` matrix. -/
def gh43Mat (i j : Fin 12) : Fin 4 :=
  (gh43Row i).getD j.val 0

theorem gh43Mat_symm : ∀ i j : Fin 12, gh43Mat i j = gh43Mat j i := by
  decide

theorem gh43Mat_diff_le :
    ∀ i j : Fin 12, i ≠ j → ∀ d : Fin 4,
      (List.finRange 12).countP
        (fun u => decide (xor4 (gh43Mat i u) (gh43Mat j u) = d)) ≤ 3 := by
  decide

/-- **Certified frontier witness `HasAvoidingColoring 4 2 4 48`:**
the `12 × 12` symmetric `GH(Z_2 × Z_2, 3)` coloring of `K_48` on `Fin 12 × Fin 4` contains no
monochromatic `K_{2,4}` (every color class has `282` edges and maximum codegree `3`). -/
theorem hasAvoidingColoring_4_2_4_48 : HasAvoidingColoring 4 2 4 48 :=
  hasAvoidingColoring_of_symmGH_klein4 gh43Mat gh43Mat_symm gh43Mat_diff_le

/-- **New frontier lower bound:** `R_4(K_{2,4}) ≥ 49` (narrowing `R_4(K_{2,4})` to `[49, 53]`). -/
theorem ramsey_4_K24_ge_49 {R : ℕ} (hR : IsBipartiteRamsey 4 2 4 R) : 49 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_4_2_4_48

/-! ### 4. Certified `10 × 10` Symmetric `GH(Z_5, 2)` witness proving `R_5(K_{2,3}) ≥ 51` -/

/-- Explicit `10 × 10` symmetric generalized Hadamard matrix `GH(Z_5, 2)` over `Fin 5`
(`data/FOUND_R5_K23_K50_GH_Z5_matrix.txt`). Every pair of distinct rows hits each difference
`d ∈ Z_5` exactly `2` times. -/
def gh52Row : Fin 10 → List (Fin 5)
  | ⟨0, _⟩ => [4, 1, 1, 1, 1, 3, 0, 2, 4, 3]
  | ⟨1, _⟩ => [1, 2, 1, 1, 4, 1, 2, 1, 3, 4]
  | ⟨2, _⟩ => [1, 1, 4, 2, 3, 1, 4, 2, 0, 2]
  | ⟨3, _⟩ => [1, 1, 2, 4, 0, 0, 0, 3, 3, 1]
  | ⟨4, _⟩ => [1, 4, 3, 0, 2, 2, 0, 2, 2, 4]
  | ⟨5, _⟩ => [3, 1, 1, 0, 2, 1, 3, 3, 1, 0]
  | ⟨6, _⟩ => [0, 2, 4, 0, 0, 3, 2, 2, 1, 1]
  | ⟨7, _⟩ => [2, 1, 2, 3, 2, 3, 2, 1, 2, 2]
  | ⟨8, _⟩ => [4, 3, 0, 3, 2, 1, 1, 2, 3, 1]
  | ⟨9, _⟩ => [3, 4, 2, 1, 4, 0, 1, 2, 1, 2]

/-- Entry `(i, j)` of the `10 × 10` symmetric `GH(Z_5, 2)` matrix. -/
def gh52Mat (i j : Fin 10) : Fin 5 :=
  (gh52Row i).getD j.val 0

theorem gh52Mat_symm : ∀ i j : Fin 10, gh52Mat i j = gh52Mat j i := by
  decide

theorem gh52Mat_diff_le :
    ∀ i j : Fin 10, i ≠ j → ∀ d : Fin 5,
      (List.finRange 10).countP
        (fun u => decide (modSub (by decide : 0 < 5) (gh52Mat i u) (gh52Mat j u) = d)) ≤ 2 := by
  decide

/-- **Certified frontier witness `HasAvoidingColoring 5 2 3 50`:**
the `10 × 10` symmetric `GH(Z_5, 2)` coloring of `K_50` on `Fin 10 × Fin 5` contains no
monochromatic `K_{2,3}` (every color class has `245` edges and maximum codegree `2`). -/
theorem hasAvoidingColoring_5_2_3_50 : HasAvoidingColoring 5 2 3 50 :=
  hasAvoidingColoring_of_symmGH_fin (by decide : 0 < 5) gh52Mat gh52Mat_symm gh52Mat_diff_le

/-- **New frontier lower bound:** `R_5(K_{2,3}) ≥ 51` (narrowing `R_5(K_{2,3})` to `[51, 56]`). -/
theorem ramsey_5_K23_ge_51 {R : ℕ} (hR : IsBipartiteRamsey 5 2 3 R) : 51 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_5_2_3_50

end Erdos558
