module

public import Erdos558.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Erdős Problem #558 — Exact Small Values & Explicit Lower-Bound Certificates

This module proves exact multicolor bipartite Ramsey numbers for small parameters and
provides kernel-verified (`decide`, zero `native_decide`) explicit lower-bound witnesses:

## Exact Values
- `Erdos558.isBipartiteRamsey_2_2_2`: `R_2(K_{2,2}) = R_2(C_4) = 6` (via `C_5` and `ex(6, C_4) ≤ 7`)
- `Erdos558.isBipartiteRamsey_2_2_3`: `R_2(K_{2,3}) = 10` (via `K_3 □ K_3` and `ex(10, K_{2,3}) ≤ 22`)
- `Erdos558.isBipartiteRamsey_3_2_2`: `R_3(K_{2,2}) = R_3(C_4) = 11` (via `Option (Fin 3 × Fin 3)` and `ex(11, C_4) ≤ 18`)

## Explicit Frontier / Wave 6b Lower-Bound Certificates
- `Erdos558.hasAvoidingColoring_3_2_3_19`: `R_3(K_{2,3}) ≥ 20` (`ℤ_19` cubic-residue 3-coloring)
- `Erdos558.hasAvoidingColoring_3_2_5_31`: `R_3(K_{2,5}) ≥ 32` (`ℤ_31` cubic-residue 3-coloring)
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-! ### Part 1: Circulant coloring helper & explicit lower-bound certificates -/

def modDiff {m : ℕ} (hm : 0 < m) (u v : Fin m) : Fin m :=
  ⟨(u.val + m - v.val) % m, Nat.mod_lt _ hm⟩

def modNeg {m : ℕ} (hm : 0 < m) (d : Fin m) : Fin m :=
  ⟨(m - d.val) % m, Nat.mod_lt _ hm⟩

private theorem modDiff_eq_zero_iff {m : ℕ} (hm : 0 < m) (u v : Fin m) :
    (modDiff hm u v).val = 0 ↔ u = v := by
  dsimp only [modDiff]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · intro h
    by_cases hvu : v.val ≤ u.val
    · have h1 : (u.val + m - v.val) % m = u.val - v.val := by
        have : u.val + m - v.val = (u.val - v.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at h
      exact Fin.ext (by omega)
    · have h1 : (u.val + m - v.val) % m = u.val + m - v.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
  · rintro rfl
    have : u.val + m - u.val = m := by omega
    rw [this, Nat.mod_self]

private theorem modDiff_swap {m : ℕ} (hm : 0 < m) (u v : Fin m) :
    modDiff hm v u = modNeg hm (modDiff hm u v) := by
  apply Fin.ext
  dsimp only [modDiff, modNeg]
  have hu := u.isLt
  have hv := v.isLt
  by_cases h : u.val = v.val
  · have h1 : (u.val + m - v.val) % m = 0 := by
      have : u.val + m - v.val = m := by omega
      rw [this, Nat.mod_self]
    have h2 : (v.val + m - u.val) % m = 0 := by
      have : v.val + m - u.val = m := by omega
      rw [this, Nat.mod_self]
    rw [h1, h2]
    simp
  · by_cases hvu : v.val < u.val
    · have h1 : (u.val + m - v.val) % m = u.val - v.val := by
        have : u.val + m - v.val = (u.val - v.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (v.val + m - u.val) % m = v.val + m - u.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      have h3 : m - (u.val - v.val) = v.val + m - u.val := by omega
      rw [h3, Nat.mod_eq_of_lt (by omega)]
    · have h1 : (u.val + m - v.val) % m = u.val + m - v.val :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (v.val + m - u.val) % m = v.val - u.val := by
        have : v.val + m - u.val = (v.val - u.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
      have h3 : m - (u.val + m - v.val) = v.val - u.val := by omega
      rw [h3, Nat.mod_eq_of_lt (by omega)]

private theorem modDiff_shift {m : ℕ} (hm : 0 < m) (w u v : Fin m) :
    modDiff hm (modDiff hm w u) (modDiff hm v u) = modDiff hm w v := by
  apply Fin.ext
  dsimp only [modDiff]
  have hw := w.isLt
  have hu := u.isLt
  have hv := v.isLt
  have step1 : ∀ a b : ℕ, a < m → b < m → (a + m - b) % m =
      if b ≤ a then a - b else a + m - b := by
    intro a b ha hb
    split_ifs with hba
    · have : a + m - b = (a - b) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [step1 w.val u.val hw hu, step1 v.val u.val hv hu, step1 w.val v.val hw hv]
  split_ifs with hwu hvu hwv
  · rw [step1 (w.val - u.val) (v.val - u.val) (by omega) (by omega)]
    split_ifs <;> omega
  · rw [step1 (w.val - u.val) (v.val - u.val) (by omega) (by omega)]
    split_ifs <;> omega
  · rw [step1 (w.val - u.val) (v.val + m - u.val) (by omega) (by omega)]
    split_ifs <;> omega
  · rw [step1 (w.val - u.val) (v.val + m - u.val) (by omega) (by omega)]
    split_ifs <;> omega
  · rw [step1 (w.val + m - u.val) (v.val - u.val) (by omega) (by omega)]
    split_ifs <;> omega
  · rw [step1 (w.val + m - u.val) (v.val - u.val) (by omega) (by omega)]
    split_ifs <;> omega
  · rw [step1 (w.val + m - u.val) (v.val + m - u.val) (by omega) (by omega)]
    split_ifs <;> omega
  · rw [step1 (w.val + m - u.val) (v.val + m - u.val) (by omega) (by omega)]
    split_ifs <;> omega

private theorem modDiff_inj_left {m : ℕ} (hm : 0 < m) (u : Fin m) :
    Function.Injective (fun w : Fin m => modDiff hm w u) := by
  intro w₁ w₂ h
  dsimp only at h
  have h0 : modDiff hm w₁ w₂ = modDiff hm (modDiff hm w₁ u) (modDiff hm w₂ u) :=
    (modDiff_shift hm w₁ u w₂).symm
  rw [h] at h0
  have hzero : (modDiff hm w₁ w₂).val = 0 := by
    rw [h0]
    exact (modDiff_eq_zero_iff hm _ _).mpr rfl
  exact (modDiff_eq_zero_iff hm w₁ w₂).mp hzero

/-- Generic translation-invariant (`Fin m` circulant) `K_{2,t}`-freeness theorem:
it suffices to check symmetry on `Fin m` and common-neighbor bounds against vertex `0`. -/
theorem hasAvoidingColoring_of_circulant {m k t : ℕ} (hm : 0 < m) (f : Fin m → Fin k)
    (hsym : ∀ d : Fin m, d.val ≠ 0 → f d = f (modNeg hm d))
    (hcn : ∀ i : Fin k, ∀ v : Fin m, v.val ≠ 0 →
      (Finset.univ.filter fun w : Fin m =>
        w.val ≠ 0 ∧ w ≠ v ∧ f w = i ∧ f (modDiff hm w v) = i).card < t) :
    HasAvoidingColoring k 2 t m := by
  let c : Fin m → Fin m → Fin k := fun u v => f (modDiff hm u v)
  have hc : ∀ u v : Fin m, u ≠ v → c u v = c v u := by
    intro u v huv
    dsimp only [c]
    rw [modDiff_swap hm u v]
    exact hsym (modDiff hm u v) (fun h0 => huv ((modDiff_eq_zero_iff hm u v).mp h0))
  refine ⟨mkTopEdgeLabeling c hc, fun i => ?_⟩
  rw [not_completeBipartiteGraph_two_isContained_iff]
  intro u v huv
  let v' : Fin m := modDiff hm v u
  have hv'_ne : v'.val ≠ 0 := fun h0 => huv ((modDiff_eq_zero_iff hm v u).mp h0).symm
  let S := ((mkTopEdgeLabeling c hc).labelGraph i).neighborFinset u ∩
    ((mkTopEdgeLabeling c hc).labelGraph i).neighborFinset v
  let T := Finset.univ.filter fun w : Fin m =>
    w.val ≠ 0 ∧ w ≠ v' ∧ f w = i ∧ f (modDiff hm w v') = i
  have hMaps : Set.MapsTo (fun w : Fin m => modDiff hm w u) (S : Set (Fin m)) (T : Set (Fin m)) := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_neighborFinset, mkTopEdgeLabeling_labelGraph_adj,
      mkTopEdgeLabeling_labelGraph_adj] at hw
    obtain ⟨⟨huw, hcuw⟩, ⟨hvw, hcvw⟩⟩ := hw
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · intro h0
      exact huw ((modDiff_eq_zero_iff hm w u).mp h0).symm
    · intro hEq
      exact hvw (modDiff_inj_left hm u hEq).symm
    · have hswap := hc u w huw
      rw [← hcuw, hswap]
    · rw [modDiff_shift hm w u v]
      have hswap := hc v w hvw
      rw [← hcvw, hswap]
  have hLe : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn (fun w => modDiff hm w u) hMaps
      (fun _ _ _ _ h => modDiff_inj_left hm u h)
  exact lt_of_le_of_lt hLe (hcn i v' hv'_ne)

/-- Lower bound `R_2(K_{2,2}) ≥ 6` via the self-complementary 5-cycle `C_5`. -/
theorem hasAvoidingColoring_2_2_2_5 : HasAvoidingColoring 2 2 2 5 := by
  let f : Fin 5 → Fin 2 := fun d => if d.val = 1 ∨ d.val = 4 then 0 else 1
  exact hasAvoidingColoring_of_circulant (by omega : 0 < 5) f (by decide) (by decide)

/-- Lower bound `R_2(K_{2,3}) ≥ 10` via the self-complementary rook's graph `K_3 □ K_3`. -/
theorem hasAvoidingColoring_2_2_3_9 : HasAvoidingColoring 2 2 3 9 := by
  let c : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → Fin 2 :=
    fun u v => if u.1 = v.1 ∨ u.2 = v.2 then 0 else 1
  have hc : ∀ u v : Fin 3 × Fin 3, u ≠ v → c u v = c v u := by
    intro u v _
    dsimp only [c]
    by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2 <;> simp [h1, h2, eq_comm]
  have hcardV : Fintype.card (Fin 3 × Fin 3) = 9 := by decide
  have hcardK : Fintype.card (Fin 2) = 2 := by decide
  refine hasAvoidingColoring_of_symm_fn hcardV hcardK c hc fun i => ?_
  rw [not_completeBipartiteGraph_two_isContained_iff]
  intro u v huv
  rw [neighborFinset_inter_eq_filter]
  have hFilt : (Finset.univ.filter fun w : Fin 3 × Fin 3 =>
      ((mkTopEdgeLabeling c hc).labelGraph i).Adj u w ∧
      ((mkTopEdgeLabeling c hc).labelGraph i).Adj v w) =
      Finset.univ.filter fun w : Fin 3 × Fin 3 =>
        (u ≠ w ∧ c u w = i) ∧ (v ≠ w ∧ c v w = i) := by
    ext w
    simp
  rw [hFilt]
  have hDec : ∀ i : Fin 2, ∀ u v : Fin 3 × Fin 3, u ≠ v →
      (Finset.univ.filter fun w : Fin 3 × Fin 3 =>
        (u ≠ w ∧ c u w = i) ∧ (v ≠ w ∧ c v w = i)).card < 3 := by decide
  exact hDec i u v huv

/-- Lower bound `R_3(K_{2,2}) ≥ 11` via the Lazebnik–Woldar coloring on `Option (Fin 3 × Fin 3)`. -/
theorem hasAvoidingColoring_3_2_2_10 : HasAvoidingColoring 3 2 2 10 := by
  let c : Option (Fin 3 × Fin 3) → Option (Fin 3 × Fin 3) → Fin 3
    | some (a, b), some (x, y) => ⟨(a.val * x.val + b.val + y.val) % 3, Nat.mod_lt _ (by omega)⟩
    | none, some (a, _) => a
    | some (a, _), none => a
    | none, none => 0
  have hc : ∀ u v : Option (Fin 3 × Fin 3), u ≠ v → c u v = c v u := by
    intro u v _
    cases u with
    | none => cases v <;> rfl
    | some p =>
      cases v with
      | none => rfl
      | some q =>
        apply Fin.ext
        dsimp only [c]
        have h1 : p.1.val * q.1.val = q.1.val * p.1.val := Nat.mul_comm _ _
        omega
  have hcardV : Fintype.card (Option (Fin 3 × Fin 3)) = 10 := by decide
  have hcardK : Fintype.card (Fin 3) = 3 := by decide
  refine hasAvoidingColoring_of_symm_fn hcardV hcardK c hc fun i => ?_
  rw [not_completeBipartiteGraph_two_isContained_iff]
  intro u v huv
  rw [neighborFinset_inter_eq_filter]
  have hFilt : (Finset.univ.filter fun w : Option (Fin 3 × Fin 3) =>
      ((mkTopEdgeLabeling c hc).labelGraph i).Adj u w ∧
      ((mkTopEdgeLabeling c hc).labelGraph i).Adj v w) =
      Finset.univ.filter fun w : Option (Fin 3 × Fin 3) =>
        (u ≠ w ∧ c u w = i) ∧ (v ≠ w ∧ c v w = i) := by
    ext w
    simp
  rw [hFilt]
  have hDec : ∀ i : Fin 3, ∀ u v : Option (Fin 3 × Fin 3), u ≠ v →
      (Finset.univ.filter fun w : Option (Fin 3 × Fin 3) =>
        (u ≠ w ∧ c u w = i) ∧ (v ≠ w ∧ c v w = i)).card < 2 := by decide
  exact hDec i u v huv

/-- Cubic-residue 3-coloring function on `ℤ_19` (`S_0 = {1,7,8,11,12,18}`,
`S_1 = {2,3,5,14,16,17}`, `S_2 = {4,6,9,10,13,15}`). -/
def cubicColor19 (d : Fin 19) : Fin 3 :=
  match d.val with
  | 1 | 7 | 8 | 11 | 12 | 18 => 0
  | 2 | 3 | 5 | 14 | 16 | 17 => 1
  | _ => 2

/-- **Wave 6b Lower Bound:** `R_3(K_{2,3}) ≥ 20`, kernel-verified via the `ℤ_19` cubic-residue
3-coloring of `K_19`. -/
theorem hasAvoidingColoring_3_2_3_19 : HasAvoidingColoring 3 2 3 19 :=
  hasAvoidingColoring_of_circulant (by omega : 0 < 19) cubicColor19 (by decide) (by decide)

/-- Cubic-residue 3-coloring function on `ℤ_31` (primitive root `g = 3`). -/
def cubicColor31 (d : Fin 31) : Fin 3 :=
  match d.val with
  | 1 | 2 | 4 | 8 | 15 | 16 | 23 | 27 | 29 | 30 => 0
  | 3 | 6 | 7 | 12 | 14 | 17 | 19 | 24 | 25 | 28 => 1
  | _ => 2

/-- **Cubic-Residue Lower Bound:** `R_3(K_{2,5}) ≥ 32`, kernel-verified via the `ℤ_31`
cubic-residue 3-coloring of `K_31`. -/
theorem hasAvoidingColoring_3_2_5_31 : HasAvoidingColoring 3 2 5 31 :=
  hasAvoidingColoring_of_circulant (by omega : 0 < 31) cubicColor31 (by decide) (by decide)

/-! ### Part 2: Directed-edge neighborhood partition toolkit for exact Turán bounds -/

private def nbrsIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => G.Adj v w

private def restIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : Finset V :=
  (S.erase v) \ nbrsIn G S v

private def degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ :=
  (nbrsIn G S v).card

private def dirEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ∑ v ∈ S, degIn G S v

private def crossEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ a ∈ A, degIn G B a

private theorem degIn_le_card_sub_one {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    degIn G S v ≤ S.card - 1 := by
  have hsub : nbrsIn G S v ⊆ S.erase v := by
    intro w hw
    rw [nbrsIn, Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
  have h := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hv] at h

private theorem dirEdges_le_card_mul_pred {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    dirEdges G S ≤ S.card * (S.card - 1) := by
  calc
    dirEdges G S ≤ ∑ _v ∈ S, (S.card - 1) := Finset.sum_le_sum fun v hv => degIn_le_card_sub_one G hv
    _ = S.card * (S.card - 1) := by simp

private theorem crossEdges_comm {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  unfold crossEdges degIn nbrsIn
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases h : G.Adj a b
  · simp [h, h.symm]
  · have h' : ¬ G.Adj b a := fun hba => h hba.symm
    simp [h, h']

private theorem dirEdges_even {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Even (dirEdges G S) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [dirEdges]
  | insert a T ha ih =>
    have hSplit : dirEdges G (insert a T) =
        dirEdges G T + 2 * degIn G T a := by
      unfold dirEdges
      rw [Finset.sum_insert ha]
      have ha_deg : degIn G (insert a T) a = degIn G T a := by
        unfold degIn nbrsIn
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hw, hadj⟩
          · exact absurd hadj G.irrefl
          · exact ⟨hw, hadj⟩
        · rintro ⟨hw, hadj⟩
          exact ⟨Or.inr hw, hadj⟩
      have hT_sum : ∑ v ∈ T, degIn G (insert a T) v =
          ∑ v ∈ T, degIn G T v + degIn G T a := by
        have hstep : ∀ v ∈ T, degIn G (insert a T) v =
            degIn G T v + if G.Adj a v then 1 else 0 := by
          intro v _
          unfold degIn nbrsIn
          rw [Finset.filter_insert]
          have hnot : a ∉ T.filter (fun w => G.Adj v w) := fun h => ha (Finset.mem_filter.mp h).1
          by_cases hav : G.Adj a v
          · have hva : G.Adj v a := hav.symm
            simp [hva, hav, Finset.card_insert_of_notMem hnot]
          · have hva : ¬ G.Adj v a := fun h => hav h.symm
            simp [hva, hav]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        congr 1
        unfold degIn nbrsIn
        rw [Finset.card_filter]
      rw [ha_deg, hT_sum]
      omega
    rw [hSplit]
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + degIn G T a, by omega⟩

private theorem dirEdges_univ_eq_twice_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    dirEdges G Finset.univ = 2 * G.edgeFinset.card := by
  have hEq : dirEdges G Finset.univ = ∑ v : V, G.degree v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold degIn nbrsIn
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  rw [hEq, SimpleGraph.sum_degrees_eq_twice_card_edges]

private theorem exists_max_degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} (hne : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, degIn G S u ≤ degIn G S v := by
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image (degIn G S) hne
  exact ⟨v, hv, hmax⟩

/-- Exact directed-edge partition of `S` around `v ∈ S` into `{v}`, `nbrsIn G S v`,
and `restIn G S v`. -/
private theorem dirEdges_partition {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    dirEdges G S = 2 * (nbrsIn G S v).card + dirEdges G (nbrsIn G S v) +
      2 * crossEdges G (restIn G S v) (nbrsIn G S v) + dirEdges G (restIn G S v) := by
  have hvN : v ∉ nbrsIn G S v := fun h => G.irrefl (Finset.mem_filter.mp h).2
  have hvR : v ∉ restIn G S v := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hDisjNR : Disjoint (nbrsIn G S v) (restIn G S v) := Finset.disjoint_sdiff
  have hNsub : nbrsIn G S v ⊆ S.erase v := fun w hw =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm, (Finset.mem_filter.mp hw).1⟩
  have hUnion : nbrsIn G S v ∪ restIn G S v = S.erase v := Finset.union_sdiff_of_subset hNsub
  have hS : S = insert v (nbrsIn G S v ∪ restIn G S v) := by
    rw [hUnion, Finset.insert_erase hv]
  have hdeg_split : ∀ u : V, degIn G S u =
      (if G.Adj u v then 1 else 0) + degIn G (nbrsIn G S v) u + degIn G (restIn G S v) u := by
    intro u
    unfold degIn
    conv_lhs => rw [nbrsIn, hS, Finset.filter_insert]
    have hv_not : v ∉ (nbrsIn G S v ∪ restIn G S v).filter (fun w => G.Adj u w) := by
      intro h
      rcases Finset.mem_union.mp (Finset.mem_filter.mp h).1 with h1 | h2
      · exact hvN h1
      · exact hvR h2
    have hfilter_union : ((nbrsIn G S v ∪ restIn G S v).filter fun w => G.Adj u w) =
        nbrsIn G (nbrsIn G S v) u ∪ nbrsIn G (restIn G S v) u :=
      Finset.filter_union _ _ _
    have hdisj_f : Disjoint (nbrsIn G (nbrsIn G S v) u) (nbrsIn G (restIn G S v) u) :=
      Finset.disjoint_filter_filter hDisjNR
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hv_not, hfilter_union, Finset.card_union_of_disjoint hdisj_f]
      omega
    · simp only [huv, ↓reduceIte]
      rw [hfilter_union, Finset.card_union_of_disjoint hdisj_f]
      omega
  have hv_notU : v ∉ nbrsIn G S v ∪ restIn G S v := by
    intro h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hvN h1
    · exact hvR h2
  have hSumS : dirEdges G S = degIn G S v +
      ∑ u ∈ nbrsIn G S v, degIn G S u + ∑ u ∈ restIn G S v, degIn G S u := by
    unfold dirEdges
    conv_lhs => arg 1; rw [hS]
    rw [Finset.sum_insert hv_notU, Finset.sum_union hDisjNR]
    omega
  have hv_deg : degIn G S v = (nbrsIn G S v).card := rfl
  have hN_sum : ∑ u ∈ nbrsIn G S v, degIn G S u =
      (nbrsIn G S v).card + dirEdges G (nbrsIn G S v) + crossEdges G (nbrsIn G S v) (restIn G S v) := by
    have hstep : ∀ u ∈ nbrsIn G S v, degIn G S u =
        1 + degIn G (nbrsIn G S v) u + degIn G (restIn G S v) u := by
      intro u hu
      have huv : G.Adj u v := (Finset.mem_filter.mp hu).2.symm
      simpa [huv] using hdeg_split u
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [dirEdges, crossEdges]
  have hR_sum : ∑ u ∈ restIn G S v, degIn G S u =
      crossEdges G (restIn G S v) (nbrsIn G S v) + dirEdges G (restIn G S v) := by
    have hstep : ∀ u ∈ restIn G S v, degIn G S u =
        degIn G (nbrsIn G S v) u + degIn G (restIn G S v) u := by
      intro u hu
      have huv : ¬ G.Adj u v := fun h =>
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hu).1).2, h.symm⟩)
      simpa [huv] using hdeg_split u
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rfl
  rw [hSumS, hv_deg, hN_sum, hR_sum, crossEdges_comm G (nbrsIn G S v) (restIn G S v)]
  omega

/-- If `G` is `K_{2,t}`-free (`∀ x ≠ y, |N(x) ∩ N(y)| ≤ t - 1`), then every vertex `u ≠ v`
has at most `t - 1` neighbors inside `nbrsIn G S v`. -/
private theorem degIn_N_le_of_k2t_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin t) ⊑ G)
    (S : Finset V) {v u : V} (huv : u ≠ v) :
    degIn G (nbrsIn G S v) u ≤ t - 1 := by
  have hcn := (not_completeBipartiteGraph_two_isContained_iff G t).mp hfree u v huv
  have hsub : nbrsIn G (nbrsIn G S v) u ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
    intro w hw
    rw [nbrsIn, Finset.mem_filter, nbrsIn, Finset.mem_filter] at hw
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
    exact ⟨hw.2, hw.1.2⟩
  have hle := Finset.card_le_card hsub
  unfold degIn
  omega

private theorem dirEdges_N_le_of_k2t_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin t) ⊑ G)
    (S : Finset V) (v : V) :
    dirEdges G (nbrsIn G S v) ≤ (nbrsIn G S v).card * (t - 1) := by
  calc
    dirEdges G (nbrsIn G S v) ≤ ∑ _u ∈ nbrsIn G S v, (t - 1) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have huv : u ≠ v := (G.ne_of_adj (Finset.mem_filter.mp hu).2).symm
      exact degIn_N_le_of_k2t_free G hfree S huv
    _ = (nbrsIn G S v).card * (t - 1) := by simp

private theorem crossEdges_RN_le_of_k2t_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ}
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin t) ⊑ G)
    (S : Finset V) (v : V) :
    crossEdges G (restIn G S v) (nbrsIn G S v) ≤ (restIn G S v).card * (t - 1) := by
  calc
    crossEdges G (restIn G S v) (nbrsIn G S v) ≤ ∑ _w ∈ restIn G S v, (t - 1) := by
      refine Finset.sum_le_sum fun w hw => ?_
      have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
      exact degIn_N_le_of_k2t_free G hfree S hwv
    _ = (restIn G S v).card * (t - 1) := by simp

private theorem card_restIn_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    (restIn G S v).card = S.card - 1 - (nbrsIn G S v).card := by
  have hNsub : nbrsIn G S v ⊆ S.erase v := fun w hw =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hw).2).symm, (Finset.mem_filter.mp hw).1⟩
  unfold restIn
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNsub, Finset.card_erase_of_mem hv]

/-! ### Part 3: Exact small Turán bounds for `C_4` (`n = 4, 5, 6, 11`) -/

private theorem dirEdges_le_eight_of_c4_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)
    {S : Finset V} (hS : S.card = 4) : dirEdges G S ≤ 8 := by
  obtain ⟨v, hv, hmax⟩ := exists_max_degIn G (Finset.card_pos.mp (by omega : 0 < S.card))
  have hd_le : (nbrsIn G S v).card ≤ 3 := by
    have := degIn_le_card_sub_one G hv
    unfold degIn at this
    omega
  by_cases hd2 : (nbrsIn G S v).card ≤ 2
  · calc
      dirEdges G S ≤ ∑ _u ∈ S, degIn G S v := Finset.sum_le_sum fun u hu => hmax u hu
      _ = S.card * (nbrsIn G S v).card := by simp [degIn]
      _ ≤ 8 := by rw [hS]; omega
  · have hd3 : (nbrsIn G S v).card = 3 := by omega
    have hR : (restIn G S v).card = 0 := by have := card_restIn_eq G hv; omega
    have hPart := dirEdges_partition G hv
    have hNle := dirEdges_N_le_of_k2t_free G hfree S v
    have hCle := crossEdges_RN_le_of_k2t_free G hfree S v
    have hRle := dirEdges_le_card_mul_pred G (restIn G S v)
    obtain ⟨m, hm⟩ := dirEdges_even G (nbrsIn G S v)
    rw [hR] at hCle hRle
    omega

private theorem dirEdges_le_twelve_of_c4_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)
    {S : Finset V} (hS : S.card = 5) : dirEdges G S ≤ 12 := by
  obtain ⟨v, hv, hmax⟩ := exists_max_degIn G (Finset.card_pos.mp (by omega : 0 < S.card))
  have hd_le : (nbrsIn G S v).card ≤ 4 := by
    have := degIn_le_card_sub_one G hv
    unfold degIn at this
    omega
  by_cases hd2 : (nbrsIn G S v).card ≤ 2
  · calc
      dirEdges G S ≤ ∑ _u ∈ S, degIn G S v := Finset.sum_le_sum fun u hu => hmax u hu
      _ = S.card * (nbrsIn G S v).card := by simp [degIn]
      _ ≤ 12 := by rw [hS]; omega
  · have hPart := dirEdges_partition G hv
    have hNle := dirEdges_N_le_of_k2t_free G hfree S v
    have hCle := crossEdges_RN_le_of_k2t_free G hfree S v
    have hRcard := card_restIn_eq G hv
    have hRle := dirEdges_le_card_mul_pred G (restIn G S v)
    obtain ⟨m, hm⟩ := dirEdges_even G (nbrsIn G S v)
    have hd_cases : (nbrsIn G S v).card = 3 ∨ (nbrsIn G S v).card = 4 := by omega
    rcases hd_cases with hd3 | hd4
    · rw [hd3, hS] at hRcard
      rw [hRcard] at hRle hCle
      omega
    · rw [hd4, hS] at hRcard
      rw [hRcard] at hRle hCle
      omega

private theorem dirEdges_le_fourteen_of_c4_free {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G)
    {S : Finset V} (hS : S.card = 6) : dirEdges G S ≤ 14 := by
  obtain ⟨v, hv, hmax⟩ := exists_max_degIn G (Finset.card_pos.mp (by omega : 0 < S.card))
  have hd_le : (nbrsIn G S v).card ≤ 5 := by
    have := degIn_le_card_sub_one G hv
    unfold degIn at this
    omega
  by_cases hd2 : (nbrsIn G S v).card ≤ 2
  · calc
      dirEdges G S ≤ ∑ _u ∈ S, degIn G S v := Finset.sum_le_sum fun u hu => hmax u hu
      _ = S.card * (nbrsIn G S v).card := by simp [degIn]
      _ ≤ 14 := by rw [hS]; omega
  · have hPart := dirEdges_partition G hv
    have hNle := dirEdges_N_le_of_k2t_free G hfree S v
    have hCle := crossEdges_RN_le_of_k2t_free G hfree S v
    have hRcard := card_restIn_eq G hv
    have hRle := dirEdges_le_card_mul_pred G (restIn G S v)
    obtain ⟨m, hm⟩ := dirEdges_even G (nbrsIn G S v)
    have hd_cases : (nbrsIn G S v).card = 3 ∨ (nbrsIn G S v).card = 4 ∨ (nbrsIn G S v).card = 5 := by
      omega
    rcases hd_cases with hd3 | hd4 | hd5
    · rw [hd3, hS] at hRcard
      rw [hRcard] at hRle hCle
      omega
    · rw [hd4, hS] at hRcard
      rw [hRcard] at hRle hCle
      omega
    · rw [hd5, hS] at hRcard
      rw [hRcard] at hRle hCle
      omega

/-- Exact Turán bound `ex(6, C_4) ≤ 7`. -/
theorem turan_6_c4 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G) :
    G.edgeFinset.card ≤ 7 := by
  have h1 := dirEdges_le_fourteen_of_c4_free G hfree (S := Finset.univ) (by simp)
  rw [dirEdges_univ_eq_twice_edges] at h1
  omega

/-- Upper bound `R_2(C_4) ≤ 6` via Turán decoupling (`2 * 7 = 14 < 15 = C(6, 2)`). -/
theorem ramseyProp_2_2_2_6 : RamseyProp 2 2 2 6 :=
  ramseyProp_of_turan (E := 7) (fun G _ hfree => turan_6_c4 G hfree) (by decide)

/-- **Exact Value:** `R_2(K_{2,2}) = R_2(C_4) = 6`. -/
theorem isBipartiteRamsey_2_2_2 : IsBipartiteRamsey 2 2 2 6 :=
  (isBipartiteRamsey_iff_ramseyProp_and_avoiding_pred (by omega : 1 ≤ 6)).mpr
    ⟨ramseyProp_2_2_2_6, hasAvoidingColoring_2_2_2_5⟩

/-- Exact Turán bound `ex(11, C_4) ≤ 18`. -/
theorem turan_11_c4 (G : SimpleGraph (Fin 11)) [DecidableRel G.Adj]
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G) :
    G.edgeFinset.card ≤ 18 := by
  by_contra hgt
  have hDirGe : 38 ≤ dirEdges G Finset.univ := by
    rw [dirEdges_univ_eq_twice_edges]
    omega
  obtain ⟨v, hv, hmax⟩ := exists_max_degIn G (Finset.univ_nonempty : (Finset.univ : Finset (Fin 11)).Nonempty)
  have hUcard : (Finset.univ : Finset (Fin 11)).card = 11 := by simp
  have hd_le : (nbrsIn G Finset.univ v).card ≤ 10 := by
    have := degIn_le_card_sub_one G hv
    unfold degIn at this
    omega
  by_cases hd3 : (nbrsIn G Finset.univ v).card ≤ 3
  · have hSum : dirEdges G Finset.univ ≤ 11 * (nbrsIn G Finset.univ v).card := by
      calc
        dirEdges G Finset.univ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin 11)), degIn G Finset.univ v :=
          Finset.sum_le_sum fun u hu => hmax u hu
        _ = 11 * (nbrsIn G Finset.univ v).card := by simp [degIn]
    omega
  have hPart := dirEdges_partition G hv
  have hNle := dirEdges_N_le_of_k2t_free G hfree Finset.univ v
  have hCle := crossEdges_RN_le_of_k2t_free G hfree Finset.univ v
  have hRcard := card_restIn_eq G hv
  have hRle := dirEdges_le_card_mul_pred G (restIn G Finset.univ v)
  obtain ⟨mN, hmN⟩ := dirEdges_even G (nbrsIn G Finset.univ v)
  rw [hUcard] at hRcard
  by_cases hd7 : 7 ≤ (nbrsIn G Finset.univ v).card
  · have hRle6 : dirEdges G (restIn G Finset.univ v) ≤ 6 := by
      have hcases : (restIn G Finset.univ v).card = 0 ∨ (restIn G Finset.univ v).card = 1 ∨
          (restIn G Finset.univ v).card = 2 ∨ (restIn G Finset.univ v).card = 3 := by omega
      rcases hcases with h | h | h | h <;> (rw [h] at hRle; omega)
    omega
  have hd_cases : (nbrsIn G Finset.univ v).card = 4 ∨ (nbrsIn G Finset.univ v).card = 5 ∨
      (nbrsIn G Finset.univ v).card = 6 := by omega
  rcases hd_cases with hd4 | hd5 | hd6
  · -- Core Δ = 4 case: |N| = 4, |R| = 6, forced exact equality everywhere.
    have hR6 : (restIn G Finset.univ v).card = 6 := by omega
    have hR14 : dirEdges G (restIn G Finset.univ v) ≤ 14 := dirEdges_le_fourteen_of_c4_free G hfree hR6
    have hN4 : dirEdges G (nbrsIn G Finset.univ v) = 4 := by omega
    have hC6 : crossEdges G (restIn G Finset.univ v) (nbrsIn G Finset.univ v) = 6 := by omega
    have hR14_eq : dirEdges G (restIn G Finset.univ v) = 14 := by omega
    let N := nbrsIn G Finset.univ v
    let R := restIn G Finset.univ v
    -- 1. Every u ∈ N has exact degree 1 inside N.
    have hdegN_eq : ∀ u ∈ N, degIn G N u = 1 := by
      have hSum : ∑ u ∈ N, degIn G N u = ∑ _u ∈ N, 1 := by simpa [dirEdges, N, hd4] using hN4
      have hLe : ∀ u ∈ N, degIn G N u ≤ 1 := fun u hu =>
        degIn_N_le_of_k2t_free G hfree Finset.univ (G.ne_of_adj (Finset.mem_filter.mp hu).2).symm
      exact fun u hu => (Finset.sum_eq_sum_iff_of_le hLe).mp hSum u hu
    -- 2. Every w ∈ R has exact degree 1 into N.
    have hdegRN_eq : ∀ w ∈ R, degIn G N w = 1 := by
      have hSum : ∑ w ∈ R, degIn G N w = ∑ _w ∈ R, 1 := by simpa [crossEdges, R, N, hR6] using hC6
      have hLe : ∀ w ∈ R, degIn G N w ≤ 1 := fun w hw =>
        degIn_N_le_of_k2t_free G hfree Finset.univ
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
      exact fun w hw => (Finset.sum_eq_sum_iff_of_le hLe).mp hSum w hw
    -- 3. Pick w₀ ∈ R of max degree in G[R]: deg_R(w₀) = 3!
    have hR6_R : R.card = 6 := hR6
    obtain ⟨w₀, hw₀, hmaxR⟩ := exists_max_degIn G (Finset.card_pos.mp (by omega : 0 < R.card))
    have hNR_ge3 : 3 ≤ (nbrsIn G R w₀).card := by
      by_contra hlt
      have hSum : dirEdges G R ≤ 6 * (nbrsIn G R w₀).card := by
        calc
          dirEdges G R ≤ ∑ _w ∈ R, degIn G R w₀ := Finset.sum_le_sum fun w hw => hmaxR w hw
          _ = R.card * (nbrsIn G R w₀).card := by simp [degIn]
          _ = 6 * (nbrsIn G R w₀).card := by rw [hR6]
      have : dirEdges G R = 14 := hR14_eq
      omega
    have hNR_le3 : (nbrsIn G R w₀).card ≤ 3 := by
      have hDisj : Disjoint (nbrsIn G R w₀) (nbrsIn G N w₀) := by
        rw [Finset.disjoint_left]
        intro x hxR hxN
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxR).1).2 (Finset.mem_filter.mp hxN).1
      have hSub : nbrsIn G R w₀ ∪ nbrsIn G N w₀ ⊆ nbrsIn G Finset.univ w₀ := by
        intro x hx
        rw [nbrsIn, Finset.mem_filter]
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1).2⟩
        · exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
      have hCard : (nbrsIn G R w₀).card + degIn G N w₀ ≤ degIn G Finset.univ w₀ := by
        unfold degIn
        rw [← Finset.card_union_of_disjoint hDisj]
        exact Finset.card_le_card hSub
      have hle4 : degIn G Finset.univ w₀ ≤ 4 := by
        have := hmax w₀ (Finset.mem_univ w₀)
        simpa [degIn, hd4] using this
      have hw0N : degIn G N w₀ = 1 := hdegRN_eq w₀ hw₀
      omega
    have hNR3 : (nbrsIn G R w₀).card = 3 := by omega
    -- 4. Partition G[R] around w₀: zero slack forces dirEdges G (nbrsIn G R w₀) = 2!
    have hPartR := dirEdges_partition G hw₀
    have hNR_le := dirEdges_N_le_of_k2t_free G hfree R w₀
    have hCRR_le := crossEdges_RN_le_of_k2t_free G hfree R w₀
    have hRRcard := card_restIn_eq G hw₀
    have hRRle := dirEdges_le_card_mul_pred G (restIn G R w₀)
    obtain ⟨mNR, hmNR⟩ := dirEdges_even G (nbrsIn G R w₀)
    have hR6' : R.card = 6 := hR6
    have hR14' : dirEdges G R = 14 := hR14_eq
    rw [hR6', hNR3] at hRRcard
    rw [hRRcard] at hRRle hCRR_le
    have hNR_dir2 : dirEdges G (nbrsIn G R w₀) = 2 := by omega
    -- Extract an edge (xa, xb) inside nbrsIn G R w₀.
    have hex_edge : ∃ xa ∈ nbrsIn G R w₀, ∃ xb ∈ nbrsIn G R w₀, G.Adj xa xb := by
      by_contra hno
      have h0 : dirEdges G (nbrsIn G R w₀) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        unfold degIn nbrsIn
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_filter] at hy
        exact hno ⟨x, hx, y, hy.1, hy.2⟩
      omega
    obtain ⟨xa, hxa, xb, hxb, hab⟩ := hex_edge
    have hxaR : xa ∈ R := (Finset.mem_filter.mp hxa).1
    have hxbR : xb ∈ R := (Finset.mem_filter.mp hxb).1
    have hw0_xa : G.Adj w₀ xa := (Finset.mem_filter.mp hxa).2
    have hw0_xb : G.Adj w₀ xb := (Finset.mem_filter.mp hxb).2
    -- 5. Extract the unique neighbor in N of w₀, xa, xb, and the unique neighbor u₀' of u₀ in N.
    have hex_f : ∀ w ∈ R, ∃ u ∈ N, G.Adj w u := fun w hw => by
      have hpos : 0 < (nbrsIn G N w).card := by
        have := hdegRN_eq w hw; unfold degIn at this; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
    obtain ⟨u₀, hu₀N, hw0_u0⟩ := hex_f w₀ hw₀
    obtain ⟨ua, huaN, hxa_ua⟩ := hex_f xa hxaR
    obtain ⟨ub, hubN, hxb_ub⟩ := hex_f xb hxbR
    have hcn_lt : ∀ x y : Fin 11, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card < 2 :=
      (not_completeBipartiteGraph_two_isContained_iff G 2).mp hfree
    have no_c4 : ∀ x y c₁ c₂ : Fin 11, x ≠ y → c₁ ≠ c₂ →
        G.Adj x c₁ → G.Adj y c₁ → G.Adj x c₂ → G.Adj y c₂ → False := by
      intro x y c₁ c₂ hxy hc h1 h2 h3 h4
      have hsub : ({c₁, c₂} : Finset (Fin 11)) ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
        intro c hcm
        rw [Finset.mem_insert, Finset.mem_singleton] at hcm
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        rcases hcm with rfl | rfl
        · exact ⟨h1, h2⟩
        · exact ⟨h3, h4⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hc] at hle
      have hlt := hcn_lt x y hxy
      omega
    have hNR_disj : ∀ w ∈ R, ∀ u ∈ N, w ≠ u := fun w hw u hu hEq =>
      (Finset.mem_sdiff.mp hw).2 (hEq ▸ hu)
    have hua_ne_u0 : ua ≠ u₀ := by
      intro hEq
      subst hEq
      exact no_c4 w₀ xa xb ua (G.ne_of_adj hw0_xa) (hNR_disj xb hxbR ua huaN)
        hw0_xb hab hw0_u0 hxa_ua
    have hub_ne_u0 : ub ≠ u₀ := by
      intro hEq
      subst hEq
      exact no_c4 w₀ xb xa ub (G.ne_of_adj hw0_xb) (hNR_disj xa hxaR ub hubN)
        hw0_xa hab.symm hw0_u0 hxb_ub
    have hua_ne_ub : ua ≠ ub := by
      intro hEq
      subst hEq
      exact no_c4 xa xb w₀ ua (G.ne_of_adj hab) (hNR_disj w₀ hw₀ ua huaN)
        hw0_xa.symm hw0_xb.symm hxa_ua hxb_ub
    have hu0'_ex : ∃ u₀' ∈ N, G.Adj u₀ u₀' := by
      have hpos : 0 < (nbrsIn G N u₀).card := by
        have := hdegN_eq u₀ hu₀N; unfold degIn at this; omega
      obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos
      exact ⟨u', (Finset.mem_filter.mp hu').1, (Finset.mem_filter.mp hu').2⟩
    obtain ⟨u₀', hu₀'N, hu0_u0'⟩ := hu0'_ex
    have hua_ne_u0' : ua ≠ u₀' := by
      intro hEq
      subst hEq
      exact no_c4 w₀ ua u₀ xa (hNR_disj w₀ hw₀ ua huaN) (hNR_disj xa hxaR u₀ hu₀N).symm
        hw0_u0 hu0_u0'.symm hw0_xa hxa_ua.symm
    have hub_ne_u0' : ub ≠ u₀' := by
      intro hEq
      subst hEq
      exact no_c4 w₀ ub u₀ xb (hNR_disj w₀ hw₀ ub hubN) (hNR_disj xb hxbR u₀ hu₀N).symm
        hw0_u0 hu0_u0'.symm hw0_xb hxb_ub.symm
    have hua_adj_ub : G.Adj ua ub := by
      have hex_ua : ∃ z ∈ N, G.Adj ua z := by
        have hpos : 0 < (nbrsIn G N ua).card := by
          have := hdegN_eq ua huaN; unfold degIn at this; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
        exact ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
      obtain ⟨z, hzN, hua_z⟩ := hex_ua
      have hN_eq : N = {u₀, u₀', ua, ub} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        · have hu0_ne_u0' : u₀ ≠ u₀' := G.ne_of_adj hu0_u0'
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · have : N.card = 4 := hd4; omega
          · simp [hua_ne_ub]
          · simp [hua_ne_u0'.symm, hub_ne_u0'.symm]
          · simp [hu0_ne_u0', hua_ne_u0.symm, hub_ne_u0.symm]
      have hz_mem : z ∈ ({u₀, u₀', ua, ub} : Finset (Fin 11)) := hN_eq ▸ hzN
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
      rcases hz_mem with hzu0 | hzu0' | hzua | hzub
      · have hua_u0 : G.Adj ua u₀ := hzu0 ▸ hua_z
        have hsub : ({u₀', ua} : Finset (Fin 11)) ⊆ nbrsIn G N u₀ := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu₀'N, hu0_u0'⟩
          · exact Finset.mem_filter.mpr ⟨huaN, hua_u0.symm⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hua_ne_u0'.symm] at hle
        have h1 := hdegN_eq u₀ hu₀N
        unfold degIn at h1
        omega
      · have hua_u0' : G.Adj ua u₀' := hzu0' ▸ hua_z
        have hsub : ({u₀, ua} : Finset (Fin 11)) ⊆ nbrsIn G N u₀' := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu₀N, hu0_u0'.symm⟩
          · exact Finset.mem_filter.mpr ⟨huaN, hua_u0'.symm⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hua_ne_u0.symm] at hle
        have h1 := hdegN_eq u₀' hu₀'N
        unfold degIn at h1
        omega
      · exact absurd (hzua ▸ hua_z) G.irrefl
      · exact hzub ▸ hua_z
    exact no_c4 xa ub xb ua (hNR_disj xa hxaR ub hubN) (hNR_disj xb hxbR ua huaN)
      hab hxb_ub.symm hxa_ua hua_adj_ub.symm
  · have hR5 : (restIn G Finset.univ v).card = 5 := by omega
    have hR12 : dirEdges G (restIn G Finset.univ v) ≤ 12 := dirEdges_le_twelve_of_c4_free G hfree hR5
    omega
  · have hR4 : (restIn G Finset.univ v).card = 4 := by omega
    have hR8 : dirEdges G (restIn G Finset.univ v) ≤ 8 := dirEdges_le_eight_of_c4_free G hfree hR4
    omega

/-- Upper bound `R_3(C_4) ≤ 11` via Turán decoupling (`3 * 18 = 54 < 55 = C(11, 2)`). -/
theorem ramseyProp_3_2_2_11 : RamseyProp 3 2 2 11 :=
  ramseyProp_of_turan (E := 18) (fun G _ hfree => turan_11_c4 G hfree) (by decide)

/-- **Exact Value:** `R_3(K_{2,2}) = R_3(C_4) = 11`. -/
theorem isBipartiteRamsey_3_2_2 : IsBipartiteRamsey 3 2 2 11 :=
  (isBipartiteRamsey_iff_ramseyProp_and_avoiding_pred (by omega : 1 ≤ 11)).mpr
    ⟨ramseyProp_3_2_2_11, hasAvoidingColoring_3_2_2_10⟩

/-! ### Part 4: Exact Turán bound `ex(10, K_{2,3}) ≤ 22` and `R_2(K_{2,3}) = 10` -/

/-- Exact Turán bound `ex(10, K_{2,3}) ≤ 22`. -/
theorem turan_10_k23 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin 3) ⊑ G) :
    G.edgeFinset.card ≤ 22 := by
  by_contra hgt
  have hDirGe : 46 ≤ dirEdges G Finset.univ := by
    rw [dirEdges_univ_eq_twice_edges]
    omega
  obtain ⟨v, hv, hmax⟩ := exists_max_degIn G (Finset.univ_nonempty : (Finset.univ : Finset (Fin 10)).Nonempty)
  have hUcard : (Finset.univ : Finset (Fin 10)).card = 10 := by simp
  have hd_le : (nbrsIn G Finset.univ v).card ≤ 9 := by
    have := degIn_le_card_sub_one G hv
    unfold degIn at this
    omega
  by_cases hd4 : (nbrsIn G Finset.univ v).card ≤ 4
  · have hSum : dirEdges G Finset.univ ≤ 10 * (nbrsIn G Finset.univ v).card := by
      calc
        dirEdges G Finset.univ ≤ ∑ _u ∈ (Finset.univ : Finset (Fin 10)), degIn G Finset.univ v :=
          Finset.sum_le_sum fun u hu => hmax u hu
        _ = 10 * (nbrsIn G Finset.univ v).card := by simp [degIn]
    omega
  have hPart := dirEdges_partition G hv
  have hNle := dirEdges_N_le_of_k2t_free G hfree Finset.univ v
  have hCle := crossEdges_RN_le_of_k2t_free G hfree Finset.univ v
  have hRcard := card_restIn_eq G hv
  have hRle := dirEdges_le_card_mul_pred G (restIn G Finset.univ v)
  obtain ⟨mR, hmR⟩ := dirEdges_even G (restIn G Finset.univ v)
  rw [hUcard] at hRcard
  by_cases hd6 : 6 ≤ (nbrsIn G Finset.univ v).card
  · have hRle6 : dirEdges G (restIn G Finset.univ v) ≤ 6 := by
      have hcases : (restIn G Finset.univ v).card = 0 ∨ (restIn G Finset.univ v).card = 1 ∨
          (restIn G Finset.univ v).card = 2 ∨ (restIn G Finset.univ v).card = 3 := by omega
      rcases hcases with h | h | h | h <;> (rw [h] at hRle; omega)
    omega
  have hd5 : (nbrsIn G Finset.univ v).card = 5 := by omega
  have hR4 : (restIn G Finset.univ v).card = 4 := by omega
  rw [hR4] at hRle hCle
  rw [hd5] at hNle
  have hR_cases : dirEdges G (restIn G Finset.univ v) = 12 ∨
      dirEdges G (restIn G Finset.univ v) = 10 := by omega
  let N := nbrsIn G Finset.univ v
  let R := restIn G Finset.univ v
  have hcn_lt : ∀ x y : Fin 10, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card < 3 :=
    (not_completeBipartiteGraph_two_isContained_iff G 3).mp hfree
  have no_k23 : ∀ x y c₁ c₂ c₃ : Fin 10, x ≠ y → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      G.Adj x c₁ → G.Adj y c₁ → G.Adj x c₂ → G.Adj y c₂ → G.Adj x c₃ → G.Adj y c₃ → False := by
    intro x y c₁ c₂ c₃ hxy h12 h13 h23 hx1 hy1 hx2 hy2 hx3 hy3
    have hsub : ({c₁, c₂, c₃} : Finset (Fin 10)) ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
      intro c hcm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcm
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      rcases hcm with rfl | rfl | rfl
      · exact ⟨hx1, hy1⟩
      · exact ⟨hx2, hy2⟩
      · exact ⟨hx3, hy3⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23] at hle
    · have hlt := hcn_lt x y hxy
      omega
    · simp [h12, h13]
  have disj_of_two_in_R : ∀ w₁ w₂ r₁ r₂ : Fin 10, w₁ ≠ w₂ → r₁ ∈ R → r₂ ∈ R → r₁ ≠ r₂ →
      G.Adj w₁ r₁ → G.Adj w₂ r₁ → G.Adj w₁ r₂ → G.Adj w₂ r₂ →
      Disjoint (nbrsIn G N w₁) (nbrsIn G N w₂) := by
    intro w₁ w₂ r₁ r₂ hw12 hr1 hr2 hr12 h11 h21 h12 h22
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [nbrsIn, Finset.mem_filter] at hu1 hu2
    have hr1u : r₁ ≠ u := fun h => (Finset.mem_sdiff.mp hr1).2 (h ▸ hu1.1)
    have hr2u : r₂ ≠ u := fun h => (Finset.mem_sdiff.mp hr2).2 (h ▸ hu1.1)
    exact no_k23 w₁ w₂ r₁ r₂ u hw12 hr12 hr1u hr2u h11 h21 h12 h22 hu1.2 hu2.2
  rcases hR_cases with hR12 | hR10
  · -- Subcase dirEdges G R = 12: G[R] = K_4, so {N_N(w) : w ∈ R} are pairwise disjoint -> crossEdges ≤ 5!
    have hAllAdj : ∀ w₁ ∈ R, ∀ w₂ ∈ R, w₁ ≠ w₂ → G.Adj w₁ w₂ := by
      have hdeg3 : ∀ w ∈ R, degIn G R w = 3 := by
        have hSum : ∑ w ∈ R, degIn G R w = ∑ _w ∈ R, 3 := by simpa [dirEdges, R, hR4] using hR12
        have hLe : ∀ w ∈ R, degIn G R w ≤ 3 := fun w hw => by
          have := degIn_le_card_sub_one G hw
          have : R.card = 4 := hR4
          omega
        exact fun w hw => (Finset.sum_eq_sum_iff_of_le hLe).mp hSum w hw
      intro w₁ hw1 w₂ hw2 hne
      have hEq : nbrsIn G R w₁ = R.erase w₁ := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro w hw
          rw [nbrsIn, Finset.mem_filter] at hw
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
        · rw [Finset.card_erase_of_mem hw1, hR4]
          have := hdeg3 w₁ hw1; unfold degIn at this; omega
      have hmem : w₂ ∈ nbrsIn G R w₁ := by
        rw [hEq]; exact Finset.mem_erase.mpr ⟨hne.symm, hw2⟩
      exact (Finset.mem_filter.mp hmem).2
    have hPairDisj : (R : Set (Fin 10)).PairwiseDisjoint (fun w => nbrsIn G N w) := by
      intro w₁ hw1 w₂ hw2 hne
      dsimp only [Function.onFun]
      have hRestCard : ((R.erase w₁).erase w₂).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hw2⟩),
          Finset.card_erase_of_mem hw1, hR4]
      obtain ⟨r₁, r₂, hr12, hEq⟩ := Finset.card_eq_two.mp hRestCard
      have hr1_mem : r₁ ∈ (R.erase w₁).erase w₂ := hEq ▸ Finset.mem_insert_self r₁ {r₂}
      have hr2_mem : r₂ ∈ (R.erase w₁).erase w₂ :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
      have hr1R : r₁ ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1_mem).2).2
      have hr2R : r₂ ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2_mem).2).2
      have h11 : w₁ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr1_mem).2).1.symm
      have h21 : w₂ ≠ r₁ := (Finset.mem_erase.mp hr1_mem).1.symm
      have h12 : w₁ ≠ r₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr2_mem).2).1.symm
      have h22 : w₂ ≠ r₂ := (Finset.mem_erase.mp hr2_mem).1.symm
      exact disj_of_two_in_R w₁ w₂ r₁ r₂ hne hr1R hr2R hr12
        (hAllAdj w₁ hw1 r₁ hr1R h11) (hAllAdj w₂ hw2 r₁ hr1R h21)
        (hAllAdj w₁ hw1 r₂ hr2R h12) (hAllAdj w₂ hw2 r₂ hr2R h22)
    have hCross5 : crossEdges G (restIn G Finset.univ v) (nbrsIn G Finset.univ v) ≤ 5 := by
      change crossEdges G R N ≤ 5
      unfold crossEdges degIn
      rw [← Finset.card_biUnion hPairDisj]
      calc
        (R.biUnion fun w => nbrsIn G N w).card ≤ N.card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ N)
        _ = 5 := hd5
    omega
  · -- Subcase dirEdges G R = 10: ZERO SLACK! dirEdges G N = 10, crossEdges G R N = 8.
    have hN10 : dirEdges G (nbrsIn G Finset.univ v) = 10 := by omega
    have hC8 : crossEdges G (restIn G Finset.univ v) (nbrsIn G Finset.univ v) = 8 := by omega
    have hdegN_eq : ∀ u ∈ N, degIn G N u = 2 := by
      have hSum : ∑ u ∈ N, degIn G N u = ∑ _u ∈ N, 2 := by simpa [dirEdges, N, hd5] using hN10
      have hLe : ∀ u ∈ N, degIn G N u ≤ 2 := fun u hu =>
        degIn_N_le_of_k2t_free G hfree Finset.univ (G.ne_of_adj (Finset.mem_filter.mp hu).2).symm
      exact fun u hu => (Finset.sum_eq_sum_iff_of_le hLe).mp hSum u hu
    have hdegRN_eq : ∀ w ∈ R, degIn G N w = 2 := by
      have hSum : ∑ w ∈ R, degIn G N w = ∑ _w ∈ R, 2 := by simpa [crossEdges, R, N, hR4] using hC8
      have hLe : ∀ w ∈ R, degIn G N w ≤ 2 := fun w hw =>
        degIn_N_le_of_k2t_free G hfree Finset.univ
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
      exact fun w hw => (Finset.sum_eq_sum_iff_of_le hLe).mp hSum w hw
    have hPairAdj : ∀ w ∈ R, ∀ u₁ ∈ N, ∀ u₂ ∈ N, u₁ ≠ u₂ → G.Adj w u₁ → G.Adj w u₂ → G.Adj u₁ u₂ := by
      intro w hw u₁ hu1 u₂ hu2 hu12 hwu1 hwu2
      by_contra hnot
      have hS1sub : nbrsIn G N u₁ ⊆ (N.erase u₁).erase u₂ := by
        intro z hz
        rw [nbrsIn, Finset.mem_filter] at hz
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(G.ne_of_adj hz.2).symm, hz.1⟩⟩
        rintro rfl
        exact hnot hz.2
      have hS2sub : nbrsIn G N u₂ ⊆ (N.erase u₁).erase u₂ := by
        intro z hz
        rw [nbrsIn, Finset.mem_filter] at hz
        refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hz.2).symm, Finset.mem_erase.mpr ⟨?_, hz.1⟩⟩
        rintro rfl
        exact hnot hz.2.symm
      have hUle3 : (nbrsIn G N u₁ ∪ nbrsIn G N u₂).card ≤ 3 := by
        calc
          (nbrsIn G N u₁ ∪ nbrsIn G N u₂).card ≤ ((N.erase u₁).erase u₂).card :=
            Finset.card_le_card (Finset.union_subset hS1sub hS2sub)
          _ = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu12.symm, hu2⟩),
              Finset.card_erase_of_mem hu1, hd5]
      have hS1c : (nbrsIn G N u₁).card = 2 := hdegN_eq u₁ hu1
      have hS2c : (nbrsIn G N u₂).card = 2 := hdegN_eq u₂ hu2
      have hInterPos : 0 < (nbrsIn G N u₁ ∩ nbrsIn G N u₂).card := by
        have h := Finset.card_union_add_card_inter (nbrsIn G N u₁) (nbrsIn G N u₂)
        omega
      obtain ⟨u₃, hu3⟩ := Finset.card_pos.mp hInterPos
      rw [Finset.mem_inter, nbrsIn, Finset.mem_filter, nbrsIn, Finset.mem_filter] at hu3
      have hu3N : u₃ ∈ N := hu3.1.1
      have hvw : v ≠ w := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1.symm
      have hvu3 : v ≠ u₃ := G.ne_of_adj (Finset.mem_filter.mp hu3N).2
      have hwu3 : w ≠ u₃ := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hu3N)
      exact no_k23 u₁ u₂ v w u₃ hu12 hvw hvu3 hwu3
        (Finset.mem_filter.mp hu1).2.symm (Finset.mem_filter.mp hu2).2.symm
        hwu1.symm hwu2.symm hu3.1.2 hu3.2.2
    have hex_nonedge : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra hAll
      have h12 : dirEdges G R = 12 := by
        have hstep : ∀ w ∈ R, degIn G R w = 3 := by
          intro w hw
          have hEq : nbrsIn G R w = R.erase w := by
            ext u
            simp only [nbrsIn, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hu, hadj⟩; exact ⟨(G.ne_of_adj hadj).symm, hu⟩
            · rintro ⟨hne, hu⟩
              refine ⟨hu, ?_⟩
              by_contra hnadj
              exact hAll ⟨w, hw, u, hu, hne.symm, hnadj⟩
          unfold degIn
          rw [hEq, Finset.card_erase_of_mem hw, hR4]
        calc
          dirEdges G R = ∑ _w ∈ R, 3 := Finset.sum_congr rfl hstep
          _ = 12 := by simp [R, hR4]
      have : dirEdges G R = 10 := hR10
      omega
    obtain ⟨x, hxR, y, hyR, hxy, hnadj_xy⟩ := hex_nonedge
    have hRest2 : ((R.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyR⟩),
        Finset.card_erase_of_mem hxR, hR4]
    obtain ⟨z, t, hzt, hRestEq⟩ := Finset.card_eq_two.mp hRest2
    have hz_mem : z ∈ (R.erase x).erase y := hRestEq ▸ Finset.mem_insert_self z {t}
    have ht_mem : t ∈ (R.erase x).erase y :=
      hRestEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t)
    have hzR : z ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).2
    have htR : t ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).2
    have hxz : x ≠ z := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).1.symm
    have hyz : y ≠ z := (Finset.mem_erase.mp hz_mem).1.symm
    have hxt : x ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).1.symm
    have hyt : y ≠ t := (Finset.mem_erase.mp ht_mem).1.symm
    have hReq : R = {x, y, z, t} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_pair hzt]
        · have : R.card = 4 := hR4; omega
        · simp [hyz, hyt]
        · simp [hxy, hxz, hxt]
    have hOtherAdj : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ¬ (a = x ∧ b = y) → ¬ (a = y ∧ b = x) → G.Adj a b := by
      have hdx : degIn G R x ≤ 2 := by
        have hsub : nbrsIn G R x ⊆ (R.erase x).erase y := by
          intro w hw
          rw [nbrsIn, Finset.mem_filter] at hw
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩⟩
          rintro rfl; exact hnadj_xy hw.2
        calc degIn G R x ≤ ((R.erase x).erase y).card := Finset.card_le_card hsub
          _ = 2 := hRest2
      have hdy : degIn G R y ≤ 2 := by
        have hsub : nbrsIn G R y ⊆ (R.erase x).erase y := by
          intro w hw
          rw [nbrsIn, Finset.mem_filter] at hw
          refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, Finset.mem_erase.mpr ⟨?_, hw.1⟩⟩
          rintro rfl; exact hnadj_xy hw.2.symm
        calc degIn G R y ≤ ((R.erase x).erase y).card := Finset.card_le_card hsub
          _ = 2 := hRest2
      have hR4_R : R.card = 4 := hR4
      have hdz : degIn G R z ≤ 3 := by have := degIn_le_card_sub_one G hzR; omega
      have hdt : degIn G R t ≤ 3 := by have := degIn_le_card_sub_one G htR; omega
      have hSum : degIn G R x + degIn G R y + degIn G R z + degIn G R t = 10 := by
        have h : ∑ w ∈ R, degIn G R w = 10 := hR10
        conv_lhs at h => arg 1; rw [hReq]
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair hzt] at h
        · omega
        · simp [hyz, hyt]
        · simp [hxy, hxz, hxt]
      have hdz3 : degIn G R z = 3 := by omega
      have hdt3 : degIn G R t = 3 := by omega
      have hEq_z : nbrsIn G R z = R.erase z := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro w hw; rw [nbrsIn, Finset.mem_filter] at hw
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
        · rw [Finset.card_erase_of_mem hzR, hR4]; unfold degIn at hdz3; omega
      have hEq_t : nbrsIn G R t = R.erase t := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro w hw; rw [nbrsIn, Finset.mem_filter] at hw
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hw.2).symm, hw.1⟩
        · rw [Finset.card_erase_of_mem htR, hR4]; unfold degIn at hdt3; omega
      intro a ha b hb hab h1 h2
      rw [hReq] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact absurd ⟨rfl, rfl⟩ h1
      · exact ((Finset.mem_filter.mp (hEq_z.symm ▸ Finset.mem_erase.mpr ⟨hxz, hxR⟩)).2).symm
      · exact ((Finset.mem_filter.mp (hEq_t.symm ▸ Finset.mem_erase.mpr ⟨hxt, hxR⟩)).2).symm
      · exact absurd ⟨rfl, rfl⟩ h2
      · exact absurd rfl hab
      · exact ((Finset.mem_filter.mp (hEq_z.symm ▸ Finset.mem_erase.mpr ⟨hyz, hyR⟩)).2).symm
      · exact ((Finset.mem_filter.mp (hEq_t.symm ▸ Finset.mem_erase.mpr ⟨hyt, hyR⟩)).2).symm
      · exact (Finset.mem_filter.mp (hEq_z.symm ▸ Finset.mem_erase.mpr ⟨hxz, hxR⟩)).2
      · exact (Finset.mem_filter.mp (hEq_z.symm ▸ Finset.mem_erase.mpr ⟨hyz, hyR⟩)).2
      · exact absurd rfl hab
      · exact (Finset.mem_filter.mp (hEq_z.symm ▸ Finset.mem_erase.mpr ⟨hzt.symm, htR⟩)).2
      · exact (Finset.mem_filter.mp (hEq_t.symm ▸ Finset.mem_erase.mpr ⟨hxt, hxR⟩)).2
      · exact (Finset.mem_filter.mp (hEq_t.symm ▸ Finset.mem_erase.mpr ⟨hyt, hyR⟩)).2
      · exact (Finset.mem_filter.mp (hEq_t.symm ▸ Finset.mem_erase.mpr ⟨hzt, hzR⟩)).2
      · exact absurd rfl hab
    have hxz_adj : G.Adj x z := hOtherAdj x hxR z hzR hxz (by simp [hyz.symm]) (by simp [hxy])
    have hxt_adj : G.Adj x t := hOtherAdj x hxR t htR hxt (by simp [hyt.symm]) (by simp [hxy])
    have hyz_adj : G.Adj y z := hOtherAdj y hyR z hzR hyz (by simp [hxy.symm]) (by simp [hxz.symm])
    have hyt_adj : G.Adj y t := hOtherAdj y hyR t htR hyt (by simp [hxy.symm]) (by simp [hxt.symm])
    have hzt_adj : G.Adj z t := hOtherAdj z hzR t htR hzt (by simp [hxz.symm]) (by simp [hyz.symm])
    have hEz2 : (nbrsIn G N z).card = 2 := hdegRN_eq z hzR
    have hEt2 : (nbrsIn G N t).card = 2 := hdegRN_eq t htR
    have hDisj_xy : Disjoint (nbrsIn G N x) (nbrsIn G N y) :=
      disj_of_two_in_R x y z t hxy hzR htR hzt hxz_adj hyz_adj hxt_adj hyt_adj
    have hDisj_zt : Disjoint (nbrsIn G N z) (nbrsIn G N t) :=
      disj_of_two_in_R z t x y hzt hxR hyR hxy hxz_adj.symm hxt_adj.symm hyz_adj.symm hyt_adj.symm
    have hRestN : (N \ (nbrsIn G N z ∪ nbrsIn G N t)).card = 1 := by
      have hSub : nbrsIn G N z ∪ nbrsIn G N t ⊆ N :=
        Finset.union_subset (Finset.filter_subset _ N) (Finset.filter_subset _ N)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub,
        Finset.card_union_of_disjoint hDisj_zt, hEz2, hEt2]
      have : N.card = 5 := hd5
      omega
    have hex_sub : ∃ a ∈ ({x, y} : Finset (Fin 10)),
        nbrsIn G N a ⊆ nbrsIn G N z ∪ nbrsIn G N t := by
      by_contra hno
      have hx_hit : (nbrsIn G N x ∩ (N \ (nbrsIn G N z ∪ nbrsIn G N t))).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hno
        refine ⟨x, Finset.mem_insert_self x {y}, fun u hu => ?_⟩
        by_contra hnot
        have hmem : u ∈ nbrsIn G N x ∩ (N \ (nbrsIn G N z ∪ nbrsIn G N t)) :=
          Finset.mem_inter.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, hnot⟩⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty u hmem
      have hy_hit : (nbrsIn G N y ∩ (N \ (nbrsIn G N z ∪ nbrsIn G N t))).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hno
        refine ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self y), fun u hu => ?_⟩
        by_contra hnot
        have hmem : u ∈ nbrsIn G N y ∩ (N \ (nbrsIn G N z ∪ nbrsIn G N t)) :=
          Finset.mem_inter.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hu).1, hnot⟩⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty u hmem
      obtain ⟨ux, hux⟩ := hx_hit
      obtain ⟨uy, huy⟩ := hy_hit
      obtain ⟨u0, hEq0⟩ := Finset.card_eq_one.mp hRestN
      have hux0 : ux = u0 := Finset.mem_singleton.mp (hEq0 ▸ (Finset.mem_inter.mp hux).2)
      have huy0 : uy = u0 := Finset.mem_singleton.mp (hEq0 ▸ (Finset.mem_inter.mp huy).2)
      exact Finset.disjoint_left.mp hDisj_xy
        (hux0 ▸ (Finset.mem_inter.mp hux).1) (huy0 ▸ (Finset.mem_inter.mp huy).1)
    obtain ⟨a, ha_mem, ha_sub⟩ := hex_sub
    have haR : a ∈ R := by
      rcases Finset.mem_insert.mp ha_mem with rfl | h
      · exact hxR
      · rw [Finset.mem_singleton] at h; subst h; exact hyR
    have haz_adj : G.Adj a z := by
      rcases Finset.mem_insert.mp ha_mem with rfl | h
      · exact hxz_adj
      · rw [Finset.mem_singleton] at h; subst h; exact hyz_adj
    have hat_adj : G.Adj a t := by
      rcases Finset.mem_insert.mp ha_mem with rfl | h
      · exact hxt_adj
      · rw [Finset.mem_singleton] at h; subst h; exact hyt_adj
    have haz : a ≠ z := G.ne_of_adj haz_adj
    have hat : a ≠ t := G.ne_of_adj hat_adj
    have hEa2 : (nbrsIn G N a).card = 2 := hdegRN_eq a haR
    have hEa_ne_Ez : nbrsIn G N a ≠ nbrsIn G N z := by
      intro hEq
      obtain ⟨u₁, u₂, hu12, hEaPair⟩ := Finset.card_eq_two.mp hEa2
      have hu1a : u₁ ∈ nbrsIn G N a := hEaPair ▸ Finset.mem_insert_self u₁ {u₂}
      have hu2a : u₂ ∈ nbrsIn G N a := hEaPair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
      have hu1z : u₁ ∈ nbrsIn G N z := hEq ▸ hu1a
      have hu2z : u₂ ∈ nbrsIn G N z := hEq ▸ hu2a
      have htu1 : t ≠ u₁ := fun h => (Finset.mem_sdiff.mp htR).2 (h ▸ (Finset.mem_filter.mp hu1a).1)
      have htu2 : t ≠ u₂ := fun h => (Finset.mem_sdiff.mp htR).2 (h ▸ (Finset.mem_filter.mp hu2a).1)
      exact no_k23 a z t u₁ u₂ haz htu1 htu2 hu12 hat_adj hzt_adj
        (Finset.mem_filter.mp hu1a).2 (Finset.mem_filter.mp hu1z).2
        (Finset.mem_filter.mp hu2a).2 (Finset.mem_filter.mp hu2z).2
    have hEa_ne_Et : nbrsIn G N a ≠ nbrsIn G N t := by
      intro hEq
      obtain ⟨u₁, u₂, hu12, hEaPair⟩ := Finset.card_eq_two.mp hEa2
      have hu1a : u₁ ∈ nbrsIn G N a := hEaPair ▸ Finset.mem_insert_self u₁ {u₂}
      have hu2a : u₂ ∈ nbrsIn G N a := hEaPair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
      have hu1t : u₁ ∈ nbrsIn G N t := hEq ▸ hu1a
      have hu2t : u₂ ∈ nbrsIn G N t := hEq ▸ hu2a
      have hzu1 : z ≠ u₁ := fun h => (Finset.mem_sdiff.mp hzR).2 (h ▸ (Finset.mem_filter.mp hu1a).1)
      have hzu2 : z ≠ u₂ := fun h => (Finset.mem_sdiff.mp hzR).2 (h ▸ (Finset.mem_filter.mp hu2a).1)
      exact no_k23 a t z u₁ u₂ hat hzu1 hzu2 hu12 haz_adj hzt_adj.symm
        (Finset.mem_filter.mp hu1a).2 (Finset.mem_filter.mp hu1t).2
        (Finset.mem_filter.mp hu2a).2 (Finset.mem_filter.mp hu2t).2
    obtain ⟨u₁, u₂, hu12, hEaPair⟩ := Finset.card_eq_two.mp hEa2
    have hu1_in : u₁ ∈ nbrsIn G N a := hEaPair ▸ Finset.mem_insert_self u₁ {u₂}
    have hu2_in : u₂ ∈ nbrsIn G N a := hEaPair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
    have hsplit : (u₁ ∈ nbrsIn G N z ∧ u₂ ∈ nbrsIn G N t) ∨
        (u₂ ∈ nbrsIn G N z ∧ u₁ ∈ nbrsIn G N t) := by
      rcases Finset.mem_union.mp (ha_sub hu1_in) with h1z | h1t <;>
      rcases Finset.mem_union.mp (ha_sub hu2_in) with h2z | h2t
      · exfalso; apply hEa_ne_Ez
        refine Finset.eq_of_subset_of_card_le ?_ (by omega)
        intro u hu
        rw [hEaPair, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      · exact Or.inl ⟨h1z, h2t⟩
      · exact Or.inr ⟨h2z, h1t⟩
      · exfalso; apply hEa_ne_Et
        refine Finset.eq_of_subset_of_card_le ?_ (by omega)
        intro u hu
        rw [hEaPair, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
    have hFinal : ∀ wz wt : Fin 10, wz ≠ wt → wz ∈ nbrsIn G N a → wt ∈ nbrsIn G N a →
        wz ∈ nbrsIn G N z → wt ∈ nbrsIn G N t → False := by
      intro wz wt hwzt hwza hwta hwzz hwtt
      have hwzN : wz ∈ N := (Finset.mem_filter.mp hwza).1
      have hwtN : wt ∈ N := (Finset.mem_filter.mp hwta).1
      have hwz_adj_wt : G.Adj wz wt :=
        hPairAdj a haR wz hwzN wt hwtN hwzt (Finset.mem_filter.mp hwza).2 (Finset.mem_filter.mp hwta).2
      have hwz_ne_t : wz ≠ t := fun h => (Finset.mem_sdiff.mp htR).2 (h ▸ hwzN)
      have ha_ne_wt : a ≠ wt := fun h => (Finset.mem_sdiff.mp haR).2 (h ▸ hwtN)
      have hz_ne_wt : z ≠ wt := fun h => (Finset.mem_sdiff.mp hzR).2 (h ▸ hwtN)
      exact no_k23 wz t a z wt hwz_ne_t haz ha_ne_wt hz_ne_wt
        (Finset.mem_filter.mp hwza).2.symm hat_adj.symm
        (Finset.mem_filter.mp hwzz).2.symm hzt_adj.symm
        hwz_adj_wt (Finset.mem_filter.mp hwtt).2
    rcases hsplit with ⟨h1z, h2t⟩ | ⟨h2z, h1t⟩
    · exact hFinal u₁ u₂ hu12 hu1_in hu2_in h1z h2t
    · exact hFinal u₂ u₁ hu12.symm hu2_in hu1_in h2z h1t

/-- Upper bound `R_2(K_{2,3}) ≤ 10` via Turán decoupling (`2 * 22 = 44 < 45 = C(10, 2)`). -/
theorem ramseyProp_2_2_3_10 : RamseyProp 2 2 3 10 :=
  ramseyProp_of_turan (E := 22) (fun G _ hfree => turan_10_k23 G hfree) (by decide)

/-- **Exact Value:** `R_2(K_{2,3}) = 10`. -/
theorem isBipartiteRamsey_2_2_3 : IsBipartiteRamsey 2 2 3 10 :=
  (isBipartiteRamsey_iff_ramseyProp_and_avoiding_pred (by omega : 1 ≤ 10)).mpr
    ⟨ramseyProp_2_2_3_10, hasAvoidingColoring_2_2_3_9⟩

end Erdos558
