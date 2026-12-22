module

public import Erdos195.Basic
public import Erdos195.ForcedDigraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — Structural Obstructions & Anti-Traps

This module formalizes four major structural obstruction theorems from the Erdős #195
Living Knowledge Graph:

1. **No Translation-Invariant Probability Measure on `L_ω(ℤ)`**
   (`stone-space-orbit-closure-obstruction`):
   - `no_invariant_prob_measure_of_equivariant_int`: No `ℤ`-invariant probability measure exists
     on any measurable space admitting a measurable `ℤ`-equivariant map to `ℤ`.
   - `no_translation_invariant_prob_measure_on_equiv`: Specialization to `ℕ ≃ ℤ` under
     `f ↦ f + c` via the minimum map `f ↦ f 0`.
   - `measurable_minElem_sikora` & `no_translation_invariant_prob_measure_on_omegaOrders`:
     Specialization to `{r : ℤ → ℤ → Prop // IsOmegaOrder r}` equipped with any measurable
     structure containing Sikora's basic clopen cylinders `{r | r x y}`.

2. **Rosales Safe-Completion Obstructions & 3-AP-Free Parity Rigidity**
   (`rosales-2026-safe-completion-obstructions`, `marquez-2026-two-ray-no-cross`):
   - `rosales_extremum_trap` & `rosales_no_safe_enumeration`: Rosales Theorem 1 (2026) —
     any 3-AP-free order on `ℤ` satisfying the 4-AP comparison identity with a minimum `a₀`
     traps every safe extension of a prefix containing `a₀` inside `[M⁻, M⁺]`.
   - `rosales_parity_block_reflection`: Rosales Theorem 3 (2026) — even for trap-free
     alternating 2-adic orders (odd-before-even), parity-block extensions `Q = P ++ O ++ E`
     fail the reflection squeeze whenever `B₁ < B₂`.
   - `threeAPFree_adjacent_parity_lock`, `threeAPFree_ray_parity_separation`, and
     `threeAPFree_int_parity_separation`: Every 3-AP-free strict linear order on `ℤ` separates
     all evens from all odds (and separates all `e, o ≥ K` with `e < o` or `e ≤ 2o - K` on
     any ray `[K, ∞)`), yielding `no_threeAPFree_tail_of_parity_conflict`.

3. **Full Van der Waerden's Theorem & Finite Monotone-Curve / Grid-Class Obstruction**
   (`geom-grid-class-obstruction`):
   - `van_der_waerden`: Complete self-contained proof of van der Waerden's theorem for all
     `k, r ≥ 1`.
   - `no_finite_monotone_cover`: No monotone-`k`-AP-free bijection `f : ℕ ≃ ℤ` can have `ℤ`
     covered by finitely many subsets on each of which `f.symm` is monotone (increasing or
     decreasing); in particular no finite permutation grid class can host a 4-AP-free bijection.

4. **Automatic Pumping Bound for `b`-Automatic `ω`-Orders**
   (`buchi-automatic-omega-orders`):
   - `SyncDFA2`: Synchronous `Q`-state 2-tape DFA over `Option Σ × Option Σ` (with `none = #`).
   - `automatic_omega_order_pumping_bound`: Every `Q`-state synchronous 2-tape DFA recognizing
     an order-type-`ω` strict linear order on a canonical LSB-first numeration domain
     `L = {w : List Σ | w.getLast? ≠ some zero}` obeys `|y| ≥ |x| + Fintype.card Q → accepts M x y`.
-/

@[expose] public section

namespace Erdos195

/-! ## Section 1: No Translation-Invariant Probability Measure on `L_ω(ℤ)` -/

section MeasureObstruction

open MeasureTheory

/-- **General Equivariant Translation-Invariance No-Go Theorem**:
No `ℤ`-invariant probability measure `μ` can exist on a measurable space `Ω` that admits a
measurable `ℤ`-equivariant map `m : Ω → ℤ` (`m (T c ω) = m ω + c`). -/
theorem no_invariant_prob_measure_of_equivariant_int
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℤ → Ω → Ω) (m : Ω → ℤ)
    (hm : Measurable m)
    (hinv : ∀ (c : ℤ) (s : Set Ω), MeasurableSet s → μ (T c ⁻¹' s) = μ s)
    (heq : ∀ (c : ℤ) (ω : Ω), m (T c ω) = m ω + c) :
    False := by
  let A : ℤ → Set Ω := fun z => m ⁻¹' {z}
  have hA_meas : ∀ z : ℤ, MeasurableSet (A z) := fun z => hm (MeasurableSet.singleton z)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro z₁ z₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hA_union : (⋃ z : ℤ, A z) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨m ω, rfl⟩
  have hA_eq : ∀ z : ℤ, μ (A z) = μ (A 0) := by
    intro z
    have hpre : T z ⁻¹' A z = A 0 := by
      ext ω
      simp only [A, Set.mem_preimage, Set.mem_singleton_iff, heq]
      omega
    rw [← hinv z (A z) (hA_meas z), hpre]
  have htsum : (∑' z : ℤ, μ (A z)) = 1 := by
    rw [← measure_iUnion hA_disj hA_meas, hA_union, measure_univ]
  by_cases h0 : μ (A 0) = 0
  · have hzero : (∑' z : ℤ, μ (A z)) = 0 := by
      simp [hA_eq, h0]
    rw [hzero] at htsum
    exact zero_ne_one htsum
  · have hsum_le : ∀ n : ℕ, (n : ENNReal) * μ (A 0) ≤ 1 := by
      intro n
      let S : Finset ℤ := (Finset.range n).image Int.ofNat
      have hcard : S.card = n := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => Int.ofNat.inj h), Finset.card_range]
      have hfin : ∑ z ∈ S, μ (A z) ≤ ∑' z : ℤ, μ (A z) := ENNReal.sum_le_tsum S
      rw [htsum] at hfin
      have hconst : ∑ z ∈ S, μ (A z) = (n : ENNReal) * μ (A 0) := by
        calc ∑ z ∈ S, μ (A z)
            = ∑ _z ∈ S, μ (A 0) := Finset.sum_congr rfl (fun z _ => hA_eq z)
          _ = (S.card : ENNReal) * μ (A 0) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = (n : ENNReal) * μ (A 0) := by rw [hcard]
      rwa [← hconst]
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0 (by simp : (1 : ENNReal) ≠ ⊤)
    exact not_lt_of_ge (hsum_le n) hn

/-- **No Translation-Invariant Probability Measure on `ℕ ≃ ℤ`**:
Under the translation action `(T_c f)(n) = f n + c`, no probability measure on `ℕ ≃ ℤ`
(with any measurable structure making `f ↦ f 0` measurable) can be `ℤ`-invariant. -/
theorem no_translation_invariant_prob_measure_on_equiv
    [MeasurableSpace (ℕ ≃ ℤ)] (μ : Measure (ℕ ≃ ℤ)) [IsProbabilityMeasure μ]
    (hm : Measurable (fun f : ℕ ≃ ℤ => f 0))
    (hinv : ∀ (c : ℤ) (s : Set (ℕ ≃ ℤ)), MeasurableSet s →
      μ ((fun f : ℕ ≃ ℤ => f.trans (Equiv.addRight c)) ⁻¹' s) = μ s) :
    False :=
  no_invariant_prob_measure_of_equivariant_int μ
    (fun c f => f.trans (Equiv.addRight c))
    (fun f => f 0) hm hinv (fun _ _ => rfl)

/-- A strict linear order `r` on `ℤ` has order type `ω` iff it is irreflexive, transitive,
trichotomous, and every integer has finitely many `r`-predecessors. -/
structure IsOmegaOrder (r : ℤ → ℤ → Prop) : Prop where
  irrefl : ∀ x : ℤ, ¬ r x x
  trans : ∀ x y z : ℤ, r x y → r y z → r x z
  trichot : ∀ x y : ℤ, x = y ∨ r x y ∨ r y x
  fin_pred : ∀ x : ℤ, {y : ℤ | r y x}.Finite

/-- The space `L_ω(ℤ)` of order-type-`ω` strict linear orders on `ℤ`. -/
abbrev OmegaOrderZ : Type := {r : ℤ → ℤ → Prop // IsOmegaOrder r}

/-- Translation action `(T_c r)(x, y) ↔ r (x - c) (y - c)` on `L_ω(ℤ)`. -/
def shiftOmegaOrder (c : ℤ) (r : OmegaOrderZ) : OmegaOrderZ :=
  ⟨fun x y => r.1 (x - c) (y - c),
   { irrefl := fun x => r.2.irrefl (x - c)
     trans := fun x y z h1 h2 => r.2.trans _ _ _ h1 h2
     trichot := fun x y => by
       rcases r.2.trichot (x - c) (y - c) with h | h | h
       · left; omega
       · right; left; exact h
       · right; right; exact h
     fin_pred := fun x => by
       have hsub : {y : ℤ | r.1 (y - c) (x - c)} = (fun z => z + c) '' {z : ℤ | r.1 z (x - c)} := by
         ext y
         simp only [Set.mem_image]
         constructor
         · intro hy; exact ⟨y - c, hy, by ring⟩
         · rintro ⟨z, hz, rfl⟩; simpa using hz
       rw [hsub]
       exact (r.2.fin_pred (x - c)).image _ }⟩

/-- Every order-type-`ω` strict linear order on `ℤ` has a unique minimum element. -/
theorem exists_min_of_isOmegaOrder {r : ℤ → ℤ → Prop} (hr : IsOmegaOrder r) :
    ∃ m : ℤ, ∀ y : ℤ, y ≠ m → r m y := by
  classical
  let S : Finset ℤ := (hr.fin_pred 0).toFinset ∪ {0}
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_union_right _ (Finset.mem_singleton_self 0)⟩
  have hmin : ∀ (T : Finset ℤ), T.Nonempty → ∃ m ∈ T, ∀ y ∈ T, y ≠ m → r m y := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a U ha ih =>
      intro _
      by_cases hU : U.Nonempty
      · obtain ⟨m, hmU, hm_min⟩ := ih hU
        have ham : a ≠ m := fun h => ha (h ▸ hmU)
        rcases hr.trichot a m with h | h | h
        · exact absurd h ham
        · refine ⟨a, Finset.mem_insert_self a U, fun y hy hya => ?_⟩
          have hyU : y ∈ U := (Finset.mem_insert.mp hy).resolve_left hya
          by_cases hym : y = m
          · exact hym ▸ h
          · exact hr.trans a m y h (hm_min y hyU hym)
        · refine ⟨m, Finset.mem_insert_of_mem hmU, fun y hy hym => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hyU
          · exact h
          · exact hm_min y hyU hym
      · rw [Finset.not_nonempty_iff_eq_empty] at hU
        subst hU
        exact ⟨a, Finset.mem_singleton_self a, fun y hy hya =>
          absurd (Finset.mem_singleton.mp hy) hya⟩
  obtain ⟨m, hmS, hm_min⟩ := hmin S hS_ne
  refine ⟨m, fun y hym => ?_⟩
  by_cases hyS : y ∈ S
  · exact hm_min y hyS hym
  · have hy_ne0 : y ≠ 0 := fun h => hyS (h ▸ Finset.mem_union_right _ (Finset.mem_singleton_self 0))
    have h0y : r 0 y := by
      rcases hr.trichot 0 y with h | h | h
      · exact absurd h.symm hy_ne0
      · exact h
      · exfalso
        exact hyS (Finset.mem_union_left _ ((hr.fin_pred 0).mem_toFinset.mpr h))
    by_cases hm0 : m = 0
    · exact hm0 ▸ h0y
    · have hm0_lt : r m 0 := hm_min 0 (Finset.mem_union_right _ (Finset.mem_singleton_self 0))
        (Ne.symm hm0)
      exact hr.trans m 0 y hm0_lt h0y

/-- The unique minimum element `m(r) ∈ ℤ` of an order-type-`ω` linear order `r ∈ L_ω(ℤ)`. -/
noncomputable def minElem (r : OmegaOrderZ) : ℤ :=
  (exists_min_of_isOmegaOrder r.2).choose

theorem minElem_lt (r : OmegaOrderZ) {y : ℤ} (hy : y ≠ minElem r) : r.1 (minElem r) y :=
  (exists_min_of_isOmegaOrder r.2).choose_spec y hy

theorem minElem_eq_iff (r : OmegaOrderZ) (z : ℤ) :
    minElem r = z ↔ ∀ y : ℤ, y ≠ z → r.1 z y := by
  constructor
  · rintro rfl; exact fun y hy => minElem_lt r hy
  · intro hz
    by_contra hne
    have h1 := minElem_lt r (Ne.symm hne)
    have h2 := hz (minElem r) hne
    exact r.2.irrefl _ (r.2.trans _ _ _ h1 h2)

theorem minElem_shiftOmegaOrder (c : ℤ) (r : OmegaOrderZ) :
    minElem (shiftOmegaOrder c r) = minElem r + c := by
  rw [minElem_eq_iff]
  intro y hy
  change r.1 ((minElem r + c) - c) (y - c)
  have h1 : (minElem r + c) - c = minElem r := by ring
  rw [h1]
  exact minElem_lt r (by omega)

/-- **Sikora Borel Measurability of `minElem`**: Under any measurable structure on `L_ω(ℤ)`
for which the basic Sikora cylinders `{r | r x y}` are measurable, `minElem : L_ω(ℤ) → ℤ` is
measurable (as each fiber `{r | minElem r = z}` is a countable intersection of cylinders). -/
theorem measurable_minElem_sikora [MeasurableSpace OmegaOrderZ]
    (hcyl : ∀ x y : ℤ, MeasurableSet {r : OmegaOrderZ | r.1 x y}) :
    Measurable minElem := by
  intro s _
  have hs : minElem ⁻¹' s = ⋃ z ∈ s, minElem ⁻¹' {z} := by
    ext r; simp
  rw [hs]
  apply MeasurableSet.biUnion (Set.to_countable s)
  intro z _
  have hfib : minElem ⁻¹' {z} = ⋂ y : ℤ, if y = z then Set.univ else {r : OmegaOrderZ | r.1 z y} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, minElem_eq_iff]
    constructor
    · intro h y
      split_ifs with hy
      · trivial
      · exact h y hy
    · intro h y hy
      have := h y
      simpa [hy] using this
  rw [hfib]
  apply MeasurableSet.iInter
  intro y
  split_ifs
  · exact MeasurableSet.univ
  · exact hcyl z y

/-- **Stone-Space Furstenberg No-Go Theorem (`stone-space-orbit-closure-obstruction`)**:
There exists NO `ℤ`-invariant probability measure on `L_ω(ℤ)` for any measurable space making
Sikora's basic clopen cylinders `{r | r x y}` measurable. -/
theorem no_translation_invariant_prob_measure_on_omegaOrders
    [MeasurableSpace OmegaOrderZ] (μ : Measure OmegaOrderZ) [IsProbabilityMeasure μ]
    (hcyl : ∀ x y : ℤ, MeasurableSet {r : OmegaOrderZ | r.1 x y})
    (hinv : ∀ (c : ℤ) (s : Set OmegaOrderZ), MeasurableSet s →
      μ (shiftOmegaOrder c ⁻¹' s) = μ s) :
    False :=
  no_invariant_prob_measure_of_equivariant_int μ shiftOmegaOrder minElem
    (measurable_minElem_sikora hcyl) hinv minElem_shiftOmegaOrder

end MeasureObstruction

/-! ## Section 2: Rosales Safe-Completion Obstructions & 3-AP-Free Parity Rigidity -/

/-- Completed order `C_lt(P)` placing a finite prefix `P` first (in list order) followed by
`ℤ \ P` ordered by `lt`. -/
def completedOrder (lt : ℤ → ℤ → Prop) (P : List ℤ) (x y : ℤ) : Prop :=
  if x ∈ P then
    if y ∈ P then P.idxOf x < P.idxOf y else True
  else
    if y ∈ P then False else lt x y

/-- A finite duplicate-free prefix `P` is `lt`-safe if `C_lt(P)` avoids all monotone 4-APs. -/
def IsSafe (lt : ℤ → ℤ → Prop) (P : List ℤ) : Prop :=
  P.Nodup ∧ ∀ a d : ℤ, d ≠ 0 →
    ¬ (completedOrder lt P a (a + d) ∧
       completedOrder lt P (a + d) (a + 2 * d) ∧
       completedOrder lt P (a + 2 * d) (a + 3 * d))

/-- **Rosales Theorem 1 (Extremum Trap, Dec 2026)**:
Let `lt` satisfy the 4-AP comparison identity `lt a b ↔ lt (2b - a) (3b - 2a)` and have a
minimum element `a₀` (`∀ x ≠ a₀, lt a₀ x`). If a finite prefix `P` contains `a₀` and every
entry of `P` at or before `a₀` lies in `[M_lo, M_hi]`, then EVERY `lt`-safe extension
`Q = P ++ W` is completely trapped inside `[M_lo, M_hi]`. -/
theorem rosales_extremum_trap {lt : ℤ → ℤ → Prop}
    (hcomp : ∀ a b : ℤ, lt a b ↔ lt (2 * b - a) (3 * b - 2 * a))
    {a₀ M_lo M_hi : ℤ}
    (hmin : ∀ x : ℤ, x ≠ a₀ → lt a₀ x)
    {P W : List ℤ} (ha₀P : a₀ ∈ P)
    (hB : ∀ x ∈ P, P.idxOf x ≤ P.idxOf a₀ → M_lo ≤ x ∧ x ≤ M_hi)
    (hsafe : IsSafe lt (P ++ W)) :
    ∀ x ∈ P ++ W, M_lo ≤ x ∧ x ≤ M_hi := by
  set Q := P ++ W
  have ha₀_bd : M_lo ≤ a₀ ∧ a₀ ≤ M_hi := hB a₀ ha₀P le_rfl
  have ha₀Q : a₀ ∈ Q := List.mem_append_left W ha₀P
  have hQ_ne : Q.toFinset.Nonempty := ⟨a₀, List.mem_toFinset.mpr ha₀Q⟩
  have hidx_append : ∀ y ∈ P, Q.idxOf y = P.idxOf y := fun y hy => List.idxOf_append_of_mem hy
  have hlt_Q_of_outside : ∀ x ∈ Q, ¬ (M_lo ≤ x ∧ x ≤ M_hi) → Q.idxOf a₀ < Q.idxOf x := by
    intro x hxQ hout
    by_cases hxP : x ∈ P
    · rw [hidx_append a₀ ha₀P, hidx_append x hxP]
      by_contra hle
      push Not at hle
      exact hout (hB x hxP hle)
    · have ha₀_lt : P.idxOf a₀ < P.length := List.idxOf_lt_length_of_mem ha₀P
      have hx_ge : P.length ≤ Q.idxOf x := by
        rw [List.idxOf_append_of_notMem hxP]
        omega
      rw [hidx_append a₀ ha₀P]
      omega
  have hmax_le : Q.toFinset.max' hQ_ne ≤ M_hi := by
    set x := Q.toFinset.max' hQ_ne
    by_contra hgt
    push Not at hgt
    have hxQ : x ∈ Q := List.mem_toFinset.mp (Finset.max'_mem _ hQ_ne)
    have hidx : Q.idxOf a₀ < Q.idxOf x := hlt_Q_of_outside x hxQ (by omega)
    have hax : a₀ < x := by omega
    have hc_not : 2 * x - a₀ ∉ Q := fun h => by
      have hle := Finset.le_max' Q.toFinset (2 * x - a₀) (List.mem_toFinset.mpr h)
      omega
    have hd_not : 3 * x - 2 * a₀ ∉ Q := fun h => by
      have hle := Finset.le_max' Q.toFinset (3 * x - 2 * a₀) (List.mem_toFinset.mpr h)
      omega
    have hlt_cd : lt (2 * x - a₀) (3 * x - 2 * a₀) := (hcomp a₀ x).mp (hmin x (by omega))
    have e1 : a₀ + (x - a₀) = x := by ring
    have e2 : a₀ + 2 * (x - a₀) = 2 * x - a₀ := by ring
    have e3 : a₀ + 3 * (x - a₀) = 3 * x - 2 * a₀ := by ring
    apply hsafe.2 a₀ (x - a₀) (by omega)
    rw [e1, e2, e3]
    refine ⟨?_, ?_, ?_⟩
    · simp [completedOrder, ha₀Q, hxQ, hidx]
    · simp [completedOrder, hxQ, hc_not]
    · simp [completedOrder, hc_not, hd_not, hlt_cd]
  have hmin_ge : M_lo ≤ Q.toFinset.min' hQ_ne := by
    set x := Q.toFinset.min' hQ_ne
    by_contra hlt
    push Not at hlt
    have hxQ : x ∈ Q := List.mem_toFinset.mp (Finset.min'_mem _ hQ_ne)
    have hidx : Q.idxOf a₀ < Q.idxOf x := hlt_Q_of_outside x hxQ (by omega)
    have hxa : x < a₀ := by omega
    have hc_not : 2 * x - a₀ ∉ Q := fun h => by
      have hge := Finset.min'_le Q.toFinset (2 * x - a₀) (List.mem_toFinset.mpr h)
      omega
    have hd_not : 3 * x - 2 * a₀ ∉ Q := fun h => by
      have hge := Finset.min'_le Q.toFinset (3 * x - 2 * a₀) (List.mem_toFinset.mpr h)
      omega
    have hlt_cd : lt (2 * x - a₀) (3 * x - 2 * a₀) := (hcomp a₀ x).mp (hmin x (by omega))
    have e1 : a₀ + (x - a₀) = x := by ring
    have e2 : a₀ + 2 * (x - a₀) = 2 * x - a₀ := by ring
    have e3 : a₀ + 3 * (x - a₀) = 3 * x - 2 * a₀ := by ring
    apply hsafe.2 a₀ (x - a₀) (by omega)
    rw [e1, e2, e3]
    refine ⟨?_, ?_, ?_⟩
    · simp [completedOrder, ha₀Q, hxQ, hidx]
    · simp [completedOrder, hxQ, hc_not]
    · simp [completedOrder, hc_not, hd_not, hlt_cd]
  intro x hxQ
  exact ⟨le_trans hmin_ge (Finset.min'_le _ _ (List.mem_toFinset.mpr hxQ)),
         le_trans (Finset.le_max' _ _ (List.mem_toFinset.mpr hxQ)) hmax_le⟩

/-- **Rosales Corollary**: Under the hypotheses of Theorem 1, no sequence of `lt`-safe extensions
of a prefix containing `a₀` can cover all of `ℤ`. -/
theorem rosales_no_safe_enumeration {lt : ℤ → ℤ → Prop}
    (hcomp : ∀ a b : ℤ, lt a b ↔ lt (2 * b - a) (3 * b - 2 * a))
    {a₀ : ℤ} (hmin : ∀ x : ℤ, x ≠ a₀ → lt a₀ x)
    (P : List ℤ) (ha₀P : a₀ ∈ P) :
    ∃ z : ℤ, ∀ W : List ℤ, IsSafe lt (P ++ W) → z ∉ P ++ W := by
  have hP_ne : P.toFinset.Nonempty := ⟨a₀, List.mem_toFinset.mpr ha₀P⟩
  let M_lo := P.toFinset.min' hP_ne
  let M_hi := P.toFinset.max' hP_ne
  refine ⟨M_hi + 1, fun W hsafe hmem => ?_⟩
  have hB : ∀ x ∈ P, P.idxOf x ≤ P.idxOf a₀ → M_lo ≤ x ∧ x ≤ M_hi := fun x hx _ =>
    ⟨Finset.min'_le _ _ (List.mem_toFinset.mpr hx),
     Finset.le_max' _ _ (List.mem_toFinset.mpr hx)⟩
  have hbd := rosales_extremum_trap hcomp hmin ha₀P hB hsafe (M_hi + 1) hmem
  omega

/-- **Rosales Theorem 3 (Parity-Block Reflection Obstruction, Dec 2026)**:
For ANY tail order `lt` placing all odd integers before all even integers (`odd_lt_even`),
no `lt`-safe parity-block extension `Q = P ++ O ++ E` (with `O` all odd, `E` all even,
`e₁, e₂ ∈ E`, `L ≤ P ≤ U`) can satisfy `max e₁ (2*e₁ - L) < min e₂ (2*e₂ - U)` if `P`
already contains at least one odd integer. -/
theorem rosales_parity_block_reflection {lt : ℤ → ℤ → Prop}
    (hodd_even : ∀ o e : ℤ, o % 2 ≠ 0 → e % 2 = 0 → lt o e)
    {P O E : List ℤ} {L U e₁ e₂ : ℤ}
    (hP_bd : ∀ x ∈ P, L ≤ x ∧ x ≤ U)
    (hP_odd : ∃ b ∈ P, b % 2 ≠ 0)
    (hO_odd : ∀ x ∈ O, x % 2 ≠ 0)
    (hE_even : ∀ e ∈ E, e % 2 = 0)
    (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E)
    (hE_min : ∀ e ∈ E, e₁ ≤ e) (hE_max : ∀ e ∈ E, e ≤ e₂)
    (hgap : max e₁ (2 * e₁ - L) < min e₂ (2 * e₂ - U))
    (hsafe : IsSafe lt (P ++ O ++ E)) :
    False := by
  set Q := P ++ O ++ E
  have hQ_nodup : Q.Nodup := hsafe.1
  have hidx_lt : ∀ x ∈ P ++ O, ∀ e ∈ E, Q.idxOf x < Q.idxOf e := by
    intro x hx e he
    have he_not : e ∉ P ++ O := by
      have hdisj := List.nodup_append.mp hQ_nodup
      intro hm
      exact hdisj.2.2 e hm e he rfl
    have h1 : Q.idxOf x = (P ++ O).idxOf x := List.idxOf_append_of_mem hx
    have h2 : Q.idxOf x < (P ++ O).length := h1 ▸ List.idxOf_lt_length_of_mem hx
    have h3 : (P ++ O).length ≤ Q.idxOf e := by
      rw [List.idxOf_append_of_notMem he_not]
      omega
    omega
  -- Key reflection lemma (*): for any odd x ∈ P ++ O and even e ∈ E,
  -- either 2e - x ∈ Q or 3e - 2x ∈ Q.
  have hrefl : ∀ x ∈ P ++ O, x % 2 ≠ 0 → ∀ e ∈ E, (2 * e - x) ∈ Q ∨ (3 * e - 2 * x) ∈ Q := by
    intro x hx hx_odd e he
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hc_not, hd_not⟩
    have he_ev : e % 2 = 0 := hE_even e he
    have hxQ : x ∈ Q := List.mem_append_left E hx
    have heQ : e ∈ Q := List.mem_append_right (P ++ O) he
    have hlt_xe : Q.idxOf x < Q.idxOf e := hidx_lt x hx e he
    have hlt_cd : lt (2 * e - x) (3 * e - 2 * x) :=
      hodd_even (2 * e - x) (3 * e - 2 * x) (by omega) (by omega)
    have e1 : x + (e - x) = e := by ring
    have e2 : x + 2 * (e - x) = 2 * e - x := by ring
    have e3 : x + 3 * (e - x) = 3 * e - 2 * x := by ring
    apply hsafe.2 x (e - x) (by omega)
    rw [e1, e2, e3]
    refine ⟨?_, ?_, ?_⟩
    · simp [completedOrder, hxQ, heQ, hlt_xe]
    · simp [completedOrder, heQ, hc_not]
    · simp [completedOrder, hc_not, hd_not, hlt_cd]
  set B₁ := max e₁ (2 * e₁ - L)
  set B₂ := min e₂ (2 * e₂ - U)
  have hO_empty : O = [] := by
    by_contra hOne
    have hO_ne : O.toFinset.Nonempty := by
      rcases List.exists_mem_of_ne_nil O hOne with ⟨x, hx⟩
      exact ⟨x, List.mem_toFinset.mpr hx⟩
    set xmin := O.toFinset.min' hO_ne
    set xmax := O.toFinset.max' hO_ne
    have hxmin_mem : xmin ∈ O := List.mem_toFinset.mp (Finset.min'_mem _ hO_ne)
    have hxmax_mem : xmax ∈ O := List.mem_toFinset.mp (Finset.max'_mem _ hO_ne)
    have hxmin_le : xmin ≤ xmax := Finset.min'_le _ _ (List.mem_toFinset.mpr hxmax_mem)
    have hbound_hi : xmax > B₁ → xmin + xmax ≤ 2 * e₁ := by
      intro hgt
      have hr := hrefl xmax (List.mem_append_right P hxmax_mem) (hO_odd xmax hxmax_mem) e₁ he₁
      rcases hr with hc | hd
      · rcases List.mem_append.mp hc with hPO | hE
        · rcases List.mem_append.mp hPO with hP | hO
          · have := (hP_bd _ hP).1; omega
          · have := Finset.min'_le O.toFinset _ (List.mem_toFinset.mpr hO); omega
        · have := hE_even _ hE; have := hO_odd xmax hxmax_mem; omega
      · rcases List.mem_append.mp hd with hPO | hE
        · rcases List.mem_append.mp hPO with hP | hO
          · have := (hP_bd _ hP).1; omega
          · have := hO_odd _ hO; have := hE_even e₁ he₁; omega
        · have := hE_min _ hE; omega
    have hbound_lo : xmin < B₂ → 2 * e₂ ≤ xmin + xmax := by
      intro hlt
      have hr := hrefl xmin (List.mem_append_right P hxmin_mem) (hO_odd xmin hxmin_mem) e₂ he₂
      rcases hr with hc | hd
      · rcases List.mem_append.mp hc with hPO | hE
        · rcases List.mem_append.mp hPO with hP | hO
          · have := (hP_bd _ hP).2; omega
          · have := Finset.le_max' O.toFinset _ (List.mem_toFinset.mpr hO); omega
        · have := hE_even _ hE; have := hO_odd xmin hxmin_mem; omega
      · rcases List.mem_append.mp hd with hPO | hE
        · rcases List.mem_append.mp hPO with hP | hO
          · have := (hP_bd _ hP).2; omega
          · have := hO_odd _ hO; have := hE_even e₂ he₂; omega
        · have := hE_max _ hE; omega
    by_cases h1 : xmax > B₁
    · by_cases h2 : xmin < B₂
      · have := hbound_hi h1; have := hbound_lo h2; omega
      · omega
    · have h2 : xmin < B₂ := by omega
      have := hbound_lo h2
      omega
  -- Now O = [], so the odd element b ∈ P triggers a violation with e₁ or e₂.
  obtain ⟨b, hbP, hb_odd⟩ := hP_odd
  have hb_bd := hP_bd b hbP
  by_cases hb1 : B₁ < b
  · have hr := hrefl b (List.mem_append_left O hbP) hb_odd e₁ he₁
    rcases hr with hc | hd
    · rcases List.mem_append.mp hc with hPO | hE
      · rcases List.mem_append.mp hPO with hP | hO
        · have := (hP_bd _ hP).1; omega
        · rw [hO_empty] at hO; cases hO
      · have := hE_even _ hE; omega
    · rcases List.mem_append.mp hd with hPO | hE
      · rcases List.mem_append.mp hPO with hP | hO
        · have := (hP_bd _ hP).1; omega
        · rw [hO_empty] at hO; cases hO
      · have := hE_min _ hE; omega
  · have hb2 : b < B₂ := by omega
    have hr := hrefl b (List.mem_append_left O hbP) hb_odd e₂ he₂
    rcases hr with hc | hd
    · rcases List.mem_append.mp hc with hPO | hE
      · rcases List.mem_append.mp hPO with hP | hO
        · have := (hP_bd _ hP).2; omega
        · rw [hO_empty] at hO; cases hO
      · have := hE_even _ hE; omega
    · rcases List.mem_append.mp hd with hPO | hE
      · rcases List.mem_append.mp hPO with hP | hO
        · have := (hP_bd _ hP).2; omega
        · rw [hO_empty] at hO; cases hO
      · have := hE_max _ hE; omega

/-- A strict linear order `R` on a domain `U ⊆ ℤ` that avoids all monotone 3-term APs. -/
structure ThreeAPFreeOrderOn (U : Set ℤ) (R : ℤ → ℤ → Prop) : Prop where
  irrefl : ∀ x ∈ U, ¬ R x x
  trans : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, R x y → R y z → R x z
  trichot : ∀ x ∈ U, ∀ y ∈ U, x = y ∨ R x y ∨ R y x
  no_3AP : ∀ a d : ℤ, d ≠ 0 → a ∈ U → a + d ∈ U → a + 2 * d ∈ U →
    ¬ (R a (a + d) ∧ R (a + d) (a + 2 * d))

/-- **Adjacent Parity Lock**: In any 3-AP-free strict linear order on `U`, whenever
`a, a + s, a + 2s, a + 3s ∈ U` (`s ≠ 0`), `R a (a + s)` forces `R (a + 2s) (a + 3s)` and
`R (a + s) a` forces `R (a + 3s) (a + 2s)`. -/
theorem threeAPFree_adjacent_parity_lock {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn U R) {a s : ℤ} (hs : s ≠ 0)
    (h0 : a ∈ U) (h1 : a + s ∈ U) (h2 : a + 2 * s ∈ U) (h3 : a + 3 * s ∈ U) :
    (R a (a + s) → R (a + 2 * s) (a + 3 * s)) ∧
    (R (a + s) a → R (a + 3 * s) (a + 2 * s)) := by
  constructor
  · intro h01
    have h21 : R (a + 2 * s) (a + s) := by
      rcases hR.trichot (a + s) h1 (a + 2 * s) h2 with heq | h12 | h21
      · omega
      · exact absurd ⟨h01, h12⟩ (hR.no_3AP a s hs h0 h1 h2)
      · exact h21
    rcases hR.trichot (a + 2 * s) h2 (a + 3 * s) h3 with heq | h23 | h32
    · omega
    · exact h23
    · exfalso
      have e1 : a + 3 * s + (-s) = a + 2 * s := by ring
      have e2 : a + 3 * s + 2 * (-s) = a + s := by ring
      exact hR.no_3AP (a + 3 * s) (-s) (by omega) h3 (e1.symm ▸ h2) (e2.symm ▸ h1)
        ⟨e1.symm ▸ h32, by rw [e1, e2]; exact h21⟩
  · intro h10
    have h12 : R (a + s) (a + 2 * s) := by
      rcases hR.trichot (a + s) h1 (a + 2 * s) h2 with heq | h12 | h21
      · omega
      · exact h12
      · exfalso
        have e1 : a + 2 * s + (-s) = a + s := by ring
        have e2 : a + 2 * s + 2 * (-s) = a := by ring
        exact hR.no_3AP (a + 2 * s) (-s) (by omega) h2 (e1.symm ▸ h1) (e2.symm ▸ h0)
          ⟨e1.symm ▸ h21, by rw [e1, e2]; exact h10⟩
    rcases hR.trichot (a + 2 * s) h2 (a + 3 * s) h3 with heq | h23 | h32
    · omega
    · exfalso
      have e1 : a + s + s = a + 2 * s := by ring
      have e2 : a + s + 2 * s = a + 3 * s := by ring
      exact hR.no_3AP (a + s) s hs h1 (e1.symm ▸ h2) (e2.symm ▸ h3)
        ⟨e1.symm ▸ h12, by rw [e1, e2]; exact h23⟩
    · exact h32

/-- Iterated Adjacent Parity Lock along a progression staying inside `U`. -/
private theorem threeAPFree_step_lock_iter {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn U R) {a s : ℤ} (hs : s ≠ 0) (m : ℕ)
    (hmem : ∀ k : ℕ, k ≤ 2 * m + 1 → a + (k : ℤ) * s ∈ U)
    (hbase : R (a + s) a) :
    R (a + ((2 * m + 1 : ℕ) : ℤ) * s) (a + ((2 * m : ℕ) : ℤ) * s) := by
  induction m with
  | zero => simpa using hbase
  | succ t ih =>
    have hprev := ih (fun k hk => hmem k (by omega))
    have e0 : a + ((2 * t : ℕ) : ℤ) * s + s = a + ((2 * t + 1 : ℕ) : ℤ) * s := by push_cast; ring
    have e1 : a + ((2 * t : ℕ) : ℤ) * s + 2 * s = a + ((2 * (t + 1) : ℕ) : ℤ) * s := by
      push_cast; ring
    have e2 : a + ((2 * t : ℕ) : ℤ) * s + 3 * s = a + ((2 * (t + 1) + 1 : ℕ) : ℤ) * s := by
      push_cast; ring
    have hstep := (threeAPFree_adjacent_parity_lock hR hs
      (hmem (2 * t) (by omega))
      (e0 ▸ hmem (2 * t + 1) (by omega))
      (e1 ▸ hmem (2 * (t + 1)) (by omega))
      (e2 ▸ hmem (2 * (t + 1) + 1) (by omega))).2 (e0 ▸ hprev)
    rwa [e2, e1] at hstep

/-- **3-AP-Free Ray Parity Separation**: On any ray `[K, ∞) ⊆ U`, if a 3-AP-free strict linear
order `R` orders adjacent even-before-odd (`∀ x ≥ K, x % 2 = 0 → R x (x + 1)`), then for EVERY
even `e ≥ K` and odd `o ≥ K` with `2 * o - e ≥ K` (automatic whenever `e < o`!), we have `R e o`. -/
theorem threeAPFree_ray_parity_separation {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn U R) {K : ℤ} (hray : ∀ z : ℤ, K ≤ z → z ∈ U)
    (heo : ∀ x : ℤ, K ≤ x → x % 2 = 0 → R x (x + 1)) :
    ∀ e o : ℤ, K ≤ e → K ≤ o → K ≤ 2 * o - e → e % 2 = 0 → o % 2 ≠ 0 → R e o := by
  have hstep_strong : ∀ n : ℕ, ∀ e o : ℤ,
      (e - o).natAbs = n → K ≤ e → K ≤ o → K ≤ 2 * o - e → e % 2 = 0 → o % 2 ≠ 0 → R e o := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro e o hn heK hoK h2oe he_ev ho_odd
      have hne : e ≠ o := by omega
      have hn_odd : n % 2 = 1 := by omega
      by_cases hn1 : n = 1
      · have habs : |e - o| = 1 := by
          rw [← Int.natCast_natAbs, hn, hn1]
          rfl
        rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
        · -- e = o + 1, so o - 1 = e - 2 ≥ K (since 2*o - e = o - 1 ≥ K)
          have h1' : R (o - 1) o := by
            have := heo (o - 1) (by omega) (by omega)
            simpa [sub_add_cancel] using this
          rcases hR.trichot o (hray o hoK) e (hray e heK) with heq | hoe | heo'
          · omega
          · exfalso
            have e1 : (o - 1) + 1 = o := by ring
            have e2 : (o - 1) + 2 * 1 = e := by omega
            exact hR.no_3AP (o - 1) 1 (by omega) (hray _ (by omega))
              (e1.symm ▸ hray o hoK) (e2.symm ▸ hray e heK)
              ⟨e1.symm ▸ h1', by rw [e1, e2]; exact hoe⟩
          · exact heo'
        · -- o = e + 1
          have := heo e heK he_ev
          have ho_eq : o = e + 1 := by omega
          rwa [ho_eq]
      · set m : ℕ := (n - 1) / 2
        have hm_pos : 1 ≤ m := by omega
        have hn_eq : n = 2 * m + 1 := by omega
        set s : ℤ := if o < e then -2 else 2
        have hs_ne : s ≠ 0 := by unfold s; split_ifs <;> omega
        have hlast : e + ((2 * m + 1 : ℕ) : ℤ) * s = 2 * o - e := by
          unfold s
          split_ifs with hlt <;> push_cast <;> omega
        have hmem : ∀ k : ℕ, k ≤ 2 * m + 1 → e + (k : ℤ) * s ∈ U := by
          intro k hk
          apply hray
          unfold s
          split_ifs with hlt <;> omega
        rcases hR.trichot e (hray e heK) o (hray o hoK) with heq | heo' | hoe
        · exact absurd heq hne
        · exact heo'
        · exfalso
          have he1_lt_o : R (e + s) o := by
            apply ih ((e + s - o).natAbs) (by unfold s; split_ifs <;> omega) (e + s) o rfl
              (by unfold s; split_ifs <;> omega) hoK (by unfold s; split_ifs <;> omega)
              (by unfold s; split_ifs <;> omega) ho_odd
          have he1_lt_e : R (e + s) e :=
            hR.trans (e + s) (by simpa using hmem 1 (by omega)) o (hray o hoK) e (hray e heK) he1_lt_o hoe
          have h2m_lt_o : R (e + ((2 * m : ℕ) : ℤ) * s) o := by
            apply ih ((e + ((2 * m : ℕ) : ℤ) * s - o).natAbs)
              (by unfold s; split_ifs <;> push_cast <;> omega)
              (e + ((2 * m : ℕ) : ℤ) * s) o rfl
              (by unfold s; split_ifs <;> push_cast <;> omega) hoK
              (by unfold s; split_ifs <;> push_cast <;> omega)
              (by unfold s; split_ifs <;> push_cast <;> omega) ho_odd
          have ho_lt_last : R o (2 * o - e) := by
            rcases hR.trichot o (hray o hoK) (2 * o - e) (hray _ h2oe) with heq | hol | hlo
            · omega
            · exact hol
            · exfalso
              have e1 : (2 * o - e) + (e - o) = o := by ring
              have e2 : (2 * o - e) + 2 * (e - o) = e := by ring
              exact hR.no_3AP (2 * o - e) (e - o) (by omega) (hray _ h2oe)
                (e1.symm ▸ hray o hoK) (e2.symm ▸ hray e heK)
                ⟨e1.symm ▸ hlo, by rw [e1, e2]; exact hoe⟩
          have h2m_lt_last : R (e + ((2 * m : ℕ) : ℤ) * s) (e + ((2 * m + 1 : ℕ) : ℤ) * s) := by
            rw [hlast]
            exact hR.trans _ (hmem (2 * m) (by omega)) o (hray o hoK) _ (hray _ h2oe)
              h2m_lt_o ho_lt_last
          have hlock := threeAPFree_step_lock_iter hR hs_ne m hmem he1_lt_e
          exact hR.irrefl _ (hmem (2 * m) (by omega))
            (hR.trans _ (hmem (2 * m) (by omega)) _ (hmem (2 * m + 1) (by omega)) _
              (hmem (2 * m) (by omega)) h2m_lt_last hlock)
  intro e o heK hoK h2oe he_ev ho_odd
  exact hstep_strong (e - o).natAbs e o rfl heK hoK h2oe he_ev ho_odd

/-- **Global 3-AP-Free Parity Separation on `ℤ`**: Every 3-AP-free strict linear order `R` on
all of `ℤ` completely separates all even integers from all odd integers (either every even
precedes every odd, or every odd precedes every even). -/
theorem threeAPFree_int_parity_separation {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn Set.univ R) :
    (∀ e o : ℤ, e % 2 = 0 → o % 2 ≠ 0 → R e o) ∨
    (∀ e o : ℤ, e % 2 = 0 → o % 2 ≠ 0 → R o e) := by
  have hlock_all : ∀ x : ℤ, (R x (x + 1) ↔ R (x + 2) (x + 3)) := fun x => by
    constructor
    · exact (threeAPFree_adjacent_parity_lock hR (by omega : (1 : ℤ) ≠ 0)
        trivial trivial trivial trivial).1
    · intro h23
      rcases hR.trichot x trivial (x + 1) trivial with heq | hlt | hgt
      · omega
      · exact hlt
      · exfalso
        have h32 := (threeAPFree_adjacent_parity_lock hR (by omega : (1 : ℤ) ≠ 0)
          trivial trivial trivial trivial).2 hgt
        exact hR.irrefl _ trivial (hR.trans _ trivial _ trivial _ trivial h23 h32)
  have hparity_all : (∀ x : ℤ, x % 2 = 0 → R x (x + 1)) ∨ (∀ x : ℤ, x % 2 = 0 → R (x + 1) x) := by
    have hshift : ∀ t : ℤ, R 0 1 ↔ R (2 * t) (2 * t + 1) := fun t => by
      induction t using Int.induction_on with
      | zero => simp
      | succ k ih =>
        have e1 : 2 * ((k : ℤ) + 1) = 2 * (k : ℤ) + 2 := by ring
        have e2 : 2 * ((k : ℤ) + 1) + 1 = 2 * (k : ℤ) + 3 := by ring
        rw [e2, e1, ← hlock_all (2 * (k : ℤ))]
        exact ih
      | pred k ih =>
        have e1 : 2 * (-(k : ℤ) - 1) + 2 = 2 * (-(k : ℤ)) := by ring
        have e2 : 2 * (-(k : ℤ) - 1) + 3 = 2 * (-(k : ℤ)) + 1 := by ring
        rw [hlock_all (2 * (-(k : ℤ) - 1)), e1, e2]
        exact ih
    rcases hR.trichot 0 trivial 1 trivial with heq | h01 | h10
    · omega
    · left
      intro x hx
      have hx2 : x = 2 * (x / 2) := by omega
      rw [hx2]
      exact (hshift (x / 2)).mp h01
    · right
      intro x hx
      have hx2 : x = 2 * (x / 2) := by omega
      rcases hR.trichot x trivial (x + 1) trivial with heq | hlt | hgt
      · omega
      · exfalso
        rw [hx2] at hlt
        have h01 := (hshift (x / 2)).mpr hlt
        exact hR.irrefl 0 trivial (hR.trans 0 trivial 1 trivial 0 trivial h01 h10)
      · exact hgt
  rcases hparity_all with heo | hoe
  · left
    intro e o he ho
    let K : ℤ := min (min e o) (2 * o - e)
    exact threeAPFree_ray_parity_separation hR (fun _ _ => trivial) (fun x _ hx => heo x hx)
      e o (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_right _ _) he ho
  · right
    -- Apply to the dual order R^op, which is also 3-AP-free on Set.univ!
    have hRop : ThreeAPFreeOrderOn Set.univ (fun x y => R y x) :=
      { irrefl := fun x _ => hR.irrefl x trivial
        trans := fun x _ y _ z _ h1 h2 => hR.trans z trivial y trivial x trivial h2 h1
        trichot := fun x _ y _ => by
          rcases hR.trichot x trivial y trivial with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        no_3AP := fun a d hd _ _ _ ⟨h1, h2⟩ => by
          have e1 : (a + 2 * d) + (-d) = a + d := by ring
          have e2 : (a + 2 * d) + 2 * (-d) = a := by ring
          exact hR.no_3AP (a + 2 * d) (-d) (by omega) trivial trivial trivial
            ⟨e1.symm ▸ h2, by rw [e1, e2]; exact h1⟩ }
    intro e o he ho
    let K : ℤ := min (min e o) (2 * o - e)
    exact threeAPFree_ray_parity_separation hRop (fun _ _ => trivial) (fun x _ hx => hoe x hx)
      e o (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_right _ _) he ho

/-- **Ray Parity-Conflict Obstruction to 3-AP-Free Tail Completions**:
If a finite prefix `P_n` of `f` (bounded above by `K - 1`) induces BOTH an even→odd forced edge
`(e₁ → o₁)` with `K ≤ o₁ < e₁` (Wait: `o₁` odd, `e₁` even, `K ≤ e₁, o₁`, `o₁ < e₁` so `K ≤ 2*e₁ - o₁`)
AND an odd→even forced edge `(o₂ → e₂)` with `K ≤ e₂ < o₂` (so `K ≤ 2*o₂ - e₂`), then NO
3-AP-free strict linear order `R` on `U_n` can be 4-AP-free with `P_n`. -/
theorem no_threeAPFree_tail_of_parity_conflict {f : ℕ ≃ ℤ} {n : ℕ} {K : ℤ}
    (hray : ∀ z : ℤ, K ≤ z → inUnplaced f n z)
    {e₁ o₁ o₂ e₂ : ℤ}
    (he₁ : K ≤ e₁) (ho₁ : K ≤ o₁) (h1_lt : o₁ < e₁) (he₁_ev : e₁ % 2 = 0) (ho₁_odd : o₁ % 2 ≠ 0)
    (he₁_edge : ForcedEdge f n e₁ o₁)
    (ho₂ : K ≤ o₂) (he₂ : K ≤ e₂) (h2_lt : e₂ < o₂) (he₂_ev : e₂ % 2 = 0) (ho₂_odd : o₂ % 2 ≠ 0)
    (he₂_edge : ForcedEdge f n o₂ e₂)
    {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn {z : ℤ | inUnplaced f n z} R)
    (hcompat : ∀ y x : ℤ, ForcedEdge f n y x → R y x) :
    False := by
  -- On [K, ∞), adjacent pairs lock into either even-before-odd or odd-before-even.
  have hlock : ∀ x : ℤ, K ≤ x → (R x (x + 1) ↔ R (x + 2) (x + 3)) := fun x hx => by
    constructor
    · exact (threeAPFree_adjacent_parity_lock hR (by omega : (1 : ℤ) ≠ 0)
        (hray _ hx) (hray _ (by omega)) (hray _ (by omega)) (hray _ (by omega))).1
    · intro h23
      rcases hR.trichot x (hray _ hx) (x + 1) (hray _ (by omega)) with heq | hlt | hgt
      · omega
      · exact hlt
      · exfalso
        have h32 := (threeAPFree_adjacent_parity_lock hR (by omega : (1 : ℤ) ≠ 0)
          (hray _ hx) (hray _ (by omega)) (hray _ (by omega)) (hray _ (by omega))).2 hgt
        exact hR.irrefl _ (hray _ (by omega))
          (hR.trans _ (hray _ (by omega)) _ (hray _ (by omega)) _ (hray _ (by omega)) h23 h32)
  let K₀ : ℤ := if K % 2 = 0 then K else K + 1
  have hK₀_ge : K ≤ K₀ := by unfold K₀; split_ifs <;> omega
  have hK₀_le : K₀ ≤ K + 1 := by unfold K₀; split_ifs <;> omega
  have hK₀_ev : K₀ % 2 = 0 := by unfold K₀; split_ifs <;> omega
  have hstep_nat : ∀ t : ℕ, R K₀ (K₀ + 1) ↔ R (K₀ + 2 * (t : ℤ)) (K₀ + 2 * (t : ℤ) + 1) := by
    intro t
    induction t with
    | zero => simp
    | succ m ih =>
      have e1 : K₀ + 2 * ((m + 1 : ℕ) : ℤ) = (K₀ + 2 * (m : ℤ)) + 2 := by push_cast; ring
      have e2 : K₀ + 2 * ((m + 1 : ℕ) : ℤ) + 1 = (K₀ + 2 * (m : ℤ)) + 3 := by push_cast; ring
      rw [e2, e1, ← hlock (K₀ + 2 * (m : ℤ)) (by omega)]
      exact ih
  rcases hR.trichot K₀ (hray _ hK₀_ge) (K₀ + 1) (hray _ (by omega)) with heq | hlt | hgt
  · omega
  · -- Even-before-odd on [K, ∞): contradicts o₂ → e₂ since e₂ < o₂ ⇒ K ≤ 2*o₂ - e₂
    have heo : ∀ x : ℤ, K ≤ x → x % 2 = 0 → R x (x + 1) := by
      intro x hx hx_ev
      have hx_ge : K₀ ≤ x := by dsimp only [K₀]; split_ifs <;> omega
      have hx_eq : x = K₀ + 2 * (((x - K₀) / 2).toNat : ℤ) := by omega
      rw [hx_eq]
      exact (hstep_nat ((x - K₀) / 2).toNat).mp hlt
    have hsep := threeAPFree_ray_parity_separation hR hray heo e₂ o₂ he₂ ho₂ (by omega)
      he₂_ev ho₂_odd
    have hfor := hcompat o₂ e₂ he₂_edge
    exact hR.irrefl e₂ (hray _ he₂) (hR.trans e₂ (hray _ he₂) o₂ (hray _ ho₂) e₂ (hray _ he₂) hsep hfor)
  · -- Odd-before-even on [K, ∞): shift by +1 so R' x y := R (x - 1) (y - 1) has even-before-odd
    -- on [K + 1, ∞), contradicting e₁ → o₁ since o₁ < e₁.
    have hoe : ∀ x : ℤ, K ≤ x → x % 2 = 0 → R (x + 1) x := by
      intro x hx hx_ev
      have hx_ge : K₀ ≤ x := by dsimp only [K₀]; split_ifs <;> omega
      have hx_eq : x = K₀ + 2 * (((x - K₀) / 2).toNat : ℤ) := by omega
      rcases hR.trichot x (hray _ hx) (x + 1) (hray _ (by omega)) with heq | h1 | h2
      · omega
      · exfalso
        rw [hx_eq] at h1
        have hlt' := (hstep_nat ((x - K₀) / 2).toNat).mpr h1
        exact hR.irrefl _ (hray _ hK₀_ge)
          (hR.trans _ (hray _ hK₀_ge) _ (hray _ (by omega)) _ (hray _ hK₀_ge) hlt' hgt)
      · exact h2
    have hR' : ThreeAPFreeOrderOn {z : ℤ | inUnplaced f n (z - 1)} (fun x y => R (x - 1) (y - 1)) :=
      { irrefl := fun x hx => hR.irrefl (x - 1) hx
        trans := fun x hx y hy z hz h1 h2 => hR.trans (x - 1) hx (y - 1) hy (z - 1) hz h1 h2
        trichot := fun x hx y hy => by
          rcases hR.trichot (x - 1) hx (y - 1) hy with h | h | h
          · left; omega
          · right; left; exact h
          · right; right; exact h
        no_3AP := fun a d hd h0 h1 h2 ⟨h12, h23⟩ => by
          have e1 : (a - 1) + d = a + d - 1 := by ring
          have e2 : (a - 1) + 2 * d = a + 2 * d - 1 := by ring
          exact hR.no_3AP (a - 1) d hd h0 (e1.symm ▸ h1) (e2.symm ▸ h2)
            ⟨e1.symm ▸ h12, by rw [e1, e2]; exact h23⟩ }
    have heo' : ∀ x : ℤ, K + 2 ≤ x → x % 2 = 0 → R (x - 1) ((x + 1) - 1) := by
      intro x hx hx_ev
      have h1 := hoe (x - 2) (by omega) (by omega)
      have h1' : R (x - 1) (x - 2) := by simpa [show x - 2 + 1 = x - 1 by ring] using h1
      rcases hR.trichot (x - 1) (hray _ (by omega)) x (hray _ (by omega)) with h | h | h
      · omega
      · simpa [add_sub_cancel_right] using h
      · exfalso
        have e1 : x + (-1) = x - 1 := by ring
        have e2 : x + 2 * (-1) = x - 2 := by ring
        exact hR.no_3AP x (-1) (by omega) (hray _ (by omega))
          (e1.symm ▸ hray _ (by omega)) (e2.symm ▸ hray _ (by omega))
          ⟨e1.symm ▸ h, by rw [e1, e2]; exact h1'⟩
    -- Notice: if o₁ = K, we need K + 2 ≤ o₁ + 1; handle o₁ = K (when K is odd) directly!
    -- Even better: observe o₁ + 1 ≥ K + 1, and for x = K + 1 (when K is odd), x - 2 = K - 1 < K.
    -- So require K + 1 ≤ o₁, OR prove R (o₁) (o₁ + 1) directly from R (o₁ + 1) (o₁ + 2)!
    -- Actually: R (x + 1) x for all even x ≥ K gives R (K + 1) K (if K even), and for K odd,
    -- K + 1 is even so R (K + 2) (K + 1), which via (K, K + 1, K + 2) forbids R (K + 1) K? No,
    -- (K, K + 1, K + 2) with R (K + 2) (K + 1) allows R K (K + 1)!
    -- Wait: K is odd ⇒ K + 1 is even ⇒ hoe (K + 1) gives R (K + 2) (K + 1).
    -- Does R K (K + 1) follow from R (K + 2) (K + 1)? By Adjacent Parity Lock (hlock K),
    -- R K (K + 1) ↔ R (K + 2) (K + 3)! Wait: K + 2 is EVEN, so hoe (K + 2)? No, K + 2 is ODD!
    -- K + 1 is EVEN, K + 3 is EVEN! So hoe (K + 1) gives R (K + 2) (K + 1), and
    -- (K + 1, K + 2, K + 3) with R (K + 2) (K + 1) forces R (K + 2) (K + 3),
    -- which by hlock K forces R K (K + 1)!!
    have heo'' : ∀ x : ℤ, K + 1 ≤ x → x % 2 = 0 → R (x - 1) ((x + 1) - 1) := by
      intro x hx hx_ev
      by_cases hx2 : K + 2 ≤ x
      · exact heo' x hx2 hx_ev
      · -- x = K + 1 (so K is odd, x is even, x + 1 = K + 2 is odd, x + 2 = K + 3 is even)
        have hxK : x = K + 1 := by omega
        have h1 := hoe x (by omega) hx_ev -- R (x + 1) x
        have h2 : R (x + 1) (x + 2) := by
          rcases hR.trichot (x + 1) (hray _ (by omega)) (x + 2) (hray _ (by omega)) with h | h | h
          · omega
          · exact h
          · exfalso
            have e1 : (x + 2) + (-1) = x + 1 := by ring
            have e2 : (x + 2) + 2 * (-1) = x := by ring
            exact hR.no_3AP (x + 2) (-1) (by omega) (hray _ (by omega))
              (e1.symm ▸ hray _ (by omega)) (e2.symm ▸ hray _ (by omega))
              ⟨e1.symm ▸ h, by rw [e1, e2]; exact h1⟩
        have h3 : R (x - 1) x := by
          have hl := hlock (x - 1) (by omega)
          have e1 : x - 1 + 1 = x := by ring
          have e2 : x - 1 + 2 = x + 1 := by ring
          have e3 : x - 1 + 3 = x + 2 := by ring
          rw [e1, e2, e3] at hl
          exact hl.mpr h2
        simpa [add_sub_cancel_right] using h3
    have hsep' := threeAPFree_ray_parity_separation hR'
      (fun z hz => hray (z - 1) (by omega)) heo''
      (o₁ + 1) (e₁ + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hsep : R o₁ e₁ := by simpa using hsep'
    have hfor := hcompat e₁ o₁ he₁_edge
    exact hR.irrefl o₁ (hray _ ho₁) (hR.trans o₁ (hray _ ho₁) e₁ (hray _ he₁) o₁ (hray _ ho₁) hsep hfor)

/-! ## Section 3: Full Van der Waerden's Theorem & Finite Monotone-Curve Obstruction -/

/-- A monochromatic `k`-term AP in a coloring `c : ℕ → α` inside `[0, N)` (with `a + k * d < N`). -/
def HasMonoAP {α : Type*} (c : ℕ → α) (k N : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a + k * d < N ∧ ∀ j : ℕ, j < k → c (a + j * d) = c a

/-- A polychromatic fan of `m` monochromatic `l`-spokes sharing a common focus `f < N`. -/
def HasFan {r : ℕ} (c : ℕ → Fin r) (l m N : ℕ) : Prop :=
  ∃ (f : ℕ) (a d : Fin m → ℕ) (col : Fin m → Fin r),
    f < N ∧
    (∀ i : Fin m, 0 < d i) ∧
    (∀ i : Fin m, a i + l * d i = f) ∧
    (∀ i : Fin m, ∀ j : ℕ, j < l → c (a i + j * d i) = col i) ∧
    Function.Injective col

/-- **Van der Waerden's Theorem**: For every length `k ≥ 1` and number of colors `r ≥ 1`,
there exists `W : ℕ` such that every `r`-coloring `c : ℕ → Fin r` contains a monochromatic
`k`-term arithmetic progression inside `[0, W)`. -/
theorem van_der_waerden (k : ℕ) (hk : 1 ≤ k) :
    ∀ r : ℕ, 1 ≤ r → ∃ W : ℕ, ∀ c : ℕ → Fin r, HasMonoAP c k W := by
  induction k with
  | zero => omega
  | succ l ih =>
    cases l with
    | zero =>
      intro r _
      refine ⟨2, fun c => ⟨0, 1, Nat.zero_lt_one, by omega, fun j hj => ?_⟩⟩
      have : j = 0 := by omega
      subst this
      simp
    | succ l' =>
      set L : ℕ := l' + 1
      have hL : 1 ≤ L := by omega
      intro r hr
      -- Inner induction on number of fan spokes m:
      have hfan : ∀ m : ℕ, ∃ N : ℕ, ∀ c : ℕ → Fin r, HasMonoAP c (L + 1) N ∨ HasFan c L m N := by
        intro m
        induction m with
        | zero =>
          refine ⟨1, fun c => Or.inr ⟨0, Fin.elim0, Fin.elim0, Fin.elim0,
            Nat.zero_lt_one, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
            fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
        | succ m' ihm =>
          obtain ⟨Nm, hNm⟩ := ihm
          have hNm_pos : 0 < Nm := by
            let c0 : ℕ → Fin r := fun _ => ⟨0, by omega⟩
            rcases hNm c0 with ⟨a, d, _, hlt, _⟩ | ⟨f, _, _, _, hlt, _, _, _, _⟩ <;> omega
          let R_blk : ℕ := Fintype.card (Fin Nm → Fin r)
          have hR_pos : 1 ≤ R_blk := by
            have : Nonempty (Fin Nm → Fin r) := ⟨fun _ => ⟨0, by omega⟩⟩
            exact Fintype.card_pos
          obtain ⟨M, hM⟩ := ih hL R_blk hR_pos
          let eBlk : (Fin Nm → Fin r) ≃ Fin R_blk := Fintype.equivFin (Fin Nm → Fin r)
          refine ⟨2 * M * Nm, fun c => ?_⟩
          let C : ℕ → Fin R_blk := fun b => eBlk (fun t => c (b * Nm + t.1))
          obtain ⟨B, D, hD_pos, hBD_lt, hC_mono⟩ := hM C
          have hB_lt : B < M := by
            have : 1 * D ≤ L * D := Nat.mul_le_mul_right D hL
            omega
          let cB : ℕ → Fin r := fun t => c (B * Nm + t)
          rcases hNm cB with ⟨a, d, hd_pos, had_lt, hmono⟩ | ⟨f₀, a₀, d₀, col₀, hf₀_lt, hd₀_pos, ha₀_eq, hcol₀, hinj₀⟩
          · left
            refine ⟨B * Nm + a, d, hd_pos, ?_, fun j hj => ?_⟩
            · have h1 : B * Nm + a + (L + 1) * d < (B + 1) * Nm := by nlinarith
              have h2 : (B + 1) * Nm ≤ M * Nm := Nat.mul_le_mul_right Nm (by omega)
              nlinarith
            · have hmj := hmono j hj
              simpa [cB, Nat.add_assoc] using hmj
          · by_cases hcol_hit : ∃ i : Fin m', col₀ i = c (B * Nm + f₀)
            · left
              obtain ⟨i, hi⟩ := hcol_hit
              refine ⟨B * Nm + a₀ i, d₀ i, hd₀_pos i, ?_, fun j hj => ?_⟩
              · have h1 : a₀ i + L * d₀ i = f₀ := ha₀_eq i
                have hd_le : d₀ i ≤ f₀ := by
                  have : 1 * d₀ i ≤ L * d₀ i := Nat.mul_le_mul_right _ hL
                  omega
                have h2 : B * Nm + a₀ i + (L + 1) * d₀ i < (B + 2) * Nm := by nlinarith
                have h3 : (B + 2) * Nm ≤ 2 * M * Nm := Nat.mul_le_mul_right Nm (by omega)
                omega
              · by_cases hjL : j < L
                · have hc1 := hcol₀ i j hjL
                  have hc0 := hcol₀ i 0 (by omega)
                  simp only [cB, Nat.zero_mul, Nat.add_zero] at hc0
                  simpa [cB, Nat.add_assoc, hc0] using hc1
                · have hj_eq : j = L := by omega
                  subst hj_eq
                  have hc0 := hcol₀ i 0 (by omega)
                  simp only [cB, Nat.zero_mul, Nat.add_zero] at hc0
                  rw [Nat.add_assoc, ha₀_eq i, ← hi, ← hc0]
            · right
              push Not at hcol_hit
              let f_new : ℕ := (B + L * D) * Nm + f₀
              let a_new : Fin (m' + 1) → ℕ :=
                Fin.snoc (fun i => B * Nm + a₀ i) (B * Nm + f₀)
              let d_new : Fin (m' + 1) → ℕ :=
                Fin.snoc (fun i => D * Nm + d₀ i) (D * Nm)
              let col_new : Fin (m' + 1) → Fin r :=
                Fin.snoc col₀ (c (B * Nm + f₀))
              have hblk_eq : ∀ j : ℕ, j < L → ∀ t : ℕ, t < Nm →
                  c ((B + j * D) * Nm + t) = c (B * Nm + t) := by
                intro j hj t ht
                have hCe := eBlk.injective (hC_mono j hj)
                exact congrFun hCe ⟨t, ht⟩
              refine ⟨f_new, a_new, d_new, col_new, ?_, ?_, ?_, ?_, ?_⟩
              · dsimp only [f_new]
                have h1 : (B + L * D + 1) * Nm ≤ M * Nm := Nat.mul_le_mul_right Nm (by omega)
                nlinarith
              · intro i
                refine Fin.lastCases ?_ (fun i' => ?_) i
                · simp only [d_new, Fin.snoc_last]; positivity
                · simp only [d_new, Fin.snoc_castSucc]; have := hd₀_pos i'; omega
              · intro i
                refine Fin.lastCases ?_ (fun i' => ?_) i
                · simp only [a_new, d_new, f_new, Fin.snoc_last]; ring
                · simp only [a_new, d_new, f_new, Fin.snoc_castSucc]
                  have := ha₀_eq i'
                  nlinarith
              · intro i j hj
                refine Fin.lastCases ?_ (fun i' => ?_) i
                · simp only [a_new, d_new, col_new, Fin.snoc_last]
                  have heq : B * Nm + f₀ + j * (D * Nm) = (B + j * D) * Nm + f₀ := by ring
                  rw [heq]
                  exact hblk_eq j hj f₀ hf₀_lt
                · simp only [a_new, d_new, col_new, Fin.snoc_castSucc]
                  have hlt_t : a₀ i' + j * d₀ i' < Nm := by
                    have h1 : a₀ i' + L * d₀ i' = f₀ := ha₀_eq i'
                    have h2 : j * d₀ i' ≤ L * d₀ i' := Nat.mul_le_mul_right _ (le_of_lt hj)
                    omega
                  have heq : B * Nm + a₀ i' + j * (D * Nm + d₀ i') =
                      (B + j * D) * Nm + (a₀ i' + j * d₀ i') := by ring
                  rw [heq, hblk_eq j hj _ hlt_t]
                  exact hcol₀ i' j hj
              · intro i₁ i₂
                refine Fin.lastCases ?_ (fun i₁' => ?_) i₁
                · refine Fin.lastCases (fun _ => rfl) (fun i₂' h => ?_) i₂
                  simp only [col_new, Fin.snoc_last, Fin.snoc_castSucc] at h
                  exact absurd h.symm (hcol_hit i₂')
                · refine Fin.lastCases (fun h => ?_) (fun i₂' h => ?_) i₂
                  · simp only [col_new, Fin.snoc_last, Fin.snoc_castSucc] at h
                    exact absurd h (hcol_hit i₁')
                  · simp only [col_new, Fin.snoc_castSucc] at h
                    exact congrArg Fin.castSucc (hinj₀ h)
      -- Instantiate at m = r: a fan of r distinct colors in Fin r forces the focus to match one!
      obtain ⟨N, hN⟩ := hfan r
      refine ⟨2 * N, fun c => ?_⟩
      rcases hN c with ⟨a, d, hd_pos, hlt, hmono⟩ | ⟨f, a, d, col, hf_lt, hd_pos, ha_eq, hcol, hinj⟩
      · exact ⟨a, d, hd_pos, by omega, hmono⟩
      · have hsurj : Function.Surjective col := (Finite.injective_iff_surjective).mp hinj
        obtain ⟨i, hi⟩ := hsurj (c f)
        refine ⟨a i, d i, hd_pos i, ?_, fun j hj => ?_⟩
        · have h1 : a i + L * d i = f := ha_eq i
          have hd_le : d i ≤ f := by
            have : 1 * d i ≤ L * d i := Nat.mul_le_mul_right _ hL
            omega
          nlinarith
        · have hc0 := hcol i 0 (by omega)
          simp only [Nat.zero_mul, Nat.add_zero] at hc0
          by_cases hjL : j < L
          · rw [hcol i j hjL, hc0]
          · have hj_eq : j = L := by omega
            subst hj_eq
            rw [ha_eq i, ← hi, hc0]

/-- **Finite Monotone-Curve / Grid-Class Obstruction (`geom-grid-class-obstruction`)**:
If `ℤ` is partitioned into finitely many (`r`) sets `Y_0, ..., Y_{r-1}` on each of which
`f.symm` is either strictly increasing or strictly decreasing, then `f : ℕ ≃ ℤ` MUST contain
a monotone `k`-term arithmetic progression (for every `k ≥ 1`). -/
theorem hasMonotoneAP_of_finite_monotone_cover {f : ℕ ≃ ℤ} {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k)
    (color : ℤ → Fin r)
    (hmono : ∀ c : Fin r,
      (∀ x y : ℤ, color x = c → color y = c → x < y → f.symm x < f.symm y) ∨
      (∀ x y : ℤ, color x = c → color y = c → x < y → f.symm y < f.symm x)) :
    HasMonotoneAP f k := by
  by_cases hk2 : k < 2
  · have hk1 : k = 1 := by omega
    subst hk1
    exact hasMonotoneAP_one f
  · obtain ⟨W, hW⟩ := van_der_waerden k hk r hr
    obtain ⟨a, d, hd_pos, _, hAP⟩ := hW (fun n : ℕ => color (n : ℤ))
    rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
    set c₀ := color (a : ℤ)
    rcases hmono c₀ with hinc | hdec
    · refine ⟨(a : ℤ), (d : ℤ), by omega, fun j hj => ?_⟩
      have h1 : color ((a : ℤ) + (j : ℤ) * (d : ℤ)) = c₀ := by
        simpa [Nat.cast_add, Nat.cast_mul] using hAP j (by omega)
      have h2 : color ((a : ℤ) + ((j + 1 : ℕ) : ℤ) * (d : ℤ)) = c₀ := by
        simpa [Nat.cast_add, Nat.cast_mul] using hAP (j + 1) hj
      exact hinc _ _ h1 h2 (by push_cast; nlinarith)
    · refine ⟨(a : ℤ) + ((k - 1 : ℕ) : ℤ) * (d : ℤ), -(d : ℤ), by omega, fun j hj => ?_⟩
      have h1 : color ((a : ℤ) + ((k - 1 : ℕ) : ℤ) * (d : ℤ) + (j : ℤ) * (-(d : ℤ))) = c₀ := by
        have heq : (a : ℤ) + ((k - 1 : ℕ) : ℤ) * (d : ℤ) + (j : ℤ) * (-(d : ℤ)) =
            ((a + (k - 1 - j) * d : ℕ) : ℤ) := by
          have : j ≤ k - 1 := by omega
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub this]
          ring
        rw [heq]
        exact hAP (k - 1 - j) (by omega)
      have h2 : color ((a : ℤ) + ((k - 1 : ℕ) : ℤ) * (d : ℤ) + ((j + 1 : ℕ) : ℤ) * (-(d : ℤ))) =
          c₀ := by
        have heq : (a : ℤ) + ((k - 1 : ℕ) : ℤ) * (d : ℤ) + ((j + 1 : ℕ) : ℤ) * (-(d : ℤ)) =
            ((a + (k - 1 - (j + 1)) * d : ℕ) : ℤ) := by
          have : j + 1 ≤ k - 1 := by omega
          push_cast [Nat.cast_sub this]
          ring
        rw [heq]
        exact hAP (k - 1 - (j + 1)) (by omega)
      exact hdec _ _ h2 h1 (by push_cast; nlinarith)

/-- Specialization to Erdős #195 (`k = 4`): no 4-AP-free bijection can be covered by finitely
many monotone subsequences. -/
theorem no_finite_monotone_cover_of_fourFree {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {r : ℕ} (hr : 1 ≤ r) (color : ℤ → Fin r) :
    ¬ ∀ c : Fin r,
      (∀ x y : ℤ, color x = c → color y = c → x < y → f.symm x < f.symm y) ∨
      (∀ x y : ℤ, color x = c → color y = c → x < y → f.symm y < f.symm x) :=
  fun h => hno (hasMonotoneAP_of_finite_monotone_cover hr (by omega) color h)

/-! ## Section 4: Automatic Pumping Bound for `b`-Automatic `ω`-Orders -/

/-- A synchronous 2-tape deterministic finite automaton over alphabet `Alph` (padded with `none`). -/
structure SyncDFA2 (Q Alph : Type*) where
  start : Q
  step : Q → Option Alph × Option Alph → Q
  accept : Q → Prop

/-- Synchronous padded tape stream for two words `u, v : List Alph` of length `max u.length v.length`. -/
def syncPairs {Alph : Type*} (u v : List Alph) : List (Option Alph × Option Alph) :=
  (List.range (max u.length v.length)).map (fun i => (u[i]?, v[i]?))

/-- Run of a synchronous 2-tape DFA on a list of input pairs. -/
def SyncDFA2.run {Q Alph : Type*} (M : SyncDFA2 Q Alph) (q : Q) :
    List (Option Alph × Option Alph) → Q :=
  List.foldl M.step q

/-- Acceptance predicate of `M` on a pair of words `(u, v)`. -/
def SyncDFA2.accepts {Q Alph : Type*} (M : SyncDFA2 Q Alph) (u v : List Alph) : Prop :=
  M.accept (M.run M.start (syncPairs u v))

/-- Suffix-only run of `M` when the second tape is padded (`none`) and the first tape reads `w`. -/
def SyncDFA2.runLeftPad {Q Alph : Type*} (M : SyncDFA2 Q Alph) (q : Q) (w : List Alph) : Q :=
  M.run q (w.map (fun a => (some a, none)))

private theorem syncPairs_split_right_short {Alph : Type*} {u v : List Alph}
    (hlen : v.length ≤ u.length) :
    syncPairs u v =
      syncPairs (u.take v.length) v ++
        (u.drop v.length).map (fun a => (some a, none)) := by
  unfold syncPairs
  have hmax1 : max u.length v.length = u.length := max_eq_left hlen
  have htake_len : (u.take v.length).length = v.length := by simp [hlen]
  have hmax2 : max (u.take v.length).length v.length = v.length := by simp [htake_len]
  rw [hmax1, hmax2]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    rw [List.getElem_map, List.getElem_range]
    by_cases hi : i < v.length
    · rw [List.getElem_append_left (by simp [hi])]
      simp only [List.getElem_map, List.getElem_range]
      congr 1
      rw [List.getElem?_eq_getElem (by omega : i < u.length),
          List.getElem?_eq_getElem (by simp [htake_len, hi]), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_drop]
      have hu_i : u[i]? = some u[i] := List.getElem?_eq_getElem hi1
      have hv_i : v[i]? = none := List.getElem?_eq_none (by omega)
      have hidx : v.length + (i - v.length) = i := by omega
      simp [hu_i, hv_i, hidx]

private theorem runLeftPad_append {Q Alph : Type*} (M : SyncDFA2 Q Alph) (q : Q) (w₁ w₂ : List Alph) :
    M.runLeftPad q (w₁ ++ w₂) = M.runLeftPad (M.runLeftPad q w₁) w₂ := by
  simp [SyncDFA2.runLeftPad, SyncDFA2.run, List.map_append, List.foldl_append]

private theorem runLeftPad_repeat {Q Alph : Type*} (M : SyncDFA2 Q Alph) {q : Q} {w : List Alph}
    (hloop : M.runLeftPad q w = q) :
    ∀ k : ℕ, M.runLeftPad q (List.flatten (List.replicate k w)) = q := by
  intro k
  induction k with
  | zero => simp [SyncDFA2.runLeftPad, SyncDFA2.run]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, runLeftPad_append, hloop, ih]

private theorem getLast?_pumped {Alph : Type*} {p u w : List Alph} (hu : u ≠ []) (k : ℕ) (hk : 1 ≤ k) :
    (p ++ (List.flatten (List.replicate k u) ++ w)).getLast? = (p ++ (u ++ w)).getLast? := by
  have hrep_ne : List.flatten (List.replicate k u) ≠ [] := by
    cases k with
    | zero => omega
    | succ m =>
      rw [List.replicate_succ, List.flatten_cons]
      intro h
      exact hu (List.append_eq_nil_iff.mp h).1
  by_cases hw : w = []
  · subst hw
    simp only [List.append_nil, List.getLast?_append_of_ne_nil _ hrep_ne,
               List.getLast?_append_of_ne_nil _ hu]
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' =>
        have hne' : List.flatten (List.replicate (m' + 1) u) ≠ [] := by
          rw [List.replicate_succ, List.flatten_cons]
          intro h
          exact hu (List.append_eq_nil_iff.mp h).1
        rw [List.replicate_succ, List.flatten_cons, List.getLast?_append_of_ne_nil _ hne']
        exact ih (by omega) hne'
  · simp only [List.getLast?_append_of_ne_nil _ hw,
               List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil _ hw)]

/-- **Exact Automatic Pumping Bound (`buchi-automatic-omega-orders`)**:
Let `M` be a `Q`-state synchronous 2-tape DFA over digit alphabet `Alph` (with zero digit `zero : Alph`)
recognizing a strict linear order of order type `ω` on the canonical LSB-first domain
`L = {w : List Alph | w.getLast? ≠ some zero}` (covering both negabinary and balanced ternary!).
Then for ALL `x, y ∈ L`:
`x.length + Fintype.card Q ≤ y.length → M.accepts x y`. -/
theorem automatic_omega_order_pumping_bound {Q Alph : Type*} [Fintype Q]
    (M : SyncDFA2 Q Alph) (zero : Alph)
    (htrichot : ∀ x y : List Alph, x.getLast? ≠ some zero → y.getLast? ≠ some zero →
      x = y ∨ M.accepts x y ∨ M.accepts y x)
    (homega : ∀ x : List Alph, x.getLast? ≠ some zero →
      {y : List Alph | y.getLast? ≠ some zero ∧ M.accepts y x}.Finite) :
    ∀ x y : List Alph, x.getLast? ≠ some zero → y.getLast? ≠ some zero →
      x.length + Fintype.card Q ≤ y.length → M.accepts x y := by
  intro x y hxL hyL hlen
  have hQ_pos : 1 ≤ Fintype.card Q := @Fintype.card_pos Q _ ⟨M.start⟩
  have hne : x ≠ y := fun h => by subst h; omega
  rcases htrichot x y hxL hyL with h | hxy | hyx
  · exact absurd h hne
  · exact hxy
  · exfalso
    set q := Fintype.card Q
    set p : List Alph := y.take x.length
    set suf : List Alph := y.drop x.length
    have hp_len : p.length = x.length := by simp [p]; omega
    have hsuf_len : q ≤ suf.length := by simp [suf]; omega
    have hy_eq : y = p ++ suf := (List.take_append_drop x.length y).symm
    let q0 : Q := M.run M.start (syncPairs p x)
    let stateAt : Fin (q + 1) → Q := fun i => M.runLeftPad q0 (suf.take i.1)
    have hcard_lt : Fintype.card Q < Fintype.card (Fin (q + 1)) := by
      simp [q]
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt stateAt hcard_lt
    obtain ⟨a, b, hab_lt, hab_le, hab_eq⟩ :
        ∃ a b : ℕ, a < b ∧ b ≤ suf.length ∧ M.runLeftPad q0 (suf.take a) = M.runLeftPad q0 (suf.take b) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
      · exact ⟨i.1, j.1, hlt, by omega, hij_eq⟩
      · exact ⟨j.1, i.1, hgt, by omega, hij_eq.symm⟩
    set s₁ : List Alph := suf.take a
    set s₂ : List Alph := (suf.drop a).take (b - a)
    set s₃ : List Alph := suf.drop b
    have hsuf_split : suf = s₁ ++ (s₂ ++ s₃) := by
      have h1 : suf.take b = s₁ ++ s₂ := by
        apply List.ext_getElem
        · simp [s₁, s₂]; omega
        · intro t ht1 ht2
          simp only [List.length_take, min_eq_left hab_le] at ht1
          rw [List.getElem_take]
          by_cases hta : t < a
          · rw [List.getElem_append_left (by simp [s₁]; omega)]
            simp [s₁]
          · rw [List.getElem_append_right (by simp [s₁]; omega)]
            simp only [s₁, s₂, List.length_take, List.getElem_take, List.getElem_drop]
            congr 1
            omega
      calc suf = suf.take b ++ suf.drop b := (List.take_append_drop b suf).symm
        _ = (s₁ ++ s₂) ++ s₃ := by rw [h1]
        _ = s₁ ++ (s₂ ++ s₃) := List.append_assoc _ _ _
    have hs₂_len : s₂.length = b - a := by simp [s₂]; omega
    have hs₂_ne : s₂ ≠ [] := by
      intro h; have := congrArg List.length h; simp [hs₂_len] at this; omega
    have hloop : M.runLeftPad (M.runLeftPad q0 s₁) s₂ = M.runLeftPad q0 s₁ := by
      have h1 : suf.take b = s₁ ++ s₂ := by
        apply List.ext_getElem
        · simp [s₁, s₂]; omega
        · intro t ht1 ht2
          simp only [List.length_take, min_eq_left hab_le] at ht1
          rw [List.getElem_take]
          by_cases hta : t < a
          · rw [List.getElem_append_left (by simp [s₁]; omega)]
            simp [s₁]
          · rw [List.getElem_append_right (by simp [s₁]; omega)]
            simp only [s₁, s₂, List.length_take, List.getElem_take, List.getElem_drop]
            congr 1
            omega
      rw [← runLeftPad_append, ← h1, ← hab_eq]
    let yk : ℕ → List Alph := fun k => p ++ (s₁ ++ (List.flatten (List.replicate (k + 1) s₂) ++ s₃))
    have hyk_in_L : ∀ k : ℕ, (yk k).getLast? ≠ some zero := by
      intro k
      have hlast : (yk k).getLast? = y.getLast? := by
        have h1 : (p ++ (s₁ ++ (List.flatten (List.replicate (k + 1) s₂) ++ s₃))) =
            (p ++ s₁) ++ (List.flatten (List.replicate (k + 1) s₂) ++ s₃) := by
          simp [List.append_assoc]
        have h2 : y = (p ++ s₁) ++ (s₂ ++ s₃) := by
          rw [hy_eq, hsuf_split, List.append_assoc]
        dsimp only [yk]
        rw [h1, getLast?_pumped hs₂_ne (k + 1) (by omega), ← h2]
      rw [hlast]
      exact hyL
    have hyk_acc : ∀ k : ℕ, M.accepts (yk k) x := by
      intro k
      unfold SyncDFA2.accepts
      have hlen_k : x.length ≤ (yk k).length := by
        simp only [yk, List.length_append, hp_len]
        omega
      rw [syncPairs_split_right_short hlen_k]
      have htake_k : (yk k).take x.length = p := by
        dsimp only [yk]
        rw [List.take_left' hp_len]
      have hdrop_k : (yk k).drop x.length = s₁ ++ (List.flatten (List.replicate (k + 1) s₂) ++ s₃) := by
        dsimp only [yk]
        rw [List.drop_left' hp_len]
      rw [htake_k, hdrop_k]
      simp only [SyncDFA2.run, List.foldl_append]
      change M.accept (M.runLeftPad q0 (s₁ ++ (List.flatten (List.replicate (k + 1) s₂) ++ s₃)))
      rw [runLeftPad_append, runLeftPad_append, runLeftPad_repeat M hloop (k + 1)]
      have hy_acc : M.accept (M.runLeftPad (M.runLeftPad q0 s₁) s₃) := by
        unfold SyncDFA2.accepts at hyx
        rw [syncPairs_split_right_short (by omega : x.length ≤ y.length)] at hyx
        simp only [SyncDFA2.run, List.foldl_append] at hyx
        change M.accept (M.runLeftPad q0 suf) at hyx
        rw [hsuf_split, runLeftPad_append, runLeftPad_append, hloop] at hyx
        exact hyx
      exact hy_acc
    have hyk_inj : Function.Injective yk := by
      intro k₁ k₂ heq
      have hlen_eq := congrArg List.length heq
      simp only [yk, List.length_append, List.length_flatten, List.map_replicate,
        List.sum_replicate, smul_eq_mul, hs₂_len] at hlen_eq
      have hba_pos : 0 < b - a := by omega
      have hmul : (k₁ + 1) * (b - a) = (k₂ + 1) * (b - a) := by omega
      have := Nat.eq_of_mul_eq_mul_right hba_pos hmul
      omega
    have hinf : (Set.range yk).Infinite := Set.infinite_range_of_injective hyk_inj
    have hsub : Set.range yk ⊆ {z : List Alph | z.getLast? ≠ some zero ∧ M.accepts z x} := by
      rintro _ ⟨k, rfl⟩
      exact ⟨hyk_in_L k, hyk_acc k⟩
    exact hinf ((homega x hxL).subset hsub)

end Erdos195
