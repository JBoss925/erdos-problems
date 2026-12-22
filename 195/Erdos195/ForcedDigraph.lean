module

public import Erdos195.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — The Forced-Precedence Digraph `D(P_n)` and Prefix Obstructions

This module formalizes the Corridor I convergent object (`forced-precedence-digraph-and-potential`):
the Closed-3-AP Prefix Law, the Forced-Precedence Digraph `D(P_n)` on the unplaced tail `U_n`,
strict acyclicity, the 6-term Pincer 2-Cycle obstruction, Source-Peeling dynamics, and the exact
Ancestor-Cone Lower Bound on Martini's rank-growth function `rankGrowth f r`.

## Main Results

- `closed_three_ap_law` & `closed_three_ap_prefix_law`: In any 4-AP-free bijection `f : ℕ ≃ ℤ`,
  every monotone 3-AP `a ≺ b ≺ c` (`c = 2b - a`) forces `f.symm (2c - b) < f.symm c` (so the
  4th term is already inside the prefix `P_n` whenever `c ∈ P_n`).
- `ForcedEdge f n y x`: The directed edge `(3b - 2a) → (2b - a)` on `U_n` induced by an ordered
  prefix pair `a ≺ b` in `P_n`.
- `forced_edge_must_respect_order` & `forced_path_must_respect_order`: Every edge (and directed
  path) `y →⁺ x` in `D(P_n)` forces `f.symm y < f.symm x`.
- `forced_digraph_acyclic`: `D(P_n)` is strictly acyclic (`∀ v, ¬ ForcedPath f n v v`).
- `pincer_two_cycle_obstruction`: No 4-AP-free bijection can place `a ≺ a + d` and
  `a + 5d ≺ a + 4d` inside `P_n` while leaving `{a + 2d, a + 3d}` unplaced (an explicit directed
  2-cycle `(a + 3d) ↔ (a + 2d)` in `D(P_n)`).
- `source_peeling_law`: The next placed integer `f n` must have in-degree `0` in `D(P_n)`.
- `ancestorCone` & `ancestor_cone_rank_bound`: For every unplaced `v ∈ [-r, r] ∩ U_n`,
  `n + (ancestorCone f hno n v).card ≤ f.symm v ≤ rankGrowth f r`.
-/

@[expose] public section

namespace Erdos195

/-! ## Section 1: Prefix `P_n`, Unplaced Tail `U_n`, and Closed-3-AP Prefix Law -/

/-- Membership in the length-`n` prefix `P_n = {f 0, ..., f (n - 1)}`. -/
def inPrefix (f : ℕ ≃ ℤ) (n : ℕ) (x : ℤ) : Prop :=
  f.symm x < n

/-- Membership in the unplaced complement `U_n = ℤ \ P_n`. -/
def inUnplaced (f : ℕ ≃ ℤ) (n : ℕ) (x : ℤ) : Prop :=
  n ≤ f.symm x

/-- **Closed-3-AP Law (Forward)**: In any monotone-4-AP-free bijection `f : ℕ ≃ ℤ`, for every
monotone 3-AP `a ≺ b ≺ c` (`c = 2*b - a`), the forward 4th term `2*c - b` must already appear
strictly before `c`. -/
theorem closed_three_ap_law {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {a b c : ℤ} (hab : f.symm a < f.symm b) (hbc : f.symm b < f.symm c)
    (hc : c = 2 * b - a) :
    f.symm (2 * c - b) < f.symm c := by
  have hfree : FourFree f.symm := (fourFree_symm_iff f).mpr hno
  have hne : 2 * c - b ≠ c := by
    intro heq
    have hba : b = a := by omega
    subst hba
    exact lt_irrefl _ hab
  by_contra hle
  push Not at hle
  have hlt : f.symm c < f.symm (2 * c - b) := by
    have hneq : f.symm (2 * c - b) ≠ f.symm c := fun h => hne (f.symm.injective h)
    omega
  have h3 : 3 * b - 2 * a = 2 * c - b := by omega
  exact hfree a b hab (hc ▸ hbc) (by rw [← hc, h3]; exact hlt)

/-- **Closed-3-AP Prefix Law**: Whenever `a ≺ b ≺ c` is a monotone 3-AP inside `P_n`, its
4th term `2*c - b` MUST already belong to `P_n` (it cannot remain in `U_n`). -/
theorem closed_three_ap_prefix_law {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n : ℕ}
    {a b c : ℤ} (hab : f.symm a < f.symm b) (hbc : f.symm b < f.symm c)
    (hcn : inPrefix f n c) (hc : c = 2 * b - a) :
    inPrefix f n (2 * c - b) :=
  lt_trans (closed_three_ap_law hno hab hbc hc) hcn

/-- **Closed-3-AP Law (Backward)**: Symmetrically, for every monotone 3-AP `a ≺ b ≺ c`
(`c = 2*b - a`), the backward extension `2*a - b` must appear strictly after `a`. -/
theorem closed_three_ap_backward_law {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {a b c : ℤ} (hab : f.symm a < f.symm b) (hbc : f.symm b < f.symm c)
    (hc : c = 2 * b - a) :
    f.symm a < f.symm (2 * a - b) := by
  have hfree : FourFree f.symm := (fourFree_symm_iff f).mpr hno
  have hne : 2 * a - b ≠ a := by
    intro heq
    have hba : b = a := by omega
    subst hba
    exact lt_irrefl _ hab
  by_contra hle
  push Not at hle
  have hlt : f.symm (2 * a - b) < f.symm a := by
    have hneq : f.symm (2 * a - b) ≠ f.symm a := fun h => hne (f.symm.injective h)
    omega
  have h2 : 2 * a - (2 * a - b) = b := by ring
  have h3 : 3 * a - 2 * (2 * a - b) = c := by omega
  exact hfree (2 * a - b) a hlt (by rwa [h2]) (by rwa [h2, h3])

/-! ## Section 2: Forced-Precedence Digraph `D(P_n)` and Strict Acyclicity -/

/-- A directed edge `y → x` in the Forced-Precedence Digraph `D(P_n)` on `U_n`:
induced by an ordered prefix pair `a ≺ b` in `P_n` with `y = 3b - 2a ∈ U_n` and
`x = 2b - a ∈ U_n`. -/
def ForcedEdge (f : ℕ ≃ ℤ) (n : ℕ) (y x : ℤ) : Prop :=
  inUnplaced f n y ∧ inUnplaced f n x ∧
    ∃ a b : ℤ, f.symm a < f.symm b ∧ f.symm b < n ∧
      y = 3 * b - 2 * a ∧ x = 2 * b - a

/-- Nonempty directed path `y →⁺ x` in `D(P_n)`. -/
def ForcedPath (f : ℕ ≃ ℤ) (n : ℕ) (y x : ℤ) : Prop :=
  Relation.TransGen (ForcedEdge f n) y x

/-- Every directed path `y →⁺ x` in `D(P_n)` starts in `U_n`. -/
theorem forcedPath_left_unplaced {f : ℕ ≃ ℤ} {n : ℕ} {y x : ℤ}
    (hp : ForcedPath f n y x) : inUnplaced f n y := by
  induction hp with
  | single h => exact h.1
  | tail _ _ ih => exact ih

/-- Every directed path `y →⁺ x` in `D(P_n)` ends in `U_n`. -/
theorem forcedPath_right_unplaced {f : ℕ ≃ ℤ} {n : ℕ} {y x : ℤ}
    (hp : ForcedPath f n y x) : inUnplaced f n x := by
  induction hp with
  | single h => exact h.2.1
  | tail _ h _ => exact h.2.1

/-- **Topological Compatibility**: In any monotone-4-AP-free bijection `f`, every forced edge
`y → x` in `D(P_n)` forces `f.symm y < f.symm x`. -/
theorem forced_edge_must_respect_order {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n : ℕ}
    {y x : ℤ} (he : ForcedEdge f n y x) : f.symm y < f.symm x := by
  obtain ⟨_, hx_unp, a, b, hab, hbn, rfl, rfl⟩ := he
  have hbx : f.symm b < f.symm (2 * b - a) := lt_of_lt_of_le hbn hx_unp
  have h3 : 2 * (2 * b - a) - b = 3 * b - 2 * a := by ring
  rw [← h3]
  exact closed_three_ap_law hno hab hbx rfl

/-- Every directed path `y →⁺ x` in `D(P_n)` forces `f.symm y < f.symm x`. -/
theorem forced_path_must_respect_order {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n : ℕ}
    {y x : ℤ} (hp : ForcedPath f n y x) : f.symm y < f.symm x := by
  induction hp with
  | single h => exact forced_edge_must_respect_order hno h
  | tail _ h ih => exact lt_trans ih (forced_edge_must_respect_order hno h)

/-- **Strict Acyclicity / Cycle Extinction Theorem**: For every monotone-4-AP-free bijection `f`
and every prefix length `n`, the Forced-Precedence Digraph `D(P_n)` contains NO directed cycle
of any length. -/
theorem forced_digraph_acyclic {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (n : ℕ) :
    ∀ v : ℤ, ¬ ForcedPath f n v v := fun _ hcyc =>
  lt_irrefl _ (forced_path_must_respect_order hno hcyc)

/-- **Source-Peeling Law**: The next placed element `f n` must be a source (in-degree `0`) of
`D(P_n)`. -/
theorem source_peeling_law {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (n : ℕ) :
    ∀ y : ℤ, ¬ ForcedEdge f n y (f n) := by
  intro y he
  have hlt := forced_edge_must_respect_order hno he
  have hunp : n ≤ f.symm y := he.1
  rw [f.symm_apply_apply] at hlt
  omega

/-! ## Section 3: The 6-Term Pincer 2-Cycle Obstruction -/

/-- A prefix containing both `a ≺ a + d` and `a + 5d ≺ a + 4d` while leaving `a + 2d, a + 3d`
unplaced creates a directed 2-cycle `(a + 3d) ↔ (a + 2d)` in `D(P_n)`. -/
theorem pincer_two_cycle_edges {f : ℕ ≃ ℤ} {n : ℕ} {a d : ℤ}
    (h1 : f.symm a < f.symm (a + d)) (h1n : f.symm (a + d) < n)
    (h2 : f.symm (a + 5 * d) < f.symm (a + 4 * d)) (h2n : f.symm (a + 4 * d) < n)
    (hu2 : inUnplaced f n (a + 2 * d)) (hu3 : inUnplaced f n (a + 3 * d)) :
    ForcedEdge f n (a + 3 * d) (a + 2 * d) ∧ ForcedEdge f n (a + 2 * d) (a + 3 * d) := by
  constructor
  · exact ⟨hu3, hu2, a, a + d, h1, h1n, by ring, by ring⟩
  · exact ⟨hu2, hu3, a + 5 * d, a + 4 * d, h2, h2n, by ring, by ring⟩

/-- **6-Term Pincer 2-Cycle Obstruction (Prefix Form)**: No 4-AP-free bijection can place
`a ≺ a + d` and `a + 5d ≺ a + 4d` in `P_n` before `{a + 2d, a + 3d}`. -/
theorem pincer_two_cycle_obstruction {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n : ℕ}
    {a d : ℤ} :
    ¬ (f.symm a < f.symm (a + d) ∧ f.symm (a + d) < n ∧
       f.symm (a + 5 * d) < f.symm (a + 4 * d) ∧ f.symm (a + 4 * d) < n ∧
       inUnplaced f n (a + 2 * d) ∧ inUnplaced f n (a + 3 * d)) := by
  rintro ⟨h1, h1n, h2, h2n, hu2, hu3⟩
  obtain ⟨e1, e2⟩ := pincer_two_cycle_edges h1 h1n h2 h2n hu2 hu3
  have hcyc : ForcedPath f n (a + 3 * d) (a + 3 * d) :=
    Relation.TransGen.tail (Relation.TransGen.single e1) e2
  exact forced_digraph_acyclic hno n (a + 3 * d) hcyc

/-- **6-Term Pincer Obstruction (Cut-Free Form)**: In any 4-AP-free bijection, `a ≺ a + d` and
`a + 5d ≺ a + 4d` cannot both finish strictly before `min(f.symm (a + 2d), f.symm (a + 3d))`. -/
theorem pincer_six_term_forbidden {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (a d : ℤ) :
    ¬ (f.symm a < f.symm (a + d) ∧
       f.symm (a + 5 * d) < f.symm (a + 4 * d) ∧
       max (f.symm (a + d)) (f.symm (a + 4 * d)) <
         min (f.symm (a + 2 * d)) (f.symm (a + 3 * d))) := by
  rintro ⟨h1, h2, hcut⟩
  let n : ℕ := min (f.symm (a + 2 * d)) (f.symm (a + 3 * d))
  exact pincer_two_cycle_obstruction hno (n := n) (a := a) (d := d)
    ⟨h1, lt_of_le_of_lt (le_max_left _ _) hcut,
     h2, lt_of_le_of_lt (le_max_right _ _) hcut,
     min_le_left _ _, min_le_right _ _⟩

/-! ## Section 4: Ancestor-Cone Lower Bound on Martini's `rankGrowth` -/

/-- Any finite set `S` of strict ancestors of `v` in `D(P_n)` satisfies `n + S.card ≤ f.symm v`. -/
theorem ancestor_finset_vertex_bound {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n : ℕ}
    {v : ℤ} (hv : inUnplaced f n v) {S : Finset ℤ}
    (hS : ∀ w ∈ S, ForcedPath f n w v) :
    n + S.card ≤ f.symm v := by
  have hsub : S.image f.symm ⊆ Finset.Ico n (f.symm v) := by
    intro k hk
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_Ico]
    exact ⟨forcedPath_left_unplaced (hS w hwS), forced_path_must_respect_order hno (hS w hwS)⟩
  have hcard : S.card = (S.image f.symm).card :=
    (Finset.card_image_of_injective S f.symm.injective).symm
  have hle := Finset.card_le_card hsub
  rw [← hcard, Nat.card_Ico] at hle
  have hnv : n ≤ f.symm v := hv
  omega

/-- The exact finite ancestor cone `Anc_{D(P_n)}(v) = {w ∈ U_n | w →⁺ v in D(P_n)}` of an
unplaced vertex `v`, realized as a `Finset ℤ` for any 4-AP-free bijection `f`. -/
noncomputable def ancestorCone (f : ℕ ≃ ℤ) (_hno : ¬ HasMonotoneAP f 4) (n : ℕ) (v : ℤ) :
    Finset ℤ := by
  classical
  exact ((Finset.Ico n (f.symm v)).image f).filter (fun w => ForcedPath f n w v)

/-- Exact membership characterization of `ancestorCone`: `w ∈ ancestorCone f hno n v` iff
`ForcedPath f n w v`. -/
theorem mem_ancestorCone_iff {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n : ℕ} {v w : ℤ} :
    w ∈ ancestorCone f hno n v ↔ ForcedPath f n w v := by
  classical
  unfold ancestorCone
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hp
    refine ⟨?_, hp⟩
    rw [Finset.mem_image]
    refine ⟨f.symm w, Finset.mem_Ico.mpr ?_, f.apply_symm_apply w⟩
    exact ⟨forcedPath_left_unplaced hp, forced_path_must_respect_order hno hp⟩

/-- **Exact Vertex Rank Bound**: `n + |Anc_{D(P_n)}(v)| ≤ f.symm v` for every `v ∈ U_n`. -/
theorem ancestor_cone_vertex_bound {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n : ℕ}
    {v : ℤ} (hv : inUnplaced f n v) :
    n + (ancestorCone f hno n v).card ≤ f.symm v :=
  ancestor_finset_vertex_bound hno hv (fun _ hw => (mem_ancestorCone_iff hno).mp hw)

/-- **Ancestor-Cone Rank-Growth Bound**: For every unplaced `v ∈ [-r, r] ∩ U_n`, Martini's cover
rank satisfies `n + |Anc_{D(P_n)}(v)| ≤ rankGrowth f r`. -/
theorem ancestor_cone_rank_bound {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n r : ℕ}
    {v : ℤ} (hv_mem : -(r : ℤ) ≤ v ∧ v ≤ (r : ℤ)) (hv_unp : inUnplaced f n v) :
    n + (ancestorCone f hno n v).card ≤ rankGrowth f r :=
  le_trans (ancestor_cone_vertex_bound hno hv_unp) (le_rankGrowth_of_mem_Icc f hv_mem)

end Erdos195
