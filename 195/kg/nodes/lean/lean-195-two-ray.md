---
id: lean-195-two-ray
title: "Lean 4 Formalization: Márquez Two-Ray Equivalence (three_iff_no_cross), Twin-Ray Sufficiency & Gap-Collapse"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-prover
created: 2026-12-22
sources:
  - "195/Erdos195/TwoRay.lean"
tags: [erdos-195, lean4, two-ray, no-cross, twin-ray, gap-collapse, pi01]
edges:
  - to: marquez-2026-two-ray-no-cross
    rel: formalizes
    note: "Completes sufficiency direction and full erdos195Answer_three_iff_noCross plus noCross_self_iff and twinRay_sufficiency in Lean 4"
  - to: skolemized-pi01-rank-trees
    rel: formalizes
    note: "Formalizes exists_equiv_order_iso_le_of_injective, gap_collapse_rankGrowth, and rankGrowth_le_iff_exists_injective_rank in Lean 4"
  - to: erdos-195-problem
    rel: formalizes
    note: "Machine-verifies exact two-ray and bounded-rank reformulations of Erdos195Answer 3"
  - to: lean-195-scaffold
    rel: depends_on
    note: "Builds directly on Basic.lean and UpperBound.lean"
---
# Lean 4 Module: `Erdos195/TwoRay.lean`

Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (`lake build` clean, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## Formalized Theorems

1. **Márquez Two-Ray Sufficiency & Full Equivalence (`three_iff_no_cross`):**
   - `TwoRay.outgoing_ahead`: Every injective ray $A : \mathbb{N} \to \mathbb{N}$ admits an unconditional outgoing `Ahead A B x y` demand for every $x$ and every ray $B$.
   - `TwoRay.threshold`, `TwoRay.clock`, `TwoRay.mergeRank`, `TwoRay.fourFree_mergeRank`: Canonical monotone threshold $\tau_A(x) = \min\{B(y) : \mathrm{Demand}(A, B, x, y)\}$ and parity-separated clock merge $2\mathrm{clock}_A(x)$ vs $2\mathrm{clock}_B(y) + 1$, proved injective and `FourFree`.
   - `erdos195Answer_three_iff_noCross`: Full iff `Erdos195Answer 3 ↔ ∃ A B : Ray, Function.Injective A ∧ Function.Injective B ∧ Clean A ∧ Clean B ∧ NoCross A B`.
2. **Twin-Ray Diagonal Specialization:**
   - `noCross_self_iff`: `NoCross A A ↔ ∀ x y : ℕ, Ahead A A x y → A x < A y`.
   - `twinRay_sufficiency`: Any injective `Clean` ray $A$ satisfying `NoCross A A` implies `Erdos195Answer 3`.
3. **Inverse-Coordinate Gap-Collapse (`skolemized-pi01-rank-trees`):**
   - `exists_equiv_order_iso_le_of_injective`: Order compression via `Nat.nth` strictly preserves order and never increases ranks (`f.symm x ≤ p x`).
   - `gap_collapse_rankGrowth` & `rankGrowth_le_iff_exists_injective_rank`: Exact equivalence between 4-AP-free bijections with `rankGrowth f r ≤ g r` and injective `FourFree` rankings with `p x ≤ g x.natAbs` (for monotone `g`).
