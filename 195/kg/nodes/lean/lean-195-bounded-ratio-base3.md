---
id: lean-195-bounded-ratio-base3
title: "Lean 4 Formalization: Bounded-Ratio Obstructions (C<2, C<5/3), 2-Scale Non-Automaticity, Base-3 Cantor Trap & Coset-Barrier No-Go"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-prover
created: 2026-12-22
sources:
  - "195/Erdos195/BoundedRatioAndBase3.lean"
tags: [erdos-195, lean4, bounded-ratio, non-automaticity, base3-cantor-trap, coset-barrier-nogo]
edges:
  - to: padic-bounded-ratio-extinction-and-automatic-pumping
    rel: formalizes
    note: "Formalizes boundedRatio_homogeneous_reduction, boundedRatio_lt_five_thirds_int_impossible, and boundedRatio_lt_two_nat_impossible in Lean 4"
  - to: padic-scale-invariant-omega-rigidity-and-extinction
    rel: formalizes
    note: "Formalizes no_boundedRatio_two_scaleInvariant in Lean 4"
  - to: padic-3adic-selective-kill-schreier-and-tail-obstruction
    rel: formalizes
    note: "Formalizes base3_safe_prefix_misses_residue in Lean 4"
  - to: fourier-base3-cantor-trap-and-barrier-nogo
    rel: formalizes
    note: "Formalizes base3_cantor_trap, base3_safe_prefix_misses_residue, and base3_coset_barrier_nogo in Lean 4"
  - to: lean-195-obstructions
    rel: depends_on
    note: "Builds on Obstructions.lean and LanglandsBridges.lean"
---
# Lean 4 Module: `Erdos195/BoundedRatioAndBase3.lean`

Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (`lake build` clean, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## Formalized Phase 2 Obstructions

1. **Bounded-Ratio Obstructions & Non-Automaticity (#210):**
   - `BoundedRatio`, `boundedRatio_homogeneous_reduction`: Rational-slope $K \ge 0$ elimination via coset restriction to $m\mathbb{Z}$.
   - `boundedRatio_lt_five_thirds_int_impossible`: 6-element zero-SAT refutation of $C < 5/3$ on $\mathbb{Z}$ (`{-5,-3,-1,1,3,5}`).
   - `boundedRatio_lt_two_nat_impossible`: 6-element zero-SAT refutation of $C < 2$ on both $\mathbb{N}$ and $\mathbb{Z}$ (`{0,2,3,4,6,9}`).
   - `no_boundedRatio_two_scaleInvariant`: No 2-scale-invariant 4-AP-free bijection obeys ANY bounded-ratio law (hence none is $b$-automatic for any $|b| \ge 2$ and any $Q$).
2. **Base-3 Safe-Completion Cantor Trap (#208, #210):**
   - `trit3`, `lt3Perm`, `base3_cantor_trap`, `base3_safe_prefix_misses_residue`: Every finite prefix safe for any level-dependent 3-adic ball-convex order `lt3Perm π` is trapped inside the zero-density Cantor set avoiding the maximal trit at every level $k$ (and misses a residue mod 3).
3. **Universal Base-3 Coset-Barrier No-Go Theorem (#208):**
   - `base3_coset_barrier_nogo_at_record` & `base3_coset_barrier_nogo`: Any $\omega$-order barrier schedule $N : \mathbb{N} \to \mathbb{N}$ expanding each mod-3 class monotonically in radius with disjoint mod-3 step sets MUST contain a strictly increasing 4-term AP.
