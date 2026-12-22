---
id: lean-195-obstructions
title: "Lean 4 Formalization: Sikora Measure No-Go, Rosales Thms 1 & 3, 3-AP-Free Parity Separation, Van der Waerden & Automatic Pumping Bound"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-prover
created: 2026-12-22
sources:
  - "195/Erdos195/Obstructions.lean"
tags: [erdos-195, lean4, measure-obstruction, rosales, parity-rigidity, van-der-waerden, grid-class, automatic-pumping]
edges:
  - to: stone-space-orbit-closure-obstruction
    rel: formalizes
    note: "Formalizes no_invariant_prob_measure_of_equivariant_int, measurable_minElem_sikora, and no_translation_invariant_prob_measure_on_omegaOrders in Lean 4"
  - to: rosales-2026-safe-completion-obstructions
    rel: formalizes
    note: "Formalizes Rosales Theorem 1 (rosales_extremum_trap) and Theorem 3 (rosales_parity_block_reflection) in Lean 4"
  - to: marquez-2026-two-ray-no-cross
    rel: formalizes
    note: "Formalizes threeAPFree_ray_parity_separation, threeAPFree_int_parity_separation, and no_threeAPFree_tail_of_parity_conflict in Lean 4"
  - to: geom-grid-class-obstruction
    rel: formalizes
    note: "Formalizes full van_der_waerden and no_finite_monotone_cover_of_fourFree in Lean 4"
  - to: buchi-automatic-omega-orders
    rel: formalizes
    note: "Formalizes SyncDFA2 and automatic_omega_order_pumping_bound in Lean 4"
  - to: lean-195-scaffold
    rel: depends_on
    note: "Builds directly on Basic.lean and ForcedDigraph.lean"
---
# Lean 4 Module: `Erdos195/Obstructions.lean`

Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (`lake build` clean, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## Formalized Obstruction Theorems

1. **No Translation-Invariant Probability Measure on $\mathcal{L}_\omega(\mathbb{Z})$ (`stone-space-orbit-closure-obstruction`):**
   - `no_invariant_prob_measure_of_equivariant_int`: General no-go theorem for any measurable space admitting a measurable $\mathbb{Z}$-equivariant map to $\mathbb{Z}$.
   - `no_translation_invariant_prob_measure_on_equiv`: Specialization to $\mathbb{N} \simeq \mathbb{Z}$ via $f \mapsto f(0)$.
   - `IsOmegaOrder`, `OmegaOrderZ`, `shiftOmegaOrder`, `minElem`, `measurable_minElem_sikora`, and `no_translation_invariant_prob_measure_on_omegaOrders`: Full Sikora Stone-space Borel no-go theorem.
2. **Rosales Safe-Completion Obstructions & 3-AP-Free Parity Rigidity:**
   - `rosales_extremum_trap` & `rosales_no_safe_enumeration` (Rosales Theorem 1, Dec 2026).
   - `rosales_parity_block_reflection` (Rosales Theorem 3, Dec 2026: reflection squeeze on $Q = P\,O\,E$).
   - `threeAPFree_adjacent_parity_lock`, `threeAPFree_ray_parity_separation`, `threeAPFree_int_parity_separation`, and `no_threeAPFree_tail_of_parity_conflict`: Exact global parity separation of 3-AP-free linear orders on $\mathbb{Z}$ and rays $[K, \infty)$.
3. **Full Van der Waerden's Theorem & Finite Monotone-Curve / Grid-Class Obstruction:**
   - `van_der_waerden`: Complete self-contained color-focusing proof of Van der Waerden's theorem for all $k, r \ge 1$.
   - `hasMonotoneAP_of_finite_monotone_cover` & `no_finite_monotone_cover_of_fourFree`: No 4-AP-free bijection can be covered by finitely many monotone subsequences (ruling out all finite permutation grid classes).
4. **Automatic Pumping Bound (`buchi-automatic-omega-orders`):**
   - `SyncDFA2`, `syncPairs`, `automatic_omega_order_pumping_bound`: Every $Q$-state synchronous 2-tape DFA recognizing an $\omega$-order on a canonical LSB-first digit domain (`w.getLast? ≠ some zero`, covering negabinary and balanced ternary) satisfies $|y| \ge |x| + |Q| \implies x \prec y$.
