---
id: lean-195-phase2-discoveries
title: "Lean 4 Formalization: Convex-Hull Localization, D^(∞) Closure, 2-Adic Twin Rays, Ho Deadlocks, Coset-Averaged limsup & Zero-Loss Fourier Contraction"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-prover
created: 2026-12-22
sources:
  - "195/Erdos195/Phase2Discoveries.lean"
tags: [erdos-195, lean4, convex-hull, dinf-closure, 2adic-twin-ray, ho-deadlock, coset-limsup, fourier-contraction]
edges:
  - to: digraph-convex-hull-localization-and-d2-closure
    rel: formalizes
    note: "Formalizes forcedEdgeWitnessEquiv, convex_hull_cycle_localization, filled_interval_digraph_acyclic, and ForcedClosure soundness/acyclicity in Lean 4"
  - to: digraph-dinf-hierarchy-and-ambient-halo-delocalization
    rel: formalizes
    note: "Formalizes inductive Level-2/Level-3 closure ForcedClosure soundness and acyclicity in Lean 4"
  - to: digraph-sqrt-r-percolation-and-spectral-transition
    rel: formalizes
    note: "Formalizes convex-hull cycle localization supporting spectral nilpotency on (L,R) in Lean 4"
  - to: sat-twin-ray-diagonal-and-rank-phase-transition
    rel: formalizes
    note: "Formalizes bit_eq_at_v2_sum_succ, dualColex2_clean_and_noCrossSelf, and colex2_clean_and_noCrossSelf in Lean 4"
  - to: sat-ho-four-stream-interleaving-deadlock
    rel: formalizes
    note: "Formalizes ho_six_element_deadlock in Lean 4"
  - to: sat-multiscale-cut-pi01-phase-transition-and-coset-limsup
    rel: formalizes
    note: "Formalizes coset_averaged_limsup_of_weighted_cut_unsat in Lean 4"
  - to: fourier-sharp-coset-contraction-and-mod3-selection
    rel: formalizes
    note: "Formalizes sharp_character_coset_contraction and sharp_fourier_coset_contraction in Lean 4"
  - to: geom-balanced-22-shear-ho-deadlock-and-lopez-seams
    rel: formalizes
    note: "Formalizes ho_twin_ray_pure_22_deadlock in Lean 4"
  - to: geom-omega-star-omega-lag-obstruction-and-shells
    rel: formalizes
    note: "Formalizes sign_parity_cut_no_odd_diff_4ap in Lean 4"
  - to: lean-195-forced-digraph
    rel: depends_on
    note: "Extends ForcedDigraph.lean and LanglandsBridges.lean"
---
# Lean 4 Module: `Erdos195/Phase2Discoveries.lean`

Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (`lake build` clean, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## Formalized Phase 2 Discoveries

1. **Corridor I — Digraph Convex-Hull Localization & Fixed-Point Closure $D^{(\infty)}(P_n)$ (#204, #213):**
   - `forcedEdgeWitnessEquiv` & `forcedEdge_witness_unique`: Exact bijection $(a, b) \mapsto (3b - 2a, 2b - a)$ on $\mathbb{Z}^2$ (zero multi-edges).
   - `convex_hull_edge_monotone`, `convex_hull_cycle_localization`, `filled_interval_digraph_acyclic`: Every directed cycle of $D(P_n)$ lies strictly inside $(L, R) \cap U_n$; every filled interval $[L, R]$ is unconditionally acyclic.
   - `ForcedClosure`, `forcedClosure_respects_order`, `forcedClosure_acyclic`: Inductive Level-2 (R1/R2) + Level-3 (0-in-$P_n$) closure $D^{(\infty)}(P_n)$ proved sound and strictly acyclic.
2. **Corridors IV & VI — Non-$\omega$ 2-Adic Twin-Ray Solutions & Ho / Sign-Parity Refutations (#198, #206):**
   - `bit_eq_at_v2_sum_succ`, `dualColex2_clean_and_noCrossSelf`, `colex2_clean_and_noCrossSelf`: Both $\triangleright_2$ (with global minimum $0$) and $\triangleleft_2$ satisfy `CleanRel ∧ NoCrossRel` globally on $\mathbb{N}$.
   - `ho_six_element_deadlock` (6-element refutation of 4-stream Ho interleaving) & `ho_twin_ray_pure_22_deadlock` (4-line purely balanced `(2+2)` deadlock of twin Ho rays).
   - `sign_parity_cut_no_odd_diff_4ap`: Sign-parity cut $L = 2\mathbb{Z}_{<0} \cup (2\mathbb{Z}_{\ge 0} + 1) \prec R$ eliminates 100% of odd-step monotone 4-APs on $\mathbb{Z}$.
3. **Corridor V — Zero-Overhang Coset-Averaged $\limsup T_f(r)/r$ Reduction (#198):**
   - `coset_averaged_limsup_of_weighted_cut_unsat`: Exact pigeonhole bridge turning finite weighted multi-scale cut UNSAT on $[-R, R-1]$ into an unconditional asymptotic bound $\limsup_{r \to \infty} T_f(r)/r \ge c$.
4. **Corridor III — Sharp Zero-Loss Fourier–Coset Contraction Theorem (#201):**
   - `sharp_character_coset_contraction` & `sharp_fourier_coset_contraction`: Exact zero-$q$-loss inequality $q \mu_{\min} + \|\sum_{x \in P(f,r)} e(ax/q)\| \le T_f(r) + 1$.
