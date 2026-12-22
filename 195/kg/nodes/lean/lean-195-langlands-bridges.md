---
id: lean-195-langlands-bridges
title: "Lean 4 Formalization: Coset-Bias Contraction, Mirsky Layers, 2-adic/3-adic Triangles & Scale-Invariant 3x<2x Rigidity"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-prover
created: 2026-12-22
sources:
  - "195/Erdos195/LanglandsBridges.lean"
tags: [erdos-195, lean4, coset-bias, equidistribution, mirsky-layers, padic-zigzag, scale-invariance]
edges:
  - to: additive-energy-self-similar-density-increment
    rel: formalizes
    note: "Formalizes coset_bias_contraction_nat, coset_bias_contraction_freq, and linear_rank_equidistribution_or_blowup_dichotomy in Lean 4"
  - to: poset-dimension-erdos-szekeres-4ap
    rel: formalizes
    note: "Formalizes mirskyHeight, mirskyDepth, mirsky_pair_injective, mirskyHeight_layer_fourAPFree, and mirskyDepth_layer_fourAPFree in Lean 4"
  - to: padic-valuation-triangle-4ap
    rel: formalizes
    note: "Formalizes two_adic_ball_convex_no_3AP, two_adic_valuation_zigzag_4AP, no_nonconst_monotone_v2_on_4AP, three_adic_ball_convex_no_4AP, and exists_three_adic_ball_convex_with_3AP in Lean 4"
  - to: scale-invariant-affine-semigroup-orders
    rel: formalizes
    note: "Formalizes scaleInvariant_zero_min, scaleInvariant_orbit_strictMono, scaleInvariant_two_three_lt_two, scaleInvariant_two_pow_chain, and no_simultaneous_two_affine_invariance in Lean 4"
  - to: lean-195-scaffold
    rel: depends_on
    note: "Builds directly on Basic.lean and UpperBound.lean"
---
# Lean 4 Module: `Erdos195/LanglandsBridges.lean`

Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (`lake build` clean, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## Formalized Cross-Domain Bridge Theorems

1. **Coset-Bias Contraction & Equidistribution / Blow-Up Dichotomy (Corridor III):**
   - `coverPrefix`, `coverPrefixCosetCount`, `sum_coverPrefixCosetCount`, `coset_bias_contraction_nat`: Exact finite inequality `rankGrowth g ((r - c) / q) + 1 ≤ #(P(f, r) ∩ (qℤ + c))`.
   - `coset_bias_contraction_freq` & `linear_rank_equidistribution_or_blowup_dichotomy`: Exact three-way dichotomy between `Erdos195Answer 4`, universal superlinear blow-up (`T_f(r)/r → ∞`), and simultaneous mod-$q$ equidistribution of near-extremal tight covering prefixes.
2. **Mirsky-Layer 4-AP-Freeness & 2D Poset Embedding (Corridor VI):**
   - `mirskyHeight`, `mirskyDepth`, `mirsky_pair_injective`: Well-founded longest increasing/decreasing subsequence ranks with injective 2D embedding $x \mapsto (h_f(x), d_f(x))$.
   - `mirskyHeight_layer_fourAPFree` & `mirskyDepth_layer_fourAPFree`: Every height layer $A_r$ and dual depth layer $B_s$ of a 4-AP-free bijection is 4-AP-free as a subset of $\mathbb{Z}$.
3. **2-adic Valuation Zig-Zag Dichotomy & 3-adic Selective Kill (Corridor IV):**
   - `two_adic_ball_convex_no_3AP`: Every 2-adic ball-convex order avoids monotone 3-APs.
   - `two_adic_valuation_zigzag_4AP` & `no_nonconst_monotone_v2_on_4AP`: Exact 3-case 2-adic valuation profile on every 4-AP; no 4-AP admits a non-constant monotone 2-adic valuation profile.
   - `three_adic_ball_convex_no_4AP` & `exists_three_adic_ball_convex_with_3AP`: Every transitive 3-adic ball-convex order avoids monotone 4-APs, while the explicit 3-adic lexicographic order `lt3Adic` is 3-adic ball-convex and contains the monotone 3-AP `(0, 1, 2)`.
4. **Scale-Invariant `3x ≺ 2x` Rigidity Theorem (Corridor III):**
   - `scaleInvariant_zero_min` & `scaleInvariant_orbit_strictMono`: For every $m$-scale-invariant bijection ($|m| \ge 2$), $0$ is the unique minimum and $f^{-1}(x) < f^{-1}(mx)$ for all $x \neq 0$.
   - `scaleInvariant_two_three_lt_two`, `scaleInvariant_two_pow_chain`, `no_simultaneous_two_affine_invariance`: Every 2-scale-invariant 4-AP-free bijection obeys $0 \prec x \prec 2x$, $3x \prec 2x$, and $3^n x \prec 2^n x$ for all $x \neq 0, n \ge 1$; no bijection is simultaneously invariant under $x \mapsto 2x$ and $x \mapsto 2x + 1$.
