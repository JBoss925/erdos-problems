---
id: lean-195-joint23-sharp-ratio
title: "Lean 4 Formalization: Branch-Free C < 15/7 Bounded-Ratio Proof, Joint (2,3)-Scale Rigidity (x < -4x), 2/3-Contraction & Halo Reach"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-prover
created: 2026-12-22
sources:
  - "195/Erdos195/Joint23AndSharpRatio.lean"
tags: [erdos-195, lean4, bounded-ratio, fifteen-sevenths, joint23-scale, two-thirds-contraction, halo-reach]
edges:
  - to: padic-bounded-ratio-branchfree-proof-1ray-and-v3-sparsity
    rel: formalizes
    note: "Formalizes zero-branching boundedRatio_lt_fifteen_sevenths_int_impossible and boundedRatio_lt_fifteen_sevenths_with_slack in Lean 4"
  - to: padic-joint23-rigidity-x-lt-neg4x-and-3div-extinction
    rel: formalizes
    note: "Formalizes joint23_scaleInvariant_lt_neg_four_mul, joint23_two_thirds_contraction, joint23_eventually_pow_two_dominates, and two_scaleInvariant_halo_reach in Lean 4"
  - to: lean-195-bounded-ratio-base3
    rel: depends_on
    note: "Builds directly on BoundedRatioAndBase3.lean, ForcedDigraph.lean, and LanglandsBridges.lean"
---
# Lean 4 Module: `Erdos195/Joint23AndSharpRatio.lean`

Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (`lake build` clean, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## Formalized Wave 2–3 Theorems

1. **Zero-Branching 7-Line Bounded-Ratio Refutation (`C < 15/7`, ALL `K : ℝ` on `ℤ`, #228):**
   - `boundedRatio_lt_fifteen_sevenths_int_impossible`: Branch-free, zero-`decide` 7-line proof on `{-1, 0, 1, 3, 4, 5, 7, 10, 11, 15}` ruling out `BoundedRatio f C 0` for all $C < 15/7$ (strictly beating Roma-Shem Theorem C $\lambda = 2$).
   - `boundedRatio_lt_fifteen_sevenths_with_slack`: Eliminates arbitrary additive slack $K \in \mathbb{R}$ via rational approximation + `boundedRatio_homogeneous_reduction`.
2. **Joint `(2, 3)`-Scale Rigidity, `2/3`-Contraction & Halo Reach (#228, #232):**
   - `joint23_scaleInvariant_lt_neg_four_mul`: Every Joint $(2, 3)$-scale-invariant 4-AP-free bijection obeys $f^{-1}(x) < f^{-1}(-4x)$ for all $x \neq 0$.
   - `joint23_two_thirds_contraction` & `joint23_eventually_pow_two_dominates`: Finite predecessor radius $M$ for $\pm 2$ implies $\pm 2 \prec 2^j w$ whenever $3^j |w| > M$, and $\pm 1 \prec 2^{k-1} w$ for ALL $w \neq 0$ once $3^k > M$.
   - `two_scaleInvariant_halo_reach`: Every 2-scale-invariant 4-AP-free bijection forces $3^n x \in P(f, R)$ whenever $|2^n x| \le R$ ($n \ge 1, x \neq 0$), yielding polynomial halo reach $\Theta(R^{\log_2 3})$.
