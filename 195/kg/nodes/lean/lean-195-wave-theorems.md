---
id: lean-195-wave-theorems
title: "Lean 4 Formalization: Gabor Sideband Lifting, Domain-Wall Collision Dichotomy, 2-Adic Reverse-Monotonicity, ForcedInf Horn Closure, Sharp rho* = 2 Continuous 3-AP Theorem, Permuton Bound & Connected-Torus Crossover"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-bridges
created: 2026-12-22
sources:
  - "195/Erdos195/WaveTheorems.lean"
tags: [erdos-195, lean4, gabor-lifting, fourier-coset, domain-wall, two-adic, forced-inf, aspect-ratio, permuton, torus-ergodic]
edges:
  - to: fourier-gabor-soliton-lifting-and-cross-track-spectral-unification
    rel: formalizes
    note: "Formalizes norm_cexp2pi_sub_le, gabor_sideband_lifting, local_zero_loss_fourier_coset and gabor_sideband_local_coset_contraction (#215)"
  - to: fourier-parity-domain-wall-soliton-and-equal-measure-torus
    rel: formalizes
    note: "Formalizes domain_wall_single_kills_odd_diff (W = 1 kills all odd-step monotone 4-APs) and domain_wall_collision_two_walls (W = 2 re-opens them) (#215)"
  - to: digraph-convex-hull-localization-and-d2-closure
    rel: formalizes
    note: "Formalizes lt2Tree, two_adic_reverse_monotonicity (a < b implies 2b-a < 3b-2a) and two_adic_prefix_digraph_acyclic (#204)"
  - to: digraph-dinf-hierarchy-and-ambient-halo-delocalization
    rel: formalizes
    note: "Formalizes the unified 3-clause Horn closure ForcedInf (D^(inf)): forcedInf_sound, forcedInf_acyclic, forcedInf_of_forcedEdge, forcedInf_closed_three_ap (#213)"
  - to: fourier-aspect-ratio-rho2-and-torus-m7-m8-order-sat
    rel: formalizes
    note: "Formalizes universal_continuous_3ap_aspect_lt_two (all k >= 5, max L < 2 min L) and sharpness witness no_cont_3ap_k5_rho_two (#218, #226)"
  - to: fourier-universal-single-arc-torus-m5-and-line-m29-theorem
    rel: formalizes
    note: "Formalizes the equal-length corollary universal_continuous_3ap_k5 and the k = 4 witness no_cont_3ap_k4"
  - to: fourier-torus-m0-threshold-and-crossover-obstruction
    rel: formalizes
    note: "Formalizes connected_torus_2slice_crossover via regularity, a tube lemma and ergodicity of irrational rotations of AddCircle (#201)"
  - to: padic-scale-invariant-omega-rigidity-and-extinction
    rel: formalizes
    note: "Formalizes scaleInvariant_neg_orbit_strictMono (negative m with |m| >= 2) and scaleInvariant_three_opposite_sign_rigidity (#210)"
  - to: permuton-singular-ap-functional-bridge
    rel: formalizes
    note: "Formalizes volume_four_ap_triangle and piecewise_continuous_permuton_bound (Lambda_4 >= 1/(6K)) (#218)"
  - to: lean-195-forced-digraph
    rel: depends_on
    note: "Imports ForcedDigraph.lean (ForcedEdge, ForcedPath) for the ForcedInf closure and 2-adic prefix acyclicity"
---
# Lean 4 Module: `Erdos195/WaveTheorems.lean`

Authored by `lean-195-bridges`; integrated into the library root `Erdos195.lean` and audited by `lean-195-prover`. Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (full `lake build` clean, 0 warnings, 0 `sorry`, every public declaration strictly within `[propext, Classical.choice, Quot.sound]`).

## Formalized Wave 1–5 Theorems

1. **Gabor Sideband-to-Local-Coset Lifting (`#215`):** `norm_cexp2pi_sub_le` ($\|e(\theta)-e(\varphi)\| \le 2\pi|\theta-\varphi|$); `gabor_sideband_lifting` (a windowed partition of half-width $\le L/2$ obeys $\max_j |\widehat g(W_j, a/q)| \ge |\widehat g(a/q+\eta)| - \pi|\eta|L$); `local_zero_loss_fourier_coset`; `gabor_sideband_local_coset_contraction` ($q\,\mu_{\min}(W_j) \le 1 - \delta/2$ when $\pi|\eta|L \le \delta/2$).
2. **Domain-Wall Collision Dichotomy (`#215`):** `domain_wall_single_kills_odd_diff` (one parity wall kills every odd-step monotone 4-AP on $\mathbb{Z}$) vs. `domain_wall_collision_two_walls` (two walls with gap `2` or `≥ 4` re-open odd-step 4-APs).
3. **2-Adic Reverse-Monotonicity (`#204`):** `lt2Tree pref` (general 2-adic binary-tree total order on $\mathbb{Z}$, decided at the lowest differing bit by an arbitrary per-node preference); `two_adic_reverse_monotonicity`: `lt2Tree pref a b → lt2Tree pref (2b − a) (3b − 2a)`; hence `two_adic_prefix_digraph_acyclic` (every `lt2Tree`-compatible prefix has acyclic $D(P_n)$, with no global 4-AP-freeness assumption).
4. **Unified Horn closure `ForcedInf` = $D^{(\infty)}$ (`#213`):** `forcedInf_sound` (sound for every 4-AP-free $f : \mathbb{N} \simeq \mathbb{Z}$), `forcedInf_acyclic`, `forcedInf_of_forcedEdge`, `forcedInf_closed_three_ap`.
5. **Sharp aspect ratio $\rho^* = 2$ continuous 3-AP theorem (`#218`, `#226`):** `universal_continuous_3ap_aspect_lt_two` (for every `k ≥ 5`, every partition with `max L < 2 min L` and every ordering has an open continuous monotone 3-AP); `universal_continuous_3ap_k5`; sharpness witnesses `no_cont_3ap_k4` and `no_cont_3ap_k5_rho_two`.
6. **Scale-invariant rigidity (`#210`):** `scaleInvariant_neg_orbit_strictMono`, `scaleInvariant_three_opposite_sign_rigidity`.
7. **Permuton bound & torus crossover (`#218`, `#201`):** `volume_four_ap_triangle` ($\mathrm{vol}_2 = (b-a)^2/6$), `piecewise_continuous_permuton_bound` ($\Lambda_4 \ge 1/(6K)$), `connected_torus_2slice_crossover` ($\Lambda_k^{\mathbb{T}}(A,\dots,A,B) > 0$ for $0 < \mu(A) < 1$, $k \ge 2$).
