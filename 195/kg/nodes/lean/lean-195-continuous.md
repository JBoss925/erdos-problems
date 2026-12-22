---
id: lean-195-continuous
title: "Lean 4 Formalization: Continuous Erdős #195 — Bit-Flip Involution (0 monotone 5-APs), Staggered (4,2) Polarity Shells (k_cont^ae <= 4) & Universal Mixed-Radix 4-AP Theorem (k_cont^mixed-radix = 4)"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-prover
created: 2026-12-22
sources:
  - "195/Erdos195/Continuous.lean"
  - "195/Erdos195/MixedRadix.lean"
tags: [erdos-195, lean4, continuous-analogue, bit-flip, measure-preserving, polarity-shells, staggered-shells, mixed-radix, exact-k-4]
edges:
  - to: geom-continuous-erdos195-bitflip-refutation
    rel: formalizes
    note: "Formalizes bitFlip (h(x) = x XOR 1/3) on [0,1) minus triadic dyadics: functional equations, involution, one_sub symmetry, BijOn, Lebesgue measure preservation, boundary 3-AP exclusion and continuous_bitflip_five_ap_free"
  - to: geom-continuous-erdos195-sharp-bound-5
    rel: formalizes
    note: "Formalizes midpoint_crossing_wall, symmetric R = 4 polarityShellMap (BijOn, measure preserving) and continuous_polarity_shells_six_ap_free (k_cont^ae <= 5)"
  - to: geom-continuous-erdos195-exact-adenwalla-bracket-4
    rel: formalizes
    note: "Formalizes sharp_half_length_wall, staggered (R, s) = (4, 2) staggeredShellMap (BijOn, measure preserving) and continuous_staggered_shells_five_ap_free (k_cont^ae <= 4)"
  - to: geom-continuous-universal-mixed-radix-and-tree-4ap-theorem
    rel: formalizes
    note: "Formalizes Theorem 1 (Universal Mixed-Radix Digit-Permutation 4-AP Theorem) as universal_mixedRadix_four_ap_pos_measure and universal_mixedRadix_four_ap"
  - to: continuous-measure-preserving-monotone-ap
    rel: formalizes
    note: "Machine-checks the continuous measure-preserving bracket: explicit 5-AP-free measure-preserving bijection R -> [0, inf) a.e., and k_cont = 4 exactly on the mixed-radix class"
  - to: lean-195-scaffold
    rel: depends_on
    note: "Part of the Erdos195 Lean library (root module Erdos195.lean)"
---
# Lean 4 Modules: `Erdos195/Continuous.lean` + `Erdos195/MixedRadix.lean`

Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (`lake build` clean, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## `Continuous.lean` (Waves 2–3, `#206`, `#224`)

1. **Alternating-bit-flip involution `bitFlip` (`h(x) = x ⊕ 1/3`)** on `unitDom = [0, 1) \ ⅓ℤ[½]`:
   `bitFlip_func_eq_left/right` (exact functional equations), `bitFlip_involutive`, `bitFlip_one_sub`,
   `bitFlip_bijOn_unitDom`, `bitFlip_measurePreserving`, `one_sub_bitFlip_measurePreserving`.
2. **Avoidance & wall lemmas:** `continuous_bitflip_boundary_3ap_free`, `continuous_bitflip_five_ap_free`
   (ZERO monotone 5-APs), `midpoint_crossing_wall`, `sharp_half_length_wall`, `Shell.no_five_ap`.
3. **Symmetric `R = 4` polarity shells:** `polarityShellMap_bijOn`, `polarityShellMap_measurePreserving`,
   `continuous_polarity_shells_six_ap_free` ($k_{\mathrm{cont}}^{\mathrm{a.e.}} \le 5$).
4. **Staggered `(R, s) = (4, 2)` polarity shells:** `staggeredShellMap_bijOn`,
   `staggeredShellMap_measurePreserving`, `continuous_staggered_shells_five_ap_free`
   ($k_{\mathrm{cont}}^{\mathrm{a.e.}} \le 4$ — exact continuous counterpart of Adenwalla 2022).

## `MixedRadix.lean` (Wave 4, `#231`)

- `universal_mixedRadix_four_ap_pos_measure`: for EVERY radix sequence `B k ≥ 2` and EVERY digit-permutation
  sequence `π k : Equiv.Perm (Fin (B k))`, one fixed step `d > 0` yields a monotone 4-AP of `mixedRadixMap B hB π`
  from every starting point of a positive-Lebesgue-measure set in `[0, 1)`.
- `universal_mixedRadix_four_ap`: `MonotoneContAP (mixedRadixMap B hB π) (Set.Ico 0 1) 4`.
- With `continuous_bitflip_five_ap_free`: $k_{\mathrm{cont}}^{\mathrm{mixed\text{-}radix}}([0,1)) = 4$ exactly.
