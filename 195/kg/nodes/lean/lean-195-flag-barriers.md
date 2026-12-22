---
id: lean-195-flag-barriers
title: "Lean 4 Formalization: Single-Cut 2-Adic Escape Barrier, Outward Sign-Pincer 6-AP (3/2), Finitary Atom-Annihilation & 5-Line 3-Band Twin-Ray No-Go"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-prover
created: 2026-12-22
sources:
  - "195/Erdos195/FlagBarriersAndTwinNoGo.lean"
tags: [erdos-195, lean4, flag-algebras, two-adic-escape, sign-pincer, szemeredi-atomless, twin-ray, three-band]
edges:
  - to: flag-single-cut-2adic-escape-and-szemeredi-atomless
    rel: formalizes
    note: "Formalizes lt2IntDual, lt2IntColex, precEscape, single_cut_two_adic_escape_fourFree, finitary_atom_annihilation_4AP_free, and finitary_atom_annihilation_4AP_free_neg in Lean 4"
  - to: flag-sign-pincer-fork3-exact-rational-34708
    rel: formalizes
    note: "Formalizes outward_sign_pincer_6ap, sign_pincer_indicator_sum_le_three, and sign_pincer_finset_average_le in Lean 4"
  - to: sat-wave3-interleaved-twin-nogo-and-minimax-limsup
    rel: formalizes
    note: "Formalizes twinRay_threeBand_obstruction and noCross_self_contiguous_three_band_nogo in Lean 4"
  - to: lean-195-two-ray
    rel: depends_on
    note: "Uses TwoRay.noCross_self_iff for the 5-line twin-ray 3-band no-go proof"
  - to: lean-195-langlands-bridges
    rel: depends_on
    note: "Uses LanglandsBridges.not_pow_succ_padicValInt_dvd for the exact 2-adic escape barrier on all of Z"
---
# Lean 4 Module: `Erdos195/FlagBarriersAndTwinNoGo.lean`

Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (`lake build` clean, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## Formalized Wave 3 Theorems

1. **Single-Cut 2-Adic Escape Barrier (`#238`):**
   - `lt2IntDual` ($\triangleright_2$) and `lt2IntColex` ($\triangleleft_2$) on all of $\mathbb{Z}$, proved 3-AP-free (`lt2IntDual_no_3AP`, `lt2IntColex_no_3AP`) with exact 4-AP comparison reversal (`lt2IntColex_not_and_dual_4AP`).
   - `precEscape R` places `([-R, R], ◁₂)` (exact size `2R + 1`) strictly before `(ℤ \ [-R, R], ▷₂)`.
   - `single_cut_two_adic_escape_fourFree`: `precEscape R` has ZERO monotone 4-APs on all of $\mathbb{Z}$, certifying the exact `2.0` ceiling of every single-cut prefix flag-algebra LP/SDP.
2. **Outward Sign-Pincer 6-AP & Exact `3/2` Density Inequality (`#238`):**
   - `outward_sign_pincer_6ap`: On `((-3a-2b)t+j, (-2a-b)t+j, -at+j, bt+j, (a+2b)t+j, (2a+3b)t+j)` with `(a+b)t ≠ 0`, antisymmetry of the center pair forbids both outer 3-chains simultaneously.
   - `sign_pincer_indicator_sum_le_three` & `sign_pincer_finset_average_le`: Pointwise sum `≤ 3` and finite-average `3/2` density inequality (`a = b = 1`).
3. **Finitary Szemerédi Atom-Annihilation Lemma (`#238`):**
   - `finitary_atom_annihilation_4AP_free` & `finitary_atom_annihilation_4AP_free_neg`: Whenever `(K - 1) * u < K * ℓ`, positive (resp. negative) multiples `m ∈ {1, ..., K}` with `f.symm (±m * t) ∈ (ℓ * C * m * t, u * C * m * t]` are strictly increasing in `f.symm` and 4-AP-free (`|S| ≤ r₄(K)`).
4. **Zero-SAT 5-Line Twin-Ray 3-Band No-Go (`#236`):**
   - `twinRay_threeBand_obstruction` & `noCross_self_contiguous_three_band_nogo`: 4 `Ahead` steps prove no `NoCross A A` ray (without even needing `Clean A` or injectivity!) can satisfy `{0, 1, 2} ≺ {3, 5, 6} ≺ {8, 10}`.
