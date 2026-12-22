---
id: lean-195-scaffold
title: "Lean 4 Formalization Scaffold, Verbatim DeepMind Statement, and {3, 4} Bracket for Erdős #195"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-setup
created: 2026-12-22
sources:
  - "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean"
  - "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean"
  - "https://arxiv.org/abs/2211.04451"
  - "https://www.erdosproblems.com/195"
tags: [erdos-195, lean4, formal-conjectures, adenwalla-2022, two-ray, rank-growth, bracket]
edges:
  - to: erdos-195-problem
    rel: formalizes
    note: "Machine-verifies the verbatim DeepMind FormalConjectures statement, foundational equivalences, k >= 3 lower bound, k <= 4 Adenwalla upper bound, and exact {3, 4} bracket"
  - to: erdos-195-status-and-formalization
    rel: formalizes
    note: "Reproduces DeepMind FormalConjectures List.IsAPOfLengthWith, List.IsAPOfLength, HasMonotoneAP, and sSup predicate rfl-identically in Lean v4.35.0"
  - to: adenwalla-2022-five-ap-free-z
    rel: formalizes
    note: "Fully formalizes Adenwalla (2022) Theorem 1 (explicit base-8 block bijection avoiding monotone 5-APs), proving DeepMind's erdos_195.variants.leq_4_bound and leq_5_bound"
  - to: marquez-2026-two-ray-no-cross
    rel: formalizes
    note: "Formalizes FourFree, Nat.nth injective ranking compression (three_iff), and Márquez's Ray / Clean / Ahead / NoCross definitions with the necessity direction twoRay_of_fourFree"
  - to: martini-2026-rank-growth-bounds
    rel: formalizes
    note: "Formalizes Martini's rank-growth function rankGrowth f r = max_{x in [-r, r]} f.symm x together with monotonicity and the baseline pigeonhole bound 2*r <= rankGrowth f r"
---

# Lean 4 Formalization Scaffold for Erdős Problem #195

## Workspace & Toolchain Configuration

- **Workspace root:** `195/` (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `.gitignore`)
- **Toolchain:** `leanprover/lean4:v4.35.0` + `mathlib` `v4.35.0` (rev `56a005855ea17e0b0958f73ec801ae140b0a1679`), reusing the cached `.lake/packages` from `273/` with zero Mathlib rebuild.
- **Lean 4.35.0 hygiene:** Every module uses `module`, `public import ...`, `@[expose] public section`, and `push Not`. Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `set_option` escape hatches; all headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## Module Architecture & Formalized Theorems

### 1. `Erdos195/Statement.lean` — Verbatim DeepMind Formal Conjectures Interface
Reproduces Google DeepMind's `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` and `FormalConjectures/ErdosProblems/195.lean` verbatim:
- `List.IsAPOfLengthWith`, `List.IsAPOfLength`, `HasMonotoneAP` (exact token-for-token definitions).
- `Erdos195.Erdos195Set := {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`.
- `Erdos195.Erdos195Answer (k : ℕ) : Prop := k = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}` with `erdos195Answer_rfl` and `erdos195Answer_of_isGreatest`.

### 2. `Erdos195/Basic.lean` — Core Equivalences, Invariances, `k ≥ 3`, and 2026 Interfaces
- **Index, difference, and rank equivalences:**
  - `list_isAPOfLength_iff_forward` (eliminates the `.reverse` branch over `ℤ`).
  - `hasMonotoneAP_iff_strictMono_int`, `hasMonotoneAP_iff_strictMono_ne_zero`, `hasMonotoneAP_equiv_iff_rank`.
  - Concrete specializations `hasMonotoneAP_three_iff`, `hasMonotoneAP_four_iff`, `hasMonotoneAP_five_iff`, plus `FourFree` and `fourFree_symm_iff`.
- **Monotonicity in `k`:** `hasMonotoneAP_mono_le`, `hasMonotoneAP_of_succ`, `erdos195Set_downward_closed`.
- **Symmetries & compression:**
  - Sign flip (`hasMonotoneAP_neg_iff`, `hasMonotoneAP_equiv_neg_iff`), translation (`hasMonotoneAP_add_const_iff`, `hasMonotoneAP_equiv_addRight_iff`), nonzero scaling (`hasMonotoneAP_mul_const_iff`), strictly monotone subsequence inheritance (`HasMonotoneAP.comp_strictMono`).
  - **Order Compression Lemma** (`exists_equiv_order_iso_of_injective`, `exists_equiv_avoiding_iff_exists_injective_rank`, `exists_equiv_avoiding_four_iff`): compresses any injective ranking $p : \mathbb{Z} \hookrightarrow \mathbb{N}$ via `Nat.nth` into a bijection $f : \mathbb{N} \simeq \mathbb{Z}$ preserving strict order.
  - **Coset Restriction Invariance** (`exists_equiv_avoiding_of_coset`): restricting any monotone-$k$-AP-free bijection $\mathbb{N} \simeq \mathbb{Z}$ to any infinite arithmetic progression $m\mathbb{Z} + r$ ($m \neq 0$) yields another monotone-$k$-AP-free bijection $\mathbb{N} \simeq \mathbb{Z}$.
- **Elementary lower bound (`k ≥ 3`):**
  - `unavoidable_three`: every bijection $f : \mathbb{N} \simeq \mathbb{Z}$ contains a monotone 3-AP (via $a = f(0)$, $b = f(1)$, $c = 2b - a = f(m)$ with $m > 1$).
  - `three_mem_erdos195Set : 3 ∈ Erdos195Set`.
- **2026 Structural Interfaces:**
  - **Márquez two-ray decomposition** ([[marquez-2026-two-ray-no-cross]]): `Ray`, `Clean`, `Ahead`, `NoCross`, `posRay`, `negRay`, and `twoRay_of_fourFree`.
  - **Martini rank-growth function** ([[martini-2026-rank-growth-bounds]]): `rankGrowth f r := (Finset.Icc (-(r : ℤ)) (r : ℤ)).sup (fun x => f.symm x)`, `le_rankGrowth_of_mem_Icc`, `rankGrowth_mono`, and `two_mul_le_rankGrowth` ($2r \le T_f(r)$).

### 3. `Erdos195/UpperBound.lean` — Full Adenwalla (2022) `k ≤ 4` Proof & Exact `{3, 4}` Bracket
Formalizes Theorem 1 of [[adenwalla-2022-five-ap-free-z]] using the unified base-8 magnitude `magNat x := if 0 ≤ x then x.toNat else (-1 - x).toNat` (satisfying `magNat (x / 8) = magNat x / 8` for all $x \in \mathbb{Z}$), alternating 3-bit reversal residue orderings mod 8 (`revBits3` vs `7 - revBits3`), and `exists_equiv_avoiding_iff_exists_injective_rank`:
- `Adenwalla.block_no_3AP`: every block $X_i$ ($i \ge 1$) avoids monotone 3-APs.
- `Adenwalla.no_4AP_consecutive`: no monotone 4-AP splits $2+2$ across consecutive blocks $X_i, X_{i+1}$.
- `Adenwalla.adenRank_no_5AP` & `exists_equiv_avoiding_five`: explicit bijection $f : \mathbb{N} \simeq \mathbb{Z}$ avoiding monotone 5-APs (also cleanly closing the $a_4 = -1$ edge case via `no_3AP_ending_neg_one`).
- **Headline DeepMind & Bracket Theorems:**
  - `erdos_195_leq_4_bound`: $4 \ge \sup \{k \in \mathbb{N} \mid \forall f : \mathbb{N} \simeq \mathbb{Z},\; \mathrm{HasMonotoneAP}\; f\; k\}$ (DeepMind `erdos_195.variants.leq_4_bound`).
  - `erdos_195_leq_5_bound`: $5 \ge \sup \{k \in \mathbb{N} \mid \forall f : \mathbb{N} \simeq \mathbb{Z},\; \mathrm{HasMonotoneAP}\; f\; k\}$ (DeepMind `erdos_195.variants.leq_5_bound`).
  - `erdos_195_geq_3_bound`: $3 \le \sup \{k \in \mathbb{N} \mid \forall f : \mathbb{N} \simeq \mathbb{Z},\; \mathrm{HasMonotoneAP}\; f\; k\}$.
  - `erdos_195_three_or_four`: `Erdos195Answer 3 ∨ Erdos195Answer 4`.
  - `erdos195Answer_four_iff`, `erdos195Answer_three_iff`, `erdos195Answer_three_iff_fourFree`.

---

## Open Questions & Bridge Hooks

1. **Two-Ray Sufficiency (`three_iff_no_cross`):** `Basic.lean` provides `twoRay_of_fourFree` (necessity); Phase 2 Lean provers can add the sufficiency direction (`merge_iff`) to complete Márquez's exact `NoCross` equivalence for [[erdos-195-problem]].
2. **Forced-Precedence Digraph & Rank-Growth Obstructions:** Both `rankGrowth` and `exists_equiv_avoiding_of_coset` are now directly importable for formalizing the Forced-Precedence Digraph acyclicity (`IsAcyclic`), the Coset-Bias Contraction Lemma, and rational SDP/LP rank-growth certificates pushing past Martini's $3.6563$.
3. **Resolving the Dichotomy (`Erdos195Answer 3` vs `Erdos195Answer 4`):** Any Phase 2 proof of either `∃ p : ℤ → ℕ, Function.Injective p ∧ FourFree p` or `∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4` immediately resolves `Erdos195Answer 3` or `Erdos195Answer 4` in one line via `erdos195Answer_three_iff_fourFree` or `erdos195Answer_four_iff`.
