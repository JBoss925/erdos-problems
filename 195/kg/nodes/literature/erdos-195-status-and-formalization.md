---
id: erdos-195-status-and-formalization
title: "Erdős Problem #195: Live Open Status, Formal Conjectures Lean 4 Specification, and Companion #196"
type: paper
domain: additive-combinatorics
status: open
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://www.erdosproblems.com/195"
  - "https://www.erdosproblems.com/196"
  - "https://erdosproblemaday.com/problem/195"
  - "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean"
  - "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean"
tags: [erdos-195, erdos-196, formal-conjectures, lean4, status-audit]
edges:
  - to: erdos-195-problem
    rel: formalizes
    note: "Exact DeepMind Formal Conjectures Lean 4 statement and verified Dec 2026 open status"
  - to: degs-1977-classical-foundations
    rel: depends_on
    note: "Establishes the classical lower bound k >= 3"
  - to: adenwalla-2022-five-ap-free-z
    rel: depends_on
    note: "Establishes the sharp known upper bound k <= 4 formalized as leq_4_bound"
  - to: ho-2026-four-ap-free-nat
    rel: analogous_to
    note: "Companion problem #196 on N was resolved negatively (k(N) = 3) in Sep 2026"
  - to: marquez-2026-two-ray-no-cross
    rel: reformulates
    note: "Formalizes three_or_four and three_iff_no_cross against the verbatim FC predicates"
---

# Erdős Problem #195: Live Status & DeepMind Formalization

## Exact Mathematical Statement

Originally posed by Erdős and Graham (1979, 1980), [[erdos-195-problem]] asks:

> What is the largest integer $k$ such that in every one-sided permutation (enumeration / bijection) $f : \mathbb{N} \simeq \mathbb{Z}$ of the integers, there must exist a monotone $k$-term arithmetic progression $f(i_1), f(i_2), \dots, f(i_k)$ with $i_1 < i_2 < \dots < i_k$ and $f(i_j) = a + (j-1)d$ for some $a \in \mathbb{Z}$ and $d \in \mathbb{Z} \setminus \{0\}$?

Here "monotone" means either strictly increasing ($d > 0$) or strictly decreasing ($d < 0$) in value as the index $i_1 < \dots < i_k$ increases. The indices $i_1, \dots, i_k$ need not be consecutive and need not form an arithmetic progression.

Equivalently, viewing $f$ as an $\omega$-order $\prec_f$ on $\mathbb{Z}$ (defined by $x \prec_f y \iff f^{-1}(x) < f^{-1}(y)$), a monotone $k$-AP is a chain $a \prec_f a+d \prec_f \dots \prec_f a+(k-1)d$ with $d \neq 0$.

## Verified Open Status (as of December 22, 2026)

Live verification across all primary registries confirms that **Erdős Problem #195 remains strictly OPEN**, with the answer bracketed to the binary choice $k \in \{3, 4\}$:

1. **`erdosproblems.com/195` & `/forum/thread/195/proof-claims`:** Open; **0 comments**, **0 proof claims**, **0 expositions**. Records Geneson (2019) $k \le 5$ and Adenwalla (2022) $k \le 4$, and links to `#194` and `#196`.
2. **`erdosproblemaday.com/problem/195`:** Listed as `OPEN`. Contains 8 community submissions between Dec 9 and Dec 22, 2026 (Josh Feingold $\times 4$, Nicolas Fernando Martini, Abraham Ledesma Márquez, Ignacio Rosales, Lidia López Sanz), **every single one explicitly labeled `PARTIAL`** and leaving $k = 3$ vs $k = 4$ unresolved.
3. **Companion Problem `#196` (`erdosproblems.com/196`, `FormalConjectures/ErdosProblems/196.lean`):** Asks whether every bijection $f : \mathbb{N} \simeq \mathbb{N}$ contains a monotone 4-AP. **SOLVED (NO, $k(\mathbb{N}) = 3$)** in September 2026 by [[ho-2026-four-ap-free-nat]] (`arXiv:2609.12780`), with independent Lean 4 formalizations by Ho (`boonsuan/4ap`), Kruer–Kohlmeyer (`lkruer/conjectures`), and `coleski/erdos196`. Note the logical direction: constructing a 4-AP-free permutation on $\mathbb{N}$ does **not** settle $\mathbb{Z}$, whereas proving $k(\mathbb{N}) = 4$ would have forced $k(\mathbb{Z}) = 4$.

## Google DeepMind Formal Conjectures Specification (`195.lean`)

In `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`, the core predicates are:

```lean
def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨
  s = (List.range l).reverse.map (fun n ↦ a + n • d)

def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)
```

Notice a subtle formalization point: because `List.IsAPOfLengthWith` does **not** explicitly require $d \neq 0$, a non-injective function could trivially have $d = 0$, **but** because `f : ℕ ≃ ℤ` is an equivalence (`Equiv`) and `l.Pairwise (· < ·)` forces distinct indices, `f` maps distinct indices to distinct values, which automatically forces $d \neq 0$ for all $k \ge 2$!

In `FormalConjectures/ErdosProblems/195.lean`:

```lean
namespace Erdos195

def erdos_195.answer : ℕ := sorry

@[category research open, question value, AMS 5]
theorem erdos_195 :
    erdos_195.answer = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000018"]
theorem erdos_195.variants.leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000018"]
theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

end Erdos195
```

Both `leq_5_bound` (Geneson 2019) and `leq_4_bound` (Adenwalla 2022) were linked to Lean 4 formalizations via `PALOMAR-2026-12-15-000018` (merged Dec 17, 2026 in PR `#10583`), and independently kernel-proved alongside `unavoidable_three` ($k \ge 3$) and `three_or_four` in [[marquez-2026-two-ray-no-cross]].

## Exact Summary of Known Bounds Across Domains

| Domain & Order Type | Forced Monotone AP Length | Sharp Construction Avoiding Next Length | Status |
|---|---|---|---|
| Finite interval $[1, n]$ | $k = 2$ (3-AP avoidable for all $n$) | Binary parity interleaving ([[degs-1977-classical-foundations]]) | Solved |
| Arbitrary linear order on $\mathbb{Z}$ | $k = 2$ (3-AP avoidable) | 2-adic chaotic order ([[chaotic-orders-abj-hirose-saito-karolyi-komjath]]) | Solved |
| Doubly-infinite ($\mathbb{Z} \simeq \mathbb{N}$) | $k = 3$ (4-AP avoidable) | [[degs-1977-classical-foundations]] | Solved |
| One-sided $\mathbb{N}$ ($\mathbb{N} \simeq \mathbb{N}$, **#196**) | **$k = 3$** (4-AP avoidable) | [[ho-2026-four-ap-free-nat]] (Sep 2026) | **Solved (2026)** |
| Doubly-infinite $\mathbb{Z}$ ($\mathbb{Z} \simeq \mathbb{Z}$) | $k \in \{3, 4\}$ | 5-AP-free by [[adenwalla-2022-five-ap-free-z]] Thm 2 | Open |
| One-sided $\mathbb{Z}$ ($\mathbb{N} \simeq \mathbb{Z}$, **#195**) | **$k \in \{3, 4\}$** | 5-AP-free by [[adenwalla-2022-five-ap-free-z]] Thm 1 | **OPEN** |

## Open Questions & Bridge Hooks

- **Binary Formal Target:** Proving `erdos_195.answer = 3` reduces to exhibiting a single `f : ℕ ≃ ℤ` with `¬ HasMonotoneAP f 4` (or equivalently two injective `Clean` rays with `NoCross` per [[marquez-2026-two-ray-no-cross]]). Proving `erdos_195.answer = 4` reduces to deriving a finite-stage contradiction from `∀ a b, p a < p b → p b < p (2*b-a) → ¬ (p (2*b-a) < p (3*b-2*a))` for injective `p : ℤ → ℕ`.
- **Lean Reusability:** Both `AbrahamCete/erdos-195-lean` and `rolottr/erdos-195-rank-growth` already provide Mathlib v4.34.1 bridges matching DeepMind's exact `HasMonotoneAP` definition by `Iff.rfl`.
