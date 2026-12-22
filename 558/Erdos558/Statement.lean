module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Order.Bounds.Defs

/-!
# Erdős Problem #558 — Official Statement

This module reproduces the exact mathematical statement of Erdős Problem #558 from
Google DeepMind's `formal-conjectures` repository:
<https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/558.lean>

*References:*
- [erdosproblems.com/558](https://www.erdosproblems.com/558)
- [Er81c] Erdős, P., *Some new problems and results in graph theory and other branches of
  combinatorial mathematics*. Combinatorics and graph theory (1981), 9–17.

## Exact correspondence with `FormalConjectures/ErdosProblems/558.lean`

In DeepMind's `FormalConjectures/ErdosProblems/558.lean` (pinned to `leanprover/lean4:v4.35.0`
and `mathlib` `v4.35.0`), the problem is stated as:

```lean
namespace Erdos558

open SimpleGraph

def erdos_558.answer : ℕ → ℕ → ℕ → ℕ := by sorry

@[category research open, AMS 5, question value]
theorem erdos_558 :
    let R : ℕ → ℕ → ℕ → ℕ := erdos_558.answer
    ∀ k ≥ 1, ∀ s ≥ 1, ∀ t ≥ 1,
      IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
        ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i} (R k s t) := by
  sorry

end Erdos558
```

Syntactic differences in this standalone project (all mathematically identical):
1. Depends directly on `Mathlib` `v4.35.0` rather than `FormalConjecturesUtil`, omitting the
   `FormalConjectures` linter attributes (`@[category research open, AMS 5, question value]`).
2. Replaces the `sorry`-backed `erdos_558.answer` / `theorem erdos_558` stub with the
   `sorry`-free specification `Erdos558Statement (R : ℕ → ℕ → ℕ → ℕ) : Prop`, whose body is
   verbatim identical to `theorem erdos_558`.
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/--
The `k`-color bipartite Ramsey property at vertex count `m`: every `k`-coloring of the edges
of the complete graph `K_m` contains a monochromatic copy of `K_{s,t}`.
-/
def RamseyProp (k s t m : ℕ) : Prop :=
  ∀ C : TopEdgeLabeling (Fin m) (Fin k),
    ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i

/--
`IsBipartiteRamsey k s t n` asserts that `n` is the exact `k`-color Ramsey number
`R_k(K_{s,t})`: the least `m : ℕ` such that every `k`-coloring of the edges of `K_m` contains
a monochromatic copy of `K_{s,t}`.

This uses the exact `IsLeast` predicate from `FormalConjectures/ErdosProblems/558.lean`.
-/
def IsBipartiteRamsey (k s t n : ℕ) : Prop :=
  IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
    ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i} n

/--
Exact mathematical statement of Erdős Problem #558 from
`FormalConjectures/ErdosProblems/558.lean`:

Let $R_k(G)$ denote the minimal $m$ such that if the edges of $K_m$ are $k$-coloured then there
is a monochromatic copy of $G$. Determine $R_k(K_{s,t})$ where $K_{s,t}$ is the complete
bipartite graph with $s$ vertices in one component and $t$ in the other, for positive integers
$k, s, t$.
-/
def Erdos558Statement (R : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ k ≥ 1, ∀ s ≥ 1, ∀ t ≥ 1,
    IsLeast {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
      ∃ i, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i} (R k s t)

theorem isBipartiteRamsey_iff_isLeast_ramseyProp (k s t n : ℕ) :
    IsBipartiteRamsey k s t n ↔ IsLeast {m : ℕ | RamseyProp k s t m} n :=
  Iff.rfl

theorem erdos558Statement_iff (R : ℕ → ℕ → ℕ → ℕ) :
    Erdos558Statement R ↔ ∀ k ≥ 1, ∀ s ≥ 1, ∀ t ≥ 1, IsBipartiteRamsey k s t (R k s t) :=
  Iff.rfl

end Erdos558
