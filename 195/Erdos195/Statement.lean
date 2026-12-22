module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Equiv.Defs

/-!
# Erdős Problem #195 — Official DeepMind Formal Conjectures Statement

This module reproduces the exact mathematical definitions and statement of Erdős Problem #195 from
Google DeepMind's `formal-conjectures` repository (pinned to `leanprover/lean4:v4.35.0` and
`mathlib` `v4.35.0`):
- <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean>
- <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean>

*References:*
- [erdosproblems.com/195](https://www.erdosproblems.com/195)
- [DEGS77] Davis, J. A., Entringer, R. C., Graham, R. L., and Simmons, G. J., *On permutations
  containing no long arithmetic progressions*. Acta Arith. 34 (1977), 81–90.
- [Ge19] Geneson, J., *Forbidden arithmetic progressions in permutations of subsets of the
  integers*. Discrete Math. 342 (2019), 1489–1491.
- [Ad22] Adenwalla, S., *Avoiding Monotone Arithmetic Progressions in Permutations of Integers*.
  arXiv:2211.04451 (2022).

## Exact Correspondence with `FormalConjectures/ErdosProblems/195.lean`

In DeepMind's `FormalConjectures/ErdosProblems/195.lean`, the problem is stated verbatim as:

```lean
namespace Erdos195

def erdos_195.answer : ℕ := sorry

theorem erdos_195 :
    erdos_195.answer = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

theorem erdos_195.variants.leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

theorem erdos_195.variants.leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  sorry

end Erdos195
```

where `List.IsAPOfLengthWith`, `List.IsAPOfLength`, and `HasMonotoneAP` are copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`.
-/

@[expose] public section

section DeepMindAP

variable {α : Type*} [AddCommMonoid α]

/--
A list version of `Set.IsAPOfLengthWith`. Copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`.
-/
def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

/--
A list version of `Set.IsAPOfLength`. Copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`.
-/
def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/--
A function `f : β → α` has a monotone `k`-term arithmetic progression if there exists a choice
of indices `b 1 < b 2 < ... < b k` such that the subsequence `f (b i)` forms an increasing or
decreasing arithmetic progression of length `k`. Copied verbatim from
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`.
-/
def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)

end DeepMindAP

namespace Erdos195

/--
The exact set of unavoidable monotone AP lengths for permutations `f : ℕ ≃ ℤ` in DeepMind's
`FormalConjectures/ErdosProblems/195.lean`.
-/
def Erdos195Set : Set ℕ :=
  {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}

/--
The exact mathematical answer predicate for Erdős Problem #195, matching DeepMind's
`erdos_195.answer = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}` definitionally (`rfl`).
-/
def Erdos195Answer (k : ℕ) : Prop :=
  k = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}

/-- Definitional (`rfl`) identity confirming `Erdos195Answer k` matches DeepMind's
`FormalConjectures/ErdosProblems/195.lean` verbatim. -/
theorem erdos195Answer_rfl (k : ℕ) :
    Erdos195Answer k = (k = sSup {m : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f m}) :=
  rfl

/-- Exact `IsGreatest` characterization of `Erdos195Answer k`: when `k` is the greatest element
of `{m : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f m}`, we have `Erdos195Answer k`. -/
theorem erdos195Answer_of_isGreatest {k : ℕ}
    (hk : IsGreatest {m : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f m} k) :
    Erdos195Answer k :=
  hk.csSup_eq.symm

end Erdos195
