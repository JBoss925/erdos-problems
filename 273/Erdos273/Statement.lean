module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Span

/-!
# Erdős Problem #273 — Official Statement

This module reproduces the exact mathematical statement of Erdős Problem #273 from
Google DeepMind's `formal-conjectures` repository:
- <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean>
- <https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean>

*References:*
- [erdosproblems.com/273](https://www.erdosproblems.com/273)
- [ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathematique (1980).

## Exact correspondence with `FormalConjectures/ErdosProblems/273.lean`

In DeepMind's `FormalConjectures/ErdosProblems/273.lean` (pinned to `leanprover/lean4:v4.35.0`
and `mathlib` `v4.35.0`), the problem is stated as:

```lean
namespace Erdos273

@[category research open, question, AMS 5 11]
theorem erdos_273 : ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 5 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} := by
  sorry

end Erdos273
```

The structures `CoveringSystem` and `StrictCoveringSystem` below are copied verbatim from
`FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean`, and `Erdos273Statement` is
definitionally identical (`rfl`) to the type of `Erdos273.erdos_273`.
-/

@[expose] public section

open Pointwise

/--
A covering system of a semiring `R` is a finite set of cosets of non-zero ideals whose union
covers the whole ring. In the case where `R = ℤ`, this corresponds to a choice of finitely many
congruence relations such that every integer satisfies at least one of the relations.
-/
structure CoveringSystem (R : Type*) [CommSemiring R] where
  ι : Type
  [fintypeIndex : Fintype ι]
  residue : ι → R
  moduli : ι → Ideal R
  unionCovers : ⋃ i, ({residue i} : Set R) + (moduli i : Set R) = @Set.univ R
  ne_bot : ∀ i, moduli i ≠ ⊥
  ne_top : ∀ i, moduli i ≠ ⊤

/--
We say a covering system is strict if all the congruence relations that define it are taken modulo
a different ideal (or number).

Note: this corresponds to the notion of a covering system that Erdős was using in
[ErGr80] Erdős, P. and Graham, R., *Old and new problems and results in combinatorial number
theory*. Monographies de L'Enseignement Mathematique (1980).
-/
structure StrictCoveringSystem (R : Type*) [CommSemiring R] extends CoveringSystem R where
  injective_moduli : moduli.Injective

namespace CoveringSystem

variable {R : Type*} [CommSemiring R]

def coset (c : CoveringSystem R) (i : c.ι) : Set R :=
  {c.residue i} + c.moduli i

@[simp]
theorem iUnion_cosets (c : CoveringSystem R) : ⋃ i, c.coset i = Set.univ :=
  c.unionCovers

end CoveringSystem

namespace Erdos273

/--
Exact mathematical statement of Erdős Problem #273 from
`FormalConjectures/ErdosProblems/273.lean`:

Is there a covering system all of whose moduli are of the form $p - 1$ for some primes $p \ge 5$?
-/
def Erdos273Statement : Prop :=
  ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 5 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)}

/-- Definitional (`rfl`) identity confirming `Erdos273Statement` matches DeepMind's
`FormalConjectures/ErdosProblems/273.lean` verbatim. -/
theorem erdos273Statement_rfl :
    Erdos273Statement =
      (∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 5 ≤ p ∧
        c.moduli i = Ideal.span {↑(p - 1)}) :=
  rfl

/--
Exact mathematical statement of the `p ≥ 3` variant from
`FormalConjectures/ErdosProblems/273.lean`.
-/
def Erdos273VariantThreeStatement : Prop :=
  ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)}

end Erdos273
