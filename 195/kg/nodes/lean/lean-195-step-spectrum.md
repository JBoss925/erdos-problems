---
id: lean-195-step-spectrum
title: "Disjoint bad lengths, reflection costs and the failure of shell fusion"
type: lean-module
domain: lean
status: formalized
confidence: high
author: Codex
created: 2026-12-27
sources:
  - "195/Erdos195/Consensus.lean"
  - "195/Erdos195/ShellVote.lean"
  - "195/Erdos195/TripleBudget.lean"
  - "195/Erdos195/ChildReflection.lean"
  - "195/Erdos195/ReflectionVote.lean"
  - "195/Erdos195/DyadicShell.lean"
  - "195/Erdos195/ShellOrder.lean"
  - "195/Erdos195/StepSpectrum.lean"
  - "195/Erdos195/ShellAnnulus.lean"
  - "195/Erdos195/DisjointSteps.lean"
  - "195/Erdos195/RouteComparison.lean"
  - "195/Erdos195/Fusion.lean"
  - "195/Erdos195/ShellFusion.lean"
  - "195/Erdos195/ExtraPair.lean"
  - "195/Erdos195/ReflectionCost.lean"
  - "195/lab/geom_order/variation.md"
tags: [erdos-195, construction, valuation, deadlines, reflection]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Local budget criterion for a counterexample"
  - to: lean-195-alternative-routes
    rel: depends_on
    note: "Tests the mass, feedback and digit constructions together"
  - to: lean-195-joint-prime-cuts
    rel: depends_on
    note: "Uses the earlier finite-window theorem"
  - to: order-type-omega-compactness-gap
    rel: bridges
    note: "Independent translations and compression still fail for shells"
  - to: scale-invariant-affine-semigroup-orders
    rel: bridges
    note: "Rank cost of reflection under doubling"
---

# Disjoint bad lengths and the obstruction to combining listings

Call a length $L>0$ bad for a listing if some starting point and some
step $d=\pm L$ give four strictly increasing ranks. This node separates
the verified branches from a paper argument and the research questions.

## Construction branch · choosing the steps

**Lean.** Given *any* function $Q:\mathbb N\to\mathbb N$, one listing
avoids every signed step $2^n q$ with $q$ odd and $|q|\le Q(n)$, at
all starting points. The function can grow arbitrarily fast. The listing
depends on it. This is `finite_fiber_escape`.

The construction orders successive shells by magnitude. Within a shell
it reads the first differing centered binary digit, preferring the opposite
digit in the adjacent shell. With boundary radii $B_{j+1}\ge8B_j$ the
only possible escapes from this argument have
$$
  2^n\le 2B_j,\qquad (B_{j+1}-B_j)/3\le |d|<B_{j+1}+B_j
$$
for some $j$. At each stage only finitely many valuations matter, so
the next boundary can outrun their cutoffs. The order has finite predecessor
sets because the shells are finite.

**Converse for forcing families.** If a step set forces a violation in
every listing, some $R>0$ works for all sufficiently large integers $X$.
The set must include a step with $X\le |d|<3X+2R$ and $2^{v_2(d)}\le2R$.
This is necessary. Sufficiency is open. Within this shell construction,
`shell_annulus` actually forces a violation for *every* positive step
$B_{j+1}/3\le d<B_{j+1}$ with $2^{v_2(d)}<B_j$ and $j>0$.

**Countable family.** Assign each interval $[8^k,8^{k+1})$ of lengths
to an index, giving each index infinitely many intervals. Require listing
$i$ to avoid all lengths outside its intervals and also all the steps
selected by $Q$. The converse above shows this is possible, since a late
assigned interval contains a whole test window beyond every selected
cutoff at the finitely many relevant valuations. Thus at most one listing
has any given bad length. The result does not say any listing has none.

## Joining branches · what can be transferred?

| Branches combined | Result | Lean theorem |
|---|---|---|
| Shells and mass profiles | A positive summable profile defeats all the selected steps even with arbitrary fixed multiplicative slack. | `restricted_mass_escape` |
| Shells and feedback | The centered shell order violates the odd reflection condition already at an odd step. | `shell_not_reflecting` |
| Disjoint lengths and deadlines | The criterion below is equivalent to answer three. | `answer_three_iff_fusion` |
| Shells and deadlines | Every such shell family fails the criterion even after recentering. | `shell_family_limit` |
| Reflection and AP closure | With exactly 1 then 3 as the odd predecessors of 2, doubling and minimal additions at 2 to 6 to 4 to 18 to 22 force a 4-AP. | `feedback_minimal_obstruction` |

**The criterion.** Find a nondecreasing budget $D$ and a family with
pairwise disjoint bad lengths. For every radius $R$, more than
$\lfloor2R/3\rfloor$ members must each admit some translated window
$t+[-R,R]$ whose internal ordering can be represented by distinct natural
ranks bounded at offset $x$ by $D(|x|)$. Translations and compressed
ranks can differ between windows. Only $\lfloor2R/3\rfloor$ positive
lengths fit, so one such window avoids every 4-AP. Compactness with the
same budget at all radii gives a listing. In the converse direction a
counterexample can be repeated, as its bad-length set is empty.

**Where this construction fails.** Set $h=2D(1)+1$,
$k=h+2D(h+1)+1$ and $R=4k$. Move outwards from the proposed window
center. Both $[0,h]$ and $[h,k]$ must see a shell change. Otherwise parity
separation places too many points before one of the first two in that
interval. Two changes force $B_2\le2k$, so the annulus theorem supplies a
bad length at most $\lfloor2R/3\rfloor$. This argument applies to every
member, even with independently chosen boundaries.

## Variation branch · status of the proof

**Lean.** Composing two reflections translates the earlier odd set.
Following each residue class to its first exit gives `reflection_rank_gap`.
Once $1,3,\ldots,4K-1$ precede $2a$, the rank difference from $2a$ to
a later $2b$ is at least $1+2\min(K,|b-a|)$.

**Paper proof only.** [Uniform variation](../../../lab/geom_order/variation.md)
uses the finite density theorem for four-term progressions. It derives
zero upper Banach density of even arrival times for an avoiding reflected
listing, and superpolynomial rank growth on every nonzero doubling orbit
if doubling also preserves order. These asymptotic conclusions have not
been formalized.

## Finite voting and synchronized triples

**Proved.** With at least 3k+2 listings and at most k dissenters on
each comparison, the vote defines a listing. Every predecessor belongs
to a finite union of finite predecessor sets. Every three comparisons
have two common supporters, ruling out cycles of length three and, if
bad lengths are pairwise disjoint, monotone four-term progressions.
For five voters this gives an equivalence because an avoiding listing
could simply be repeated. No such family has been constructed.

**Shell obstruction.** Every target listing has arbitrarily distant
positive points ordered y, x, y+2 with x of opposite parity to y.
Shell voters supporting both comparisons share a bad length determined
by y. With disjoint bad lengths at most one can do this, so at least
floor(n/2) voters dissent on one of the comparisons.

**Reflection and voting.** More than 2k voters reflecting odd predecessors
at even centers transmit this property to the vote. At a reflected cut
the two odd classes modulo four have equal size. At most half of one
class can reflect a nonempty earlier set from the other class. For each
choice of outer odd residue, at least n−2k voters must therefore share
a triple of step 2 modulo 4 whose center exceeds any prescribed rank in
every listing. The supporting voters may change with the cutoff. With
disjoint bad lengths all but at most one supporter must put the fourth
term before the third. These reversals have yet to yield a contradiction.

**Deadline obstruction.** Every deadline function determines disjoint
intervals forcing monotone triples in any sufficiently large budgeted
window, after translation. Consequently no fixed number of marks can
meet every triple span, even when marks may lie between terms. This
rules out the fusion threshold for families admitting that bound when
short bad lengths are absent. Compactness gives no explicit interval sizes.

## Open branches

1. Can the shell order be replaced by one that allows many short changes
   of parity preference while still confining every bad length to assigned
   intervals? The deadline obstruction uses just the lowest digit within
   each shell.
2. Can a set of steps with infinitely many odd parts at *two* fixed
   valuations always be avoided? The odd-insertion construction handles
   valuation zero alone. The finite-cutoff theorem handles finitely many
   steps per valuation. Neither settles the union of valuations zero and one.
3. Can the variation proof be made independent of reflection by finding
   enough forced comparisons to pay for long jumps in every listing?
