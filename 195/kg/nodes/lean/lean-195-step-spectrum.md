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
  - "195/Erdos195/BandExtend.lean"
  - "195/Erdos195/BandJoint.lean"
  - "195/Erdos195/ThreeBandGrid.lean"
  - "195/Erdos195/RadialObstruction.lean"
  - "195/Erdos195/TwoBandGrid.lean"
  - "195/Erdos195/TwoCutObstruction.lean"
  - "195/Erdos195/BandForce.lean"
  - "195/Erdos195/BandTriple.lean"
  - "195/Erdos195/BandInteraction.lean"
  - "195/Erdos195/NoRadialMerge.lean"
  - "195/Erdos195/RadialPair.lean"
  - "195/Erdos195/BlockCross.lean"
  - "195/Erdos195/BlockOverlap.lean"
  - "195/Erdos195/ExactVote.lean"
  - "195/Erdos195/ReverseChild.lean"
  - "195/Erdos195/BeyondShell.lean"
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

## Exact votes and unrestricted reversal consequences

**Finite construction.** For each finite W, infinitely many distinct
listings with disjoint bad lengths agree on all comparisons in W.
Translate the listings to remove parity symmetry about zero, then
select a common restriction by the infinite pigeonhole principle.
The ranks of zero strictly increase. The family depends on W.

**Global obstruction.** It suffices for no two voters to share the
same start and signed step of a monotone 4-AP. Even this weaker
separation fails for four translated shell tails among five voters
agreeing four to one on every pair. A far bracket y, x, y+2 fixes the
order in the next band. With a = 1−(y mod 2), each supporting shell
tail orders a, y, 2y−a, 3y−2a identically. Of s such tails at least
s−2k support this progression when each comparison has at most k
dissenters. If s > 3k the vote contains the progression regardless
of complementarity. Only eventual comparisons on the positive ray
are required.

**Removing reflection.** At a reflected even cut with odd extremes
b±d oriented in rank order, avoidance forces b+5d before b+3d.
The unrestricted proof replaces those extremes with a large odd
record v and all odd anchors u in [−N,N]. Each 3v−2u precedes 2v−u.
Immediately before the first odd value exceeding 3v−2N−1, the whole
odd block [2v−N,2v+N] is still missing. At the preceding even marker
either an earlier odd has reached 5v/2 or that first crossing extends
the previous right edge by at least v/3 before the next even marker.
Here v > 12N+12 and the preceding marker can be arbitrarily late.

## Synchronization and its limit

**Proved.** Write p for rank. Outward closure means that for |x| < |y|,
if 2x−y precedes x and x precedes y, then 2y−x precedes y. Avoidance
implies this condition. The following two results use only this condition.

* At a sufficiently late positive odd record v among odds, one odd z
  within 2N of 3v precedes the entire odd block within N of 2v. Every
  odd record w with |2w−3v| ≤ N satisfies 4v < 2z−w and
  p(w) < p(2z−w) < p(z). The set of such w may be empty.
* Take positive outward records xᵢ with radii Dᵢ < xᵢ such that all
  anchors of magnitude at most Dᵢ precede xᵢ. When
  2Dᵢ + |3xᵢ−2xᵢ₊₁| ≤ Dᵢ₊₁, the map y ↦ 2y−xᵢ transfers the block
  centered at 2xᵢ into the next one and decreases rank. At the first
  crossing w of 3xₙ−2Dₙ every point y of block i satisfies
  p(w) + (n−i) < p(y).

**Countermodel to a proof using only outward closure.** Order the bands
cut out by |x| < 5, 25, 125, … from small to large. Within each band
visit larger magnitudes first, breaking ties by value. Every monotone
4-AP stays in one band and its middle step decreases magnitude. Indeed,
if the middle step enters a new band, the fourth term cannot escape
that band by the factor-five bound and its magnitude would force it
before the third. This listing satisfies outward closure, hence both
synchronization results, yet contains 4,3,2,1 in order.

The second listing uses the same bands and orders each by the first
differing centered binary digit. A monotone triple cannot stay in a
band. Every monotone 4-AP therefore crosses a boundary and its middle
step increases magnitude. One example is 0,4,8,12. Thus the two
listings share every complete band prefix and no exact signed 4-AP.
This supplies two voters only and gives no near-unanimous vote.

## Mixing directions at a boundary

**Proved.** For the radial pair above, any listing preserving all
unanimous comparisons beyond some positive threshold has a monotone
4-AP. The proof only needs comparisons among positive values.

Write i for t+i·d on a grid with positive odd stride d. Suppose 0
precedes 3 and 6 precedes 9 by the cuts. If the four inward comparisons
7 before 6, 5 before 4, 7 before 5 and 3 before 1 all hold, avoiding
7654 requires 5 before 6 and avoiding 7531 requires 3 before 5.
This completes 0369. In a band [B,C), choose 7d ≤ C−B ≤ 9d−4
and d ≥ 4. One of the four starts B−4 through B−1 realizes both
prescribed low digit preferences at index 7. Each of the four inward
comparisons then agrees with both voters, regardless of those preferences.
The proof works with just the relevant parts of the two cuts.

A separate twelve-point argument forces at least floor(B/35) distinct
disagreement gaps at a single positive cut B congruent to 1 modulo 4
for the zero priorities. Also, complete cuts at B/5 and B force a
monotone triple among 6h through 13h in steps of h whenever
5|h| < B ≤ 6|h|.

## Common cuts ruled out

**Proved.** No internal orders can make a listing avoiding while keeping
the power-five cuts, even if finitely many initial cuts are discarded.
The proof bypasses the question of whether the triple and disagreement
conditions in isolation are consistent.

1. For a fixed band, all information about earlier bands needed to test
   progression avoidance is contained in the immediately preceding band.
   If both initial terms have magnitude below B, the last has magnitude
   below 5B. Thus the path formulation uses adjacent orders. There is no
   infinite compatible path.
2. A finite grid certificate first rules out three cuts at normalized
   radii 3, 14, 70. Dilation by 9r forces a progression with cuts at
   25r, 125r, 625r even when points strictly inside each radius-r
   boundary layer are unconstrained.
3. An independent certificate uses two families of local comparisons between
   regions. On any grid a+ih, h nonzero, an avoiding rank function p
   must put some y before x with |x| ≤ 6 and 7 ≤ |y| ≤ 30, or with
   7 ≤ |x| ≤ 30 and 31 ≤ |y| ≤ 66. More precisely, at least one of
   these two families of required comparisons must fail.
4. For complete cuts at B and C around any common center, choose
   h = max(ceil(B/7),ceil(C/31)). When C > 900, 30(B+6) < 7C and
   6(C+30) < 31B, we have 6h < B ≤ 7h and 30h < C ≤ 31h.
   The grid inversion then contradicts the cuts. This includes C = 5B
   for every integer B > 180.

The certificates replay transitivity, strict rank comparisons and the
three ways that two ordered edges force the remaining edge of a 4-AP
to reverse. Each trial closes a cycle under a temporary assumption.
The numerous private lemmas are certificate steps. No solver output is
trusted as an axiom.

## Open branches

Can the inversion alternatives be synchronized across overlapping affine
grids without assuming complete cuts? A single complete cut at an
arbitrarily large radius is also unresolved by these arguments.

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
