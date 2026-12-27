---
id: lean-195-alternative-routes
title: "Three changes of setting for Erdős 195"
type: lean-module
domain: lean
status: formalized
confidence: high
author: Codex
created: 2026-12-27
sources:
  - "195/Erdos195/VectorRoute.lean"
  - "195/Erdos195/MassProfile.lean"
  - "195/Erdos195/BlockFlux.lean"
  - "195/Erdos195/OddInsertion.lean"
  - "195/Erdos195/Feedback.lean"
  - "https://www.sciencedirect.com/science/article/pii/S0012365X10003936"
  - "https://arxiv.org/abs/2608.12604"
tags: [erdos-195, construction, valuation, summability, finite-fields]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Equivalent positive mass and block sum problems"
  - to: scale-invariant-affine-semigroup-orders
    rel: bridges
    note: "Concrete doubling invariant order and a surviving odd progression"
  - to: order-type-omega-compactness-gap
    rel: bridges
    note: "Summability encodes finite predecessor sets"
  - to: negabinary-balanced-ternary-numeration
    rel: analogous_to
    note: "Leading coordinate obstruction for arbitrary integer encodings"
  - to: lean-195-joint-prime-cuts
    rel: depends_on
    note: "Uses the strict order listing theorem from InfinitePred"
---

# Three changes of setting for Erdős 195

The common question is which property of integer addition obstructs a
one-sided enumeration. The results below separate the effects of carrying,
finite predecessor sets, and the way the two parities interleave.

## 1. Change the ambient group

In the direct sum of countably many copies of $\mathbb F_5$, read vectors
at their highest differing coordinate using the order $0,1,3,2,4$. A fixed
vector has only finitely many predecessors because all coordinates above
its support must vanish in every predecessor. The highest nonzero coordinate
of a step decides all three comparisons. None of the field's nonconstant
four-term lines rises in this five-element order. This gives an injective
natural rank avoiding all monotone four-term progressions, proved in
`five_space_escape`.

**Why the direct transfer fails.** Take any injective encoding of the
natural numbers into these vectors, even a nonlinear one. Fix a starting
point and a finite coordinate box containing the next two encoded points.
At the first exit, the last two points inside have zero in every new high
coordinate. In the four-point window beginning with those two, the highest
varying coordinate therefore starts with a repeat. This happens arbitrarily
late by `leading_repeat`. It rules out the requirement that this coordinate
always be a nonconstant field progression. More elaborate rules could use a
second coordinate to handle ties.

## 2. Replace order by mass

For any fixed real $C\ge1$, answer four is equivalent to the following
claim by `answer_four_iff_mass`. For every strictly positive summable
$w:\mathbb Z\to\mathbb R$, some $a$ and signed $d\ne0$ satisfy

$$w(a+(j+1)d)\le C w(a+jd) \quad(j=0,1,2).$$

Sorting by decreasing mass is possible since each positive level has a
finite superlevel set. Conversely an avoiding listing with inverse rank
$p$ gives $w(x)=(C+1)^{-p(x)}$. Each reversal then exceeds the permitted
factor. This explains both the flexibility in $C$ and a difficulty with
averaging arguments. An arbitrarily small mass can encode a decisive
comparison. Strict positivity matters at every integer.

For $C=1$ put $g(x)=w(x+1)-w(x)$. The equivalent target is three adjacent
equal-length blocks of $g$ with sums all nonnegative or all nonpositive
(`answer_four_iff_block_sign`). Write $B_n(x)=w(x+n)-w(x)$. Every row has
total zero by `blockFlux_zero`. An additional identity by telescoping is

$$B_{m+n}(x)=B_m(x)+B_n(x+m).$$

A row-by-row argument using only zero total cannot work. For example on
each of the $n$ residue classes prescribe values in blocks of two, giving
positions $r+2kn$ and $r+(2k+1)n$ the respective values $2^{-|k|}$ and
$-2^{-|k|}$ for $0\le r<n$. The row is absolutely summable with total zero
and signs alternate along each class. The rows chosen independently in
this example violate the identity already at $m=n=1$. This illustrative
example and the cross-row research proposal are informal.

## 3. Change the construction order by feeding a queue back into itself

[LeSaulnier and Vijay](https://www.sciencedirect.com/science/article/pii/S0012365X10003936)
gave odd-difference avoidance on the positive integers. In `odd_insertion`
on the two-sided integers, the entire odd subsequence can be prescribed.
Just before each odd center is inserted, expand the listed evens to an
interval symmetric about that center. A triple with that middle term and
even endpoints cannot occur in order. Every odd-step four-term progression
contains such a triple.

The stronger construction in `feedback_listing` reverses the roles. Start
the queue with zero. At stage $n$, read entry $v_n$ and set $c=2v_n$.
Append every odd integer in $[c-R,c+R]$, then append $c$. Here
$R=|c|+n+M$ with $M$ the largest absolute value already in the queue.
Retain repeats during processing and use first appearances for the final
listing. Every odd number eventually occurs, and any number that occurs
eventually has its double appended. The first occurrences of the even
numbers are in precisely the order of doubled first occurrences.

At every even center, earlier odd points are symmetric about it. This
blocks odd differences. Doubling invariance therefore blocks every step
$d=2^k u$ with $u$ odd whenever $2^k$ divides the start. In particular
all progressions through zero are blocked. A surviving progression must
have all four values of the same finite 2-adic valuation. Dividing it out
gives an all-odd progression. Conversely an all-odd violation reproduces
at every larger scale.

**Verified failure.** The chosen queue admits either $(1,5,9,13)$ or
its negative in order. The first four batches force these points into
successive stages. Permuting entries within the batches cannot repair this
example. This is a restriction on this schedule, not a general impossibility
theorem.

## What to investigate next

The construction and analysis suggest different tests. For construction,
allow finite symmetric sets with holes in place of intervals. At each
stage keep all old odds, include their reflections, and eventually cover
every odd integer. The first-occurrence proof suggests that these changes
preserve doubling and odd-step avoidance. The new task is to control the
order induced on odd points. Its affine rescaling is another copy of the
original problem, so restricting to odds alone gives no proof. The
additional constraint worth testing is that the centers of the symmetric
sets are generated by that very queue.

For impossibility, seek a cross-row inequality using the identity in
section 2 and positivity of the primitive. Density alone is a weak guide.
[Geneson's density result](https://arxiv.org/abs/2608.12604) gives subsets
of lower symmetric density arbitrarily near one admitting avoiding
listings. That question counts omitted integers. The queue above covers
every integer and restricts which progressions survive, a different metric.
