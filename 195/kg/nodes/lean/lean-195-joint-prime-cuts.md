---
id: lean-195-joint-prime-cuts
title: "Shared factor-four cuts for finite families of primes"
type: lean-module
domain: lean
status: formalized
confidence: high
author: Codex
created: 2026-12-23
sources:
  - "195/Erdos195/BinaryCut.lean"
  - "195/Erdos195/BinaryChildren.lean"
  - "195/Erdos195/DyadicWindows.lean"
  - "195/Erdos195/JointDigitCuts.lean"
  - "195/Erdos195/DyadicBarrier.lean"
  - "195/Erdos195/DenseFibers.lean"
  - "195/Erdos195/ProductWindows.lean"
  - "195/Erdos195/ProductDensity.lean"
  - "195/Erdos195/ProductChain.lean"
  - "195/Erdos195/ProductCuts.lean"
  - "195/Erdos195/OddBarrier.lean"
  - "195/Erdos195/JointPrimeCuts.lean"
  - "195/Erdos195/PrimeCuts.lean"
  - "195/Erdos195/UniformCuts.lean"
  - "195/Erdos195/ProjectionBound.lean"
  - "195/Erdos195/EqualStride.lean"
  - "195/Erdos195/Annulus.lean"
tags: [erdos-195, lean4, residue-classes, bounded-ratio, ultrafilters]
edges:
  - to: erdos-195-problem
    rel: obstructs
    note: "Any avoiding listing must satisfy the simultaneous cut constraints."
  - to: lean-195-bounded-ratio-base3
    rel: depends_on
    note: "Uses the bounded-ratio framework and the finite record certificate."
  - to: lean-195-obstructions
    rel: depends_on
    note: "Uses the formalized finite van der Waerden theorem."
  - to: lean-195-forced-digraph
    rel: depends_on
    note: "The finite certificate uses the two forced comparison rules."
---
# Shared factor-four cuts

Assume a listing of the integers avoids monotone four-term arithmetic progressions.
The Lean theorem `joint_prime_cuts` gives a fixed set of primes $P$ with
$\sum_{p\notin P}1/p<\infty$ and $\sum_{p\in P}1/p=\infty$.

Choose any nonempty finite $S\subset P$, length $k\ge1$, prefix bound $N$,
and integer slack $K$. There is one rank $n$ and one positive stride $d$,
divisible by every prime in $S$. For each $p\in S$ there are inner and
outer length-$k$ progressions of stride $d$ in every class modulo $p$.
For this modulus, every outer point $v$ and every inner point $u$ satisfy

$$N<f^{-1}(v)\le n<f^{-1}(u),\qquad |v|>4|u|+K.$$

## Proof outline

1. A finite record argument gives an inversion on every translated dilation
   of a fixed integer window excluding zero.
2. Van der Waerden's theorem fixes the inversion coefficients and the
   relative order of outer ranks along a progression of translations.
3. Chinese remaindering represents residue tuples as offsets. Choose a
   frequent coefficient pair and split the offsets at its median rank.
   Each missing projection value costs a factor of at least $p/(p-1)$
   in the ratio of available tuples to retained tuples.
4. The equal-stride lemma splits the pivot's ranks into two runs. The
   stabilized order transfers the split across all covered classes.
5. The reciprocal bound is independent of length, prefix, and slack.
   An ultrafilter selects one family that serves every finite demand.

## Synchronizing products

`product_cuts` gives a fixed infinite family with full coverage modulo
each finite product. The family may differ from the one above.

1. Retain both dense halves of the residue grid at the median cut.
   Call a modulus $M$ admissible when it divides the stride and each
   of its classes retains a uniform positive fraction of the whole grid
   on both sides along the ultrafilter. Start with $M=1$.
2. For each class and side, mark one sparse digit per deficient prime
   coordinate. Independence of the coordinates bounds the variance of
   their indicator sum. On the retained set the mean drops by at least
   half the marked reciprocal mass. If the retained fraction is at least
   $1/C$, a second-moment estimate bounds that mass by $4C$.
3. Summing across both sides and all classes costs at most $8MC$.
   Outside the exceptional coordinates, CRT gives every class modulo
   $Mp$ density at least $1/(2pC)$ for $p>M$. The ultrafilter transfers
   the finite bound to the primes that fail to extend $M$.
4. Prime reciprocal divergence lets us append arbitrarily large primes.
   Every finite product from this chain divides a later modulus, so
   restricting its witnesses proves the required cut.

## Powers of two

For base $B=2^s$, a missing digit costs $1/B$ in the finite projection
bound. Only finitely many aligned positions can therefore fail along
the ultrafilter. Every finite selection of the remaining positions has
one cut and stride. Each position individually sees all words.

At the low bit, `simultaneous_binary_cut` gives a weaker magnitude
comparison $10|x|>11|y|+K$ within each parity at a shared cut. A key
case occurs when a record $b$ of the lagging parity is less than one
twentieth of the previous maximum magnitude $|p|$. Take $z$ of the
same parity as $b$, opposite in sign to $p$, near $3|b|/4$ in magnitude.
If $z$ comes before $b$, a missing midpoint near $b/2$ keeps an inversion
active. If $b$ comes first, $z$ itself supplies the missing point.
This prevents the other parity from setting a new record in between
without giving both gaps. Reflection about $z$ sends $p$ outside its
previous radius. The proof also handles an intervening large jump.

`binary_coset_children` transfers the result to every affine copy.
`monotone_four_of_dyadic_blocks` rules out grouping siblings in each
rank block when inversions across blocks obey the stated 11/10 bound.

## Remaining gap

The exception bound varies with the modulus. This argument gives no
divergence guarantee for the product family. Adenwalla's 5-AP-free
listing realizes every odd modulus with stride $8q$ and fails every even
modulus for positive lengths, nonnegative slack and sufficiently late cuts. Deriving a 4-AP
from the synchronized cuts remains open. See [[erdos-195-problem]].
