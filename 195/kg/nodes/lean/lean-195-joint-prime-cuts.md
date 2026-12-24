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

## Remaining gap

Starting points may differ between moduli. The proof gives coverage modulo
each selected prime separately. It leaves open coverage modulo their
product, membership of any specified small prime, and whether these
constraints contradict avoidance. See [[erdos-195-problem]].
