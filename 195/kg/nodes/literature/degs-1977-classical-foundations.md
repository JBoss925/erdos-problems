---
id: degs-1977-classical-foundations
title: "Odda (1975) and Davis–Entringer–Graham–Simmons (1977): Foundations of Monotone AP Avoidance"
type: paper
domain: additive-combinatorics
status: proven
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://doi.org/10.4064/aa-34-1-81-90"
  - "https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r63/pdf/"
  - "https://arxiv.org/abs/1004.1740"
tags: [erdos-195, classical, degs77, binary-interleaving, doubling-chain, sharma-rigidity]
edges:
  - to: erdos-195-problem
    rel: implies
    note: "Establishes the unconditional lower bound k >= 3 on N and Z via the anchor/doubling-chain argument"
  - to: lesaulnier-vijay-2011-and-hegarty-2004
    rel: inspired_by
    note: "Direct successor sharpening M(n) bounds and introducing restricted-difference and density parameters"
  - to: geneson-2019-and-2026-density-bounds
    rel: inspired_by
    note: "DEGS77 5-AP-free N-permutation yields 7-AP-free Z-permutation, improved to 6-AP-free by Geneson (2019)"
  - to: ho-2026-four-ap-free-nat
    rel: inspired_by
    note: "Poses the N-version (Erdos #196) finally settled by Ho (2026) using the 2-adic parity recursion"
---

# Odda (1975) & Davis–Entringer–Graham–Simmons (1977): Classical Foundations

## Historical Origin: Entringer–Jackson (1973) & "Tom Odda" (1975)

The study of permutations avoiding monotone arithmetic progressions began with *American Mathematical Monthly* Elementary Problem E2440 posed by R. C. Entringer and D. E. Jackson (1973), with solutions by **Tom Odda** (a well-known pseudonym of **Ronald L. Graham**, anagram of *R. L. Graham*), G. J. Simmons, and H. E. Thomas Jr. (1975). This launched the landmark paper:

> **J. A. Davis, R. C. Entringer, R. L. Graham, and G. J. Simmons (1977)**, *On permutations containing no long arithmetic progressions*, Acta Arithmetica 34(1), 81–90.

## Core Theorems of DEGS (1977)

### 1. Every Finite Interval $[1, n]$ Admits a Monotone 3-AP-Free Permutation
Let $M(n)$ be the number of permutations of $\{1, 2, \dots, n\}$ containing no monotone 3-AP. By parity splitting: if $\sigma_0$ is a 3-AP-free permutation of the evens $\{2, 4, \dots, 2\lfloor n/2 \rfloor\}$ (obtained by scaling a 3-AP-free permutation of $[1, \lfloor n/2 \rfloor]$ by $x \mapsto 2x$) and $\sigma_1$ is a 3-AP-free permutation of the odds $\{1, 3, \dots, 2\lceil n/2 \rceil - 1\}$ (via $x \mapsto 2x - 1$), then **both** concatenations $\sigma_0 \sigma_1$ and $\sigma_1 \sigma_0$ are 3-AP-free!

*Why:* In any 3-AP $(a, a+d, a+2d)$, the outer terms $a$ and $a+2d$ have the **same parity**. Because all evens are strictly separated from all odds in $\sigma_0 \sigma_1$, no 3-AP can have its outer terms in one parity class and its midpoint in the other.

This yields the fundamental recurrences and bounds of DEGS (1977):
$$M(2n) \ge 2\,[M(n)]^2, \qquad M(2n+1) \ge 2\,M(n)\,M(n+1),$$
$$2^{n-1} \le M(n) \le \lfloor (n+1)/2 \rfloor!\,\lceil (n+1)/2 \rceil! \qquad (n \ge 2).$$

*(Later improvements: **Sharma (2009)**, EJC 16 #R63, proved $M(n) \le 2.7^n / 21$ for $n \ge 11$ and $M(n)/(2^n n^k) \to \infty$ via his **Zigzag Lemma** and **Gap Lemma** showing that any 3-AP-free order of an interval is locally forced to agree with a 2-adic parity separation; **LeSaulnier–Vijay (2011)** improved the lower bound to $M(n) \ge \frac{1}{2} c^n$ with $c = (2M(10))^{1/10} = (2132)^{1/10} \approx 2.152$.)*

### 2. Unavoidability of Monotone 3-APs on $\mathbb{N}$ and $\mathbb{Z}$ ($k \ge 3$)
**Theorem (DEGS77, Fact 3).** *Every one-sided permutation $a_1, a_2, \dots$ of $\mathbb{N}$ contains a monotone 3-AP.*

**Two-line proof (First-Greater-Entry / Anchor Rule):**
Let $a_1$ be the first term, and let $j > 1$ be the least index with $a_j > a_1$. Then $c = 2a_j - a_1 > a_j > a_1$. Since $a_j$ is the *first* entry exceeding $a_1$, $c$ cannot occur before $a_j$; hence $a_1, a_j, 2a_j - a_1$ is an increasing 3-AP starting at $a_1$.

*(Alternative **Doubling-Chain Proof**: If a 3-AP-free $\omega$-order has first element $a_1$, then for any $w > a_1$, the midpoint rule forces $w' = 2w - a_1$ to precede $w$, and inductively $w^{(m)} = a_1 + 2^m(w - a_1)$ precedes $w^{(m-1)}$, giving an infinite descending chain of predecessors before $w$ — impossible in order type $\omega$!)*

**Corollary for $\mathbb{Z}$ ([[erdos-195-problem]] lower bound $k \ge 3$):**
Restricting any bijection $f : \mathbb{N} \simeq \mathbb{Z}$ to $\{z \in \mathbb{Z} : z > f(0)\}$ yields a bijection $\mathbb{N} \simeq \mathbb{N}$ (up to translation), which contains a monotone 3-AP; even more directly, the first-greater-entry proof applies verbatim to $\mathbb{Z}$ starting at $a_0 = f(0)$! Note also that DEGS77 proved every **doubly-infinite** permutation $\mathbb{Z} \simeq \mathbb{N}$ (hence $\mathbb{Z} \simeq \mathbb{Z}$) also contains a monotone 3-AP.

### 3. Avoiding Monotone 5-APs on $\mathbb{N}$ (and 4-APs Doubly-Infinitely)
- **One-sided 5-AP-free permutation of $\mathbb{N}$ (DEGS77, Fact 4):** Partition $\mathbb{N}$ into rapidly growing blocks (e.g., geometric blocks $[r^i, r^{i+1})$) and order each block via a finite 3-AP-free permutation. Any monotone 5-AP cannot place 3 terms in the same block, and the geometric growth ensures that once the first two terms appear in $B_{\le i}$, the jump to the next block forces the remaining 3 terms into a single block $B_{i+1}$ (contradiction) or skips past $B_{i+1}$ (impossible for $r$ large enough).
- **Consequence for $\mathbb{Z}$:** Interleaving or alternating a 5-AP-free permutation of $\mathbb{N}$ with its negation on $-\mathbb{N}$ immediately yields a **7-AP-free** permutation of $\mathbb{Z}$ (later tightened to 6-AP-free by [[geneson-2019-and-2026-density-bounds]] and 5-AP-free by [[adenwalla-2022-five-ap-free-z]]).
- **Doubly-infinite 4-AP-free permutation of $\mathbb{N}$:** Placing evens on one ray and odds on the other (extending to the left and right via parity recursion) gives a bijection $\mathbb{Z} \simeq \mathbb{N}$ avoiding all monotone 4-APs.

## Open Questions & Bridge Hooks

- **Rigidity vs. Flexibility Tension:** DEGS77's parity-splitting recursion (`2A, 2A-1`) is the ancestor of ALL 2-adic constructions through [[ho-2026-four-ap-free-nat]], while Sharma's (2009) Zigzag/Gap rigidity shows that 3-AP-free finite blocks are *forced* to look 2-adic in their interior — a rigidity directly exploited in [[lopez-sanz-2026-finite-cut-packing]] and [[marquez-2026-two-ray-no-cross]] (`RigidTail`).
- **Why the 3-AP Anchor Proof Fails at Length 4:** For 3-APs, fixing $a_1$ turns $w \mapsto 2w - a_1$ into an **unconditional** predecessor edge $2w - a_1 \prec w$, creating an infinite chain. For 4-APs, $(a_1, w, 2w - a_1, 3w - 2a_1)$ only forces a **disjunction**: either $2w - a_1 \prec w$ OR $3w - 2a_1 \prec 2w - a_1$ (precisely Thompson's $F_a / G_a$ choice in [[thompson-2026-finitely-many-starts]]!). Can an order-theoretic / dynamical-systems invariant turn this binary choice into a forced infinite descent on $\mathbb{Z}$ (proving $k=4$), or can the choice be coordinated globally (proving $k=3$)?
