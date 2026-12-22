---
id: profinite-tree-automorphisms-odometers
title: "Profinite Tree Automorphisms, p-adic Odometers, and Twisted Cantor Traversals"
type: bridge
domain: p-adic
status: open
confidence: medium
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/math/0501146"
  - "https://arxiv.org/abs/1202.0789"
  - "https://bookstore.ams.org/surv-117"
tags: [erdos-195, langlands-bridge, profinite, tree-automorphisms, odometer, adding-machine, wreath-product, cantor-tree]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Maps twisted Aut(T_p) actions and odometer orbits onto finite-height Cantor-tree enumerations of Z"
  - to: padic-valuation-triangle-4ap
    rel: depends_on
    note: "Uses the 2-adic and 3-adic sibling-splitting geometry of 4-APs on the rooted trees T_2 and T_3"
  - to: anashin-van-der-put-mahler-bijections
    rel: analogous_to
    note: "Elements of Aut(T_p) are precisely the 1-Lipschitz isometries (measure-preserving bijections) of Z_p"
  - to: schreier-graph-automata-group-traversals
    rel: bridges
    note: "Finite-state subgroups of Aut(T_p) generate Schreier graphs whose rays give structured traversals of Z"
  - to: permuton-singular-ap-functional-bridge
    rel: bridges
    note: "Elements of Aut(T_p) and 1-Lipschitz profinite bijections supply the exact non-Archimedean marginals for adelic/profinite permutons on [0,1] x (R x Z_hat)"
---

# Profinite Tree Automorphisms, $p$-adic Odometers, and Twisted Cantor Traversals

## Source Object & Known Theorems

Let $T_p$ be the infinite $p$-ary rooted tree (vertices $X^* = \{0, \dots, p-1\}^*$, boundary $\partial T_p \cong \mathbb{Z}_p$). Its full automorphism group is the profinite iterated wreath product
$$\mathrm{Aut}(T_p) \cong \varprojlim_{n} \underbrace{S_p \wr S_p \wr \dots \wr S_p}_{n \text{ times}},$$
where every $g \in \mathrm{Aut}(T_p)$ is uniquely specified by its **portrait** $\{\sigma_v \in S_p : v \in X^*\}$ assigning a local permutation of the $p$ children at each node $v$.

Key theorems in self-similar group theory and profinite dynamics (Grigorchuk, Nekrashevich *Self-Similar Groups*, AMS Surv. 117, 2005; Grigorchuk–Nekrashevich–Sushchanskii 2000):
1. **Isometry Correspondence:** $\mathrm{Aut}(T_p) = \mathrm{Isom}(\mathbb{Z}_p, |\cdot|_p)$ is *literally* the group of all $p$-adic distance-preserving bijections of $\mathbb{Z}_p$.
2. **The $p$-adic Odometer (Adding Machine):** The map $\tau(x) = x + 1$ on $\mathbb{Z}_p$ is an element of $\mathrm{Aut}(T_p)$ with recursive wreath-product decomposition $\tau = \sigma (1, \dots, 1, \tau)$ (where $\sigma = (0\;1\;\dots\;p-1)$). It is **level-transitive** (acting as a single $p^n$-cycle on $\mathbb{Z}/p^n\mathbb{Z}$ for every $n$) and **uniquely ergodic** with respect to Haar measure on $\mathbb{Z}_p$.
3. **Bass–Serre / Conjugacy Criterion (Gawron–Nekrashevich–Sushchanskii 2001):** An element $g \in \mathrm{Aut}(T_2)$ is conjugate in $\mathrm{Aut}(T_2)$ to the binary odometer $\tau$ if and only if $g$ is **spherically transitive** (acting transitively on every level $X^n$), which holds iff the parity of active portrait swaps at every level $n$ is odd.

---

## Exact Functor / Translation to Erdős #195

We construct two distinct functors mapping $\mathrm{Aut}(T_p)$ onto order-type-$\omega$ enumerations $f : \mathbb{N} \simeq \mathbb{Z}$:

### Functor A: The Twisted Portrait Pullback on Finite-Height Truncations
Fix a radix embedding $\iota : \mathbb{Z} \hookrightarrow \mathbb{Z}_p$ whose image is identified with finite words (specifically: **negabinary** for $p = 2$, where $\mathbb{Z} \cong 0^* 1 \{0,1\}^* \cup \{0\} \subset \{0,1\}^\omega$ via $x = \sum b_k (-2)^k$, OR **balanced ternary** for $p = 3$, where $\mathbb{Z} \cong \{-1,0,1\}^*$ with nonzero top trit).

Any automorphism $g \in \mathrm{Aut}(T_p)$ acts on the level-$k$ vertices $X^k$. However, $g$ preserves level $k$ (distance from the root), whereas for $\mathbb{Z}$ the $p$-adic metric reads digits **LSB-first** while integer magnitude reads digits **MSB-first**! This creates a **duality between two trees on the same set $\mathbb{Z}$**:
- The **$p$-adic tree $T_p^{\text{LSB}}$** (branching by $x \bmod p, x \bmod p^2, \dots$), where $4$-APs obey the rigid ultrametric triangles of [[padic-valuation-triangle-4ap]].
- The **Archimedean / length tree $T_p^{\text{MSB}}$** (branching by digit length / leading sign), which guarantees **order type $\omega$** whenever we traverse levels $k = 0, 1, 2, \dots$ in increasing order.

**Twisted Dual-Tree Functor $\Phi_{g, \psi}$:**
Choose:
1. A portrait automorphism $g \in \mathrm{Aut}(T_p^{\text{LSB}})$ twisting the sibling order of $p$-adic residue classes at every node $v$ (so $g$ breaks translation-uniformity of residue ordering across cosets!), and
2. A **mixed-radix / Cantor height function** $H : \mathbb{Z} \to \mathbb{N}$ with finite fibers (e.g., $H(x) = \psi(\text{len}_p(x), v_p(x))$ rather than pure $\text{len}_p(x)$).

Order $\mathbb{Z}$ lexicographically by $(H(x),\, g(\iota(x))_{\text{LSB-lex}})$. Since $H$ has finite fibers, this **always** defines a bijection $f_{g,H} : \mathbb{N} \simeq \mathbb{Z}$ of order type $\omega$!

### Functor B: The Odometer Orbit-Interleaving Pullback
If $g \in \mathrm{Aut}(T_2)$ is conjugate to the binary odometer $\tau$ via $g = h \tau h^{-1}$ ($h \in \mathrm{Aut}(T_2)$), then the forward orbit $\{g^n(0) : n \in \mathbb{N}\}$ is dense in $\mathbb{Z}_2$ and visits each residue class mod $2^k$ exactly once per block of length $2^k$.
Restricting $h$ to a bijection preserving the countable dense subset $\mathbb{Z} \subset \mathbb{Z}_2$ (which happens iff $h$ is **finitary** or **negabinary-bounded**, i.e., maps eventually-$0$ and eventually-$1$ binary tails into eventually-$0$/$1$ tails!) directly induces a **bijection $\tilde{h} : \mathbb{Z} \simeq \mathbb{Z}$**! Composing with any standard spiral enumeration $\sigma : \mathbb{N} \simeq \mathbb{Z}$ yields $f = \tilde{h} \circ \sigma : \mathbb{N} \simeq \mathbb{Z}$ whose residue-class distribution mod $2^k$ is **uniformly equidistributed** while scrambling additive linearity via the non-linear wreath-product action of $h$!

**Concrete Algebraic Invariant (Carry-Linearity Obstruction Measure):**
For a portrait $g = \{\sigma_v\} \in \mathrm{Aut}(T_2)$, define the **level-$k$ parity twist** $\epsilon_k(v) \in \mathbb{F}_2$ ($\epsilon_k(v) = 1$ iff $\sigma_v$ swaps $0 \leftrightarrow 1$). The **additive discrepancy** of $g$ on a $4$-AP $(a, a+d, a+2d, a+3d)$ with $v_2(d) = v$ is governed by whether the portrait twists $\epsilon_v$ at $a \bmod 2^v$ vs $(a+d) \bmod 2^v$ have **opposite** signs — if $g$ is non-linear (i.e., not affine mod $2^k$), $g(a), g(a+d), g(a+2d), g(a+3d)$ ceases to be an arithmetic progression in $\mathbb{Z}/2^k\mathbb{Z}$!

---

## Testable Prediction or Prototype Experiment

1. **Finite Portrait SAT/Evolutionary Search over $\mathrm{Aut}(T_2)$ and $\mathrm{Aut}(T_3)$ (Python/C):**
   - Represent $g \in \mathrm{Aut}(T_3)$ up to depth $L = 5$ (portrait of $S_3$-permutations on the $1 + 3 + 9 + 27 + 81 = 121$ internal nodes of $T_3^{(5)}$, acting on $\mathbb{Z}/3^5\mathbb{Z}$ identified with balanced ternary $[-121, 121]$).
   - Pair $g$ with a parameterized height function $H(x) = \lfloor \alpha \log_3(|x|+1) + \beta v_3(x) \rfloor$ (or $2$-adic analog on $[-128, 127]$) and optimize the portrait $\{\sigma_v\}$ via SAT or simulated annealing to minimize the count of monotone $4$-APs in the resulting $\omega$-truncation.
   - **Sharp Hypothesis to Test:** Can a **periodic / self-similar portrait** (an element of a finite-state automata group, e.g., Grigorchuk/Basilica/twisted odometer) achieve **zero** monotone $4$-APs on $[-N, N]$ for arbitrarily large $N$ with $O(1)$ portrait states, or does every finite-state portrait in $\mathrm{Aut}(T_p)$ fail at some bounded radius $N_0$?
2. **Mixed-Radix Cantor Tree Test ($\widehat{\mathbb{Z}} = \varprojlim \mathbb{Z}/n!\mathbb{Z}$):**
   - Replace $T_p$ by the **factorial / primorial tree** $T_{(2,3,5,7,\dots)}$ (whose boundary is $\widehat{\mathbb{Z}}$). At level $k$, a $4$-AP with step $d$ hits distinct residues mod $p_k$ whenever $p_k \nmid d$, creating simultaneous multi-prime ultrametric barriers. Test whether a mixed-radix primorial-shell traversal reduces 4-AP density dramatically compared to single-prime $T_2$ or $T_3$.

---

## Failure Modes / Obstructions

- **Tail-Preservation Rigidity of $\mathbb{Z} \subset \mathbb{Z}_2$:** Most elements $g \in \mathrm{Aut}(T_2)$ do **not** map $\mathbb{Z}$ into $\mathbb{Z}$ (they map finite binary integers to non-rational $2$-adic integers whose bit-strings are neither eventually $0$ nor eventually $1$!). Only automorphisms preserving the set of eventually-constant tails $\{0^\infty, 1^\infty\}$ restrict to bijections of $\mathbb{Z}$ — a countable subgroup closely related to **Thompson-like / Grigorchuk / finitary-tail** groups!
- **Shell-Boundary Leakage:** Even if $g \in \mathrm{Aut}(T_p)$ completely destroys intra-shell $4$-APs, any height function $H(x)$ that grows monotonically with $|x|$ eventually satisfies $H(a) < H(a+d) < H(a+2d) < H(a+3d)$ for large progressions, completely bypassing the $g$-ordering within shells! Thus **Functor A can ONLY succeed if $H(x)$ is strongly non-monotone in $|x|$** (e.g., dominated by $p$-adic valuations or Cantor-pairing interleaving).

---

## Open Questions & Bridge Hooks

1. Which subgroups $G \le \mathrm{Aut}(T_2)$ preserve $\mathbb{Z} \subset \mathbb{Z}_2$ (i.e., preserve eventually-$0$ and eventually-$1$ infinite binary tails) while being maximally non-affine mod $2^k$?
2. If $g \in \mathrm{Aut}(T_2)$ is a **self-similar finite-state automaton**, is 4-AP-avoidance of the induced order on $\mathbb{Z}$ decidable via [[buchi-automatic-omega-orders]]?
3. How do the **big Ramsey degrees** of $T_p$ ([[ultrametric-ramsey-profinite-obstruction]]) constrain any $\omega$-traversal of $\partial T_p \cap \mathbb{Z}$?
