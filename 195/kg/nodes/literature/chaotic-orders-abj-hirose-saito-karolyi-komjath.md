---
id: chaotic-orders-abj-hirose-saito-karolyi-komjath
title: "Chaotic Orderings and Well-Orderings: Ardal–Brown–Jungić (2011), Károlyi–Komjáth (2017), and Hirose–Saito (2025)"
type: theorem
domain: additive-combinatorics
status: proven
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://doi.org/10.4169/amer.math.monthly.118.10.921"
  - "https://doi.org/10.1007/s11083-016-9400-5"
  - "https://arxiv.org/abs/2404.06049"
tags: [erdos-195, chaotic-order, 2-adic-order, order-type, well-ordering, hirose-saito, karolyi-komjath]
edges:
  - to: erdos-195-problem
    rel: analogous_to
    note: "Separates arbitrary linear orders on Z (which avoid 3-APs!) from order type omega (which forces 3-APs and makes 4-AP avoidance open)"
  - to: ho-2026-four-ap-free-nat
    rel: depends_on
    note: "Ho's base order is the dual of ABJ's binary chaotic order and relies on Hirose-Saito's 4-AP comparison identity"
  - to: thompson-2026-finitely-many-starts
    rel: inspired_by
    note: "Thompson adapts Karolyi-Komjath's finite prerequisite closure method (Lemma 8 for Q) to Z"
  - to: rosales-2026-safe-completion-obstructions
    rel: depends_on
    note: "Rosales classifies the 2-adic extrema of generalized ABJ orders and proves the Extremum Trap Theorem for any order satisfying Hirose-Saito's identity with a minimum"
---

# Chaotic Orderings & Well-Orderings: ABJ (2011), Károlyi–Komjáth (2017), Hirose–Saito (2025)

## 1. Ardal, Brown, and Jungić (2011): *Chaotic Orderings of the Rationals and Reals*

*American Mathematical Monthly* 118(10), 921–925.

**Theorem (ABJ 2011, Def. 2.2 & Thm. 2.2):** There exists an explicit strict linear order $\prec_{\mathrm{ABJ}}$ on $\mathbb{Z}$ (extending to $\mathbb{Q}$ and $\mathbb{R}$) containing **no monotone 3-term arithmetic progression**.

**Definition (Binary Chaotic Order on $\mathbb{Z}$):** For distinct $u, v \in \mathbb{Z}$, let $k = \nu_2(v - u)$ be the least index where the two's-complement binary digits $b_k(u) = \lfloor u/2^k \rfloor \bmod 2$ and $b_k(v)$ differ. Set
$$u \prec_{\mathrm{ABJ}} v \iff b_k(u) < b_k(v) \qquad (\text{i.e., } b_k(u) = 0,\, b_k(v) = 1).$$

- **Why 3-AP-free:** If $d = 2^k q$ with $q$ odd, then $a, a+d, a+2d$ agree on all bits $< k$ and have $k$-th bits $(0, 1, 0)$ or $(1, 0, 1)$. Thus $a+d$ either precedes both endpoints or follows both endpoints.
- **Why NOT an $\omega$-order:** Every even integer precedes every odd integer, so $1$ has infinitely many predecessors ($2\mathbb{Z}$). Indeed, its order type on $\mathbb{Z}$ is **dense** (without endpoints on $\mathbb{Z}$? Wait: $0$ has all bits $0$, so $0 = \min(\mathbb{Z}, \prec_{\mathrm{ABJ}})$, and $-1$ has all bits $1$, so $-1 = \max(\mathbb{Z}, \prec_{\mathrm{ABJ}})$; on $\mathbb{Z} \setminus \{0, -1\}$ it is isomorphic to $\mathbb{Q}$!).
- **Dual Order $\lhd_2$ (used by [[ho-2026-four-ap-free-nat]]):** Reversing $\prec_{\mathrm{ABJ}}$ ($1 \prec 0$ at bit $k$) makes $0 = \max(\mathbb{N}_0, \lhd_2)$ on $\mathbb{N}_0$, while on $\mathbb{Z}$ it makes $-1 = \min(\mathbb{Z}, \lhd_2)$ — the exact asymmetry exploited in [[rosales-2026-safe-completion-obstructions]] Theorem 1!

## 2. Hirose & Saito (2025): *Characterization of Order Structures Avoiding Three-Term Arithmetic Progressions*

*Order* 42 (2025), 231–239 (`arXiv:2404.06049`).

Hirose and Saito completely characterize **all** 3-AP-free total orders on $\mathbb{N}, \mathbb{Z}, \mathbb{Q}$ and establish the general **Comparison Identity** (Lemma 2.5): for any 2-adic / binary tree order $\prec$ (choosing independently at every dyadic node $r \pmod{2^k}$ which child $r$ or $r + 2^k \pmod{2^{k+1}}$ precedes the other, or specifically any uniform bit-preference order $\lhd_\sigma$), every 4-AP $(a, b, c, d)$ satisfies:
$$a \prec b \iff c \prec d.$$
More generally, every 3-AP-free linear order on $\mathbb{Z}$ is rigidly constrained by 2-adic tree decompositions (the global infinite analogue of Sharma's 2009 finite Zigzag/Gap rigidity).

**Structural consequence for Erdős #195:** Any 3-AP-free linear order on $\mathbb{Z}$ has **unboundedly many predecessors** for almost every element, and its finite restrictions have forced 2-adic structure. Consequently, trying to construct a 4-AP-free $\omega$-order on $\mathbb{Z}$ by "gluing a finite prefix $P$ onto a 3-AP-free tail order $R$" immediately runs into the global rigidity of 3-AP-free tails — formally proved impossible at all sufficiently late cuts by Márquez's `eventually_no_triple_free_tail` ([[marquez-2026-two-ray-no-cross]])!

## 3. Károlyi & Komjáth (2017): *Well Ordering Groups with No Monotone Arithmetic Progressions*

*Order* 34 (2017), 299–306.

While compactness (König's lemma / ultrafilters) produces 3-AP-free *total* orders on any torsion-free abelian group (e.g. $\mathbb{Q}$-vector spaces), **compactness cannot enforce well-ordering (order type $\omega$)** because "finitely many predecessors" is not a first-order / finitary compactness property!

Károlyi and Komjáth proved:
1. **No infinite group** admits a well-ordering avoiding monotone 3-APs (same anchor/doubling-chain descent).
2. **Every solvable group** admits a well-ordering avoiding monotone **6-APs**; in particular, their **Lemma 8** constructs an $\omega$-order of $\mathbb{Q}$ avoiding monotone 6-APs using **finite prerequisite closure** (building a finitely branching DAG of prerequisite inequalities with a bounded decreasing potential so every element has a finite transitive closure of predecessors!).
3. **Every hypoabelian group** admits a linear order avoiding 5-APs, and **every group** admits a well-ordering avoiding infinite monotone APs.

This finite-prerequisite-closure paradigm of Károlyi–Komjáth directly inspired [[thompson-2026-finitely-many-starts]] (`arXiv:2609.13350`), who used a bounded integer potential $V(x) \in \{0, \dots, 2m-1\}$ to avoid 4-APs starting in any prescribed finite set $A \subset \mathbb{Z}$.

## Open Questions & Bridge Hooks

- **Order-Type Phase Transition:** Why is monotone 3-AP avoidance possible in dense order type ($\mathbb{Q}$, ABJ 2011) yet impossible in order type $\omega$ (DEGS 1977) and $\omega^* + \omega$? And for **4-AP avoidance on $\mathbb{Z}$**, does the phase transition occur between arbitrary linear orders and $\omega^* + \omega$, between $\omega^* + \omega$ and $\omega$, or NOT AT ALL (if $k=3$)?
- **Non-Uniform Binary Tree Orders & Ultrametric Dynamics:** Notice that Hirose–Saito's 4-AP comparison identity $a \prec b \iff c \prec d$ holds for *uniform* bit-preference orders $\lhd_\sigma$, whereas Thompson's **general binary orders** (independent child choice at every node $r \pmod{2^t}$ of the 2-adic tree!) break $a \prec b \iff c \prec d$ because $a, b$ and $c, d$ can split at the *same* depth $t$ but at *different* nodes $r \not\equiv r' \pmod{2^t}$! Wait — NO: $c - a = 2d$ has $\nu_2(2d) = t+1 > t$, so $c \equiv a \pmod{2^t}$! Hence $a, b, c, d$ ALL share the SAME node modulo $2^t$!! That means the 4-AP comparison identity $a \prec b \iff c \prec d$ holds for **EVERY** binary tree order on $\mathbb{Z}$, even non-uniform ones! That is a deep algebraic rigidity fact of $\mathbb{Z}_2$!
