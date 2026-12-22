---
id: erdos-195-problem
title: "Erdős Problem #195: Longest Guaranteed Monotone AP in Permutations of Z"
type: problem
domain: additive-combinatorics
status: open
confidence: high
author: kg-architect
created: 2026-12-22
sources:
  - "https://www.erdosproblems.com/195"
  - "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean"
tags: [erdos-195, monotone-ap, permutations-of-z, ramsey-theory, order-type-omega, root]
edges: []
---

# Erdős Problem #195

## Exact Statement

What is the largest integer $k$ such that **every** bijection $f : \mathbb{N} \simeq \mathbb{Z}$ (equivalently, every listing of $\mathbb{Z}$ in order type $\omega$ as a sequence $f(0), f(1), f(2), \dots$) contains a **monotone $k$-term arithmetic progression**?

Formally, $f : \mathbb{N} \to \mathbb{Z}$ contains a monotone $k$-term arithmetic progression ($k$-AP) if there exist indices
$$i_0 < i_1 < \dots < i_{k-1} \quad \text{in } \mathbb{N}$$
and integers $a \in \mathbb{Z}$, $d \in \mathbb{Z} \setminus \{0\}$ such that
$$f(i_j) = a + j d \qquad \text{for all } j \in \{0, 1, \dots, k - 1\}.$$
When $d > 0$ the progression is strictly increasing; when $d < 0$ it is strictly decreasing.

Equivalently, in terms of the induced linear order $\prec_f$ on $\mathbb{Z}$ defined by $x \prec_f y \iff f^{-1}(x) < f^{-1}(y)$:
- $(\mathbb{Z}, \prec_f)$ is a linear ordering of $\mathbb{Z}$ of order type $\omega$ (every element has only finitely many $\prec_f$-predecessors).
- Problem #195 asks for the largest $k$ such that every order-type-$\omega$ linear ordering $(\mathbb{Z}, \prec)$ contains a $k$-term arithmetic progression $a, a+d, \dots, a+(k-1)d$ ($d \neq 0$) satisfying
$$a \prec a + d \prec \dots \prec a + (k - 1)d.$$

---

## Known Bounds ($k \in \{3, 4\}$)

The problem remains **open**, bracketed strictly to $k \in \{3, 4\}$:

1. **Lower bound ($k \ge 3$) — Elementary 3-line proof:**
   Let $f : \mathbb{N} \simeq \mathbb{Z}$ be any bijection. Put $a = f(0)$ and $b = f(1)$. Since $f$ is injective, $b \neq a$, so $d = b - a \neq 0$. Consider $c = 2b - a = a + 2d$. Clearly $c \neq a$ and $c \neq b$, so by surjectivity $c = f(m)$ for a unique index $m > 1$. Then $0 < 1 < m$ and $(f(0), f(1), f(m)) = (a, b, 2b - a)$ is a monotone $3$-AP.
   *(In fact, every bijection $f : \mathbb{N} \simeq \mathbb{Z}$ contains infinitely many monotone $3$-APs: for any $x = f(i)$ and any $y = f(j)$ with $j > i$ such that $2y - x \notin \{f(0), \dots, f(j)\}$, the triple $(x, y, 2y - x)$ is a monotone $3$-AP.)*

2. **Upper bound ($k \le 4$):**
   There exist explicit bijections $f : \mathbb{N} \simeq \mathbb{Z}$ containing **no** monotone $5$-term arithmetic progression (following the classical Davis–Entringer–Graham–Simmons 1977 framework and sharp refinements by Geneson 2019 and Adenwalla 2022).

3. **The Open Dichotomy ($k = 3$ vs $k = 4$):**
   - **$k = 4$** iff every bijection $f : \mathbb{N} \simeq \mathbb{Z}$ contains a monotone $4$-AP.
   - **$k = 3$** iff there exists a bijection $f : \mathbb{N} \simeq \mathbb{Z}$ avoiding all monotone $4$-APs.

---

## Fundamental Invariances & Structural Features

Let $\mathcal{F}_k(\mathbb{Z})$ denote the set of bijections $f : \mathbb{N} \simeq \mathbb{Z}$ avoiding monotone $k$-APs.

- **Affine symmetries of the codomain $\mathbb{Z}$:** $\mathcal{F}_k(\mathbb{Z})$ is closed under sign reversal $f \mapsto -f$ and translation $f \mapsto f + c$ ($c \in \mathbb{Z}$).
- **Monotonicity in $k$:** $\mathcal{F}_k(\mathbb{Z}) \subseteq \mathcal{F}_{k+1}(\mathbb{Z})$.
- **Restricted scaling / coset inheritance:** For any $m \ge 1$ and $r \in \mathbb{Z}$, restricting the induced order $\prec_f$ to the arithmetic progression $m\mathbb{Z} + r$ yields another order-type-$\omega$ ordering of $\mathbb{Z}$ (via $x \mapsto (x - r)/m$) that STILL avoids monotone $k$-APs! Thus $\mathcal{F}_k(\mathbb{Z})$ is closed under passing to arbitrary infinite arithmetic subprogressions (and under rescaling any residue class mod $m$ back to $\mathbb{Z}$).
- **Non-compactness of order type $\omega$:** Arbitrary linear orders $(\mathbb{Z}, \prec)$ avoiding monotone $4$-APs are controlled by compactness (finite prefixes/intervals), whereas requiring order type $\omega$ enforces that every $x \in \mathbb{Z}$ has only finitely many predecessors — a genuinely infinitary, non-first-order constraint!
- **Asymmetry between $\mathbb{N}$ and $\mathbb{Z}$:** On $\mathbb{N}$ (which has a lower boundary $0$), the geometry of available differences is one-sided; on $\mathbb{Z}$, every element has unbounded space in *both* positive and negative directions, allowing bijections to interleave $+\infty$ and $-\infty$ rays.

---

## Open Questions & Bridge Hooks

1. **Order-type-$\omega$ vs. Compactness Gap (`order-theory`):** How does the finiteness of every principal down-set $\{y \in \mathbb{Z} : y \prec_f x\}$ prevent the standard finite $4$-AP-free constructions (which grow exponentially in $n$ on $[1..n]$) from extending to a single order-type-$\omega$ listing of $\mathbb{Z}$?
2. **Coset-Restriction Self-Similarity (`p-adic`, `dynamics`):** Because every residue class $m\mathbb{Z} + r$ inherits a monotone-$4$-AP-free order of type $\omega$, can we analyze $f^{-1}$ through its $2$-adic / $3$-adic profinite tree structure, negabinary (base $-2$) / balanced ternary numeration, or self-similar tree automorphisms?
3. **Two-Ray Geometry & Crossing Obstructions (`geometry`, `additive-combinatorics`):** Writing the graph $\{(n, f(n)) : n \in \mathbb{N}\} \subset \mathbb{N} \times \mathbb{Z}$, a monotone $4$-AP is a strictly $x$-monotone collinear $4$-tuple whose $y$-coordinates are equally spaced. What geometric/extremal invariants of the positive and negative rays force a $4$-AP?
4. **Spectral & Discrepancy Obstructions (`spectral-fourier`, `probability`):** For any prefix $P_N = \{f(0), \dots, f(N-1)\}$, the transition from $P_N$ to $\mathbb{Z} \setminus P_N$ must avoid creating $3$-APs inside $P_N$ that extend to $4$-APs outside $P_N$, and vice versa. Does Fourier uniformity or Roth/Szemerédi-type density increment on growing prefixes force a monotone $4$-AP?
5. **Infinite-Game & Automata Perspective (`game-theory`, `automata-logic`, `computation`):** Viewing the construction of $f$ as a Maker–Breaker game (Builder lists integers one by one without completing a $4$-AP, while forced to eventually cover every integer) or searching finite/automatic templates via SAT/CSP — can finite-state or recursive templates witness $k = 3$, or do finite forcing certificates prove $k = 4$?
