---
id: lesaulnier-vijay-2011-and-hegarty-2004
title: "LeSaulnier–Vijay (2011), Nathanson (1977), and Hegarty (2004/2015): Restricted Differences, Densities, and Modular AP-Avoidance"
type: paper
domain: additive-combinatorics
status: proven
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/1004.1740"
  - "https://doi.org/10.1016/j.disc.2010.10.006"
  - "https://www.combinatorics.org/ojs/index.php/eljc/article/view/v11i1r39"
tags: [erdos-195, density-bounds, odd-difference, modular-ap, permissibility, hegarty]
edges:
  - to: erdos-195-problem
    rel: analogous_to
    note: "Introduces restricted-difference 4-AP avoidance, density parameters alpha/beta, and modular 3-permissibility used in Z-constructions"
  - to: degs-1977-classical-foundations
    rel: depends_on
    note: "Sharpens DEGS77 M(n) lower bound and extends 3-AP/4-AP analysis to odd differences and subsets of N"
  - to: geneson-2019-and-2026-density-bounds
    rel: contradicts
    note: "Geneson (2026) disproved LeSaulnier-Vijay's conjecture that alpha_N(3) = 1/2 by showing alpha_N(3) >= 2/3"
  - to: adenwalla-2022-five-ap-free-z
    rel: inspired_by
    note: "Adenwalla generalized LeSaulnier-Vijay's odd-difference 4-AP avoidance to all differences not divisible by 2^k"
  - to: alex-lopez-2026-density-one-and-seams
    rel: inspired_by
    note: "Alex Lopez lifted odd-difference and 2^k-restricted 4-AP avoidance from N to Z"
---

# LeSaulnier–Vijay (2011), Nathanson (1977), and Hegarty (2004/2015)

## 1. LeSaulnier & Vijay (2011): *On Permutations Avoiding Arithmetic Progressions*

*Discrete Mathematics* 311(2–3), 205–207 (`arXiv:1004.1740`). *(Note: frequently misremembered as "LeSaulnier–Robertson"; the coauthor is **Sujith Vijay**.)*

### Theorem 1 (Exponential Improvement on $M(n)$)
Using the DEGS (1977) parity-splitting recurrences $M(2n) \ge 2[M(n)]^2$, $M(2n+1) \ge 2 M(n) M(n+1)$ seeded with $M(8)=282, \dots, M(10)=1066, \dots, M(15)=73904$:
$$M(n) \ge \frac{1}{2}\,c^n \quad (n \ge 8), \qquad c = (2 M(10))^{1/10} = (2132)^{1/10} \approx 2.152\dots$$
This negatively settled the 1975 AMM Problem Section Editor's question of whether $\lim_{n \to \infty} M(n+1)/M(n) = 2$.

### Theorem 2 (Odd-Difference Dichotomy on $\mathbb{N}$)
1. **3-APs with odd difference are unavoidable on $\mathbb{N}$:** Every permutation of $\mathbb{N}$ contains a monotone 3-AP with odd common difference. The proof uses a finite forced gadget: every permutation of $\{1, \dots, 11\}$ starting with $(2, 1)$ contains a monotone 3-AP with odd difference. *(Later generalized by Geneson 2019 to differences not divisible by any integer $k > 1$.)*
2. **4-APs with odd difference ARE avoidable on $\mathbb{N}$:** Concatenate $\sigma_1 \pi_1 \sigma_2 \pi_2 \cdots$, where:
   - $\sigma_i$ is a 3-AP-free permutation of the $2^i$ consecutive evens $\{(4^i+2)/3, \dots, (4^{i+1}-4)/3\}$,
   - $\pi_i$ is a 3-AP-free permutation of the $2^{i-1}$ consecutive odds $\{(4^i+2)/6, \dots, (4^{i+1}-6)/6\}$.

   By construction, whenever an odd $x$ precedes an even $y$, we have $2x - y < 0$ (impossible in $\mathbb{N}$!). Because any 4-AP with odd difference alternates parity, it contains either `(odd, even, odd)` with $x_{\text{odd}}$ preceding $y_{\text{even}}$ (forcing the first term $2x - y \le 0$? Wait: if $(a, b, c, d)$ is `(even, odd, even, odd)`, then $b$ odd precedes $c$ even, so $a = 2b - c < 0 \notin \mathbb{N}$! If `(odd, even, odd, even)`, then $a$ odd precedes $b$ even so $c = 2b - a$... specifically either $b$ precedes $c$ or $a$ precedes $b$ with $2x - y < 0$, forcing $a \le 0$!). **Crucial contrast with $\mathbb{Z}$:** This trick relies explicitly on the lower boundary $2x - y < 0 \notin \mathbb{N}$!

### Theorem 3 (Subset Density Parameters $\alpha_{\mathbb{N}}, \beta_{\mathbb{N}}$)
Calling $S \subseteq \mathbb{N}$ *$k$-free* if it admits a $k$-AP-free $\omega$-permutation, define
$$\alpha_{\mathbb{N}}(k) = \sup\{\overline{d}(S) : S \text{ is } k\text{-free}\}, \qquad \beta_{\mathbb{N}}(k) = \sup\{\underline{d}(S) : S \text{ is } k\text{-free}\}.$$
LeSaulnier–Vijay proved:
$$\alpha_{\mathbb{N}}(4) = 1, \qquad \beta_{\mathbb{N}}(4) \ge \frac{1}{3}, \qquad \alpha_{\mathbb{N}}(3) \ge \frac{1}{2}, \qquad \beta_{\mathbb{N}}(3) \ge \frac{1}{4}.$$
They conjectured $\alpha_{\mathbb{N}}(3) = 1/2$ and $\beta_{\mathbb{N}}(3) = 1/4$ (which would imply $\alpha_{\mathbb{N}}(3)+\beta_{\mathbb{N}}(3) < 1$ and resolve Erdős Problem #197 negatively). **Geneson (Aug 2026) disproved $\alpha_{\mathbb{N}}(3) = 1/2$** by proving $\alpha_{\mathbb{N}}(3) \ge 2/3$ ([[geneson-2019-and-2026-density-bounds]]).

## 2. Nathanson (1977) & Modular $k$-Permissibility

Call $n \ge 1$ *$k$-permissible* if $\{1, \dots, n\}$ has a permutation avoiding monotone $k$-APs modulo $n$ (subsequences $a_{i_1}, \dots, a_{i_k}$ with $a_{i_t} \equiv a + td \pmod n$, $d \not\equiv 0 \pmod n$).
- **Nathanson (1977)** (and independently Hegarty / Goh–Zhao): **$n$ is 3-permissible if and only if $n = 2^m$ is a power of 2!** Moreover, there are exactly $2^{2^m - 1}$ such permutations of $[1, 2^m]$ (Adenwalla 2022 gives a structural proof).
- **Why this dominates Erdős #195:** Any modular block-ordering gadget attempting to eliminate progressions across blocks via a 3-AP-free residue order modulo $n$ is **mathematically forced to use $n = 2^m$** (powers of 2)! Odd primes cannot be 3-AP-free mod $p$. This explains why 2-adic residue trees appear ubiquitously across [[adenwalla-2022-five-ap-free-z]], [[geneson-2019-and-2026-density-bounds]], [[ho-2026-four-ap-free-nat]], [[thompson-2026-finitely-many-starts]], and [[rosales-2026-safe-completion-obstructions]].

## 3. Hegarty (2004) & Hegarty–Martinsson (2015): AP-Destroying Permutations

**Caution on Terminology Distinction!** Peter Hegarty's classic paper *Permutations avoiding arithmetic patterns* (EJC 11, 2004, `#R39`) and Hegarty–Martinsson (2015) study a **strictly weaker / different** property on abelian groups $G$: a bijection $\pi : G \to G$ that *destroys* 3-APs satisfies:
$$c - b = b - a \neq 0 \implies \pi(c) - \pi(b) \neq \pi(b) - \pi(a),$$
i.e. **no index-AP maps to a value-AP** (a simultaneous 3-AP in both domain and codomain, whereas Erdős #195 forbids *any* subsequence $i_1 < i_2 < \dots < i_k$ mapping to a value-AP!).
- Hegarty (2004) conjectured that $\mathbb{Z}/n\mathbb{Z}$ admits a 3-AP-destroying permutation for all $n \notin \{2, 3, 5, 7\}$ (proved for $n \ge 1.4 \times 10^{14}$ by Hegarty–Martinsson 2015, and later fully resolved).
- By contrast, **monotone 3-AP avoidance** in $\mathbb{Z}/n\mathbb{Z}$ (only requiring order preservation $i_1 < i_2 < i_3$, not $i_3 - i_2 = i_2 - i_1$) is vastly more rigid: it exists **only** for $n = 2^m$.

## Open Questions & Bridge Hooks

- **The $2^k$ Residue Wall vs. Non-Cyclic Group Structures:** Because 3-permissibility mod $n$ exists strictly for $n = 2^m$, can **4-permissible** odd moduli $p$ (Adenwalla proved every $n$ with all prime factors $\le 23$ is 4-permissible!) ever play a role in a 4-AP-free permutation of $\mathbb{Z}$, or does the internal 3-AP-freeness of blocks always force $2$-adic rigidity?
- **Density Gap vs. Full $\mathbb{Z}$:** Compare [[geneson-2019-and-2026-density-bounds]] ($\beta_{\mathbb{Z}}(4) = 1$) and [[alex-lopez-2026-density-one-and-seams]] (density-1 subset of $\mathbb{Z}$ is 4-AP-free!). Why does deleting an arbitrarily thin density-0 seam set immediately allow 4-AP avoidance, whereas closing the seam seems catastrophically hard?
