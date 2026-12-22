---
id: adenwalla-2022-five-ap-free-z
title: "Adenwalla (2022/2024): 5-AP-Free Permutation of Z (k <= 4), Doubly-Infinite 5-AP Avoidance, and 2^k-Restricted 4-APs"
type: construction
domain: additive-combinatorics
status: proven
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/2211.04451"
  - "https://doi.org/10.1016/j.disc.2024.114183"
tags: [erdos-195, adenwalla, 5-ap-free, powers-of-8, mod-8-alternation, upper-bound-4]
edges:
  - to: erdos-195-problem
    rel: implies
    note: "Proves the sharpest known upper bound k <= 4 on Z (FormalConjectures leq_4_bound)"
  - to: geneson-2019-and-2026-density-bounds
    rel: depends_on
    note: "Sharpens Geneson (2019) powers-of-10 annuli from 6-AP-free to 5-AP-free by alternating mod-8 residue orders across consecutive shells"
  - to: rosales-2026-safe-completion-obstructions
    rel: analogous_to
    note: "Rosales analyzes why Adenwalla's powers-of-8 alternation eliminates 2+2 consecutive-block 4-APs yet leaves (X_{<i}, X_i, X_{i+1}, X_{i+1}) 4-APs"
  - to: erdos-195-status-and-formalization
    rel: formalizes
    note: "Formalized in Lean 4 as erdos_195.variants.leq_4_bound via PALOMAR-2026-12-15-000018 and AbrahamCete/erdos-195-lean"
---

# Adenwalla (2022/2024): Avoiding Monotone 5-APs in Permutations of $\mathbb{Z}$ ($k \le 4$)

**Citation:** Sarosh Adenwalla, *Avoiding Monotone Arithmetic Progressions in Permutations of Integers*, Discrete Mathematics 347(11) (2024), 114183 (`arXiv:2211.04451`, first posted Nov 2022, v7 Jul 2024).

## Main Theorem 1: Explicit Monotone 5-AP-Free Bijection $\mathbb{N} \simeq \mathbb{Z}$

Partition $\mathbb{Z} \setminus \{0, -1\}$ into powers-of-8 symmetric annuli:
$$A_i = [-8^i, -8^{i-1}-1] \cup [8^{i-1}, 8^i - 1] \qquad (i \ge 1).$$
Define permutations $X_i$ of $A_i$ recursively as follows:
- **Base block $X_1$** (permutation of $[-8, -2] \cup [1, 7]$, grouped by residue mod $8$ in order $0, 4, 2, 6, 1, 5, 3, 7$, negative before positive inside each residue):
  $$X_1 = (-8,\; -4, 4,\; -6, 2,\; -2, 6,\; -7, 1,\; -3, 5,\; -5, 3,\; 7).$$
- **Even-indexed annuli $X_{2n}$** (residue order **reversed**: $7, 3, 5, 1, 6, 2, 4, 0$):
  $$X_{2n} = (8X_{2n-1}+7,\; 8X_{2n-1}+3,\; 8X_{2n-1}+5,\; 8X_{2n-1}+1,\; 8X_{2n-1}+6,\; 8X_{2n-1}+2,\; 8X_{2n-1}+4,\; 8X_{2n-1}).$$
- **Odd-indexed annuli $X_{2n+1}$** (residue order: $0, 4, 2, 6, 1, 5, 3, 7$):
  $$X_{2n+1} = (8X_{2n},\; 8X_{2n}+4,\; 8X_{2n}+2,\; 8X_{2n}+6,\; 8X_{2n}+1,\; 8X_{2n}+5,\; 8X_{2n}+3,\; 8X_{2n}+7).$$

Then the full bijection of $\mathbb{Z}$ is:
$$P = 0,\; X_1,\; -1,\; X_2,\; X_3,\; X_4,\; X_5,\; \dots$$

### Proof Architecture (Why 5-APs Fail — and Which 4-APs Survive!)
1. **Every block $X_i$ is 3-AP-free** (by induction: $8 X_{k-1} + r$ is 3-AP-free, and the mod-8 residue permutations $(0,4,2,6,1,5,3,7)$ and $(7,3,5,1,6,2,4,0)$ are 3-AP-free mod 8).
2. **NO 4-AP lies across two consecutive blocks $X_i, X_{i+1}$!** This is Adenwalla's crucial upgrade over Geneson (2019):
   - A 4-AP in $X_i, X_{i+1}$ must split $2+2$: $b_1, b_2 \in X_i$ and $b_3, b_4 \in X_{i+1}$.
   - **Case $4 \nmid d$:** The concatenated residue order of $X_i, X_{i+1}$ (e.g. `0,4,2,6,1,5,3,7, 7,3,5,1,6,2,4,0`) avoids 4-APs mod 8 with distinct terms!
   - **Case $d \equiv 4 \pmod 8$:** $b_1 \equiv b_3 \equiv x$ and $b_2 \equiv b_4 \equiv y \pmod 8$, requiring $x$ before $y$ in *both* $X_i$ and $X_{i+1}$ — impossible because the mod-8 residue orders of $X_i$ and $X_{i+1}$ are **exact reversals** of each other!
   - **Case $8 \mid d$:** All four terms lie in the same residue class $w \pmod 8$; subtracting $w$ and dividing by $8$ shifts $(b_1, b_2, b_3, b_4)$ down to a 4-AP in $X_{i-1}, X_i$ with $8 \mid d'$, descending inductively to the base case $(X_1, X_2)$ where the 6 pairs of $8$-separated elements in $X_1$ (`{-4,4}, {-6,2}, {-2,6}, {-7,1}, {-3,5}, {-5,3}`) are checked directly to reverse in $X_2$!
3. **Eliminating 5-APs $a_1, a_2, a_3, a_4, a_5$:**
   - If $a_2, a_3$ are in different blocks ($a_2 \in X_i$): $|d| < 2 \cdot 8^i \implies |a_3| < 3 \cdot 8^i, |a_4| < 5 \cdot 8^i, |a_5| < 7 \cdot 8^i < 8^{i+1}$, forcing $a_3, a_4, a_5 \in X_{i+1}$, contradicting 3-AP-freeness of $X_{i+1}$.
   - If $a_2, a_3 \in X_i$: then $a_4, a_5 \in X_{i+1}$ (since $|a_4| < 3 \cdot 8^i, |a_5| < 5 \cdot 8^i < 8^{i+1}$), giving a $2+2$ 4-AP $(a_2, a_3, a_4, a_5)$ across $X_i, X_{i+1}$, impossible by Step 2!
   - Special cases $a_2 \in \{0, -1\}$ or $a_3 \in \{0, -1\}$ are handled explicitly via $X_1, X_2$.

### Exactly Which 4-APs Survive in Adenwalla's $P$?
Because consecutive blocks $X_i, X_{i+1}$ have **no 4-APs at all**, every monotone 4-AP in $P$ must span **at least 3 blocks**: specifically,
$$a_1 \in X_{<i} \text{ (or } \{0,-1\}\text{)}, \qquad a_2 \in X_i, \qquad a_3, a_4 \in X_{i+1}!$$
Notice that in this `1 + 1 + 2` pattern, $a_1$ and $a_2$ are NOT in the same block, so the residue-order reversal between $X_i$ and $X_{i+1}$ no longer links $(a_1, a_2)$ to $(a_3, a_4)$!

## Other Major Results in Adenwalla (2022/2024)

- **Theorem 2 (Doubly-Infinite 5-AP-Free Permutation of $\mathbb{Z}$):**
  $$T = \dots, Z_6, Z_4, Z_2, 0, Z_1, -1, Z_3, Z_5, \dots$$
  with $Z_i$ any 3-AP-free permutation of $[-8^i, -8^{i-1}-1] \cup [8^{i-1}, 8^i-1]$. *(Whether a doubly-infinite 4-AP-free permutation of $\mathbb{Z}$ exists also remains open!)*
- **Theorem 4 ($2^k$-Restricted 4-AP Avoidance on $\mathbb{N}$):** For every $n = 2^k$, there is a permutation of $\mathbb{N}$ in which every monotone 4-AP has $2^k \mid d$ (generalizing LeSaulnier–Vijay's odd-difference theorem via staggered residue-class intervals $[a^i, a^{i+n})$).
- **Theorems 6, 7, 8 (Density Bounds):**
  $$\beta_{\mathbb{N}}(4) = 1, \qquad \alpha_{\mathbb{Z}}(4) = 1, \qquad \beta_{\mathbb{Z}}(4) \ge \frac{2}{3}, \qquad \beta_{\mathbb{Z}}(3) \ge \frac{3}{10}.$$
  *(Note: $\beta_{\mathbb{Z}}(3) \ge 3/10 > 1/4$ is strictly higher than the best known $\beta_{\mathbb{N}}(3) \ge 1/4$, achieved by alternating positive and negative intervals $Y_0, X_1, Y_2, X_3, \dots$!)*
- **Section 5 (Multiplicativity of $k$-Permissibility):** If $n, m$ are $k$-permissible then $mn$ is $k$-permissible; all integers whose prime factors are $\le 23$ are 4-permissible; exact count $2^{2^k-1}$ of 3-AP-free permutations of $[1, 2^k]$ mod $2^k$.

## Open Questions & Bridge Hooks

- **Can Adenwalla's `1 + 1 + 2` Leak Be Plugged?** In $P$, the surviving 4-APs have $(a_1, a_2, a_3, a_4)$ with $a_1 \in X_{<i}, a_2 \in X_i, a_3, a_4 \in X_{i+1}$. The leakage occurs because the internal order of $X_{i+1}$ ignores which pairs $(a_1, a_2)$ appeared across *earlier* shells. Compare [[ho-2026-four-ap-free-nat]] (which prevents `2 + 2` and `1 + 1 + 2` leaks on $\mathbb{N}_0$ by pre-placing odd defusers before even blocks) and [[rosales-2026-safe-completion-obstructions]] (which shows why naive completion on $X_{\le i}$ fails on $\mathbb{Z}$).
- **Doubly-Infinite $\mathbb{Z}$ vs. One-Sided $\mathbb{Z}$:** On $\mathbb{N}$, DEGS77 found a doubly-infinite 4-AP-free permutation 49 years before Ho found a one-sided one! On $\mathbb{Z}$, **even the doubly-infinite 4-AP-free question is still open** — could a doubly-infinite 4-AP-free permutation of $\mathbb{Z}$ (order type $\omega^* + \omega$) be constructed first as a stepping stone, or does $\mathbb{Z}$ already obstruct order type $\omega^* + \omega$?
