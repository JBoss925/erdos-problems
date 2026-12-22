---
id: geom-grid-class-obstruction
title: "Geometric Grid Classes & Monotone Curve Decompositions of 4-AP-Free Bijections"
type: bridge
domain: geometry
status: open
confidence: high
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/1107.0185"
  - "https://arxiv.org/abs/1306.5653"
  - "https://arxiv.org/abs/math/0309064"
  - "https://arxiv.org/abs/1705.01703"
tags: [erdos-195, langlands-bridge, geometry, grid-classes, monotone-curves, stanley-wilf, erdos-szekeres]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Translates monotone 4-AP avoidance of f: N -> Z into 2D monotone-curve and permutation grid-class obstructions on Gamma_f"
  - to: random-permutation-rsk-concentration-bridge
    rel: bridges
    note: "Greene's theorem equates monotone-curve cover number with RSK Young diagram rank and row/column bounds via r_4(N)"
  - to: crossing-rays-circle-graph-bridge
    rel: analogous_to
    note: "Both analyze the 2D planar graph Gamma_f subset N x Z via forbidden geometric configurations"
  - to: self-similar-block-grammars-l-systems
    rel: bridges
    note: "Proves finite geometric grid classes cannot host 4-AP-free bijections, forcing any grammar-based construction to have unbounded monotone-curve complexity"
---

# Geometric Grid Classes & Monotone Curve Decompositions of 4-AP-Free Bijections

## Source Object & Known Theorems

In 2D discrete geometry and permutation pattern theory, a permutation $\pi \in S_n$ is identified with its planar point set $\Gamma_\pi = \{(i, \pi(i)) : 1 \le i \le n\} \subset \mathbb{R}^2$.

1. **Grid Classes & PWO Characterization (Murphy–Vatter, 2003):** Given a finite $\{0, 1, -1\}$-matrix $M$, the **grid class** $\mathrm{Grid}(M)$ consists of all permutations whose plot $\Gamma_\pi$ can be partitioned by axis-parallel lines into cells matching $M$, where a $1$-cell contains an increasing sequence, a $-1$-cell a decreasing sequence, and a $0$-cell is empty. Murphy and Vatter proved $\mathrm{Grid}(M)$ is partially well-ordered (pwo) under pattern containment if and only if the cell graph of $M$ is a forest.
2. **Geometric Grid Classes (Albert–Atkinson–Bouvel–Ruškuc–Vatter, 2013, *Trans. AMS*):** The **geometric grid class** $\mathrm{Geom}(M) \subseteq \mathrm{Grid}(M)$ restricts points to lie on unit line segments of slope $\pm 1$ dictated by $M$. Every $\mathrm{Geom}(M)$ is finitely based, pwo, encoded by a regular language (trace monoid), and has a rational generating function.
3. **Bevan's Spectral Growth Rate Theorem (2015, *EJC*):** The exponential growth rate of $\mathrm{Geom}(M)$ is the square of the largest root of the matching polynomial of its cell graph.
4. **Marcus–Tardos Theorem (2004, *JCTA*):** Any $n \times n$ binary matrix avoiding a fixed $k \times k$ permutation matrix has at most $C_k n$ ones (resolving the Stanley–Wilf conjecture).
5. **Green–Tao $r_4(N)$ Bound (2017, *Mathematika*):** Every 4-AP-free subset $A \subseteq [-R, R]$ satisfies $|A| \le r_4(2R+1) \ll R / (\log R)^c$ for an absolute constant $c > 0$.

---

## Exact Functor / Translation to Erdős #195

Map any bijection $f : \mathbb{N} \simeq \mathbb{Z}$ to its infinite 2D point set
$$\Gamma_f := \{(n, f(n)) : n \in \mathbb{N}\} \subset \mathbb{N} \times \mathbb{Z},$$
and for each radius $R \ge 1$ let $\pi_R \in S_{2R+1}$ be the finite permutation obtained by restricting $\Gamma_f$ to the horizontal strip $\mathbb{N} \times [-R, R]$ and compressing the $x$-coordinates to $\{1, \dots, 2R+1\}$.

### 1. Monotone-Curve No-Go Theorem for [[erdos-195-problem]]

**Theorem (Finite Grid-Class Obstruction):** *No monotone-$k$-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ can have its graph $\Gamma_f$ covered by finitely many monotone (increasing or decreasing) curves in $\mathbb{N} \times \mathbb{Z}$; in particular, the family of finite restrictions $\{\pi_R\}_{R \ge 1}$ cannot lie inside ANY finite grid class $\mathrm{Grid}(M)$ (nor any geometric grid class $\mathrm{Geom}(M)$).*

**Proof:** Suppose $\Gamma_f = \bigcup_{j=1}^m C_j$ where each $C_j$ is strictly increasing or strictly decreasing in $\mathbb{N} \times \mathbb{Z}$. Let $Y_j = \{y \in \mathbb{Z} : (f^{-1}(y), y) \in C_j\}$ be the $y$-projections. Then $\mathbb{Z} = \bigsqcup_{j=1}^m Y_j$ is a finite $m$-coloring of $\mathbb{Z}$. By **van der Waerden's theorem** (or Szemerédi's theorem applied to a class $Y_j$ of upper Banach density $\ge 1/m$), some $Y_j$ contains a $k$-term arithmetic progression $a, a+d, \dots, a+(k-1)d$ ($d > 0$). Because $C_j$ is strictly monotone, the map $y \mapsto f^{-1}(y)$ is strictly increasing (or strictly decreasing) on $Y_j$, so this $k$-AP is a **monotone $k$-AP in $f$**. $\square$

### 2. Quantitative Monotone-Cover Growth Bound

Even for finite windows $[-R, R]$, every strictly increasing (or strictly decreasing) subsequence $S \subseteq \Gamma_f \cap (\mathbb{N} \times [-R, R])$ projects to a $4$-AP-free subset of $[-R, R]$. Therefore:
$$\max\bigl(\mathrm{LIS}(\pi_R),\, \mathrm{LDS}(\pi_R)\bigr) \le r_4(2R+1) \ll \frac{R}{(\log R)^c}.$$
Let $\kappa_{\mathrm{mon}}(\pi_R)$ denote the minimum number of monotone curves (chains + antichains in the 2D dominance poset on $\Gamma_{\pi_R}$) needed to cover $\Gamma_{\pi_R}$. By pigeonhole:
$$\kappa_{\mathrm{mon}}(\pi_R) \ge \frac{2R+1}{r_4(2R+1)} \gg (\log R)^c \longrightarrow \infty.$$
Combined with **Erdős–Szekeres**, $\sqrt{2R+1} \le \max(\mathrm{LIS}(\pi_R), \mathrm{LDS}(\pi_R)) \le r_4(2R+1)$, forcing the 2D dominance poset of $\pi_R$ to stay strictly in the intermediate width/height band $[\sqrt{2R+1},\, r_4(2R+1)]$.

### 3. Infinite-Matrix Grid Decompositions (2-Adic / Self-Similar Gridding)

While *finite* grid classes are ruled out, Adenwalla's 5-AP-free bijection on $\mathbb{Z}$ and Ho's 4-AP-free bijection on $\mathbb{N}$ can be viewed as living in an **infinite hierarchical grid class** $\mathrm{Grid}(M_\infty)$ whose cells correspond to arithmetic cosets (e.g., $2$-adic strata) arranged in a self-similar block matrix. Crucially, the regular-language encoding of $\mathrm{Geom}(M)$ fails precisely because the cell graph of $M_\infty$ has unbounded size $\ge \Omega((\log R)^c)$ on $[-R, R]$.

---

## Testable Prediction or Prototype Experiment

1. **Exact Monotone-Curve Cover Audit (Python/SAT):** Generate monotone-4-AP-free permutations $\pi_R$ of $[-R, R]$ for $R = 5, 10, \dots, 40$ via SAT (plus finite slices of Adenwalla's 5-AP-free bijection and Ho's 4-AP-free $\mathbb{N}$-bijection).
2. Compute exact $\mathrm{LIS}(\pi_R)$, $\mathrm{LDS}(\pi_R)$, and minimum monotone-cover number $\kappa_{\mathrm{mon}}(\pi_R)$ (via Dilworth/Greene's theorem on the permutation graph, linking to [[random-permutation-rsk-concentration-bridge]]).
3. **Prediction:** On $[-R, R]$, $\kappa_{\mathrm{mon}}(\pi_R)$ grows far faster than $(\log R)^c$ — specifically, test whether any 4-AP-free bijection of $\mathbb{Z}$ forces $\kappa_{\mathrm{mon}}(\pi_R) = \Omega(R^\alpha)$ for some $\alpha > 0$ (which would immediately rule out Rankin/Behrend-size monotone runs!).
4. **Lean 4 Micro-Theorem:** Formalize the finite monotone-curve obstruction (`FiniteMonotoneCover -> HasMonotoneAP f k`) directly from van der Waerden's theorem in 40 lines of Lean 4.

---

## Failure Modes & Obstructions

- **Rankin/Behrend Headroom:** Because $r_4(N) \ge N \exp(-C\sqrt{\log N})$ is almost linear, the single-curve bound $\max(\mathrm{LIS}, \mathrm{LDS}) \le r_4(2R+1)$ leaves an enormous gap above $\sqrt{2R+1}$. It cannot by itself distinguish $k = 3$ from $k = 4$, since a 5-AP-free bijection of $\mathbb{Z}$ already exists with $\kappa_{\mathrm{mon}}(\pi_R) \to \infty$.
- **Order-Only Blindness of Classical Grid Classes:** Classical $\mathrm{Grid}(M)$ treats all permutations with the same relative order identically, ignoring arithmetic spacing. To detect $k = 4$ vs. $k = 5$, cells must carry **coset/modular labels** rather than pure $\pm 1$ slopes.

---

## Open Questions & Bridge Hooks

- **Monotone-Curve vs. Arithmetic-Subgrid Coupling:** If $\Gamma_f$ is decomposed into $\kappa_{\mathrm{mon}}(\pi_R)$ monotone curves, how do pairs of curves interact across $y = 0$? See [[crossing-rays-circle-graph-bridge]] for the bipartite crossing geometry between positive and negative rays.
- **RSK Shape Rigidity:** Does avoiding monotone 4-APs force the RSK Young diagram of $\pi_R$ to compress below the Vershik–Kerov limit shape? See [[random-permutation-rsk-concentration-bridge]].
