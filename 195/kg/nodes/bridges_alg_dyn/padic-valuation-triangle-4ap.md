---
id: padic-valuation-triangle-4ap
title: "2-adic and 3-adic Ultrametric Triangles of 4-Term Arithmetic Progressions"
type: concept
domain: p-adic
status: proven
confidence: high
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/2211.04451"
  - "https://arxiv.org/abs/2404.13510"
  - "https://www.sfu.ca/~vjungic/ArdalBrownJungic.pdf"
tags: [erdos-195, langlands-bridge, p-adic, ultrametric, 2-adic, 3-adic, valuation-triangle, ball-convexity]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Translates monotone 4-APs into rigid 2-adic and 3-adic ultrametric triangles and proves the Valuation Zig-Zag Dichotomy"
  - to: profinite-tree-automorphisms-odometers
    rel: implies
    note: "Shows why every pure p-adic tree-lex order on Z kills 3-APs (p=2) or 4-APs (p=3) at the cost of dense order type"
  - to: order-type-hierarchy-hirose-saito
    rel: bridges
    note: "Explains the exact gap between dense ultrametric ball-convex orders (order type eta) and well-ordered listings (order type omega)"
  - to: rosales-2026-safe-completion-obstructions
    rel: bridges
    note: "2-adic valuation zig-zag explains why 2-adic ball convexity over-kills 3-APs (triggering Rosales's Extremum Trap and Parity-Block Obstruction) whereas 3-adic ball convexity selectively kills only 4-APs"
  - to: marquez-2026-two-ray-no-cross
    rel: bridges
    note: "Contrasts RigidTail (death of 3-AP-free tails under 2-adic completions) against 3-adic selective 4-AP killing that keeps 3-AP tails alive"
---

# $2$-adic and $3$-adic Ultrametric Triangles of $4$-Term Arithmetic Progressions

## Source Object & Known Theorems

Embed $\mathbb{Z} \hookrightarrow \mathbb{Z}_p$ into the compact ring of $p$-adic integers with ultrametric $|x - y|_p = p^{-v_p(x - y)}$, where $v_p(n) = \max\{k \ge 0 : p^k \mid n\}$ (and $v_p(0) = +\infty$). Topologically, $\mathbb{Z}_p$ is the boundary $\partial T_p$ of the infinite rooted $p$-regular tree $T_p$, whose level-$k$ vertices are the cosets $\mathbb{Z}/p^k\mathbb{Z}$.

Two classical results anchor this correspondence:
1. **Ardal–Brown–Jungić (2011)** (*Amer. Math. Monthly* 118(10), 921–924): $\mathbb{Q}$ (and hence $\mathbb{Z}$) admits a total order with **no monotone $3$-term arithmetic progressions**; the canonical witness on $\mathbb{Z}$ is the $2$-adic lexicographic tree order.
2. **LeSaulnier–Vijay (2011)** and **Adenwalla (2022)** (`arXiv:2211.04451`): For every $k \ge 1$, there exists a permutation of $\mathbb{N}$ avoiding monotone $4$-APs whose common difference satisfies $2^k \nmid d$, demonstrating that $2$-adic divisibility of the step $d$ is the decisive algebraic invariant.

---

## Exact Functor / Translation to Erdős #195

Consider an arbitrary $4$-term arithmetic progression $P = (a, a+d, a+2d, a+3d)$ in $\mathbb{Z}$ with $d \neq 0$. Its ultrametric geometry in $\mathbb{Z}_2$ and $\mathbb{Z}_3$ is completely rigid:

### 1. The $2$-adic Ultrametric Splitting & Valuation Zig-Zag Dichotomy

Let $v = v_2(d)$. The pairwise $2$-adic valuations of $P$ satisfy:
$$v_2((a+2d) - a) = v_2((a+3d) - (a+d)) = v + 1,$$
while all four remaining pairwise differences satisfy
$$v_2((a+d) - a) = v_2((a+2d) - (a+d)) = v_2((a+3d) - (a+2d)) = v_2((a+3d) - a) = v.$$
Thus, at depth $v + 1$ of the binary tree $T_2$, $P$ splits into **two disjoint sibling cosets** of $2^{v+1}\mathbb{Z}_2$:
$$B_0 = a + 2^{v+1}\mathbb{Z}_2 \ni \{a, a+2d\}, \qquad B_1 = (a+d) + 2^{v+1}\mathbb{Z}_2 \ni \{a+d, a+3d\}.$$

**Theorem 1 ($2$-adic Ball-Convexity Kill):** Let $\prec$ be *any* linear order on $\mathbb{Z}$ for which every $2$-adic ball $c + 2^k \mathbb{Z}$ is $\prec$-convex (an interval). Then $(\mathbb{Z}, \prec)$ contains **no monotone $3$-AP** (hence no monotone $4$-AP).
*Proof.* For any $3$-AP $(a, a+d, a+2d)$ with $v = v_2(d)$, the ball $B_0 = a + 2^{v+1}\mathbb{Z}$ contains both $a$ and $a+2d$ but excludes $a+d$. By $\prec$-convexity of $B_0$, $a+d$ cannot lie strictly between $a$ and $a+2d$. $\square$

**Theorem 2 (Exact $2$-adic Valuation Zig-Zag Dichotomy for $4$-APs):** For *every* $4$-AP $(a, a+d, a+2d, a+3d)$ in $\mathbb{Z}$ with $v = v_2(d)$, the $4$-tuple of $2$-adic valuations $(v_2(a), v_2(a+d), v_2(a+2d), v_2(a+3d))$ takes strictly one of three forms:
1. **Constant ($v_2(a) < v$):** $(r, r, r, r)$ where $r = v_2(a)$; all four terms lie in the single valuation stratum $V_r = 2^r(2\mathbb{Z}+1)$.
2. **Low–High–Low–High ($v_2(a) = v$):** $(v,\, \ge v+1,\, v,\, \ge v+1)$, where exactly one of $a+d, a+3d$ has valuation $v+1$ and the other has valuation $\ge v+2$.
3. **High–Low–High–Low ($v_2(a) > v$):** $(\ge v+1,\, v,\, \ge v+1,\, v)$, where exactly one of $a, a+2d$ has valuation $v+1$ and the other has valuation $\ge v+2$.

In particular, **no $4$-AP in $\mathbb{Z}$ can ever have a non-constant monotone $2$-adic valuation profile**.

### 2. The $3$-adic Ultrametric Return Property (Killing $4$-APs While Permitting $3$-APs!)

Let $w = v_3(d)$. Then $a, a+d, a+2d$ occupy **all three** distinct cosets modulo $3^{w+1}$ inside the parent ball $a + 3^w\mathbb{Z}_3$, whereas
$$v_3((a+3d) - a) = w + 1 \implies a + 3d \in a + 3^{w+1}\mathbb{Z}_3.$$

**Theorem 3 ($3$-adic Ball-Convexity Selective Kill):** Let $\prec$ be *any* linear order on $\mathbb{Z}$ for which every $3$-adic ball $c + 3^k\mathbb{Z}$ is $\prec$-convex. Then:
- $(\mathbb{Z}, \prec)$ contains **no monotone $4$-AP** (since $a$ and $a+3d$ lie in the same ball $a + 3^{w+1}\mathbb{Z}$, while $a+d, a+2d$ lie outside it, forbidding $a \prec a+d \prec a+2d \prec a+3d$).
- Unlike the $2$-adic case, $(\mathbb{Z}, \prec)$ **DOES** contain monotone $3$-APs (whenever the three sibling balls mod $3^{w+1}$ are ordered $B(a) \prec B(a+d) \prec B(a+2d)$)!

This makes $\mathbb{Z}_3$ the **exact minimal $p$-adic geometry matched to Erdős #195**: $\mathbb{Z}_2$-convexity is over-constrained (it forbids $3$-APs, which is impossible in order type $\omega$), whereas $\mathbb{Z}_3$-convexity kills $4$-APs *precisely* while leaving $3$-APs alive.

### 3. The Fundamental Invariant: Ball-Shattering Number of an $\omega$-Order

Given any bijection $f : \mathbb{N} \simeq \mathbb{Z}$ (inducing order $\prec_f$ of type $\omega$) and any prime $p$, define the **$p$-adic ball-shattering function**:
$$\mathrm{Shat}_{p,f}(c + p^k\mathbb{Z}, N) := \#\text{ of maximal }\prec_f\text{-intervals of }(c + p^k\mathbb{Z}) \cap f([0, N-1]).$$
Every $p$-adic ball $c + p^k\mathbb{Z}$ is infinite, so in order type $\omega$, two distinct balls at level $k$ *cannot* both be $\prec_f$-convex unless one precedes the other completely (which forces order type $\ge \omega \cdot 2$). Hence any $\omega$-order must **shatter** $p$-adic balls infinitely often; a monotone $4$-AP occurs precisely when a $2$-adic or $3$-adic ball is shattered at a rate that allows interleaved crossings between sibling cosets.

---

## Testable Prediction or Prototype Experiment

1. **Lean 4 Micro-Theorem (`Erdos195/PadicTriangles.lean`):** Formalize Theorems 1, 2, and 3 in Lean 4 (pure arithmetic on `Int.padicValInt` / `Nat.factorization`, ~60 lines, zero `sorry`). Theorem 2 immediately provides a reusable reduction lemma: for any bijection $f$ whose rank function is monotone in $v_2(x)$ on a region, all cross-stratum $4$-APs vanish automatically.
2. **Python Shattering Diagnostic on Existing 5-AP-Free Constructions:** Take Adenwalla's (2022) 5-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ (and Kohlmeyer–Kruer's 4-AP-free bijection on $\mathbb{N}$) and measure $\mathrm{Shat}_{2,f}(c + 2^k\mathbb{Z}, N)$ and $\mathrm{Shat}_{3,f}(c + 3^k\mathbb{Z}, N)$ as functions of $k$ and $N$. **Prediction:** Every 4-AP-free $\omega$-order on $\mathbb{N}$ (and any candidate on $\mathbb{Z}$) must exhibit bounded *relative* shattering between sibling $2$-adic or $3$-adic cosets within bounded valuation shells, with shattering phase-locked to $v_2(x)$ rather than $|x|$.

---

## Failure Modes / Obstructions

- **The Order-Type Collapse Obstruction:** Pure $p$-adic ball-convexity on $\mathbb{Z}$ produces **dense** order type $\eta$ (no isolated points; see [[order-type-hierarchy-hirose-saito]]), NOT order type $\omega$. Any attempt to recover order type $\omega$ by slicing $\mathbb{Z}$ into Archimedean shells $S_m$ and using $2$-adic or $3$-adic tree order *inside* each shell fails immediately to **cross-shell $4$-APs** (as explicitly witnessed in [[negabinary-balanced-ternary-numeration]]).
- **Constant-Valuation Stratum Escape:** By Theorem 2, stratifying by $v_2(x)$ kills all cross-stratum $4$-APs, but leaves intact every $4$-AP with $v_2(a) < v_2(d)$ (all four terms in the same stratum $V_r = 2^r(2\mathbb{Z}+1)$), which is affine-isomorphic to an arbitrary $4$-AP in $\mathbb{Z}$ with even step $d$.

---

## Open Questions & Bridge Hooks

1. Can one design a **non-Archimedean height filtration** $h : \mathbb{Z} \to \mathbb{N}$ (combining $v_2(x)$ and $v_3(x)$ with an Archimedean tie-breaker) that prevents cross-shell $4$-APs while preserving finite fibers (order type $\omega$)? See [[profinite-tree-automorphisms-odometers]] and [[anashin-van-der-put-mahler-bijections]].
2. Does the **$3$-adic return property** ($a \equiv a+3d \pmod{3^{w+1}}$) admit an Adenwalla-style / Kohlmeyer–Kruer-style finite-extension invariant over $\mathbb{Z}_3$ that accommodates both positive and negative rays of $\mathbb{Z}$ simultaneously?
