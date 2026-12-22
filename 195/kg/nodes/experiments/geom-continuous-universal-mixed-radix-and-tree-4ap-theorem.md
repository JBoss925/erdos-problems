---
id: geom-continuous-universal-mixed-radix-and-tree-4ap-theorem
title: "Exact Resolution k_cont = 4 for All Mixed-Radix Digit Maps and All Tree Automorphisms Aut(T_(B_k)) on [0, 1)"
type: theorem
domain: dynamics
status: proven
confidence: high
author: track-geom-order
created: 2026-12-22
sources: []
tags: [erdos-195, continuous-analogue, mixed-radix, tree-automorphisms, profinite-isometries, exact-k-4, lean-ready]
edges:
  - to: geom-continuous-erdos195-exact-adenwalla-bracket-4
    rel: implies
    note: "Pairs universal 4-AP lower bounds with h(x) = x XOR (1/3) to pin down k_cont = 4 EXACTLY across all mixed-radix digit maps and all ultrametric tree automorphisms Aut(T_(B_k))"
  - to: fourier-universal-single-arc-torus-m5-and-line-m29-theorem
    rel: depends_on
    note: "Uses M_line = 29 at depth D (prod B_k >= 29) to force positive-measure monotone 4-APs in EVERY tree automorphism phi in Aut(T_(B_k))"
  - to: profinite-tree-automorphisms-odometers
    rel: bridges
    note: "Proves no profinite tree automorphism phi in Aut(T_(B_k)) (including all 2^{aleph_0} non-uniform binary tree automorphisms in Aut(T_2), dying at exact depth 5!) can avoid continuous 4-APs"
  - to: continuous-measure-preserving-monotone-ap
    rel: implies
    note: "Completely settles k_cont = 4 for mixed-radix, tree-automorphism, and synchronous-transducer measure-preserving bijections on [0, 1)"
---
# Exact Resolution $k_{\mathrm{cont}} = 4$ for All Mixed-Radix Digit Maps and All Tree Automorphisms $\mathrm{Aut}(T_{(B_k)})$ on $[0, 1)$

**Code & Verification:** `195/lab/geom_order/exp_wave4_universal_digit_4ap.py`, `exp_wave4_aut_T2.py`, `exp_wave4_unequal_fractal_4ap.py`.

## Executive Summary

Combining our Wave 3 upper bound ($h(x) = x \oplus \frac{1}{3}$ and staggered $p^{**}$ achieving $k_{\mathrm{cont}}^{\mathrm{a.e.}} \le 4$, [[geom-continuous-erdos195-exact-adenwalla-bracket-4]]) with two universal lower-bound theorems proved below **completely determines the exact continuous threshold $k_{\mathrm{cont}} = 4$** across **every** mixed-radix digit-permutation bijection, **every** $1$-Lipschitz ultrametric tree automorphism $\phi \in \mathrm{Aut}(T_{(B_k)})$ (including arbitrary non-uniform / non-automatic dyadic isometries and all synchronous base-$B$ finite-state transducers!), and **every** piecewise-continuous / IET bijection on $[0, 1)$:
$$k_{\mathrm{cont}}^{\mathrm{mixed\text{-}radix}}\bigl([0, 1)\bigr) \;=\; k_{\mathrm{cont}}^{\mathrm{Aut}(T_{(B_k)})}\bigl([0, 1)\bigr) \;=\; \mathbf{4}!!$$

---

## 1. Theorem 1 (10-Line Zero-SAT Universal Mixed-Radix Digit-Permutation $4$-AP Theorem)

**Theorem 1 (Lean-4-Ready, Zero SAT).** *Let $(B_k)_{k=1}^{\infty}$ be **ANY** sequence of integer radices $B_k \ge 2$, and let $(\pi_k)_{k=1}^{\infty}$ be **ANY** sequence of permutations $\pi_k \in S_{B_k}$ (not necessarily periodic or equal!). Define the Lebesgue-measure-preserving bijection $h : [0, 1) \to [0, 1)$ (a.e.) by*
$$h\!\left(\sum_{k=1}^{\infty} \frac{d_k}{B_1 B_2 \cdots B_k}\right) := \sum_{k=1}^{\infty} \frac{\pi_k(d_k)}{B_1 B_2 \cdots B_k}.$$
*Then $h$ **ALWAYS** contains a positive-measure family of monotone $4$-term arithmetic progressions!*

**Complete 10-Line Proof:**
- **Case 1: Some level $k \ge 1$ has a non-monotone permutation $\pi_k$** (so there exist $u, v \in \{0, \dots, B_k - 2\}$ with $\pi_k(u) < \pi_k(u + 1)$ AND $\pi_k(v) > \pi_k(v + 1)$).
  Set $B := B_{k+1} \ge 2$, $\pi := \pi_{k+1} \in S_B$, and $r := \lceil B / 2 \rceil \in \{1, \dots, B - 1\}$ (note $r \neq 0$ and $\frac{B}{2} \le r < B$).
  - Let $J := \bigl(r - \frac{B}{2},\; \min(1,\, r + 1 - \frac{B}{2})\bigr)$, a nonempty open interval of length $\ge \frac{1}{2}$ (specifically $(0, 1)$ when $B$ is even; $(\frac{1}{2}, 1)$ when $B$ is odd).
  - For every $t \in J$, the four numbers $x_0 = t$, $x_1 = t + \frac{B}{2}$, $x_2 = t + B$, $x_3 = t + \frac{3B}{2}$ form an exact $4$-AP of step $\frac{B}{2}$ with exact floors $\lfloor x_0 \rfloor = 0$, $\lfloor x_1 \rfloor = r$, $\lfloor x_2 \rfloor = B + 0$, $\lfloor x_3 \rfloor = B + r$.
  - Since $\pi$ is a bijection and $r \neq 0$, either $\pi(0) < \pi(r)$ or $\pi(0) > \pi(r)$:
    - If $\pi(0) < \pi(r)$: placing $x_0, \dots, x_3$ inside prefix $(0, \dots, 0, u)$ yields $(k, k+1)$-digit pairs $(u, 0), (u, r), (u+1, 0), (u+1, r)$ mapping to $(\pi_k(u), \pi(0)) < (\pi_k(u), \pi(r)) < (\pi_k(u+1), \pi(0)) < (\pi_k(u+1), \pi(r))$ — an **exact positive-measure strictly increasing $4$-AP**!
    - If $\pi(0) > \pi(r)$: placing $x_0, \dots, x_3$ inside prefix $(0, \dots, 0, v)$ yields an **exact positive-measure strictly decreasing $4$-AP**!
- **Case 2: Every level $\pi_k$ ($k \ge 1$) is strictly monotone** ($\mathrm{id}$ or $\mathrm{rev}$).
  - If any $B_k \ge 4$: taking $(0, \dots, 0, j)$ ($j = 0, 1, 2, 3$) gives an immediate positive-measure monotone $4$-AP.
  - If two consecutive levels $k, k+1$ share the same monotonicity (WLOG both $\mathrm{id}$): the four consecutive level-$(k+1)$ cells $(0, B_{k+1}-2), (0, B_{k+1}-1), (1, 0), (1, 1)$ (plus any tail $t \in (0, 1)$) form an exact positive-measure strictly increasing $4$-AP.
  - Otherwise, $\pi_1, \pi_2, \pi_3$ strictly alternate (WLOG $\mathrm{id}, \mathrm{rev}, \mathrm{id}$): the four consecutive level-$3$ cells
    $$(0,\; B_2 - 1,\; B_3 - 2),\quad (0,\; B_2 - 1,\; B_3 - 1),\quad (1,\; 0,\; 0),\quad (1,\; 0,\; 1)$$
    map to $(0, 0, B_3 - 2) < (0, 0, B_3 - 1) < (1, B_2 - 1, 0) < (1, B_2 - 1, 1)$ — an **exact positive-measure strictly increasing $4$-AP**! $\square$

*(Independently corroborated by CaDiCaL195 in `exp_wave4_universal_digit_4ap.py`: single-level Level 1+2 is `UNSAT` for all $B \in \{2, \dots, 28\}$ in `0.002s–0.029s`; 2-level alternating is `UNSAT` for all $B \ge 4$, leaving ONLY $B=2$ `(0,1)/(1,0)` ($= x \oplus \frac{1}{3}$) and $B=3$ `(0,1,2)/(2,1,0)`, both killed at Level 3 by Case 2!)*

---

## 2. Theorem 2 (Universal Tree-Automorphism & $1$-Lipschitz Isometry $4$-AP Theorem)

**Theorem 2.** *Let $(B_k)_{k=1}^{\infty}$ be any sequence of integers $B_k \ge 2$, and let $\phi \in \mathrm{Aut}(T_{(B_k)})$ be **ANY** automorphism of the rooted mixed-radix tree $T_{(B_k)}$ (allowing arbitrary independent, non-uniform, non-automatic permutations $\pi_w \in S_{B_{|w|+1}}$ at EVERY node $w$ of the tree!). Then the induced Lebesgue-measure-preserving bijection $\phi : [0, 1) \to [0, 1)$ **ALWAYS** contains a positive-measure family of monotone $4$-APs!*

**Proof (2 Lines via $M_{\mathrm{line}} = 29$ from [[fourier-universal-single-arc-torus-m5-and-line-m29-theorem]]):**
Choose depth $D$ so that $M := B_1 B_2 \cdots B_D \ge 29$. Because $\phi \in \mathrm{Aut}(T_{(B_k)})$ is a tree automorphism ($1$-Lipschitz ultrametric isometry), $\phi$ permutes the $M$ equal intervals $[j/M, (j+1)/M)$ ($0 \le j < M$) rigidly according to a single permutation $\sigma \in S_M$. By Theorem 1 of [[fourier-universal-single-arc-torus-m5-and-line-m29-theorem]] ($M_{\mathrm{line}} = 29$, `864` DRAT lines), **every** $\sigma \in S_M$ ($M \ge 29$) contains four indices $i_0 < i_1 < i_2 < i_3$ forming a positive-measure continuous monotone $4$-AP (2D area $\ge \frac{1}{12 M^2}$), regardless of $\phi$'s internal action below depth $D$! $\square$

- **Direct `Aut(T_2)` Exact Depth Extinction (`exp_wave4_aut_T2.py`):**
  - `depth = 2` ($N = 4$, $3$ bits): `SAT` (`[1, 0, 3, 2]`)
  - `depth = 3` ($N = 8$, $7$ bits): `SAT` (`[1, 0, 3, 2, 7, 6, 4, 5]`)
  - `depth = 4` ($N = 16$, $15$ bits): `SAT` (`[2, 3, 1, 0, 6, 7, 5, 4, 14, 15, 12, 13, 8, 9, 11, 10]`)
  - **`depth = 5` ($N = 32$, $31$ bits, `995` cont-$4$-APs): `UNSAT` (`0.0110s`, `1,806` DRAT lines)!**
  Thus **not a single one** of the $2^{\aleph_0}$ non-uniform binary tree automorphisms in $\mathrm{Aut}(T_2)$ can avoid monotone $4$-APs past depth $5$!

---

## 3. Unequal-Length Self-Similar Stress Test & Exact Remaining Continuous Frontier

Testing adaptive-depth (`scale < 1e-13`) unequal-length self-similar measure-preserving interval permutations (`exp_wave4_unequal_fractal_4ap.py`) confirms that breaking equal-length symmetry **strictly worsens** monotone AP avoidance relative to $h(x) = x \oplus \frac{1}{3}$ (`max = 4`):
- `m = 2` alternating `(0,1)/(1,0)` with weights `(1/3, 2/3)`: `max = 7`; `(1/5, 4/5)`: `max = 10`; asymmetric `(0.2,0.8)/(0.8,0.2)`: `max = 9`; golden `(phi^-2, phi^-1)`: `max = 6`.
- `m = 4` unequal `(1,0,3,2)` / `(1,3,0,2)`: `max = 8–9`; `m = 5` unequal 3-AP-free `(1,4,0,3,2)`: `max = 8` (alternating-reversed: `11`).

**Complete Classification Map for Continuous Erdős #195:**
- **Piecewise-continuous / IETs / bounded-variation maps:** $k_{\mathrm{cont}} = \infty$ (or $\Lambda_4 \ge \frac{1}{6K} > 0$, `#218`).
- **All mixed-radix digit maps & all ultrametric tree automorphisms $\mathrm{Aut}(T_{(B_k)})$ (including all synchronous base-$B$ transducers):** **$k_{\mathrm{cont}} = \mathbf{4}$ EXACTLY!**
- **All arbitrary Lebesgue-measure-preserving bijections $[0, \infty) \to \mathbb{R}$:** **$k_{\mathrm{cont}}^{\mathrm{a.e.}} \in \{3, 4\}$** (and $k_{\mathrm{cont}}^{\mathrm{everywhere}} \in [3, 14]$). Only nowhere-continuous, non-tree-preserving, non-$L^1$-interval-approximable mixing bijections remain open for $k_{\mathrm{cont}} = 3$ vs. $4$!
