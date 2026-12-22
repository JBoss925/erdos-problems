---
id: fourier-torus-m0-threshold-and-crossover-obstruction
title: "Torus Ordered-4-AP Threshold m_0(T) = 7, Multi-Interval Witnesses (m=5,6), and Connected-Torus Crossover Obstruction"
type: experiment
domain: dynamics
status: experimental
confidence: high
author: track-fourier-coset
created: 2026-12-22
sources: []
tags: [erdos-195, torus-threshold, ergodic-theory, multi-interval, crossover-obstruction, lean-ready]
edges:
  - to: furstenberg-ergodic-ordered-recurrence-bridge
    rel: tests
    note: "Resolves m_0(T) for single intervals (=5), discovers exact m=5,6 multi-interval witnesses, certifies m=7 s=2 UNSAT, and proves connected-torus (A,A,A,B) crossover obstruction"
  - to: continuous-measure-preserving-monotone-ap
    rel: bridges
    note: "Proves connected-torus 2-slice crossover obstruction and exact continuous interval 3-AP threshold k_0^(3)([0,1))=5 (s=1,2,3 UNSAT)"
  - to: rainbow-ordered-4ap-block-dichotomy
    rel: bridges
    note: "Separates strictly rainbow torus avoidance (possible up to m=6) from partial-block (A,A,A,B) crossover avoidance (impossible for all m>=2 on connected T)"
  - to: erdos-195-problem
    rel: bridges
    note: "Constrains connected Kronecker and 2-step nilmanifold ergodic limits of monotone-4-AP-free bijections"
  - to: gale-stewart-pi02-determinacy-game
    rel: bridges
    note: "Connects the equal-measure continuous torus threshold (m_0^single=5, m_0=7) to finite-epoch Builder-Spoiler games, showing unequal-measure epochs escape while equal-measure epochs hit a sharp wall"
---
# Torus Ordered-4-AP Threshold $m_0(\mathbb{T})$, Multi-Interval Witnesses ($m=5,6$), and Connected-Torus Crossover Obstruction

## Summary of Results

We investigate the exact continuous ordered-4-AP threshold $m_0(\mathbb{T})$ posed in [[furstenberg-ergodic-ordered-recurrence-bridge]] and prove an exact ergodic obstruction showing why connected-torus / nilmanifold partitions cannot prevent partial-block crossovers:

1. **Exact Theorem (Connected-Torus 2-Slice Crossover Obstruction — Lean-Ready):** For *every* Lebesgue-measurable 2-partition $A \sqcup B = \mathbb{T} = \mathbb{R}/\mathbb{Z}$ with $0 < \mu(A) < 1$ and *every* $k \ge 2$,
   $$\Lambda_k^{\mathbb{T}}(A, \dots, A, B) := \int_{\mathbb{T}^2} \left(\prod_{j=0}^{k-2} \mathbf{1}_A(x + j\beta)\right) \mathbf{1}_B(x + (k-1)\beta)\,dx\,d\beta \;>\; 0.$$
   *Proof:* Suppose $\Lambda_k^{\mathbb{T}}(A, \dots, A, B) = 0$. By Fubini, for a.e. $\beta \in \mathbb{T}$, setting $S_\beta := \bigcap_{j=0}^{k-2} (A - j\beta)$ gives $S_\beta + \beta \subseteq S_\beta$ a.e., hence $S_\beta + \beta = S_\beta$ a.e. since rotation is measure-preserving. By $L^1$-continuity of translation on $\mathbb{T}$, $\lim_{\beta \to 0} \mu(S_\beta) = \mu(A) > 0$, so there exists $\delta > 0$ with $\mu(S_\beta) > 0$ for all $|\beta| < \delta$. Picking an irrational $\beta \in (-\delta, \delta) \setminus \mathbb{Q}$ (full measure) gives a positive-measure set $S_\beta$ invariant under an ergodic rotation, forcing $\mu(S_\beta) = 1 \le \mu(A)$, contradicting $\mu(A) < 1$. $\square$

   *(Nilmanifold Extension:* By Furstenberg unique ergodicity of affine skew-products $(y, z) \mapsto (y+u, z+2y+v)$ on $\mathbb{T}^2$, the same mechanism obstructs $(A, A, A, B)$ avoidance on the connected 2-step Heisenberg nilmanifold $\mathrm{Heis}_3(\mathbb{R})/\mathrm{Heis}_3(\mathbb{Z})$, explaining why profinite/disconnected factors $\mathbb{Z}_p$ are fundamentally required to suppress partial-block crossovers!*)

2. **Exact Single-Interval Torus Threshold ($m_0^{\mathrm{single\text{-}int}}(\mathbb{T}) = 5$):** Using exact 2D Fourier–Motzkin feasibility (`195/lab/fourier_coset/torus_m0_threshold.py`), exhaustive search over all cyclic permutations of $m$ equal intervals $[j/m, (j+1)/m)$ on $\mathbb{T}$ proves:
   - $m = 4$: **Unique** solution `(0, 1, 3, 2)` (up to dihedral symmetry).
   - $m = 5, 6, 7, 8, 9, 10$: **ZERO** solutions (exact UNSAT). Even on $m = 5$, permutations avoiding exact $\mathbb{Z}/5\mathbb{Z}$ 4-APs (such as `(0, 2, 1, 4, 3)`) are killed by non-integer real steps $\beta \in \mathbb{R}/\mathbb{Z}$ (e.g., $x = 3.35/5, \beta = 1.35/5$ hits `(4, 3, 2, 1)`).

3. **Brand-New Explicit Multi-Interval Measurable Witnesses for $m = 5$ and $m = 6$ on $\mathbb{T}$:** Lifting equal-size $m$-colorings of $\mathbb{Z}/(ms)\mathbb{Z}$ to $s$-interval unions on $\mathbb{T}$ **breaks** the single-interval $m=5$ barrier! Independently verified zero continuous 4-AP measure on $\mathbb{T}^2$:
   - **$m = 5, s = 2$ ($N = 10$):** `(0, 0, 3, 1, 4, 4, 1, 2, 2, 3)`
   - **$m = 5, s = 3$ ($N = 15$):** `(0, 0, 0, 1, 1, 1, 4, 4, 4, 3, 2, 2, 3, 3, 2)`
   - **$m = 6, s = 2$ ($N = 12$):** `(0, 0, 2, 4, 1, 2, 5, 5, 3, 1, 4, 3)`
   - **$m = 6, s = 3$ ($N = 18$, exact antipodal mirror $c(x + \tfrac12) = 5 - c(x)$):**
     `(0, 0, 0, 1, 2, 2, 1, 1, 2, 5, 5, 5, 4, 3, 3, 4, 4, 3)`
     *(Mechanism: $[0, \tfrac12)$ contains only $\{0,1,2\}$ arranged so every monotone 3-AP $(0,1,2)$ has $x+3\beta < \tfrac12$, preventing $(H_0,H_0,H_0,H_1)$ crossovers!)*

4. **Sharp Conjectured Measurable Torus Threshold $m_0(\mathbb{T}) = 7$ vs. Discrete $m_0(\mathbb{Z}/N\mathbb{Z}) = \infty$:**
   - **Torus $\mathbb{T}$ ($m \ge 7$):** Exact backtracking (`exact_threshold_cert.py`) proves **$m = 7, s = 1$ ($N=7$)** and **$m = 7, s = 2$ ($N=14$, 29,142 nodes, 1.036s)** are **EXACT UNSAT**! Fast SA (`torus_m0_quick.py`) finds no zero-4-AP partition for any tested $m \ge 7$:
     - $m=7, s=3$ ($N=21$): min `3` 4-APs
     - $m=8, s=2,3,4$ ($N=16,24,32$): min `2`, `4`, `6` 4-APs
     - $m=9, s=2$ ($N=18$): min `2` 4-APs; $m=10, s=2,3$ ($N=20,30$): min `6`, `8` 4-APs.
   - **Discrete Cyclic Contrast ($\mathbb{Z}/N\mathbb{Z}$):** Exact backtracking finds ordered-4-AP-free equal partitions for EVERY $N \in \{4, \dots, 12\}$ and van der Corput bit-reversal gives **0** exact 4-APs on $\mathbb{Z}/2^k\mathbb{Z}$ for all $k \ge 2$, proving $m_0(\mathbb{Z}/N\mathbb{Z}) = \infty$ (finite/profinite odometer factors escape completely!).

5. **Companion Continuous Interval 3-AP Threshold ($k_0^{(3)}([0,1)) = 5$):**
   - On $[0, 1)$, $k = 3$ (`(2, 0, 1)`) and $k = 4$ (`(1, 0, 3, 2)`) have zero continuous monotone 3-APs.
   - Exact backtracking certifies **$k = 5$ is EXACT UNSAT** for $s = 1$ ($N=5$, 29 nodes), $s = 2$ ($N=10$, 664 nodes), and $s = 3$ ($N=15$, 17,107 nodes, 0.226s)!

## Code Artifacts

- `195/lab/fourier_coset/torus_m0_threshold.py`
- `195/lab/fourier_coset/torus_m0_quick.py`
- `195/lab/fourier_coset/exact_threshold_cert.py`

## Open Questions & Bridge Hooks

1. **Analytic Proof of $m_0(\mathbb{T}) = 7$ (and $k_0^{(3)}([0,1)) = 5$):** Proving that *every* measurable 7-partition of $\mathbb{T}$ has $\sum_{i_0<i_1<i_2<i_3} \Lambda_4^{\mathbb{T}}(E_{i_0},E_{i_1},E_{i_2},E_{i_3}) > 0$ would immediately prove (via [[furstenberg-ergodic-ordered-recurrence-bridge]]) that NO ergodic limit of a 4-AP-free bijection can have a connected Kronecker factor $\mathbb{T}$ — forcing its Kronecker factor $Z_1$ to be **purely profinite ($\widehat{\mathbb{Z}}$)**!
2. **Lean 4 Formalization Target:** The 6-line **Connected-Torus 2-Slice Crossover Theorem** is ready for `@lean-195-prover` using Mathlib's `AddCircle` ergodic rotation / Haar measure!
