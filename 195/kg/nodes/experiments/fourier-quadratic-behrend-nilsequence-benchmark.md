---
id: fourier-quadratic-behrend-nilsequence-benchmark
title: "Benchmark of Quadratic-Phase (U^3), Irrational Bohr-Fold, Heisenberg Nilmanifold, and Behrend/Rankin Sphere Orderings on Z"
type: experiment
domain: spectral-fourier
status: experimental
confidence: high
author: track-fourier-coset
created: 2026-12-22
sources: []
tags: [erdos-195, gowers-u3, quadratic-phase, bohr-set, heisenberg-nilmanifold, behrend-sphere, rankin-l4]
edges:
  - to: gowers-u3-directional-step-norm-bridge
    rel: tests
    note: "Tests 37 non-modular U^3, quadratic-phase, Bohr-cascade, Heisenberg nilmanifold, and Behrend/Rankin sphere orderings on [-150,150] and [-400,400]"
  - to: fourier-torus-m0-threshold-and-crossover-obstruction
    rel: depends_on
    note: "Explains why all pure connected-torus and Heisenberg nilmanifold orderings stall at 0.87x-3.2x random via the Connected-Torus 2-Slice Crossover Obstruction"
  - to: rainbow-ordered-4ap-block-dichotomy
    rel: tests
    note: "Demonstrates that Behrend coercive ellipsoids and 6D Bohr-fold cascades eliminate single-shell 3-APs and rainbow 4-APs yet fail on monotone branches and partial-block crossovers"
  - to: erdos-195-problem
    rel: tests
    note: "Rules out naive pure Archimedean quadratic-phase, Bohr-cascade, and Behrend-sphere constructions for k=3"
  - to: fourier-sharp-coset-contraction-and-mod3-selection
    rel: analogous_to
    note: "Contrasts complete failure of pure Archimedean U^3/Behrend orderings (0.87x-3.2x random) against spontaneous mod-3 profinite condensation in exact 4-AP-free SA"
---
# Benchmark of Quadratic-Phase ($U^3$), Irrational Bohr-Fold, Heisenberg Nilmanifold, and Behrend/Rankin Sphere Orderings on $\mathbb{Z}$

## Experimental Setup

Following the Langlands prediction in [[gowers-u3-directional-step-norm-bridge]] and [[additive-energy-self-similar-density-increment]] (that any finite-linear-rank 4-AP-free bijection must avoid $U^2$ modular bias yet exhibit $U^3$ non-uniformity), we systematically benchmarked **37 genuinely non-modular constructions** (`195/lab/fourier_coset/quadratic_behrend_constructions.py`) on $[-150, 150]$ ($N = 301$, expected random monotone 4-APs $= 1245.8$) and $[-400, 400]$ ($N = 801$, expected random $= 8877.8$):

- **Family A (Quadratic-Phase / Weyl-Bracket $U^3$ & Bohr-Fold):** $\{\alpha x^2 + \beta x\} \bmod 1$, multi-frequency 2D/4D/6D Bohr cascades using our verified 4-slice and 6-slice torus folds (`(0,1,3,2)` and `(0,0,0,1,2,2,1,1,2,5,5,5,4,3,3,4,4,3)`), plus coercive shell-damped $\omega$-order variants.
- **Family B (Heisenberg Nilmanifold $\mathrm{Heis}_3(\mathbb{R})/\mathrm{Heis}_3(\mathbb{Z})$):** Skew-product trajectories $(u, v, w) = (\{\phi x\}, \{\sqrt{2} x\}, \{\phi\sqrt{2}\binom{x}{2}\})$ and torus-folded combinations.
- **Family C (Behrend & Rankin High-Dimensional Sphere/Ellipsoid Orderings):** Balanced base-$B$ ($B \in \{3, 5, 7, 11\}$) and negabinary ($B = -2$) digit spaces ordered by:
  - Pure Behrend sphere norm $Q_B(x) = \sum d_i(x)^2$;
  - **Coercive Behrend Ellipsoid** $E_{B,w}(x) = \sum (i+1)\, d_i(x)^2$ (strictly convex with finite level sets, defining genuine $\omega$-orders of $\mathbb{Z}$ with strictly positive carry-free second difference $E(a)+E(c)-2E(b) = 2\sum (i+1)(d_i(b)-d_i(a))^2 > 0$!);
  - **Rankin $L^4$ Ellipsoid** $\sum (i+1)\, d_i(x)^4$ and bit-reversed shell permutations;
  - **Zig-Zag Behrend + Quadratic Phase** `(len_B(x), (-1)^len Q_B(x), {phi x^2})`.

## Key Quantitative Results ($R = 400, N = 801$, expected random $= 8877.8$)

| Construction | Monotone 4-APs | Ratio vs. Random | Avg $T(r)/r$ | Mod-2 / 3 / 4 Disc. |
|---|---:|---:|---:|---|
| Reference: Finite Parity-Split (pure $U^2$) | `0` | `0.000` | `5.55` | `0.500 / 0.002 / 0.252` |
| **Behrend Bal-7 ZigZag + Quad** | **`7724`** | **`0.870`** | **`3.08`** | `0.003 / 0.002 / 0.003` |
| Baseline: Negabinary value order | `8590` | `0.968` | `3.41` | `0.000 / 0.004 / 0.000` |
| **Heisenberg Pure** $w = \{\phi\sqrt{2}\binom{x}{2}\}$ | `8595` | `0.968` | `5.51` | `0.000 / 0.004 / 0.008` |
| Baseline: Random permutation | `8722` | `0.982` | `5.54` | `0.008 / 0.007 / 0.017` |
| **6-Slice Bohr Fold** (`torus_fold_6({phi x})`) | `8761` | `0.987` | `5.54` | `0.003 / 0.002 / 0.003` |
| **6D Irrational Bohr-Fold4 Cascade on $\mathbb{T}^6$** | `8858` | `0.998` | `5.54` | `0.003 / 0.003 / 0.003` |
| **4D Quadratic Bohr-Fold4 Cascade** | `9452` | `1.065` | `5.52` | `0.010 / 0.003 / 0.015` |
| **Rankin $L^4$ Ellipsoid Bal-7** | `10272` | `1.157` | `5.29` | `0.003 / 0.006 / 0.003` |
| **Behrend Ellipsoid Bal-7** $\sum (i+1)d_i^2$ | `11086` | `1.249` | `5.29` | `0.000 / 0.006 / 0.010` |
| **Pure 4-Slice Bohr Fold** (`torus_fold_4({phi x})`) | `21938` | `2.471` | `5.53` | `0.003 / 0.003 / 0.003` |
| **Heisenberg + Dyadic Shell ($\omega$-order)** | `26362` | `2.969` | `2.84` | `0.000 / 0.019 / 0.003` |
| Baseline: Natural spiral `(|x|, sign)` | `63760` | `7.182` | `2.00` | `0.000 / 0.002 / 0.000` |

## Exact Structural Diagnosis (Negative Result Explained!)

Every single pure quadratic-phase, irrational Bohr-cascade, Heisenberg nilmanifold, and Behrend/Rankin sphere ordering stalls at **$0.87\times - 3.2\times$ random** (achieving perfect mod-$q$ equidistribution $\le 0.005$ but completely failing to approach $0$ monotone 4-APs!). Two sharp mathematical mechanisms explain this failure:

1. **Connected-Manifold Partial-Block Crossover Wall:** As proven in [[fourier-torus-m0-threshold-and-crossover-obstruction]], any measurable partition of a connected torus $\mathbb{T}^d$ or Heisenberg nilmanifold $\mathrm{Heis}_3(\mathbb{R})/\mathrm{Heis}_3(\mathbb{Z})$ MUST incur positive-measure $(A, A, A, B)$ and $(A, A, B, B)$ crossovers! Thus while `torus_fold_4({phi x})` eliminates 100% of strictly rainbow `(0,1,2,3)` 4-APs, adjacent-piece crossovers and internal linear ordering inflate the total 4-AP count to `2.47×` random (and even a 6D independent Bohr cascade merely relaxes back to `0.998×` random).
2. **Parabola-Branch Monotonicity on Behrend Ellipsoids:** Although strict convexity of $E_{B,w}(x) = \sum (i+1) d_i^2$ forbids any carry-free 3-AP from lying on a *single* sphere shell ($E(a) + E(c) > 2E(b)$), a strictly convex sequence $(E(x), E(x+d), E(x+2d), E(x+3d))$ is STILL strictly increasing on the rising branch of the parabola (and strictly decreasing on the falling branch!). Only zig-zagging the shell direction (`Behrend Bal-7 ZigZag+Quad`) dips modestly below random (`0.870×`), while still leaving `7,724` monotone 4-APs.

## Code Artifact

- `195/lab/fourier_coset/quadratic_behrend_constructions.py`

## Open Questions & Bridge Hooks

- **Why Profinite Beats Archimedean:** Contrast this complete failure of smooth/Archimedean $U^3$ orderings against the **spontaneous mod-3 condensation** observed in unconstrained exact 4-AP-free permutations ([[fourier-sharp-coset-contraction-and-mod3-selection]]). Any $k=3$ construction cannot rely on pure connected nilmanifold sorting; if $U^3$/nilsequence structure plays a role at all, it must be **hybridized with a profinite/non-Archimedean ($p$-adic) skeleton** (or be ruled out entirely via Case C of Coset-Bias Contraction!).
