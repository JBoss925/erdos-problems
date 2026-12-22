---
id: padic-3adic-selective-kill-schreier-and-tail-obstruction
title: "3-adic Selective Kill, 3-adic Tail-Completion Obstruction, and Grigorchuk / Gupta-Sidki / Thompson-V3 Benchmark"
type: experiment
domain: p-adic
status: proven
confidence: high
author: track-padic-automata
created: 2026-12-22
sources: []
tags: [erdos-195, 3-adic, selective-kill, tail-obstruction, grigorchuk, gupta-sidki, thompson-v3, balanced-ternary, schreier-graphs]
edges:
  - to: padic-valuation-triangle-4ap
    rel: tests
    note: "Empirically verifies pure 3-adic selective kill (120022 3-APs, 0 4-APs) and proves 5-line 3-adic Tail-Completion Obstruction"
  - to: schreier-graph-automata-group-traversals
    rel: tests
    note: "Benchmarks Grigorchuk, Hanoi H^(3), Gupta-Sidki, and asynchronous Higman-Thompson V_3 rays (57x 4-AP reduction)"
  - to: rosales-2026-safe-completion-obstructions
    rel: analogous_to
    note: "Proves 3-adic analog of Extremum Trap: placing ANY element of max mod-3 class c_2 triggers infinitely many 4-APs in C_{<_3}(P)"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: analogous_to
    note: "Balanced-ternary + 3-adic LSB shells yield 0% balanced --++ 4-APs, the exact sign-shape complement of Theorem A'"
  - to: order-type-hierarchy-hirose-saito
    rel: bridges
    note: "Tests doubly-infinite omega*+omega balanced-ternary 3-adic shells, revealing 45.5% balanced --++ crossings across the sign cut"
  - to: automatic-transducer-bijections-z
    rel: bridges
    note: "Shows asynchronous Thompson V_3 weighted prefix rewriting escapes synchronous shell walls by 57x yet remains bounded-ratio"
  - to: fourier-base3-cantor-trap-and-barrier-nogo
    rel: analogous_to
    note: "Independent convergence on the exact 5-line 3-adic Tail-Completion / Base-3 Cantor Trap theorem forbidding any element of the max mod-3 class c_2 in a <_3-safe prefix"
---
# $3$-adic Selective Kill, $3$-adic Tail-Completion Obstruction, and Grigorchuk / Gupta–Sidki / Thompson-$V_3$ Benchmark

**Code:** `195/lab/padic_automata/attack_c_3adic_schreier.py`, `verify_certificates.py`

## 1. Exact New Theorem — The $3$-adic Tail-Completion Obstruction (Lean-Ready!)

While [[padic-valuation-triangle-4ap]] Theorem 3 proves that any pure $3$-adic ball-convex order $\lhd_3$ on $\mathbb{Z}$ kills $4$-APs selectively while preserving $3$-APs (avoiding `RigidTail` / Rosales's Extremum Trap for $3$-AP-free tails), attempting to build a Ho-style safe completion $\mathcal{C}_{\lhd_3}(P) = P \mathbin{\Vert} (\mathbb{Z} \setminus P, \lhd_3)$ fails immediately on the **very first element** from the largest mod-$3$ coset:

**Theorem ($3$-adic Tail-Completion Obstruction).** *Let $\lhd_3$ be any strict linear order on $\mathbb{Z}$ in which the three residue classes modulo $3$ are ordered $c_0 \lhd_3 c_1 \lhd_3 c_2$ (every $3$-adic ball-convex tree order satisfies this for one of the 6 permutations of $\{0, 1, 2\}$). Let $P \subset \mathbb{Z}$ be any finite prefix containing at least one integer $a \equiv c_2 \pmod 3$. Then $\mathcal{C}_{\lhd_3}(P)$ contains **infinitely many** monotone $4$-term arithmetic progressions.*

*Proof (5 lines!).* Choose $d_0 \equiv c_0 - c_2 \pmod 3$ ($d_0 \in \{1, 2\}$). Since $c_0 + c_1 + c_2 \equiv 0 \pmod 3$, for every integer $k$ the progression $(a, a+d, a+2d, a+3d)$ with $d = d_0 + 3k$ satisfies:
- $a + d \equiv c_2 + (c_0 - c_2) \equiv c_0 \pmod 3$,
- $a + 2d \equiv 2c_0 - c_2 \equiv -c_0 - c_2 \equiv c_1 \pmod 3$,
- $a + 3d \equiv a \equiv c_2 \pmod 3$.

Since $P$ is finite, for all sufficiently large $k$ we have $a+d, a+2d, a+3d \notin P$, whence $a \prec_{\mathcal{C}} (a+d) \lhd_3 (a+2d) \lhd_3 (a+3d)$ is a monotone $4$-AP in $\mathcal{C}_{\lhd_3}(P)$. $\square$

*(Verified across all 6 mod-3 permutations! Complements Rosales's Theorem 1 for $\lhd_2$: whereas $\lhd_2$ traps prefixes once the unique minimum $a_* \in \mathbb{Z}$ is placed, $\lhd_3$ forbids placing **even a single element** of the entire residue class $c_2 \pmod 3$ into any safe prefix — showing why any $3$-adic $k=3$ construction must use **dynamic/superlinear coset switching** rather than a static $\lhd_3$ tail!)*

---

## 2. Empirical Benchmark: $p$-adic Trees, Schreier Rays, Height Filtrations, Thompson $V_3$, and $\omega^* + \omega$

All $\omega$-listings tested on first $N = 1500$ terms (pure dense & $\omega^* + \omega$ tested on $[-600, 600]$, $N = 1201$):

| Construction Family | Order Type | 3-APs | **4-APs** | 5-APs | $\mathrm{Shat}_3(3)$ | Earliest 4-AP & Key Structural Finding |
|---|---|---:|---:|---:|---:|---|
| Pure $3$-adic LSB tree order (Thm 3) | $\eta$ | 120,022 | **0** | **0** | 1.0 | **Exact verification of selective kill** ($3$-APs alive, 0 $4$-APs!) |
| Pure $2$-adic LSB tree order (Thm 1) | $\eta$ | **0** | **0** | **0** | 230.0 | Over-kills all $3$-APs |
| Grigorchuk $1$-ended Schreier ray (negabinary) | $\omega$ | 287,973 | 106,612 | 36,610 | 500.0 | `(0,1,2,3)` at `(0,1,4,5)` — hits synchronous $2^k$-shell wall |
| Hanoi $H^{(3)}$ Gray-code ray (balanced ternary) | $\omega$ | 298,754 | 98,119 | 35,314 | 333.7 | `(0,1,2,3)` at `(0,1,3,5)` — hits synchronous $3^k$-shell wall |
| Gupta–Sidki $3$-group Schreier ray (BT) | $\omega$ | 181,291 | 35,711 | 6,196 | 286.3 | `(0,1,2,3)` at `(0,1,6,7)` — **3× fewer 4-APs, 6× fewer 5-APs** than Grigorchuk |
| BT length shells + $3$-adic LSB (`a=1, v3=0`) | $\omega$ | 181,876 | 40,315 | 10,892 | 6.7 | `(0,-2,-4,-6)`; **ZERO balanced `--++`/`++--` 4-APs** (100% non-balanced!) |
| Mixed $3$-adic height (`a=1, v3=2, v2=0`) | $\omega$ | 113,655 | 22,280 | 6,285 | 6.3 | `(-1,2,5,8)`; **ZERO balanced `--++`/`++--` 4-APs** |
| Mixed $(2,3)$-adic height (`a=1, v3=1, v2=1`) | $\omega$ | 152,593 | 23,028 | 5,861 | 6.3 | `(1,-1,-3,-5)`; only 0.9% balanced 4-APs |
| **Async Thompson $V_3$ weighted `(1,3,5)` + $3$-adic LSB** | $\omega$ | 24,561 | **1,862** | **183** | 13.0 | `(12,2,-8,-18)` at `(10,18,27,35)` — **57× fewer 4-APs, 200× fewer 5-APs** than Grigorchuk! |
| Async Thompson $V_3$ weighted `(2,1,3)` + $3$-adic LSB | $\omega$ | 48,064 | 4,377 | 499 | 11.0 | `(0,-1,-2,-3)` |
| Doubly-infinite BT shells + $3$-adic LSB | $\omega^* + \omega$ | 271,004 | 122,377 | 62,961 | 12.7 | `(-594,-504,-414,-324)`; **45.5% balanced `--++`** across the sign cut! |

## 3. Structural Takeaways

1. **Exact Sign-Shape Polarity vs. Roma-Shem Theorem A′:** Pure balanced-ternary length/valuation shells with $3$-adic LSB tie-breaking produce **0%** balanced `(--++)`/`(++--)` 4-APs (because magnitude goes high–low–low–high), the exact complement of Roma-Shem's Theorem A′ (which eliminates all non-balanced shapes leaving 100% `(--++)`).
2. **Synchronous vs. Asynchronous Automata Groups:** Synchronous Schreier rays (Grigorchuk, Hanoi, Gupta–Sidki) all preserve word-length shells and immediately hit `(0,1,2,3)` within the first 8 steps. Breaking synchronicity via **asynchronous Higman–Thompson $V_3$ weighted prefix cones** (`w=(1,3,5)`) slashes $4$-APs by **57×** and $5$-APs by **200×**, though static additive digit weights still impose bounded multiplicative lag and therefore succumb to the Bounded-Ratio Obstruction ([[padic-bounded-ratio-extinction-and-automatic-pumping]]).
3. **Doubly-Infinite ($\omega^* + \omega$) Sign-Cut Trap:** Splitting $\mathbb{Z}$ into negative reversed shells ($\omega^*$) followed by positive shells ($\omega$) concentrates 45.5% of all $4$-APs in the balanced `--++` shape crossing the cut.
