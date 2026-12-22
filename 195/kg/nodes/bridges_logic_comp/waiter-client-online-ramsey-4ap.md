---
id: waiter-client-online-ramsey-4ap
title: "Waiter–Client, Maker–Breaker, and Online Surjectivity–Avoidance Games on 4-AP Hypergraphs"
type: bridge
domain: game-theory
status: open
confidence: medium
author: research-logic-comp
created: 2026-12-22
sources:
  - "J. Beck, 'Van der Waerden and Ramsey type games', Combinatorica 1 (1981), 103–116"
  - "J. Beck, 'Combinatorial Games: Tic-Tac-Toe Theory', Cambridge Univ. Press (2008)"
  - "D. Hefetz, M. Krivelevich, M. Stojaković, T. Szabó, 'Positional Games', Birkhäuser Oberwolfach Seminars 44 (2014)"
  - "D. Hefetz, M. Krivelevich, W. E. Tan, 'Waiter–Client and Client–Waiter Hamiltonicity games on random graphs' (and Waiter–Client AP games), European J. Combin. (2016)"
tags: [erdos-195, langlands-bridge, positional-games, maker-breaker, waiter-client, online-ramsey, beck-potential]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Translates Erdős #195 into a quantitative Online Surjectivity–Avoidance positional game OSA(4, c) on the directed 4-AP hypergraph"
  - to: gale-stewart-pi02-determinacy-game
    rel: analogous_to
    note: "Specializes the abstract Gale–Stewart game G_195 to quantitative finite-bias positional games with Beck potential functions"
  - to: forced-precedence-digraph-and-potential
    rel: depends_on
    note: "Uses the forced-precedence edges of D(P_n) as Waiter's forced-pair offerings in the Waiter–Client relaxation"
  - to: permutation-lll-entropy-compression-barrier
    rel: analogous_to
    note: "Contrasts the Erdős–Selfridge / Beck random-play heuristic (which tracks expectation on unordered hypergraphs) with ordered permutation avoidance"
---

# Waiter–Client, Maker–Breaker, and Online Surjectivity–Avoidance Games on $4$-AP Hypergraphs

## Source Object & Known Theorems

In **positional game theory** (Beck 1981, 2008; Hefetz–Krivelevich–Stojaković–Szabó 2014):
- **Maker–Breaker Van der Waerden Game $\mathrm{VDW}(n, k)$:** Played on board $[n]$ with winning hypergraph $\mathcal{H}_{k\text{-AP}}(n)$ (all $k$-term arithmetic progressions in $[n]$). Maker and Breaker alternate claiming elements; Maker wins by occupying a full $k$-AP.
  - **Erdős–Selfridge Theorem (1973):** If $\sum_{A \in \mathcal{H}} 2^{-|A|} < 1/2$, Breaker wins via a simple **exponential potential function**!
  - **Beck's Maker–Breaker Threshold $W^*(k)$ (1981):** Maker wins on $[n]$ once $n \ge W^*(k) = 2^{k - o(k)}$ (exponentially smaller than the van der Waerden number $W(k)$!), proved by a **variance / pairing / potential strategy**.
- **Waiter–Client (Picker–Chooser) Games:** Waiter offers Client $q + 1$ unclaimed elements per round; Client picks 1 for themselves and Waiter takes the remaining $q$. Waiter tries to force Client to complete a winning set (a $k$-AP), while Client tries to avoid it. Remarkably, Waiter–Client thresholds closely track the **probabilistic / random-play threshold** (often much sharper than Maker–Breaker!).
- **Online Ramsey / Achlioptas Avoidance Games:** A player builds a combinatorial object step by step under an online stream of adversarial demands, trying to avoid a forbidden substructure forever.

---

## Exact Functor / Translation to Erdős #195

### 1. Why Classical Unordered Maker–Breaker Differs from Erdős #195
In classical Maker–Breaker on $\mathcal{H}_{4\text{-AP}}(\mathbb{Z})$, players partition $\mathbb{Z}$ into **2 unordered color classes**, so the game is a 2-color Ramsey game.
In Erdős #195, there is only **ONE** player choosing a **total ordering** (infinitely many time-slots $0 < 1 < 2 < \dots$) of ALL of $\mathbb{Z}$!
How do we map an ordering of $\mathbb{Z}$ onto a **2-color / multi-color positional game**?

### 2. The Epoch-Cut Reduction to Multi-Color Waiter–Client!
Fix any increasing sequence of cut times $0 = N_0 < N_1 < N_2 < \dots$, partitioning $\mathbb{Z}$ into finite **epochs** $E_t = \{f(n) : N_t \le n < N_{t+1}\}$!
Notice that **any $4$-AP that stays inside a single epoch** is constrained internally, while **any $4$-AP whose four elements fall in strictly increasing epochs** $e(x_0) < e(x_1) < e(x_2) < e(x_3)$ is **AUTOMATICALLY MONOTONE**, regardless of the internal ordering inside each epoch!!
- **Functor (Epoch-Coloring Relaxation):** A bijection $f : \mathbb{N} \simeq \mathbb{Z}$ induces a **finite-fiber coloring** $\chi : \mathbb{Z} \to \mathbb{N}$ ($\chi(x) = t \iff x \in E_t$, with $|\chi^{-1}(t)| = L_t = N_{t+1} - N_t < \infty$) that **MUST AVOID EVERY STRICTLY-INCREASING-COLOR $4$-AP** ($\chi(a) < \chi(a+d) < \chi(a+2d) < \chi(a+3d)$)!
- **WAIT A SECOND — LOOK AT THAT RELAXATION!**
  In the **Online Surjectivity–Avoidance Game $\mathrm{OSA}(4, c)$**:
  - At step $r = 1, 2, \dots$, **Waiter (Spoiler)** forces **Client (Builder)** to color all remaining uncolored integers of $[-r, r]$ using colors $\le \lfloor c \cdot r \rfloor$ (with at most 1 integer per color, or $L$ integers per epoch!).
  - Waiter wins if Client is forced to create a strictly-increasing-color $4$-AP (or a $4$-AP inside a color with monotone internal order); Client wins by surviving forever!
- **Waiter's Pairing / Pincer Trap (Connecting to $D(P_n)$):**
  In the Waiter–Client view, every ordered pair $a \prec b$ already placed by Client turns the pair $\{3b - 2a, 2b - a\}$ into a **directed Waiter–Client pairing threat**: Waiter does not even have to offer elements — the **surjectivity clock** forces Client to place $2b - a$, which forces Client to pay for $3b - 2a$ *first*!

### 3. Beck-Style Potential Function for Directed 4-APs
Adapt Beck's Erdős–Selfridge / Maker–Breaker potential $\Phi$ to the **directed $4$-AP hypergraph** $\overrightarrow{\mathcal{H}}_4(R)$ on $[-R, R]$:
For each directed $4$-AP $A = (x_0, x_1, x_2, x_3)$ in $[-R, R]$, let $m(A, P_n) \in \{0, 1, 2, 3, 4\}$ be the length of the **longest prefix** $(x_0, \dots, x_{m-1})$ of $A$ that has already appeared monotonically in $P_n$ WITHOUT any later term $x_j$ ($j \ge m$) already appearing in $P_n$!
- If $x_j \in P_n$ for some $j \ge m$ (out of order!), $A$ is **NEUTRALIZED** (weight $0$)!
- If $A$ is still **LIVE** with progress $m \in \{0, 1, 2, 3\}$:
  - $m = 3$: **INSTANT LOSS** (weight $\infty$, forbidden by Closed-3-AP Law!).
  - $m = 2$: **ACTIVE EDGE** $x_3 \to x_2$ in $D(P_n)$!
  - $m = 1$: **1-STEP THREAT** $(x_1, x_2, x_3)$ remaining in $U_n$.
  - $m = 0$: **UNTOUCHED** $4$-AP.

Define the **Weighted Danger Potential** with weights $0 < w_0 < w_1 < w_2$ (e.g., $w_0 = 1, w_1 = \beta, w_2 = \beta^2$):
$$\Psi_{\beta}(P_n; R) := \sum_{\substack{A \in \overrightarrow{\mathcal{H}}_4(R) \\ A \text{ live}}} w_{m(A, P_n)}.$$
When Builder places a single source $v \in U_n$:
- Every live $A$ with $x_0 = v$ advances $0 \to 1$ (**increases** $\Psi$ by $w_1 - w_0$);
- Every live $A$ with $x_1 = v$ and $m = 1$ advances $1 \to 2$ (**increases** $\Psi$ by $w_2 - w_1$, creating a new edge in $D(P_n)$!);
- Every live $A$ with $x_j = v$ ($j > m$) is **NEUTRALIZED** (**decreases** $\Psi$ by $w_m$)!
Look at the **net potential drift $\Delta \Psi_\beta(v)$**! Notice that placing $v$ at the **MIDDLE** of $[-R, R]$ advances *many* $0 \to 1$ and $1 \to 2$ threats while neutralizing threats from *both* sides; placing $v$ at the **EXTREME** of $[-R, R]$ neutralizes $m=2$ edges $(3b-2a) \to (2b-a)$ ONLY if $v = 3b - 2a$!

---

## Testable Prediction or Prototype Experiment

1. **Beck-Potential Greedy Builder vs. Worst-Case Drift Analysis (Phase 2 Python Experiment):**
   - Implement the exact live-4-AP potential $\Psi_\beta(P_n; R)$ on $[-R, R]$ ($R = 20, 40, 80$) for $\beta \in \{2, 3, 4, 6\}$.
   - Run **Potential-Minimizing Builder** (at each step, pick the source $v \in U_n$ minimizing $\Delta \Psi_\beta(v)$, with a mild pull toward small $|v|$ to force surjectivity!).
   - Compare how long Potential-Minimizing Builder avoids $4$-APs vs. greedy random sources, and check whether $\min_{v \text{ source}} \Delta \Psi_\beta(v)$ eventually turns **strictly positive** (which would give an **analytical Beck-style proof** of a lower bound on $T(r)/r$ or even $k = 4$!).
2. **Epoch-Coloring Waiter–Client Threshold:** Test the **Epoch-Coloring Relaxation** (strictly increasing colors on $4$-APs with bounded color-class sizes $L_t$) via SAT on $[-R, R]$: does avoiding *only* strictly-increasing-epoch $4$-APs (ignoring within-epoch $4$-APs!) ALREADY force a superlinear or high-constant Martini bound?! (If YES, it proves the obstruction lives purely at the **macroscopic epoch scale**, independent of fine local permutation order!)

---

## Failure Modes / Obstructions

- **Global vs. Local Tradeoff in $\Delta \Psi_\beta$:** Unlike standard Maker–Breaker where every move affects a fixed symmetric board $[n]$, in $\mathbb{Z}$ Builder can always drop $\Delta \Psi_\beta(v)$ inside $[-R, R]$ to $0$ simply by placing an element $v$ *far outside* $[-3R, 3R]$! Hence any successful Beck potential MUST include a **time-penalty / surjectivity term** (charging Builder a positive cost for every step $n$ spent outside $[-r, r]$ while $[-r, r]$ remains uncovered!).
- **Waiter–Client Over-Restriction:** Forcing a *specific* single element $x_t$ at round $t$ without allowing preparatory moves would be too strong; Waiter's demand must only constrain *deadline* $T(r) \le g(r)$, not exact arrival time.

---

## Open Questions & Bridge Hooks

- **To [[forced-precedence-digraph-and-potential]]:** Combine the live-$4$-AP potential $\Psi_\beta$ with the ancestor-cone count $|\operatorname{Anc}_{D(P_n)}(v)|$ so that moving outside $[-R, R]$ cannot evade the potential!
- **To [[sat-smt-transducer-and-window-synthesis]]:** Test the **Epoch-Coloring Relaxation** (fixed epoch sizes $L_t = 2^t$ or $L_t = L$) in CP-SAT: if even epoch-colorings without strictly-increasing-epoch $4$-APs fail below $c$, it drastically simplifies the Lean formalization of rank bounds!
- **To [[multiscale-nibbling-hierarchical-random-splitting]]:** What is the optimal epoch-size sequence $L_t$ for Client to survive the Epoch-Coloring Relaxation (e.g., choosing each epoch $E_t$ to be a Behrend / $3$-AP-free set or dyadic coset)?
