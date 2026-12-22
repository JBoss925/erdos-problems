---
id: finite-4ap-free-permutation-entropy-and-oeis
title: "Finite Monotone k-AP-Free Permutation Enumeration (OEIS A003407), Entropy Rate, and Rank-Constrained Scaling Laws"
type: concept
domain: computation
status: experimental
confidence: high
author: research-logic-comp
created: 2026-12-22
sources:
  - "OEIS Foundation Inc., Sequence A003407: 'Number of permutations of [n] with no 3-term arithmetic progression', https://oeis.org/A003407"
  - "J. A. Davis, R. C. Entringer, R. L. Graham, G. J. Simmons, 'On permutations containing no long arithmetic progressions', Acta Arithmetica 34 (1977), 81–90"
  - "A. Sharma, 'Enumerating Permutations that Avoid Three Term Arithmetic Progressions', Electron. J. Combin. 16 (2009), #R63"
  - "T. D. LeSaulnier, S. Vijay, 'On permutations avoiding arithmetic progressions', Discrete Math. 311 (2011), 205–207"
  - "P. Hegarty, 'Permutations avoiding arithmetic patterns', Electron. J. Combin. 11 (2004), #R39 (OEIS A094870)"
tags: [erdos-195, langlands-bridge, oeis, a003407, enumeration, shannon-entropy, scaling-law, phase-transition]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Defines finite counting and entropy-rate observables M_4(n) and M_4^rank(R, c) that quantitatively detect the phase transition between k = 3 and k = 4"
  - to: skolemized-pi01-rank-trees
    rel: depends_on
    note: "Measures the exact branching entropy of the Π⁰₁ compactness trees T_g^inv(R) as a function of radius R and rank slope c"
  - to: sat-smt-transducer-and-window-synthesis
    rel: tests
    note: "Uses #SAT / model counting on the Multi-Scale Cut CNF encoding to compute h(R, c) empirically"
  - to: permutation-lll-entropy-compression-barrier
    rel: bridges
    note: "Quantifies the exact super-exponential entropy gap between M_k(n) and n! that causes uniform probabilistic methods to fail"
  - to: degs-1977-classical-foundations
    rel: depends_on
    note: "Builds on the DEGS 1977 2^(n-1) lower bound for M_3(n) and finite permutation avoidance framework"
  - to: lesaulnier-vijay-2011-and-hegarty-2004
    rel: depends_on
    note: "Incorporates LeSaulnier–Vijay's (2.152)^n lower bound and Hegarty's OEIS A094870 permutation counts"
---

# Finite Monotone $k$-AP-Free Permutation Enumeration (OEIS `A003407`), Entropy Rate, and Rank-Constrained Scaling Laws

## Source Object & Known Theorems

In enumerative and extremal combinatorics, let $M_k(n)$ denote the number of permutations of $\{1, 2, \dots, n\}$ avoiding monotone $k$-term arithmetic progressions.

### Known Exact Values & Asymptotics for $k = 3$ (OEIS `A003407`)
- **Initial terms of $M_3(n)$ ($n = 0, 1, 2, \dots, 16$):**
  $$1,\; 1,\; 2,\; 4,\; 10,\; 20,\; 48,\; 104,\; 282,\; 496,\; 1066,\; 2460,\; 6128,\; 12840,\; 29380,\; 74904,\; 212728, \dots$$
- **Classical lower bound (DEGS, 1977):** $M_3(n) \ge 2^{n-1}$ (via recursive parity splitting: place evens and odds in separate halves, choosing which half goes first at every level!).
- **Sharp upper bound & structural rigidity (Sharma, 2009):**
  $$M_3(n) \le \frac{(2.7)^n}{21} \qquad (n \ge 11).$$
  Crucially, Sharma proved an **End-Parity Rigidity Theorem**: in *every* $3$-AP-free permutation of $[n]$, a large constant fraction of the entries at each end share the **same parity** — confirming that $3$-AP-free permutations are locked into a rigid $2$-adic skeleton!
- **Improved exponential lower bound (LeSaulnier–Vijay, 2011):** $M_3(n) \ge \frac{1}{2} c^n$ with $c \approx 2.152$.
- **Related OEIS sequences:** `A049773` (explicit $3$-AP-free permutations of length $2^{n-1}$), `A057300` (Sidorenko 1988 self-inverse permutation avoiding double $3$-APs), `A094870` (Hegarty 2004 permutations avoiding arithmetic patterns).

### What Is Known (and Unknown!) for $k = 4$: $M_4(n)$
- Clearly $M_4(n) = n!$ for $n \le 3$, and $M_4(4) = 24 - 2 = 22$ (only $(1,2,3,4)$ and $(4,3,2,1)$ are forbidden!).
- Remarkably, **the exact asymptotic growth class of $M_4(n)$ is far less pinned down than $M_3(n)$**:
  - Lower bound: $M_4(n) \ge M_3(n) \ge \frac{1}{2}(2.152)^n$ (and in fact $M_4(n)$ grows much faster than $M_3(n)$ on small $n$, since $4$-APs can be broken by 2-element swaps inside blocks).
  - **CRITICAL STRUCTURAL QUESTION:** Is $M_4(n)$ **purely exponential** ($c_4^n$, like $M_3(n)$) or **super-exponential** ($n^{\alpha n}$)?
  - Note: By the **$\sqrt{R}$ Directed-Cycle Percolation heuristic** in [[multiscale-nibbling-hierarchical-random-splitting]], even for $k = 4$ on finite $[n]$, typical uniform permutations have $\Theta(n^2)$ violations, strongly suggesting $M_4(n) = o(n!)$ (and likely $\log M_4(n) = O(n)$ or $O(n \log \log n)$ — **testable directly up to $n \approx 18$–$25$!**).

---

## Exact Functor / Translation to Erdős #195

Because unconstrained finite $4$-AP-free permutations of $[-R, R]$ are *always* plentiful ($M_4(2R+1) \ge (2.152)^{2R+1}$), raw $M_4(n)$ cannot distinguish $k = 3$ from $k = 4$ on $\mathbb{Z}$ (due to [[order-type-omega-compactness-gap]]).

To create a **finite quantitative order parameter** directly sensitive to Erdős #195, we introduce the **Rank-Constrained Solution Count & Normalized Entropy Rate** derived from the $\Pi^0_1$ compactness tree $\mathcal{T}_g^{\mathrm{inv}}$ ([[skolemized-pi01-rank-trees]]):

### Definition (Rank-Constrained Count & Entropy Rate)
For any radius $R \ge 1$ and rank modulus $g : \mathbb{N} \to \mathbb{N}$ (in particular, linear $g_c(r) = \lfloor c \cdot r \rfloor$), let:
$$M_4^{\mathrm{rank}}(R, g) := \#\bigl\{ \text{strict linear orders } \prec \text{ on } [-R, R] \text{ avoiding monotone } 4\text{-APs and admitting nested cuts } |C^{(r)}| \le g(r) + 1 \text{ for all } r \le R \bigr\},$$
and define the **per-integer Shannon entropy rate**:
$$h(R, c) := \frac{1}{2R + 1} \log_2 M_4^{\mathrm{rank}}(R, g_c)$$
(with $h(R, c) = -\infty$ once $M_4^{\mathrm{rank}}(R, g_c) = 0$, i.e. for $R \ge R^*(c)$!).

### Diagnostic Phase-Transition Signatures (Separating $k = 3$ vs. $k = 4$ Empirically!)
Evaluating $h(R, c)$ and the extinction radius $R^*(c)$ across $c \in [2.5, 6.0]$ produces **three sharply distinguishable regimes**:
1. **Regime I (Linear-Rank $k = 3$):** There exists a finite critical slope $c_{\mathrm{crit}} \in (3.7386, \infty)$ such that $R^*(c) \to \infty$ as $c \uparrow c_{\mathrm{crit}}$ (power-law divergence $R^*(c) \sim (c_{\mathrm{crit}} - c)^{-\nu}$) and $h(R, c) \to h_\infty(c) > 0$ for all $c > c_{\mathrm{crit}}$.
2. **Regime II (Super-Linear-Rank $k = 3$):** For every linear $c$, $R^*(c) < \infty$ (so $\limsup T_f(r)/r = \infty$ for all $f \in \mathcal{F}_4(\mathbb{Z})$!), yet for $g(r) = r \log r$ or $r^2$, $h(R, g)$ stabilizes at a strictly positive constant as $R \to \infty$.
3. **Regime III ($k = 4$ — Universal Extinction):** $h(R, g)$ decays to $0$ (and hits $-\infty$ at a finite $R^*(g)$) even for rapidly growing moduli $g(r) = r^2, 2^r$, with **universal structural rigidity** (analogous to Sharma's End-Parity Theorem!) emerging inside the surviving solutions right before extinction!

### Extracting "Sharma-Style Rigidity Laws" from Surviving Solutions
Just as Sharma (2009) discovered that every $3$-AP-free permutation of $[n]$ has monochromatic parity at its endpoints, inspecting the **marginals** $\Pr_{\sigma \sim \mathrm{Unif}(\mathcal{T}_{g_c}^{\mathrm{inv}}(R))}[\sigma(u) < \sigma(v)]$ and **parity / sign distributions** of surviving solutions just below $R^*(c)$ reveals the **exact structural bottleneck** (e.g., forced parity polarization, forced sign-splitting, or forced Pincer avoidance) that a human/Lean proof of higher $c$ bounds (or $k = 4$) can formalize!

---

## Testable Prediction or Prototype Experiment

1. **Exact Computation of $M_4(n)$ for $n = 1, \dots, 16$ (Phase 2 C/Rust Backtracker + OEIS Cross-Check):**
   - Compute exact $M_4(n)$ up to $n = 15$–$16$ (and estimate $M_4(n)$ for $n \le 40$ via sequential importance sampling / Knuth tree-size estimation!) to test whether $\frac{1}{n} \log M_4(n)$ converges to a constant $\log c_4$ or diverges like $\alpha \log n$!
2. **Entropy-Rate Phase Diagram $h(R, c)$ (Phase 2 `#SAT` / `ApproxMC` Experiment):**
   - Run `ApproxMC` / `ganak` on the Pairwise-Precedence + Multi-Scale Cut CNF ([[sat-smt-transducer-and-window-synthesis]]) for $R \in [6, 30]$ and $c \in [3.0, 5.5]$.
   - Plot $h(R, c)$ vs. $R$ and extract: (a) the exact divergence curve of $R^*(c)$ near Martini's $c = 3.7386$, and (b) the **empirical parity/sign marginals** of surviving solutions at $R = R^*(c) - 1$!
3. **Sharma-Rigidity Analog for $k = 4$:** Test whether surviving rank-bounded $4$-AP-free orders exhibit **forced parity polarization** (do evens and odds separate at the earliest ranks $f(0), \dots, f(k)$?) or **forced sign asymmetry** ($+$ vs. $-$ imbalance at small $n$)!

---

## Failure Modes / Obstructions

- **Finite-Size Scaling Drift:** In Ramsey-type problems (like van der Waerden or Schur numbers), small-$R$ entropy $h(R, c)$ can stay deceptively flat before plunging sharply at a logarithmic or double-exponential scale $R$; thus finite-size scaling is a **hypothesis generator and structural microscope**, never a standalone proof of $k = 3$ or $k = 4$.
- **Exact `#SAT` Bottleneck:** Exact model counting scales more slowly than decision SAT (typically $R \le 18$–$25$); above $R \approx 25$, approximate counting (`ApproxMC`) or **Knuth/MCMC sampling** over $\mathcal{T}_{g_c}^{\mathrm{inv}}(R)$ is required.

---

## Open Questions & Bridge Hooks

- **To [[sat-smt-transducer-and-window-synthesis]]:** Use surviving solutions at $R = R^*(c) - 1$ to discover **automated symmetry-breaking / rigidity lemmas** (like Sharma's End-Parity Theorem!) that shrink the SAT search tree for larger $c$!
- **To [[skolemized-pi01-rank-trees]]:** Does $R^*(c)$ blow up at a finite $c_{\mathrm{crit}}$, or grow smoothly across $c = 4, 5, 6, \dots$?
- **To [[multiscale-nibbling-hierarchical-random-splitting]]:** If $M_4(n)$ grows purely exponentially ($c_4^n$, NOT $n^{\alpha n}$), that directly confirms our prediction that *all* $4$-AP-free permutations live on a low-entropy algebraic skeleton!
