---
id: continuous-measure-preserving-monotone-ap
title: "Continuous Erdős #195: Monotone k-APs in Lebesgue-Measure-Preserving Bijections [0, inf) -> R"
type: hypothesis
domain: dynamics
status: open
confidence: medium
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/0909.3073"
  - "https://arxiv.org/abs/1401.2193"
  - "https://arxiv.org/abs/2311.09753"
tags: [erdos-195, langlands-bridge, continuous-analogue, brunn-minkowski, steinhaus, measure-preserving, lebesgue-density]
edges:
  - to: erdos-195-problem
    rel: analogous_to
    note: "Formulates the exact continuous measure-preserving analogue of Erdos #195 on [0, inf) -> R and proves k_cont >= 3 via Brunn-Minkowski"
  - to: permuton-singular-ap-functional-bridge
    rel: inspired_by
    note: "Specializes permuton functionals to deterministic graphs of Lebesgue-measure-preserving bijections without profinite escape hatches"
  - to: furstenberg-ergodic-ordered-recurrence-bridge
    rel: bridges
    note: "Links continuous measurable avoidance to multiple ergodic recurrence and divisibility of (R, +)"
---

# Continuous Erdős #195: Monotone $k$-APs in Lebesgue-Measure-Preserving Bijections $[0, \infty) \to \mathbb{R}$

## Source Object & Known Theorems

1. **Steinhaus Theorem (1920) & 1D Brunn–Minkowski Inequality:** For Lebesgue-measurable sets $A, B \subset \mathbb{R}$ of positive measure, $A - A$ contains an open neighborhood of $0$, and $\lambda(A + B) \ge \lambda(A) + \lambda(B)$. Consequently, $(\mathbb{R}, +)$ has **no proper measurable subgroup of positive measure**.
2. **Erdős Problem #194 (Ardal–Brown–Jungić, 2011):** Without measurability (using the Axiom of Choice / Hamel bases), there exists a "chaotic" linear ordering of $\mathbb{R}$ containing **no** monotone 3-term arithmetic progression at all.
3. **Fractal Avoidance Threshold (Keleti 1998/2008; Maga 2011; Máthé 2017):** Compact subsets $E \subset \mathbb{R}$ of **full Hausdorff dimension $1$** can completely avoid 3-APs and polynomial configurations — proving Hausdorff dimension fails to force APs, whereas **positive Lebesgue measure** forces arbitrarily long APs (by Lebesgue density).
4. **Continuous Monochromatic APs (Greenwood–Kariv–Williams):** Quantitative continuous Ramsey bounds for measurable colorings of $[0,1]$ show how discrete van der Waerden phenomena lift to Lebesgue-measurable partitions.

---

## Exact Functor / Translation to Erdős #195

Replace the discrete counting-measure-preserving bijection $f : (\mathbb{N}, \#) \simeq (\mathbb{Z}, \#)$ by its **exact continuous measure-theoretic counterpart**: a Lebesgue-measure-preserving bijection
$$f : ([0, \infty), \lambda) \xrightarrow{\;\sim\;} (\mathbb{R}, \lambda).$$
Say $f$ contains a **monotone $k$-AP** if there exist $0 \le x_0 < x_1 < \dots < x_{k-1} < \infty$ and $d \neq 0$ with $f(x_j) = y + j d$ ($0 \le j < k$). Define $k_{\mathrm{cont}}$ to be the largest $k$ forced in *every* Lebesgue-measure-preserving bijection $f : [0, \infty) \to \mathbb{R}$.

### 1. Exact Proof of $k_{\mathrm{cont}} \ge 3$ (Continuous DEGS via Brunn–Minkowski)

**Theorem (Continuous 3-AP Forcing):** *Every Lebesgue-measure-preserving bijection $f : [0, \infty) \to \mathbb{R}$ contains a positive-measure family of monotone $3$-APs.*

**Proof:** Partition $[0, \infty)$ into $I_1 = [0, 1]$, $I_2 = (1, 2]$, and $I_3 = (2, \infty)$, and set $A = f(I_1)$, $B = f(I_2)$, $C = f(I_3) = \mathbb{R} \setminus (A \cup B)$. Since $f$ preserves Lebesgue measure, $\lambda(A) = 1$, $\lambda(B) = 1$, and $\lambda(\mathbb{R} \setminus C) = 2$. By inner regularity of Lebesgue measure, choose compact subsets $K_A \subseteq A$ and $K_B \subseteq B$ (of Lebesgue density points) with $\lambda(K_A), \lambda(K_B) > 1 - \varepsilon$ for any $\varepsilon \in (0, 1/3)$; then $2K_B - K_A$ is compact (hence Borel-measurable, avoiding non-measurable sumsets!) and the 1D Brunn–Minkowski inequality yields
$$\lambda(2K_B - K_A) \ge \lambda(2K_B) + \lambda(K_A) = 2\lambda(K_B) + \lambda(K_A) > 3 - 3\varepsilon.$$
Letting $\varepsilon \to 0^+$ (e.g., $\varepsilon < 1/6$) gives $\lambda\bigl((2K_B - K_A) \cap C\bigr) \ge (3 - 3\varepsilon) - 2 = 1 - 3\varepsilon > 0$ (and inner-regularity supremum $\ge 1$). Every $c \in (2K_B - K_A) \cap C$ can be written $c = 2b - a$ with $a \in K_A \subseteq A$, $b \in K_B \subseteq B$, $c \in C$; since $f^{-1}(a) \le 1 < f^{-1}(b) \le 2 < f^{-1}(c)$, the triple $(a, b, c)$ is a monotone 3-AP (and the set of valid $(a, b)$ pairs has positive planar measure by Fubini/Lusin)! $\square$

*(Remark: Notice why the same 3-line proof FAILS on $[0,1] \to [0,1]$: on $[0,1]$, $2B - A$ can spill outside $[0,1]$ if $A$ is near $1$ and $B$ is near $0$! Unboundedness of $\mathbb{R}$ in BOTH directions — the exact geometry of $\mathbb{Z}$ vs. $\mathbb{N}$! — is what powers Brunn–Minkowski here!)*

### 2. The Continuous Divisibility Collapse Hypothesis ($k_{\mathrm{cont}} \ge 4$, or even $k_{\mathrm{cont}} = \infty$?)

In discrete Erdős #195, the upper bound $k \le 4$ (Adenwalla 2022) and the 3-AP-free finite constructions (DEGS 1977) fundamentally exploit the **proper finite-index subgroup $2\mathbb{Z} \subset \mathbb{Z}$** (splitting evens and odds, then recursing mod $4, 8, \dots$).
- In $(\mathbb{R}, +)$, **NO** proper measurable subgroup of positive measure exists (Steinhaus's theorem), and dyadic digit-permutation bijections on $[0,1]$ fail to kill monotone 4-APs (for instance, the adjacent-bit-swap map $\tau(0.b_1 b_2 b_3 b_4\dots_2) = 0.b_2 b_1 b_4 b_3\dots_2$ immediately admits the increasing 4-AP $(0, \frac{2}{16}, \frac{4}{16}, \frac{6}{16}) \mapsto (0, \frac{1}{16}, \frac{8}{16}, \frac{9}{16})$!).
- **Hypothesis (Continuous Collapse):** Does **every** Lebesgue-measure-preserving bijection $f : [0, \infty) \to \mathbb{R}$ contain a monotone 4-AP — and in fact monotone $k$-APs for **every** $k \ge 3$ ($k_{\mathrm{cont}} = \infty$)?
- **Bridge Value to Discrete #195:** Determining $k_{\mathrm{cont}}$ cleanly separates **Archimedean/order-type-$\omega$ geometry** from **non-Archimedean ($p$-adic/modular) arithmetic**. If $k_{\mathrm{cont}} = \infty$ is provable via a Brunn–Minkowski / Lusin / Lebesgue-density increment argument, translating that exact proof to $\mathbb{Z}$ isolates **precisely** how much $2$-adic/modular skewing is needed to defeat it (and whether $2$-adic skewing has enough degrees of freedom at $k = 4$ or runs out between $k = 5$ and $k = 4$!).

---

## Testable Prediction or Prototype Experiment

1. **Continuous Chaos Stress-Test (Python):** Approximate candidate measure-preserving bijections $h : [0, 1) \to [0, 1)$ on dyadic grids $2^{-m}$ ($m = 10, \dots, 16$):
   - Dyadic digit permutations (bit-block swaps, Gray-code digit maps, van der Corput–type maps);
   - Piecewise-affine **interval exchange transformations (IETs)** and irrational rotations $x \mapsto \{x + \alpha\}$;
   - **Baker's map** and **dyadic odometer** projections.
   Measure the minimum empirical monotone 4-AP density $\Lambda_4(h)$ across all families!
2. **4-Set Brunn–Minkowski Test:** Test numerically whether for EVERY partition of $\mathbb{R}$ into measurable sets $A_1, A_2, A_3$ of measures $m_1, m_2, m_3$ and co-finite tail $A_4 = \mathbb{R} \setminus (A_1 \cup A_2 \cup A_3)$, there is an explicit lower bound on $\lambda\bigl(\{3b - 2a : a \in A_1, b \in A_2, 2b - a \in A_3\} \cap A_4\bigr)$ when $A_1, A_2, A_3$ are unions of intervals — OR construct a counterexample family of intervals showing a single 4-cut cannot force $k_{\mathrm{cont}} \ge 4$!
3. **Lean 4 Benchmark:** Formalize the 5-line Brunn–Minkowski proof of $k_{\mathrm{cont}} \ge 3$ in Lean 4 using Mathlib's `MeasureTheory.Measure.addHaar`!

---

## Failure Modes & Obstructions

- **Single-Cut Counterexample for $k = 4$:** Taking $A_1 = [0, 1]$, $A_2 = [2, 3]$, $A_3 = [1, 2]$ gives $2B - A = [3, 6]$ which is **disjoint** from $A_3 = [1, 2]$, so there are ZERO $(A_1, A_2, A_3)$ 3-APs! Thus a proof of $k_{\mathrm{cont}} \ge 4$ CANNOT use only one fixed 3-set partition $(A_1, A_2, A_3)$ — it must exploit **either** internal monotone 4-APs inside a dense block (via Lusin + Lebesgue density!) **or** multiple nested time cuts simultaneously.
- **Discrete Non-Transfer:** Even if $k_{\mathrm{cont}} = \infty$, we ALREADY know $k_{\mathrm{disc}}(\mathbb{Z}) \le 4$ (Adenwalla 2022), so any continuous proof MUST explicitly account for why $\mathbb{Z}$ escapes at $k = 5$ via $2\mathbb{Z} \subset \mathbb{Z}$.

---

## Open Questions & Bridge Hooks

- **Measure-Preserving Bijections of $[0,1]$:** Does every Lebesgue-measure-preserving bijection $h : [0, 1] \to [0, 1]$ contain a monotone 3-AP? (Notice the outside-in peeling map $h(x) = \dots$ can dodge $2B - A \subset [0,1]$ at one cut, yet inside $h([0, 1/2])$ the same problem recurses!)
- **Ergodic Link:** See [[furstenberg-ergodic-ordered-recurrence-bridge]] for how Bergelson–Host–Kra 4-AP recurrence separates $k = 4$ from $k = 5$ dynamically.
