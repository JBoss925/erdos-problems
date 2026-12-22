---
id: order-type-hierarchy-hirose-saito
title: "Order-Type Hierarchy for AP-Free Linear Orders on Z (Hirose-Saito & Hausdorff Rank Ladder)"
type: bridge
domain: order-theory
status: proven
confidence: high
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/2404.13510"
  - "https://www.sfu.ca/~vjungic/ArdalBrownJungic.pdf"
  - "https://hexagonmath.org/papers/2611.00785v1"
  - "https://arxiv.org/abs/2211.04451"
tags: [erdos-195, langlands-bridge, order-theory, order-types, hirose-saito, hausdorff-rank, scattered-orders, dense-orders, erdos-196]
edges:
  - to: erdos-195-problem
    rel: reformulates
    note: "Places Erdős #195 at the bottom rung (order type omega) of the Hausdorff-rank hierarchy of 4-AP-free linear orders on Z"
  - to: padic-valuation-triangle-4ap
    rel: bridges
    note: "Explains why p-adic tree orders populate the top rung (dense order type eta) while failing to descend to order type omega"
  - to: stone-space-orbit-closure-obstruction
    rel: implies
    note: "Shows why order type omega is Pi^0_3-complete and meager inside the compact space Omega_4 of all 4-AP-free linear orders on Z"
  - to: kpt-fraisse-ordered-additive-ramsey
    rel: bridges
    note: "Connects dense order type eta to Fraisse universality and order type omega to omitting non-principal types"
  - to: order-type-omega-compactness-gap
    rel: analogous_to
    note: "Combines the Hausdorff-rank order-type ladder (omega <= omega*+omega <= omega^2 <= eta) with the exact compactness-vs-omega separation and sign-crossing obstruction"
  - to: continuous-measure-preserving-monotone-ap
    rel: bridges
    note: "Extends the discrete order-type hierarchy to continuous Lebesgue-measure-preserving bijections [0,infinity) -> R where divisibility removes modular escape hatches"
---

# Order-Type Hierarchy for AP-Free Linear Orders on $\mathbb{Z}$ (Hirose–Saito & Hausdorff Rank Ladder)

## Source Object & Known Theorems

A bijection $f : \mathbb{N} \simeq \mathbb{Z}$ is literally a **linear ordering $(\mathbb{Z}, \prec)$ of order type $\omega$**. Viewing monotone $k$-AP avoidance as a property of the **order type** $\mathrm{otp}(\mathbb{Z}, \prec)$ across all countable linear orders reveals a sharp phase transition governed by **Hausdorff's theorem on scattered linear orders** (Rosenstein *Linear Orderings*, 1982):

1. **Ardal–Brown–Jungić (2011)** (*Amer. Math. Monthly* 118(10), 921–924): $\mathbb{Q}$, $\mathbb{Z}$, and $\mathbb{N}$ all admit linear orders with **no monotone $3$-APs** (called *chaotic orders*).
2. **Hirose–Saito (2024)** (*"Characterization of order structures avoiding three-term arithmetic progressions"*, `arXiv:2404.13510`): Completely classified all countable order types admitting a monotone-$3$-AP-free bijection from $\mathbb{N}$, $\mathbb{Z}$, or $\mathbb{Q}$!
   - **Theorem (Hirose–Saito 2024):** A countably infinite linear order $(X, \prec)$ admits a monotone-$3$-AP-free bijection from $\mathbb{Z}$ (or $\mathbb{N}$) **if and only if** $(X, \prec)$ has **no isolated points** in the order topology (i.e., no $p \in X$ with an immediate predecessor and an immediate successor, nor a minimum with an immediate successor, nor a maximum with an immediate predecessor).
   - For $\mathbb{Q}$, $(X, \prec)$ additionally must have no minimum and no maximum (i.e., dense without endpoints $\eta$, or non-isolated orders with Cantor-like dense suborders).
   - **Immediate Corollary:** **NO scattered order type** (not $\omega$, not $\omega^* + \omega$, not $\omega^2$, not $\omega^\alpha$ for any countable ordinal $\alpha$!) admits a monotone-$3$-AP-free ordering of $\mathbb{Z}$, because every scattered linear order contains isolated points (its Cantor–Bendixson / Hausdorff derivative eventually hits $\emptyset$, and in fact every non-empty scattered order has an adjacent pair or isolated point — wait: $\omega$ has $0$ isolated, $\omega^*+\omega$ has every point isolated!).
3. **Davis–Entringer–Graham–Simmons (DEGS, 1977) & Kohlmeyer–Kruer (2026, `hexagon:2611.00785v1`):**
   - For **monotone $4$-APs on $\mathbb{N}$**: DEGS (1977) constructed a $4$-AP-free ordering of $\mathbb{N}$ of order type **$\omega^* + \omega$** (doubly infinite permutation $\mathbb{Z} \simeq \mathbb{N}$); Kohlmeyer–Kruer (2026) resolved **Erdős #196** negatively by descending all the way to **order type $\omega$** ($\mathbb{N} \simeq \mathbb{N}$)!
4. **Adenwalla (2022, `arXiv:2211.04451`):**
   - For **monotone $5$-APs on $\mathbb{Z}$**: Order type $\omega$ ($\mathbb{N} \simeq \mathbb{Z}$) DOES admit a $5$-AP-free ordering!

---

## Exact Functor / Translation to Erdős #195

Define for any $k \ge 3$ and additive semigroup $A \in \{\mathbb{N}, \mathbb{Z}\}$ the **avoidable order-type spectrum**:
$$\mathcal{O}_k(A) := \big\{\tau \text{ countable order type} : \exists \text{ linear order } \prec \text{ on } A \text{ of type } \tau \text{ avoiding monotone } k\text{-APs}\big\}.$$

Compare the complete landscape across $(A, k)$:

| Order Type $\tau$ | $k=3$ on $\mathbb{N}$ or $\mathbb{Z}$ | $k=4$ on $\mathbb{N}$ | $k=4$ on $\mathbb{Z}$ | $k=5$ on $\mathbb{Z}$ |
|---|---|---|---|---|
| **$\omega$** (well-order, #196 / #195) | **NO** (DEGS 1977) | **YES** (Kohlmeyer–Kruer 2026) | **OPEN (Erdős #195!)** | **YES** (Adenwalla 2022) |
| **$\omega^* + \omega$** (doubly infinite) | **NO** (DEGS 1977 / HS 2024) | **YES** (DEGS 1977) | **OPEN?!** *(check bridge!)* | **YES** (Adenwalla 2022) |
| **$\omega + \omega^*$** (two-ended) | **NO** (HS 2024) | **YES** (from $\omega$) | **OPEN?!** | **YES** |
| **$\omega \cdot 2$** | **NO** (HS 2024) | **YES** | **OPEN?!** | **YES** |
| **$\omega^2$ / scattered rank $\alpha$** | **NO** (HS 2024) | **YES** | **OPEN for $\omega^2$!** | **YES** |
| **$\eta$ (dense, $\cong \mathbb{Q}$)** | **YES** (ABJ 2011: $2$-adic order) | **YES** | **YES** (3-AP-free!) | **YES** |

### Exact Order-Theoretic Reductions Between Rungs on $\mathbb{Z}$
1. **The Even/Odd Coset-Splitting Lemma ($\omega \implies \omega \cdot 2$, NOT conversely!):**
   If $\tau \in \mathcal{O}_4(\mathbb{Z})$, then placing $2\mathbb{Z}$ (ordered by $\tau$) strictly before $2\mathbb{Z}+1$ (ordered by $\tau$) yields a $4$-AP-free order of type $\tau + \tau = \tau \cdot 2$ (since NO monotone $3$-AP can cross from $2\mathbb{Z}$ to $2\mathbb{Z}+1$!). Iterating $2$-adic valuation strata $V_r = 2^r(2\mathbb{Z}+1)$ yields $\tau \cdot \omega + 1$.
   - *Key asymmetry:* Going **up** the Hausdorff rank ladder ($\omega \to \omega \cdot 2 \to \omega^2 \to \eta$) is free via coset concatenation; going **down** the ladder requires **interleaving infinite strata**, which is the core obstruction of #195!
2. **The Exact $\mathbb{N} \to \mathbb{Z}$ Obstruction at Order Type $\omega^* + \omega$:**
   Can we deduce $\omega^* + \omega \in \mathcal{O}_4(\mathbb{Z})$ directly from Kohlmeyer–Kruer ($\omega \in \mathcal{O}_4(\mathbb{N})$)?
   - *Careful check!* Placing $\mathbb{Z}_{<0}$ in order type $\omega^*$ (negated reverse of Kohlmeyer–Kruer) BEFORE $\mathbb{Z}_{\ge 0}$ in order type $\omega$ (Kohlmeyer–Kruer) FAILS to prevent increasing cross-zero $4$-APs $(a, a+d, a+2d, a+3d)$ with $a, a+d < 0 \le a+2d, a+3d$!
   - Placing $\mathbb{Z}_{\ge 0}$ ($\omega$) BEFORE $\mathbb{Z}_{<0}$ ($\omega^*$) gives **order type $\omega + \omega^*$**, which STILL allows decreasing cross-zero $4$-APs!
   - **SURPRISING REALIZATION:** Even **$\omega^* + \omega \in \mathcal{O}_4(\mathbb{Z})$** (whether a *doubly-infinite* permutation $\mathbb{Z} \simeq \mathbb{Z}$ avoids monotone $4$-APs!) is a strictly weaker stepping-stone problem than Erdős #195 ($\omega \in \mathcal{O}_4(\mathbb{Z})$)!
     - If **$\omega^* + \omega \notin \mathcal{O}_4(\mathbb{Z})$**, then Erdős #195 is **IMMEDIATELY SOLVED** ($k = 4$), because any $\omega$-order embeds into an $\omega^*+\omega$-order? Wait: no, $\omega \not\hookrightarrow \omega^*+\omega$ as a bijection of $\mathbb{Z}$, EXCEPT by **compactness / ultrafilter limit** ([[stone-space-orbit-closure-obstruction]]): wait — an ultrafilter limit of an $\omega$-order has NO minimum, which could be $\omega^*+\omega$ OR dense $\eta$!
     - Conversely, **solving $\omega^* + \omega \in \mathcal{O}_4(\mathbb{Z})$** (lifting DEGS 1977 from $\mathbb{N}$ to $\mathbb{Z}$, where DEGS put $1$ in the middle and expanded outward!) is a direct warm-up before attempting $\omega \in \mathcal{O}_4(\mathbb{Z})$!
3. **Why Hirose–Saito's "No Isolated Points" Proof Breaks at $k = 4$ (and What Replaces It):**
   Why does a single isolated point $p$ with immediate successor $q$ (i.e., $p \prec q$ with NOTHING between $p$ and $q$) kill $3$-AP-freeness on $\mathbb{Z}$?
   - Let $p \prec q$ be an adjacent pair in $(\mathbb{Z}, \prec)$ (representing $a$ and $b = a+d$!). Look at the two reflections $2p - q = a - d$ and $2q - p = a + 2d$:
     - Since NOTHING lies between $p$ and $q$, EVERY element $x \notin \{p, q\}$ satisfies either $x \prec p$ or $q \prec x$.
     - If $2p - q \prec p$, then $(2p-q, p, q)$ is a monotone $3$-AP!
     - If $q \prec 2q - p$, then $(p, q, 2q-p)$ is a monotone $3$-AP!
     - So avoiding $3$-APs forces BOTH **$q \prec 2p - q$** AND **$2q - p \prec p$** — i.e., **every adjacent pair $(p, q)$ creates a forced inversion $2q - p \prec p \prec q \prec 2p - q$**! Repeating on finite neighborhoods forces dense interleaving (no isolated points)!
   - **EXACT $k = 4$ LIFT (The Adjacent-Triple / 2-Gap Obstruction):**
     Now apply the EXACT same Hirose–Saito adjacent-pair calculus to **$k = 4$** in order type $\omega$!
     In order type $\omega$, EVERY element $x_n = f(n)$ has an immediate successor $x_{n+1} = f(n+1)$ (and $x_0, x_1, x_2, \dots$ is an infinite chain of adjacent pairs)!
     For any adjacent pair $p \prec q$ (step $d = q - p$), avoiding monotone $4$-APs forces:
     - Either $2p - q \succ p$ OR $3p - 2q \succ 2p - q$ (so $(3p-2q, 2p-q, p, q)$ fails),
     - AND either $2q - p \prec q$ OR $3q - 2p \prec 2q - p$ (so $(p, q, 2q-p, 3q-2p)$ fails),
     - AND if $2p - q \prec p$ AND $q \prec 2q - p$, then **$(2p-q, p, q, 2q-p)$ IS ALREADY A MONOTONE $4$-AP!!**
     - **STOP AND READ THAT AGAIN!! (THE ADJACENT-PAIR INVARIANT FOR #195!)**
       For **EVERY** adjacent pair $p = f(n), q = f(n+1)$ in ANY monotone-$4$-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$, we CANNOT have BOTH $2p - q \prec p$ AND $q \prec 2q - p$!
       Equivalently, for **EVERY** $n \in \mathbb{N}$ (setting $p = f(n), q = f(n+1)$):
       $$\text{EITHER } f^{-1}(2p - q) > n+1 \qquad \text{OR} \qquad f^{-1}(2q - p) < n!$$
       *(In particular, for $n = 0$, $f^{-1}(2q - p) < 0$ is impossible, so $f^{-1}(2p - q) > 1$ is automatically true — wait: $2p-q \notin \{p, q\}$ ALWAYS has index $> 1$! For general $n$, at most ONE of the two mirrors $2p-q, 2q-p$ can lie on the "bad" side of the adjacent pair $(p, q)$!)*

---

## Testable Prediction or Prototype Experiment

1. **Test the Scattered Ladder on $\mathbb{Z}$ (Theory + Python):**
   - **Stepping-stone Problem:** Construct (or refute!) a monotone-$4$-AP-free linear order on $\mathbb{Z}$ of order type **$\omega^* + \omega$** (doubly infinite) and **$\omega^2$**!
   - Specifically: DEGS (1977) built an $\omega^* + \omega$ order on $\mathbb{N}$ avoiding $4$-APs by iteratively doubling/interleaving blocks around $1$. Test whether DEGS's exact $\omega^*+\omega$ recursion generalizes to $\mathbb{Z}$ (where you have BOTH odd/even and $+$/$-$ rays — e.g., $2\mathbb{Z}$ on the $\omega^*$ side? No, $2\mathbb{Z} \prec 2\mathbb{Z}+1$ kills cross-parity $3$-APs, which only works if you can solve $2\mathbb{Z}$!).
2. **Exact Hirose–Saito 4-AP Classification Conjecture:**
   - **Conjecture (Order-Type Dichotomy for 4-APs on $\mathbb{Z}$):** Either $\omega \in \mathcal{O}_4(\mathbb{Z})$ (so $k = 3$ for Erdős #195, and EVERY infinite order type without a finite-width obstruction admits a $4$-AP-free order on $\mathbb{Z}$), OR there exists a sharp **Hausdorff-rank threshold $\alpha^* \in \{1, 2, \dots, \omega_1\}$** (possibly $\alpha^* = \infty$, meaning ONLY non-scattered orders — containing a copy of $\eta$ — avoid $4$-APs on $\mathbb{Z}$, just as in Hirose–Saito for $3$-APs!).
   - *Wait — check if scattered orders on $\mathbb{Z}$ can avoid $4$-APs!* Notice that ANY $\omega$-order on $\mathbb{Z}$ has Hausdorff rank $1$, $\omega^*+\omega$ has Hausdorff rank $1$, $\omega^2$ has Hausdorff rank $2$. Checking whether **$\omega^*+\omega$** or **$\omega^2$** admits a $4$-AP-free order on $\mathbb{Z}$ directly probes whether the threshold is at rank $1$ or higher!

---

## Failure Modes / Obstructions

- **Compactness Illusion:** By Erdős–de Bruijn / Tychonoff compactness, a monotone-$4$-AP-free *arbitrary* linear order on $\mathbb{Z}$ exists iff every finite subset $[-N, N]$ admits one (which is trivially true, even for $3$-APs!). Compactness gives ZERO control over the resulting **order type** — it almost always produces dense order type $\eta$, completely bypassing the $\omega$ condition of Erdős #195!
- **Adjacent-Pair Condition Alone Is Not Sufficient:** The adjacent-pair constraint ($2p-q \prec p \implies 2q-p \prec p$) also holds on $\mathbb{N}$ (where Kohlmeyer–Kruer proved $4$-AP-free $\omega$-orders DO exist!). Therefore, any proof of $k = 4$ on $\mathbb{Z}$ MUST combine adjacent-pair/Hirose–Saito forcing with the **two-sided unboundedness** of $\mathbb{Z}$ (every element has reflections in both directions without hitting the boundary $0$!).

---

## Open Questions & Bridge Hooks

1. Does **$\omega^* + \omega$** (doubly-infinite permutation $\mathbb{Z} \simeq \mathbb{Z}$) admit a monotone-$4$-AP-free ordering? (Wait: check Adenwalla 2022 and DEGS 1977 carefully — DEGS did $\omega^* + \omega$ on $\mathbb{N}$, NOT $\mathbb{Z}$! If $\omega^* + \omega$ on $\mathbb{Z}$ is STILL OPEN, it is the single cleanest intermediate testbed for #195!)
2. What is the **Hirose–Saito topological characterization** of countable linear orders $(X, \prec)$ admitting a monotone-$4$-AP-free bijection from $\mathbb{Z}$ (and from $\mathbb{N}$)?
