---
id: poset-dimension-erdos-szekeres-4ap
title: "2-Dimensional Permutation Posets, Mirsky-Dilworth Rank Layers, and Additive Erdos-Szekeres"
type: bridge
domain: order-theory
status: open
confidence: medium
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://en.wikipedia.org/wiki/Dilworth%27s_theorem"
  - "https://en.wikipedia.org/wiki/Mirsky%27s_theorem"
  - "https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Szekeres_theorem"
  - "https://en.wikipedia.org/wiki/Order_dimension"
tags: [erdos-195, langlands-bridge, poset-dimension, dilworth, mirsky-rank, erdos-szekeres, chains, antichains, van-der-waerden]
edges:
  - to: erdos-195-problem
    rel: reformulates
    note: "Rewrites every bijection f : N <-> Z as a 2-dimensional poset P_f where increasing 4-APs are 4-AP chains and decreasing 4-APs are 4-AP antichains"
  - to: order-type-hierarchy-hirose-saito
    rel: analogous_to
    note: "Mirsky rank layers partition Z into decreasing antichains, generalizing the order-type structure of the bijection"
  - to: kpt-fraisse-ordered-additive-ramsey
    rel: bridges
    note: "The 3-AP-preclosed forcing invariant constrains the boundary of each Mirsky rank layer"
  - to: random-permutation-rsk-concentration-bridge
    rel: bridges
    note: "Connects Mirsky-Dilworth chain/antichain layer decomposition of P_f directly to Greene-RSK Young diagram shape bounds sum lambda_i <= k * r_4(2R+1)"
---

# $2$-Dimensional Permutation Posets, Mirsky–Dilworth Rank Layers, and Additive Erdős–Szekeres

## Source Object & Known Theorems

Every linear ordering $\prec_f$ of $\mathbb{Z}$ paired with the standard integer order $<_{\mathbb{Z}}$ canonically defines a **2-dimensional partially ordered set** (Dushnik–Miller 1941, *Amer. J. Math.* 63):
$$P_f := (\mathbb{Z}, \sqsubseteq_f), \qquad x \sqsubseteq_f y \iff (x \le_{\mathbb{Z}} y \;\text{ and }\; x \preceq_f y).$$

Classical structural theorems on 2-dimensional posets and permutation graphs:
1. **Dushnik–Miller Theorem (1941):** A poset has **order dimension $\le 2$** if and only if it is the intersection of two linear orders (equivalently, its comparability graph is a permutation graph, and its incomparability graph is also a comparability graph!).
2. **Dilworth's Theorem (1950) & Mirsky's Dual Theorem (1971):**
   - In any poset with no chain of size $r + 1$, the elements partition into $r$ antichains via the **Mirsky height function** $h(x) = \max\{k : \exists\, x_1 \sqsubset x_2 \sqsubset \dots \sqsubset x_k = x\}$.
   - Dually, in any finite poset with no antichain of size $s + 1$, the elements partition into $s$ chains (giving the classic proof of the **Erdős–Szekeres Theorem**: every sequence of $rs + 1$ real numbers has an increasing subsequence of length $r+1$ or a decreasing subsequence of length $s+1$).
3. **Erdős–Szekeres Dichotomy for $\omega$-Bijections $f : \mathbb{N} \simeq \mathbb{Z}$:**
   In $P_f = (\mathbb{Z}, \sqsubseteq_f)$ for an order-type-$\omega$ bijection $f : \mathbb{N} \simeq \mathbb{Z}$:
   - Every element $x \in \mathbb{Z}$ has **infinitely many** elements $y >_{\mathbb{Z}} x$ with $y \succ_f x$ (so $P_f$ has **infinite chains**!), AND
   - Every element $x \in \mathbb{Z}$ has **infinitely many** elements $y <_{\mathbb{Z}} x$ with $y \succ_f x$ (so $P_f$ ALSO has **infinite antichains**!!).
   - **HOWEVER**, every element $x \in \mathbb{Z}$ has only **FINITELY MANY** $\sqsubseteq_f$-predecessors $\{y : y \le_{\mathbb{Z}} x \text{ and } y \preceq_f x\}$ (because $\{y : y \preceq_f x\}$ itself is finite!) — so **$P_f$ is well-founded (locally finite downward)**, and the **Mirsky height function $h_f : \mathbb{Z} \to \mathbb{Z}_{\ge 1}$ is WELL-DEFINED AND FINITE AT EVERY SINGLE INTEGER $x \in \mathbb{Z}$!!**

---

## Exact Functor / Translation to Erdős #195

### The Exact Poset Dictionary
Under the functor $f \mapsto P_f = (\mathbb{Z}, \sqsubseteq_f)$:
- An **increasing $4$-AP** ($a < a+d < a+2d < a+3d$ with $a \prec_f a+d \prec_f a+2d \prec_f a+3d$) is **precisely a $4$-AP CHAIN** in $P_f$!
- A **decreasing $4$-AP** ($a > a-d > a-2d > a-3d$ with $a \prec_f a-d \prec_f a-2d \prec_f a-3d$) is **precisely a $4$-AP ANTICHAIN** in $P_f$ (since for $x >_{\mathbb{Z}} y$, $x \prec_f y \iff x, y$ are $\sqsubseteq_f$-incomparable!!)!
- **Therefore, Erdős #195 asks:** Does every well-founded 2-dimensional poset $P_f$ (whose second linear extension has order type $\omega$) contain either a **$4$-AP chain** or a **$4$-AP antichain**?!

### The Mirsky–Antichain Layer Decomposition (Additive Ramsey Lift!)
Because $P_f$ is downward-finite, define for every $x \in \mathbb{Z}$ its **Mirsky height (longest increasing subsequence in $f$ ending at $x$)**:
$$h_f(x) := \max\big\{L \ge 1 : \exists\, x_1 <_{\mathbb{Z}} \dots <_{\mathbb{Z}} x_L = x \text{ with } x_1 \prec_f \dots \prec_f x_L\big\} \in \mathbb{Z}_{\ge 1},$$
and its **dual Mirsky co-height (longest decreasing subsequence in $f$ ending at $x$)**:
$$d_f(x) := \max\big\{L \ge 1 : \exists\, x_1 >_{\mathbb{Z}} \dots >_{\mathbb{Z}} x_L = x \text{ with } x_1 \prec_f \dots \prec_f x_L\big\} \in \mathbb{Z}_{\ge 1}.$$

Now partition $\mathbb{Z}$ into its **Mirsky antichain layers**:
$$A_r := \{x \in \mathbb{Z} : h_f(x) = r\} \qquad (r = 1, 2, 3, \dots).$$

**EXACT STRUCTURAL THEOREMS ON THE LAYERS $A_r$:**
1. **Every layer $A_r$ is strictly decreasing in $f$!**
   If $x, y \in A_r$ with $x \prec_f y$, then we CANNOT have $x <_{\mathbb{Z}} y$ (otherwise $h_f(y) \ge h_f(x) + 1 = r + 1$!), so we MUST have **$x >_{\mathbb{Z}} y$**!
   - **CONSEQUENCE (Szemerédi / Roth Killer on Every Layer $A_r$!!):**
     Because $A_r$ is strictly decreasing in arrival order, **ANY $4$-term arithmetic progression contained inside a single layer $A_r$ is AUTOMATICALLY a decreasing monotone $4$-AP in $f$!!**
     Therefore, if $f$ avoids monotone $4$-APs:
     $$\textbf{EVERY Mirsky layer } A_r \text{ MUST be } 4\textbf{-AP-free as a subset of } \mathbb{Z}!$$
     And by **Szemerédi's Theorem (1975)** (and Gowers's / Green–Tao's / Leng–Sah–Sawhney's quantitative bounds for $r_4(N)$!), **EVERY Mirsky layer $A_r$ MUST have upper Banach density $0$** (in fact, $|A_r \cap [-N, N]| \le N / \exp(c (\log \log N)^{c'})$)!
2. **Simultaneous Dual Layers $B_s = \{x \in \mathbb{Z} : d_f(x) = s\}$:**
   By exact sign-flip symmetry ($f \mapsto -f$), every dual layer $B_s$ is strictly increasing in $f$, so **EVERY dual layer $B_s$ MUST ALSO be $4$-AP-free** (hence density $0$)!
3. **The 2D Rank-Lattice Embedding $\Phi_f : \mathbb{Z} \hookrightarrow \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\ge 1}$:**
   Map every integer $x \in \mathbb{Z}$ to its **Mirsky-Erdős–Szekeres rank pair**:
   $$\Phi_f(x) := \big(h_f(x),\, d_f(x)\big) \in \mathbb{Z}_{\ge 1}^2!$$
   - **Injectivity!** If $x \prec_f y$, then either $x <_{\mathbb{Z}} y$ (forcing $h_f(y) \ge h_f(x) + 1$) OR $x >_{\mathbb{Z}} y$ (forcing $d_f(y) \ge d_f(x) + 1$). Hence **$\Phi_f : \mathbb{Z} \hookrightarrow \mathbb{Z}_{\ge 1}^2$ is ALWAYS INJECTIVE!**
   - **Monotonicity of $h_f$ along increasing $4$-APs:** A $4$-AP $(a, a+d, a+2d, a+3d)$ ($d > 0$) is increasing iff $h_f(a) < h_f(a+d) < h_f(a+2d) < h_f(a+3d)$? Wait: careful! $h_f(a) < h_f(a+d)$ is **NECESSARY** for $a \prec_f a+d$, NOT sufficient (since $h_f$ can jump up via a chain not containing $a$)!
   - **HOWEVER**, the **sufficient obstruction** is extraordinary:
     - **Every horizontal line $\{h = r\}$ is $4$-AP-free!**
     - **Every vertical line $\{d = s\}$ is $4$-AP-free!**
     - **Moreover, along ANY finite prefix $P_N = \{f(0), \dots, f(N-1)\}$:** Let $R(N) = \max_{x \in P_N} h_f(x)$ and $S(N) = \max_{x \in P_N} d_f(x)$. Because every layer $A_r \cap [-M, M]$ has size at most $r_4(2M+1)$ (the maximal $4$-AP-free subset of $[-M, M]$!), **pigeonhole over Mirsky layers** immediately proves a quantitative lower bound on the longest increasing subsequence in $[-M, M]$:
       $$R([-M, M]) \ge \frac{2M + 1}{r_4(2M + 1)} \to \infty \quad \text{AND} \quad S([-M, M]) \ge \frac{2M + 1}{r_4(2M + 1)} \to \infty!$$
     - **AND EVEN BETTER (3-AP-Free Mirsky Coloring!):** By **van der Waerden's Theorem**, NO finite union of $K$ Mirsky layers $\bigcup_{r=1}^K A_r$ can cover any interval of length $W(K, 4)$! More sharply: in ANY interval $[u, v]$ of length $L$, the function $h_f$ MUST take at least $L / r_4(L)$ distinct values — and **$h_f$ MUST oscillate** (cannot increase monotonically across 4 equally spaced points in the same arrival order!).

---

## Testable Prediction or Prototype Experiment

1. **Formalize the Mirsky Layer $4$-AP-Freeness Theorem in Lean 4 (`Erdos195/MirskyLayers.lean`):**
   - Define `mirskyHeight f x : ℕ` (length of longest strictly increasing subsequence of $f$ ending at $x$, well-defined since $\{y : f^{-1}(y) < f^{-1}(x)\}$ is finite!).
   - Prove with ZERO `sorry`:
     1. Every layer $A_r = \{x : h_f(x) = r\}$ is strictly decreasing under $f$.
     2. If $f$ avoids monotone $4$-APs, then every layer $A_r$ (and every dual layer $B_s$) contains **no $4$-term arithmetic progression**!
     3. The map $x \mapsto (h_f(x), d_f(x))$ is **injective** on $\mathbb{Z}$!
2. **Additive Erdős–Szekeres Diagnostic on Finite $4$-AP-Free Permutations (Python):**
   - Compute the exact $(h_f(x), d_f(x))$ point cloud for Kohlmeyer–Kruer's 4-AP-free permutations on $[1..N]$ and Adenwalla's 5-AP-free permutations on $[-N..N]$.
   - Measure the **maximum density** of any single Mirsky layer $A_r$ and the **additive correlation** between adjacent layers $A_r, A_{r+1}, A_{r+2}, A_{r+3}$!
   - **Crucial Test:** Does the **2-sided symmetry** of $\mathbb{Z}$ force the $2$-dimensional rank cloud $\{(h_f(x), d_f(x)) : x \in [-M, M]\}$ to have a *tighter* frontier curve than on $\mathbb{N}$ (where $d_f(x)$ is bounded on the left by $x$ itself: $d_f(x)$ can only use numbers $> x$, while $h_f(x) \le x + 1$!!)?
   - **WAIT A SECOND!! LOOK AT THAT ASYMMETRY BETWEEN $\mathbb{N}$ AND $\mathbb{Z}$ IN THE MIRSKY CLOUD!!**
     - On **$\mathbb{N}$**: for EVERY $x \in \mathbb{N}$, $h_f(x) \le x + 1$ (there are at most $x$ integers smaller than $x$!), while $d_f(x)$ can be arbitrarily large! So on $\mathbb{N}$, the Mirsky layers $A_r$ are **automatically empty below $r - 1$** ($A_r \subseteq [r-1, \infty)$)!
     - On **$\mathbb{Z}$**: EVERY Mirsky layer $A_r$ can extend infinitely to **$-\infty$** AND every dual layer $B_s$ can extend infinitely to **$+\infty$**! In particular, the **first layer $A_1$** (the running left-to-right minima of $f$!) is an infinite strictly decreasing sequence $a_1 > a_2 > a_3 > \dots \to -\infty$ that MUST be **$4$-AP-free**!

---

## Failure Modes / Obstructions

- **Van der Waerden Alone Gives Only Logarithmic / Weak Layer Growth:** Knowing that each layer $A_r$ is $4$-AP-free only forces $R([-M, M]) \ge (2M+1)/r_4(2M+1) \gg \exp(c(\log\log M)^{c'})$, which is far weaker than the $\sqrt{M}$ bound already guaranteed by ordinary Erdős–Szekeres (since $R \cdot S \ge 2M+1$)!
- **To Beat Erdős–Szekeres, You Must Couple Across Layers:** A monotone increasing $4$-AP sits across **four distinct layers** $A_{r_1}, A_{r_2}, A_{r_3}, A_{r_4}$ with $r_1 < r_2 < r_3 < r_4$ AND $x_1 \sqsubset_f x_2 \sqsubset_f x_3 \sqsubset_f x_4$. Merely forbidding $4$-APs *within* each layer $A_r$ ignores cross-layer chains; any proof of $k = 4$ via $P_f$ must exploit the **joint interaction** of $h_f$ and $d_f$ (e.g., via a **3-AP-free / Behrend-type** tension between $A_r$ and $B_s$, or linking $h_f$ directly to Martini's rank function!).

---

## Open Questions & Bridge Hooks

1. **Connection to Martini's Rank Function $T(r)$:** Compare the Mirsky height $h_f(x)$ and dual co-height $d_f(x)$ directly against Martini's rank function $T(r)$ and Márquez's `NoCross` invariant for Erdős #195! Does a bounded-height antichain decomposition refine `NoCross`?
2. **Additive Poset-Dimension Conjecture:** If a 2-dimensional downward-finite poset $P_f$ on $\mathbb{Z}$ has both all horizontal layers $A_r$ and all vertical layers $B_s$ $4$-AP-free, what is the tightest lower bound on $\max(h_f(x), d_f(x))$ for $x \in [-M, M]$?
