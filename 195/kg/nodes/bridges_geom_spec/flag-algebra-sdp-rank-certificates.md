---
id: flag-algebra-sdp-rank-certificates
title: "Ordered-Arithmetic Flag Algebras, Razborov SDP & Automated Martini Rank Certificates"
type: bridge
domain: spectral-fourier
status: open
confidence: high
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://doi.org/10.2178/jsl/1203350785"
  - "https://arxiv.org/abs/1305.5122"
  - "https://erdosproblemaday.com/problem/195"
tags: [erdos-195, langlands-bridge, flag-algebras, razborov-sdp, rational-certificates, martini-rank, lean-4]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Lifts Martini's linear rank certificates T(r)/r >= 3.6563 to an Affine-Ordered Flag Algebra SDP with exact Lean-verifiable rational PSD matrices"
  - to: permuton-singular-ap-functional-bridge
    rel: bridges
    note: "Adds affine incidence structure and binary prefix tags to permutation flag algebras to restore sensitivity to codimension-2 4-APs"
  - to: rainbow-ordered-4ap-block-dichotomy
    rel: depends_on
    note: "Incorporates multi-block prefix closure constraints as linear equalities/inequalities inside the flag-algebra cone"
  - to: additive-energy-self-similar-density-increment
    rel: bridges
    note: "Coupling flag SDP with Case-C mod-q equidistribution tests whether linear rank growth T(r)/r < inf is infeasible"
  - to: sat-smt-transducer-and-window-synthesis
    rel: bridges
    note: "Pairs Razborov PSD/SDP affine-template certificates (targeting T(r)/r > 4) with Track A pairwise-precedence multi-scale cut SAT/LRAT refutation"
  - to: skolemized-pi01-rank-trees
    rel: bridges
    note: "Inverse-coordinate Pi^0_1 rank trees T_g^inv provide the formal compactness bridge turning finite-radius SDP/SAT rank bounds into global refutations of T_f(r) <= g(r)"
  - to: lopez-sanz-2026-finite-cut-packing
    rel: bridges
    note: "Incorporates Lopez Sanz's Omega(r) disjoint tail-3-AP packing across finite cuts as additional linear/PSD constraints in the affine-ordered prefix flag algebra"
---

# Ordered-Arithmetic Flag Algebras, Razborov SDP & Automated Martini Rank Certificates

## Source Object & Known Theorems

1. **Razborov's Flag Algebra Calculus (2007, *J. Symbolic Logic*):** Converts asymptotic extremal density inequalities on discrete structures into finite-dimensional **semidefinite programs (SDPs)** via Cauchy–Schwarz positivity $\llbracket v_\theta^T Q v_\theta \rrbracket \ge 0$ ($Q \succeq 0$) over rooted $\theta$-flags.
2. **Permutation Flag Algebras (Balogh–Hu–Lidický–Pikhurko, 2015; Král–Pikhurko, 2013):** Established sharp asymptotic minimum/maximum densities for 4-point permutation patterns and proved $S_4$ forces quasirandomness.
3. **Formalized Rational Flag Certificates (e.g., $K_4^-$ Turán density $2/7$ in Lean 4):** Floating-point SDP dual matrices $Q \succeq 0$ can be rounded to exact rational Cholesky/LDL$^T$ decompositions, yielding 100% kernel-checked Lean 4 proofs.
4. **Martini's Rank Certificate for Erdős #195 (Dec 2026):** Proved $\limsup_{r \to \infty} T_f(r)/r \ge 3.6563$ in Lean 4 (and $\ge 3.7386$ on paper) using finite rational certificates bounding prefix-covering density.

---

## Exact Functor / Translation to Erdős #195

Classical permutation flag algebras ONLY record relative order ($\pi \in S_m$), making them blind to arithmetic progressions (as proven via bit-reversal in [[permuton-singular-ap-functional-bridge]]). To capture Erdős #195 exactly, we construct the **Affine-Ordered Prefix Flag Algebra $\mathcal{A}_{\mathrm{AP}}^{\mathrm{pref}}$**.

### 1. Objects: Tagged Affine-Ordered Templates

Fix an integer template grid $G_M$ — either a 1D progression template $G_M = \{0, 1, \dots, M-1\}$ (e.g., $M = 5, 6, 7$) or a 2D affine grid $G_{3 \times 3} = \{0, 1, 2\}^2$. For a bijection $f : \mathbb{N} \simeq \mathbb{Z}$ and covering time $T = T_f(R)$ (with prefix $P_T = \{f(0), \dots, f(T)\} \supseteq [-R, R]$):

For each affine embedding $\iota_{a, d}(x) = a + d x$ ($d \ge 1$) of $G_M$ into a surrounding window $[-L R, L R]$ (with $L \ge 2$):
- Record the **relative arrival order** $\sigma \in S_M$ of $\{f^{-1}(a + d x) : x \in G_M\}$;
- Record the **prefix-membership tag** $b \in \{0, 1\}^{G_M}$ where $b(x) = \mathbf{1}_{a + dx \in P_T}$, AND the **core-interval tag** $c \in \{0, 1\}^{G_M}$ where $c(x) = \mathbf{1}_{|a + dx| \le R}$.

Let $\mathcal{T}_M$ be the finite set of all valid triples $(\sigma, b, c)$ satisfying:
1. **No Monotone 4-AP:** For every 4-AP $\{x_0, x_1, x_2, x_3\} \subseteq G_M$, $\sigma(x_0), \sigma(x_1), \sigma(x_2), \sigma(x_3)$ is NOT strictly monotone.
2. **Prefix Monotonicity:** Whenever $b(x) = 1$ and $b(y) = 0$, we MUST have $\sigma(x) < \sigma(y)$ (every placed element arrives before every unplaced element!).
3. **Core Coverage:** $c(x) = 1 \implies b(x) = 1$ (since $[-R, R] \subseteq P_T$!).

### 2. The Exact Martini Rank Objective & Linear/SDP Constraints

Average the indicator of $(\sigma, b, c)$ over all $(a, d)$ in a scaled box $(a, d) \in \Omega(R, L)$ to obtain an empirical probability distribution $p \in \Delta(\mathcal{T}_M)$:

- **Linear Objective (Martini's $T_f(R)/R$):** The average of $b(x)$ over the box $[-LR, LR]$ is $\frac{|P_T \cap [-LR, LR]|}{2LR + 1} \le \frac{T_f(R) + 1}{2LR + 1}$, while the average of $c(x)$ is $\frac{1}{L}$. Thus minimizing $p(b(x) = 1) \cdot 2L$ directly computes a **rigorous asymptotic lower bound on $\limsup_{R \to \infty} T_f(R)/R$**!
- **Affine Marginal Consistency (Exact Linear Equalities):**
  - **Sub-template Shift Invariance:** Restricting $G_M = \{0, \dots, M-1\}$ to $\{0, \dots, M-2\}$ vs. $\{1, \dots, M-1\}$ must agree up to $O(1/R)$ boundary terms (which are tracked explicitly via the known geometric distribution of $c(x)$!).
  - **Dilation Invariance ($d \mapsto 2d$):** On $M = 7$, restricting $\{0, 1, 2, 3, 4, 5, 6\}$ to $\{0, 2, 4, 6\}$ produces the exact same 4-AP distribution as $\{0, 1, 2, 3\}$ restricted to even steps!
  - **Reflection Symmetry ($d \mapsto -d$):** Reversing $G_M$ preserves the distribution of $(c, b, \sigma)$!
- **Razborov PSD Inequalities ($\llbracket v_\theta^T Q v_\theta \rrbracket \ge 0$):**
  Fix a rooted **type $\theta$** — for example:
  - Type $\theta_2$: a placed pair $\{x_0, x_1\}$ with $b(x_0) = b(x_1) = 1$ and $x_0 \prec x_1$;
  - Type $\theta_3$: a monotone 3-AP $\{x_0, x_1, x_2\}$ (which forces $b(x_3) = 1$ and $x_3 \prec x_2$!).
  For any vector $v_\theta$ of $\theta$-flags (ways to extend $\theta$ to a larger affine configuration inside $G_M$ or $G_{3\times 3}$) and ANY positive semidefinite matrix $Q \succeq 0$, the averaged quadratic form $\sum_{\tau \in \mathcal{T}_M} \alpha_\tau(Q)\, p(\tau) \ge 0$ is a valid inequality!

### 3. Why SDP Strictly Dominates Martini's Linear Certificate

Every linear/double-counting bound on $T(r)/r$ corresponds to setting $Q = 0$ (pure LP dual over $\mathcal{T}_M$). Turning on $Q \succeq 0$ automatically discovers **nonlinear Cauchy–Schwarz correlations** (e.g., variance of the number of placed 3-AP extensions per element $y$, or cross-correlations between $+d$ and $-d$ extensions anchored at the same $y$!). Better yet:
- If the SDP optimum **diverges** (or becomes infeasible at finite $M$ under the linear-growth ansatz $T(R)/R \le C$), that yields a **computer-verified proof of superlinear growth $\limsup T(r)/r \ge C$** (or even $k = 4$ if coupled with an unbounded-window scaling!).
- If the SDP optimum **plateaus** at a finite constant $C^*$, the **primal optimal distribution $p^*$** reveals the exact local statistical fingerprint of a candidate 4-AP-free bijection (guiding Phase 2 constructions for $k = 3$)!

---

## Testable Prediction or Prototype Experiment

1. **Prototype Affine-Ordered Flag LP/SDP (Python + `scipy.optimize.linprog` / `cvxpy`):**
   - Start with $M = 5$ (only $5! = 120$ orderings, even fewer after pruning monotone 4-APs and enforcing prefix monotonicity — $\le 500$ valid tagged templates!) and $L = 3, 4, 5$.
   - First run the pure **LP** to verify it reproduces/beats Martini's $3.6563 / 3.7386$ lower bound on $T(r)/r$.
   - Next turn on **Razborov PSD blocks** on rooted types $\theta_1$ (single point) and $\theta_2$ (ordered pair $\{0, 1\}$), and push to $M = 6$ ($6! = 720$ orderings) and $M = 7$ (with $d \mapsto 2d$ dilation coupling!).
2. **Exact Rational Certificate Export to Lean 4:** Round the optimal dual multipliers + PSD Cholesky factors to $\mathbb{Q}$ and verify strict positivity via exact rational arithmetic, ready for one-shot Lean 4 formalization!

---

## Failure Modes & Obstructions

- **Boundary-Leakage Sensitivity:** Unlike closed graphs or periodic $\mathbb{Z}/N\mathbb{Z}$, the covering core $[-R, R]$ sits inside the infinite line $\mathbb{Z}$. The SDP MUST carefully model the spatial coordinate $a/R \in [-L, L]$ (discretizing $a/R$ into $K$ spatial bins $I_1, \dots, I_K$!) so that $c(x) = \mathbf{1}_{|a+dx| \le R}$ is exact rather than approximate! *(Discretizing $a/R$ into $K$ spatial bins turns this into a **Spatial-Affine Flag SDP**, which directly generalizes Martini's piecewise-constant density functions!)*
- **Finite-Window Feasibility:** For any fixed finite window $[-LR, LR]$, a finite monotone-4-AP-free ordering of $[-LR, LR]$ exists (e.g., bit-reversal) with $T_f(R) = 2LR$, so the SDP at fixed $L$ can never yield a lower bound exceeding $2L$. Thus one must sweep $L = 3, 4, 6, 8, 10$ (or take the continuous spatial limit $K \to \infty$ on $\mathbb{R}$) to test whether the lower bound grows unboundedly with $L$!

---

## Open Questions & Bridge Hooks

- **Spatial-Density Continuum Limit ($K \to \infty$):** What is the exact **continuous variational problem** obtained as the spatial bin resolution $K \to \infty$ of the Affine-Ordered Flag SDP? Does its Euler–Lagrange equation admit an analytic lower bound pushing Martini's $3.7386$ past $4.0$ (or to $\infty$)?
- **Adding Coset Equidistribution:** Coupling this SDP with the mod-$q$ equidistribution constraints of [[additive-energy-self-similar-density-increment]] directly tests whether Case C ($\underline{\tau}^* < \infty$) is feasible!
