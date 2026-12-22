---
id: furstenberg-ergodic-ordered-recurrence-bridge
title: "Furstenberg Correspondence & Ordered Multiple Recurrence on the Shift Space of Bijections"
type: bridge
domain: dynamics
status: open
confidence: medium
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://doi.org/10.1007/BF02790335"
  - "https://doi.org/10.4007/annals.2005.161.397"
  - "https://arxiv.org/abs/math/0402192"
tags: [erdos-195, langlands-bridge, ergodic-theory, furstenberg-correspondence, host-kra, nilsystems, multiple-recurrence]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Maps m-block arrival partitions of f: N -> Z to shift-invariant measures on {1..m}^Z with zero ordered 4-tuple multiple recurrence"
  - to: gowers-u3-directional-step-norm-bridge
    rel: bridges
    note: "Host-Kra 2-step nilfactor Z_2 is the exact ergodic counterpart of the finitary Gowers U^3 inverse theorem"
  - to: continuous-measure-preserving-monotone-ap
    rel: analogous_to
    note: "Both translate monotone 4-AP avoidance into measure-theoretic dynamics, highlighting the sharp structural transition between k=4 and k=5"
---

# Furstenberg Correspondence & Ordered Multiple Recurrence on the Shift Space of Bijections

## Source Object & Known Theorems

1. **Furstenberg's Correspondence Principle & Multiple Recurrence (1977, *J. Analyse Math.*):** Any subset $E \subseteq \mathbb{Z}$ of positive upper Banach density $\delta > 0$ induces a measure-preserving system $(X, \mathcal{B}, \mu, T)$ and measurable set $A$ with $\mu(A) = \delta$ such that $\mu(A \cap T^{-d} A \cap \dots \cap T^{-(k-1)d} A)$ lower-bounds the asymptotic density of $k$-APs with step $d$ in $E$.
2. **Host–Kra Structure Theorem (2005, *Annals of Math.*):** For every ergodic system $(X, \mu, T)$, the multiple ergodic averages $\frac{1}{N}\sum_{d=1}^N \prod_{j=0}^{k-1} f_j(T^{jd} x)$ are controlled by the **$(k-2)$-step Host–Kra characteristic factor $Z_{k-2}(X)$**, which is an inverse limit of $(k-2)$-step nilsystems. In particular, **4-APs are governed by 2-step nilsystems $Z_2(X)$**.
3. **Bergelson–Host–Kra Optimal Recurrence Threshold (2005, *Invent. Math.*):** In every ergodic system, for any $\epsilon > 0$, there are syndetically many $d$ with $\mu(A \cap T^{-d}A \cap T^{-2d}A) \ge \mu(A)^3 - \epsilon$ and $\mu(A \cap T^{-d}A \cap T^{-2d}A \cap T^{-3d}A) \ge \mu(A)^4 - \epsilon$ — **WHEREAS FOR $k = 5$, THIS FAILS!** (There exist ergodic skew-product systems with Behrend-type sets where $\mu(\bigcap_{j=0}^4 T^{-jd} A)$ drops strictly below $\mu(A)^5$ for all $d \neq 0$!)

---

## Exact Functor / Translation to Erdős #195

### 1. Ordered Furstenberg Correspondence for Arrival-Time Partitions

Fix an integer $m \ge 4$ and a monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$. For each radius $R \ge 1$, partition $[-R, R]$ by arrival time $f^{-1}$ into $m$ consecutive quantile blocks $B_1^{(R)} \prec_f B_2^{(R)} \prec_f \dots \prec_f B_m^{(R)}$, each of size $\lfloor (2R+1)/m \rfloor$ (so each block has density $1/m$ inside $[-R, R]$).

Encode this partition as a coloring $c_R \in \Omega_m := \{1, \dots, m\}^{\mathbb{Z}}$ (setting $c_R(y) = j$ for $y \in B_j^{(R)}$, extended arbitrarily outside $[-R, R]$). Let $T : \Omega_m \to \Omega_m$ be the left shift $(T\omega)(n) = \omega(n+1)$.

By weak-* compactness of probability measures on $\Omega_m$, pass to a subsequence $R_s \to \infty$ so that the Cesàro-averaged empirical measures
$$\mu_s := \frac{1}{2R_s + 1} \sum_{n = -R_s}^{R_s} \delta_{T^n c_{R_s}}$$
converge weakly to a **$T$-invariant Borel probability measure** $\mu$ on $\Omega_m$. Let $E_j = \{\omega \in \Omega_m : \omega(0) = j\}$ ($j = 1, \dots, m$). Then:
1. $\Omega_m = \bigsqcup_{j=1}^m E_j$ with $\mu(E_j) = \frac{1}{m}$ for all $j = 1, \dots, m$;
2. **Exact Ordered-4-AP Vanishing Law:** For **every** strictly monotone quadruple $1 \le i_0 < i_1 < i_2 < i_3 \le m$ (or $i_0 > i_1 > i_2 > i_3$) and **every** $d \in \mathbb{Z} \setminus \{0\}$,
   $$\mu\bigl(E_{i_0} \cap T^{-d} E_{i_1} \cap T^{-2d} E_{i_2} \cap T^{-3d} E_{i_3}\bigr) = 0!!$$
   *(Proof: The set $E_{i_0} \cap T^{-d} E_{i_1} \cap T^{-2d} E_{i_2} \cap T^{-3d} E_{i_3}$ is clopen in $\Omega_m$. If it had positive $\mu$-measure, it would have positive $\mu_s$-measure for large $s$, producing $n \in [-R_s, R_s]$ with $n + j d \in B_{i_j}^{(R_s)}$ — an explicit monotone 4-AP in $f$!)*

### 2. Zero-Uniformity Collapse onto the 2-Step Host–Kra Factor $Z_2$

For each $j$, write $\mathbf{1}_{E_j} = \mathbb{E}[\mathbf{1}_{E_j} \mid Z_2] + g_j$, where $g_j \perp Z_2$ (zero Host–Kra $U^3$-seminorm: $\|g_j\|_{U^3(\mu)} = 0$). By the Host–Kra structure theorem, for EVERY $i_0 < i_1 < i_2 < i_3$:
$$0 = \lim_{N \to \infty} \frac{1}{N} \sum_{d=1}^N \mu\bigl(E_{i_0} \cap T^{-d} E_{i_1} \cap T^{-2d} E_{i_2} \cap T^{-3d} E_{i_3}\bigr) = \lim_{N \to \infty} \frac{1}{N} \sum_{d=1}^N \int \prod_{r=0}^3 \mathbb{E}[\mathbf{1}_{E_{i_r}} \mid Z_2](T^{rd} x)\, d\mu(x).$$
**Sharp Structural Consequence:**
- **Weak-Mixing No-Go:** $(\Omega_m, \mu, T)$ CANNOT be weakly mixing (if $Z_2$ were trivial, the right-hand side would equal $(1/m)^4 > 0$, immediate contradiction!).
- **No-Uniform-Component Conjecture:** Take $m \to \infty$ (lifting to the continuous order-function space $[0,1]^{\mathbb{Z}}$!). Does exact vanishing for *all* $i_0 < i_1 < i_2 < i_3$ force every ergodic component of $\mu$ to be **almost surely measurable with respect to $Z_2$** (a pure 2-step pro-nilsystem, with ZERO Bernoulli/weak-mixing entropy)?!
- **The $k=4$ vs. $k=5$ Ergodic Resonance:** The fact that Bergelson–Host–Kra's $\delta^k$ recurrence holds for $k = 3, 4$ and **breaks for the first time at $k = 5$** is a striking Langlands-style parallel to Adenwalla's $k \le 4$ upper bound! Crucially, in our problem the 4 sets $E_{i_0}, E_{i_1}, E_{i_2}, E_{i_3}$ are **distinct** (off-diagonal recurrence), and on the **Kronecker / 2-adic odometer factor $\mathbb{Z}_2$**, Adenwalla's 5-AP-free bijection achieves zero ordered 5-tuple recurrence by arranging 5 classes on $\mathbb{Z}_2$. Can ANY ergodic 2-step nilsystem $Z_2$ support a partition into $m$ equal sets $E_1, \dots, E_m$ with zero ordered 4-tuple recurrence for ALL $d \neq 0$ (not just on average, and compatible with order-type-$\omega$ nesting)?

---

## Testable Prediction or Prototype Experiment

1. **Empirical Shift-Space Spectrum (Python):** For Adenwalla's 5-AP-free bijection on $\mathbb{Z}$ and Ho's 4-AP-free bijection on $\mathbb{N}$, extract $c_R \in \{1, \dots, m\}^{[-R, R]}$ for $m = 4, 8, 16$, $R = 4000$.
   - Compute the discrete Fourier power spectrum $|\hat{\mathbf{1}}_{E_j}(\xi)|^2$ (measuring projection onto the Kronecker factor $Z_1$) and the $2$-step Heisenberg/quadratic correlation (measuring $Z_2 \setminus Z_1$).
   - Verify whether $\sum_{\xi} |\hat{\mathbf{1}}_{E_j}(\xi)|^2$ is concentrated on dyadic rationals $\xi = a/2^k$ (the $2$-adic odometer $Z_1 = \mathbb{Z}_2$!).
2. **Nilsystem & Torus Obstruction Search:** Test algebraically and numerically what the exact threshold $m_0(\mathbb{T})$ is for an equal-measure $m$-partition $E_1, \dots, E_m$ of the circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (or the 3D Heisenberg nilmanifold $\mathrm{Heis}(\mathbb{R})/\mathrm{Heis}(\mathbb{Z})$) to satisfy $\mu(E_{i_0} \cap T^{-d}E_{i_1} \cap T^{-2d}E_{i_2} \cap T^{-3d}E_{i_3}) = 0$ for all $1 \le i_0 < i_1 < i_2 < i_3 \le m$ and all $d \neq 0$!
   - **Exact $m = 4$ Torus Counterexample (Verified!):** Setting $E_1 = [0, 1/4)$, $E_2 = [1/4, 1/2)$, $E_4 = [1/2, 3/4)$, $E_3 = [3/4, 1)$ on $\mathbb{T}$ yields **ZERO** measure of both $(1,2,3,4)$ and $(4,3,2,1)$ 4-APs! *(Proof: $x \in [0, 1/4)$ and $x + \beta \in [1/4, 1/2) \pmod 1$ forces $\beta \in (0, 1/2)$; then $x + 2\beta \in [3/4, 1)$ implies $x + 3\beta = (x + 2\beta) + \beta < 1 + 1/2 = 1.5$, which can NEVER reach $[1.5, 1.75) \equiv E_4 \pmod 1$! By $\beta \mapsto -\beta$, $(4,3,2,1)$ also has measure zero!)*
   - **Sharp Phase-2 Question:** Does an equal-measure $m$-partition of $\mathbb{T}$ avoiding all monotone ordered 4-APs exist for arbitrarily large $m$, OR is there a **finite torus threshold $m_0(\mathbb{T})$** (e.g., $m_0 \le 8$ or $m_0 \le 12$) above which EVERY equal-measure partition of $\mathbb{T}$ has strictly positive ordered 4-AP measure?! (Compare to Axenovich–Fon-Der-Flaass / Conlon–Fox–Sudakov rainbow thresholds in [[rainbow-ordered-4ap-block-dichotomy]]!)

---

## Failure Modes & Obstructions

- **Non-Ergodic / Trivial-Shift Escape:** A sequence of partitions $c_R$ that assigns $[-R, -R/2) \to 1$, $[0, R/2) \to 2$, $[-R/2, 0) \to 3$, $[R/2, R] \to 4$ converges weakly to the **identity shift** ($T = \mathrm{id}$ on 4 fixed points $\{1^\infty, 2^\infty, 3^\infty, 4^\infty\}$), where $E_1, E_2, E_3, E_4$ are $T$-invariant and trivially have zero cross-class recurrence. To rule out the trivial $T = \mathrm{id}$ limit, one must couple the limit with internal 4-AP avoidance inside each macroscopic interval or use scale-invariant coset averaging.
- **Exact $m = 4$ Kronecker Escape:** As proved above, even an *ergodic* irrational rotation on $\mathbb{T}$ admits a $4$-interval partition avoiding $(E_1, E_2, E_3, E_4)$ and $(E_4, E_3, E_2, E_1)$ 4-APs! Thus any Kronecker/Host–Kra obstruction must use $m \ge 5$ (or the full continuous $[0,1]$-valued limit $m \to \infty$!).

---

## Open Questions & Bridge Hooks

- **Torus Ordered-4-AP Threshold $m_0(\mathbb{T})$:** Does there exist a finite $m_0$ such that EVERY $m$-partition of $\mathbb{T}$ into equal-measure sets ($m \ge m_0$) has strictly positive $\sum_{i_0 < i_1 < i_2 < i_3} \int_{\mathbb{T}^2} \prod_{r=0}^3 \mathbf{1}_{E_{i_r}}(x + r\beta)\,dx\,d\beta > 0$? If YES, then NO ergodic limit of a 4-AP-free bijection can have a non-trivial connected Kronecker factor $\mathbb{T}$ — forcing its $Z_1$ factor to be **purely profinite ($\widehat{\mathbb{Z}}$)**!
- **Finitary Gowers $U^3$ Counterpart:** See [[gowers-u3-directional-step-norm-bridge]] for the quantitative finitary version without passing to non-ergodic limits.
