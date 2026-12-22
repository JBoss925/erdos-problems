---
id: permuton-singular-ap-functional-bridge
title: "Permuton Scaling Limits & Singular Codimension-2 Monotone 4-AP Functionals"
type: bridge
domain: probability
status: open
confidence: high
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/1106.1200"
  - "https://arxiv.org/abs/1202.2750"
  - "https://arxiv.org/abs/math/0401190"
tags: [erdos-195, langlands-bridge, permutons, quasirandom-permutations, singular-functional, profinite-lift]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Lifts finite windows of f: N -> Z to permutons and proves classical weak convergence misses singular 4-AP functionals unless lifted to profinite fibers"
  - to: continuous-measure-preserving-monotone-ap
    rel: bridges
    note: "Evaluates the continuous monotone 4-AP density functional Lambda_4 on deterministic permutons supported on graphs of measure-preserving bijections"
  - to: flag-algebra-sdp-rank-certificates
    rel: depends_on
    note: "Permutons are the analytic duals of permutation flag algebra homomorphisms; arithmetic refinement requires adding affine incidence data"
---

# Permuton Scaling Limits & Singular Codimension-2 Monotone 4-AP Functionals

## Source Object & Known Theorems

1. **Permuton Limit Theory (Hoppen–Kohayakawa–Moreira–Ráth–Sampaio, 2013, *JCTA*):** A **permuton** is a Borel probability measure $\mu$ on $[0,1]^2$ with uniform Lebesgue marginals ($\mu(A \times [0,1]) = \mu([0,1] \times A) = \lambda(A)$). A sequence of permutations $(\sigma_n)$ converges in pattern densities $t(\tau, \sigma_n)$ for all $\tau$ iff its empirical measures $\mu_{\sigma_n}$ converge weakly to a unique permuton $\mu$.
2. **Král–Pikhurko Quasirandomness Theorem (2013, *GAFA*):** A sequence of permutations converges to the uniform (quasirandom) permuton $\lambda_{[0,1]^2}$ if and only if the densities of all $24$ four-point patterns converge to $1/24$ ($S_4$ is quasirandom-forcing).
3. **Cooper's Quasirandomness via Arithmetic Progressions (2004, *JCTA*):** Quasirandomness of permutations is equivalent to uniform discrepancy over products of intervals and arithmetic progressions (connecting permutation limits to additive discrepancy).

---

## Exact Functor / Translation to Erdős #195

### 1. Rescaled Window Permutons & $\sigma$-Finite Measure Lift

For a bijection $f : \mathbb{N} \simeq \mathbb{Z}$ and radius $R \ge 1$, let $T = T_f(R) = \max_{|y| \le R} f^{-1}(y)$. There are **two canonical scaling lifts**:

- **Compressed Window Permuton $\mu_R$ on $[0,1]^2$:** Map each $y \in [-R, R]$ to $\bigl(\frac{\mathrm{rank}_R(f^{-1}(y))}{2R+1},\, \frac{y+R}{2R}\bigr) \in [0,1]^2$ with mass $\frac{1}{2R+1}$ (uniform marginals!).
- **Uncompressed Prefix-Envelope Measure $\tilde{\mu}_R$ on $[0,1] \times \mathbb{R}$:** Map each $n \in \{0, \dots, T\}$ to $\bigl(\frac{n}{T},\, \frac{f(n)}{R}\bigr)$ with mass $\frac{1}{T+1}$. Here the $x$-marginal is uniform on $[0,1]$, while the $y$-marginal restricted to $[-1, 1]$ has density $\frac{2R}{T_f(R)} \le \frac{2}{3.6563} \approx 0.547$ (by Martini's bound!) — meaning **at least $45.3\%$ of the mass MUST spill outside $[-1, 1]$** along the $\limsup$ subsequence!

### 2. The Singular Monotone $k$-AP Density Functional $\Lambda_k(\mu)$

For an absolutely continuous permuton $\mu(dx, dy) = \rho(x, y)\,dx\,dy$, define the **continuous monotone $k$-AP density**:
$$\Lambda_k(\mu) := \int_{0 < x_1 < \dots < x_k < 1} \int_{\mathbb{R}} \int_{\mathbb{R} \setminus \{0\}} \prod_{j=0}^{k-1} \rho(x_{j+1}, y + j d)\, dd\, dy\, dx_1 \cdots dx_k.$$
For the uniform (quasirandom) permuton $\rho \equiv 1$, an exact calculation gives:
$$\Lambda_4(\lambda_{[0,1]^2}) = \frac{1}{4!} \cdot 2 \int_0^1 \frac{1 - y}{3}\, dy = \frac{1}{24} \cdot \frac{1}{3} = \frac{1}{72} > 0.$$

### 3. Proven Obstruction: Discontinuity of $\Lambda_4$ Under Classical Weak Convergence

**Proposition (Weak-Limit Blindness):** *$\Lambda_3$ and $\Lambda_4$ are NOT continuous under weak convergence of permutons.*

**Exact Proof:** Let $\sigma_m \in S_{2^m}$ be the **bit-reversal (DEGS parity-splitting) permutation** on $\{0, \dots, 2^m - 1\}$. Every $\sigma_m$ contains **zero monotone 3-APs** (hence zero monotone 4-APs), so $\Lambda_4^{\text{disc}}(\sigma_m) = 0$ for every $m \ge 1$. Yet every dyadic square $[a/2^r, (a+1)/2^r] \times [b/2^s, (b+1)/2^s]$ contains exactly $2^{m-r-s}$ points of $\Gamma_{\sigma_m}$ for all $m \ge r+s$, hence
$$\mu_{\sigma_m} \xrightharpoonup{\;w\;} \lambda_{[0,1]^2}, \qquad \text{while } 0 = \lim_{m \to \infty} \Lambda_4^{\text{disc}}(\sigma_m) < \Lambda_4(\lambda_{[0,1]^2}) = \frac{1}{72}.$$
**Why this happens mathematically:** The arithmetic condition $y_3 = 2y_2 - y_1,\, y_4 = 3y_2 - 2y_1$ is a **codimension-2 singular hypersurface** in $[0,1]^4$. High-frequency modular (2-adic) oscillations average out to Lebesgue measure weakly, yet destroy all codimension-2 additive coincidences!

### 4. The Langlands Upgrade: Profinite / Adelic Permutons on $[0,1] \times (\mathbb{R} \times \widehat{\mathbb{Z}})$

To restore continuity of $\Lambda_4$, lift $\mathbb{Z}$ diagonally into its **adelic completion** $\mathbb{R} \times \widehat{\mathbb{Z}}$ (or at least $[-1, 1] \times \mathbb{Z}_2 \times \mathbb{Z}_3$). Define a **profinite permuton** as a probability measure $\hat{\mu}$ on $[0,1] \times ([0,1] \times \widehat{\mathbb{Z}})$ whose marginals are $\lambda_{[0,1]}$ and $\lambda_{[0,1]} \otimes m_{\widehat{\mathbb{Z}}}$ (Haar measure on $\widehat{\mathbb{Z}}$).
- For bit-reversal $\sigma_m$, the profinite permuton $\hat{\mu}$ is **NOT** product measure: its $x$-coordinate is **rigidly locked** to the $2$-adic fiber $y_2 \in \mathbb{Z}_2$ via the Monna map $x = \Phi_2(y_2)$!
- **Structural Prediction:** Any weak-* limit $\hat{\mu}$ of a monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ MUST fail to be product measure on $[0,1] \times ([0,1] \times \widehat{\mathbb{Z}})$ — either its **Archimedean shadow** $\mu$ on $[0,1]^2$ is already non-uniform (forced if $\Lambda_4(\mu) = 0$ macroscopically, or by Martini's spilled mass in $\tilde{\mu}_R$), OR its **non-Archimedean fibers** over $\widehat{\mathbb{Z}}$ carry rigid modular correlations!

---

## Testable Prediction or Prototype Experiment

1. **Archimedean vs. 2-Adic Permuton Tomography (Python):** Plot the $32 \times 32$ empirical permuton $\mu_R$ AND its conditional mod-$2$, mod-$4$, mod-$3$ fiber heatmaps for:
   - Adenwalla's 5-AP-free bijection on $\mathbb{Z}$ ($R = 5000$),
   - Ho's 4-AP-free bijection on $\mathbb{N}$ ($R = 5000$),
   - SAT-discovered 4-AP-free permutations of $[-R, R]$ ($R = 30, 50$).
2. **Test Král–Pikhurko 4-Pattern Vector:** Compute the 24-dimensional 4-pattern density vector $t(\tau, \mu_R)$ ($\tau \in S_4$) and its $L^2$-distance from $(1/24, \dots, 1/24)$. Check whether 4-AP-free permutations of $[-R, R]$ stay bounded away from quasirandomness in $S_4$ or approach $\lambda_{[0,1]^2}$ while hiding structure in $\mathbb{Z}_2$/$\mathbb{Z}_3$ fibers!

---

## Failure Modes & Obstructions

- **Pure Archimedean Permuton Blindness:** Any theorem proving $\Lambda_4(\mu) > 0$ for all *smooth* permutons $\mu$ cannot directly refute $k = 3$ on $\mathbb{Z}$, because discrete bijections can hide 4-AP avoidance inside $\widehat{\mathbb{Z}}$ fibers (as bit-reversal does on $[1..2^m]$).
- **Zero-Density Tails:** In the uncompressed lift $\tilde{\mu}_R$, if $T_f(R)/R \to \infty$ (superlinear rank growth), the mass inside $[-1, 1]$ vanishes as $R \to \infty$, requiring a non-linear rescaling of the $y$-axis (e.g., $\log|y|$ or $y / M(T)$) to obtain a non-degenerate limit measure.

---

## Open Questions & Bridge Hooks

- **Continuous Collapse:** What if we forbid the $\widehat{\mathbb{Z}}$ escape hatch altogether by asking for a *genuine* Lebesgue-measure-preserving bijection $f : [0, \infty) \to \mathbb{R}$? See [[continuous-measure-preserving-monotone-ap]].
- **Coset Equidistribution Tension:** By [[additive-energy-self-similar-density-increment]], if $\underline{\tau}^* < \infty$, near-extremal bijections MUST have *uniform* $\widehat{\mathbb{Z}}$ marginals at covering times — directly colliding with the profinite escape hatch above!
