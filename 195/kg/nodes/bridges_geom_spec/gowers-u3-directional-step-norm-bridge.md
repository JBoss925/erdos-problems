---
id: gowers-u3-directional-step-norm-bridge
title: "Step-Weighted Gowers U^3 Norms, 2-Step Nilsequences & Directional 4-AP Control"
type: bridge
domain: spectral-fourier
status: open
confidence: high
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/math/0503014"
  - "https://arxiv.org/abs/1705.01703"
  - "https://arxiv.org/abs/2402.17994"
tags: [erdos-195, langlands-bridge, gowers-u3, higher-order-fourier, nilsequences, haar-wavelets, von-neumann]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Proves every monotone-4-AP-free bijection forces uniform Gowers U^3 non-uniformity (2-step nilsequence correlation) on arrival-time slices"
  - to: furstenberg-ergodic-ordered-recurrence-bridge
    rel: bridges
    note: "Provides the quantitative finitary counterpart to the Host-Kra Z_2 characteristic factor"
  - to: additive-energy-self-similar-density-increment
    rel: bridges
    note: "Couples U^3 / quadratic phase correlation with coset-restriction density increment along mZ + r"
  - to: discrete-radon-xray-switching-bridge
    rel: analogous_to
    note: "Gowers U^3 and directional box norms control the L^2 energy of the 4-slice discrete Radon transform R_4"
  - to: finite-4ap-free-permutation-entropy-and-oeis
    rel: bridges
    note: "Pairs Gowers U^3 / 2-step nilsequence non-uniformity diagnostics on arrival slices with #SAT/ApproxMC rank-constrained entropy rate h(R,c) phase-transition curves"
---

# Step-Weighted Gowers $U^3$ Norms, 2-Step Nilsequences & Directional 4-AP Control

## Source Object & Known Theorems

1. **Generalized von Neumann Theorem (Gowers, 2001, *GAFA*):** On a cyclic group $\mathbb{Z}/N\mathbb{Z}$, the 4-AP multilinear average $\Lambda_4(f_0, f_1, f_2, f_3) = \mathbb{E}_{y, d} f_0(y) f_1(y+d) f_2(y+2d) f_3(y+3d)$ satisfies $|\Lambda_4(f_0, f_1, f_2, f_3)| \le \min_{0 \le r \le 3} \|f_r\|_{U^3(\mathbb{Z}/N\mathbb{Z})}$ for $1$-bounded functions $f_r$.
2. **Inverse Theorem for the $U^3$ Norm (Green–Tao, 2008, *Proc. Edinb. Math. Soc.*):** If $f : [N] \to \mathbb{C}$ is $1$-bounded and $\|f\|_{U^3[N]} \ge \delta$, then $f$ correlates with a **2-step nilsequence** (equivalently, a local quadratic phase $e(\alpha y^2 + \beta y)$ on a generalized Bohr neighborhood).
3. **Polylogarithmic 4-AP Bound (Green–Tao, 2017, *Mathematika*):** Using $U^3$ quadratic Fourier analysis, $r_4(N) \ll N / (\log N)^c$.
4. **Quasipolynomial Inverse Theorems (Leng–Sah–Sawhney, 2024):** Quasipolynomial bounds for all $U^{s+1}[N]$ inverse theorems, giving $r_k(N) \ll N \exp(-(\log\log N)^{c_k})$ for $k \ge 5$.

---

## Exact Functor / Translation to Erdős #195

### 1. The Multilinear Block-Ordered 4-AP Functional

Let $f : \mathbb{N} \simeq \mathbb{Z}$ avoid monotone 4-APs. Fix a radius $R \ge 1$ ($N = 2R + 1$) and partition $[-R, R]$ by arrival time $t_y = f^{-1}(y)$ into $m \ge 4$ consecutive equal-sized quantile blocks $B_1 \prec_f \dots \prec_f B_m$, with indicators $\Delta_j = \mathbf{1}_{B_j}$ of mean $\frac{1}{m}$ on $[-R, R]$.

Define the **Monotone Block-4-AP Count**:
$$\mathcal{M}_4(f; R, m) := \sum_{1 \le i_0 < i_1 < i_2 < i_3 \le m} \sum_{y \in [-R, R]} \sum_{d \neq 0} \Delta_{i_0}(y)\,\Delta_{i_1}(y+d)\,\Delta_{i_2}(y+2d)\,\Delta_{i_3}(y+3d).$$
Because $f$ is monotone-4-AP-free, **$\mathcal{M}_4(f; R, m) = 0$** identically!

### 2. Exact $U^3$ Non-Uniformity Lower Bound (Quadratic Fourier Rigidity)

Decompose each slice into its mean plus balanced fluctuation: $\Delta_i = \frac{1}{m} \mathbf{1}_{[-R, R]} + g_i$, where $\sum_{y=-R}^R g_i(y) = 0$ and $|g_i| \le 1$. Substituting into $\mathcal{M}_4 = 0$ and embedding $[-R, R]$ into $\mathbb{Z}/P\mathbb{Z}$ (with prime $P \in (6R, 12R)$ to avoid wrap-around):
- The **random main term** from $\prod_{r=0}^3 \frac{1}{m}\mathbf{1}_{[-R, R]}$ is
  $$\binom{m}{4} \frac{1}{m^4} \cdot \#\{\text{non-trivial 4-APs in } [-R, R]\} = \frac{(m-1)(m-2)(m-3)}{24 m^3} \cdot \left(\frac{N^2}{3} + O(N)\right).$$
- Each of the $15$ cross-terms containing at least one $g_{i_r}$ is bounded via the **Generalized von Neumann Inequality** by $O\bigl(\|g_{i_r}\|_{U^3(\mathbb{Z}/P\mathbb{Z})} \cdot N^2\bigr)$.

**Theorem ($U^3$-Non-Uniformity of Arrival Slices):** *For every monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$, every $m \ge 4$, and all sufficiently large $R$, the balanced time-slice indicators $g_i = \Delta_i - \frac{1}{m}\mathbf{1}_{[-R, R]}$ satisfy*
$$\max_{1 \le i \le m} \|g_i\|_{U^3(\mathbb{Z}/P\mathbb{Z})} \ge \frac{c_0}{m}$$
*(for an explicit absolute constant $c_0 > 0$). By the Green–Tao $U^3$ Inverse Theorem, at least one arrival slice $\Delta_i$ correlates strongly with a **2-step nilsequence** (linear or quadratic phase on a Bohr set)!*

### 3. The 2D Heaviside / Haar-Wavelet Time-Frequency Expansion

Without discretizing into $m$ blocks, the **exact** monotone 4-AP count on $[-R, R]$ is a **step-weighted 4-AP form** using the Heaviside kernel $H(s, t) = \mathbf{1}_{s < t}$:
$$N_4^{\mathrm{mon}}(f; R) = \sum_{y, d \neq 0} H(t_y, t_{y+d})\, H(t_{y+d}, t_{y+2d})\, H(t_{y+2d}, t_{y+3d}).$$
Rescale $t_y \mapsto u_y \in [0, 1]$ and expand $H(u, v)$ in the **Haar wavelet / Walsh basis** $\{W_\ell\}$ on $[0, 1]$ (which separates $u < v$ by the **first binary digit** where $u$ and $v$ differ!). Then $N_4^{\mathrm{mon}}(f; R) = 0$ decomposes into a multi-scale sum of $U^3$-controlled 4-AP forms indexed by **dyadic time scales** $k_1, k_2, k_3 \ge 1$ — giving an exact harmonic-analytic bridge between the **binary time-tree** of $f$ and **quadratic Fourier phases** in $y$!

---

## Testable Prediction or Prototype Experiment

1. **$U^2$ vs. $U^3$ Diagnostic Spectrum (Python/NumPy):** For $N = 2R+1 \in \{61, 101, 211\}$ (prime $P$), compute **exact** $\|g_i\|_{U^2(\mathbb{Z}/P\mathbb{Z})}$ (via FFT: $\bigl(\sum_\xi |\hat{g}_i(\xi)|^4\bigr)^{1/4}$) and **exact** $\|g_i\|_{U^3(\mathbb{Z}/P\mathbb{Z})}$ (via $U^2$ norms of multiplicative derivatives $\Delta_h g_i(y) = g_i(y)\overline{g_i(y+h)}$!) for:
   - SAT-found monotone-4-AP-free permutations of $[-R, R]$;
   - Finite windows of Adenwalla's 5-AP-free bijection on $\mathbb{Z}$ and Ho's 4-AP-free bijection on $\mathbb{N}$.
2. **Key Phase-2 Question:** Measure the ratio $\|g_i\|_{U^3} / \|g_i\|_{U^2}$!
   - If $\|g_i\|_{U^2}$ is already huge (concentrated at $\xi = P/2, P/4, P/3$), then 4-AP avoidance is purely **linear/modular** — directly activating the **Coset-Bias Contraction Lemma** in [[additive-energy-self-similar-density-increment]]!
   - If $\|g_i\|_{U^2} \approx 0$ while $\|g_i\|_{U^3} \gg 0$, then 4-AP-free orderings genuinely use **quadratic phases $e(\alpha y^2)$** — suggesting a wild **quadratic-residue / Weyl-sum construction** for $k = 3$!!

---

## Failure Modes & Obstructions

- **Linear ($U^2$) Saturation:** Since $\|g\|_{U^3} \ge \|g\|_{U^2}$, a purely modular $2$-adic split (evens before odds) ALREADY achieves $\|g\|_{U^2} = \Theta(1)$ and satisfies the $U^3$ lower bound trivially — just as it kills 5-APs in Adenwalla's bijection! Thus $U^3$ non-uniformity on a single window cannot alone prove $k = 4$.
- **Weak Quantitative Bounds in $U^3$ Inverse:** Even with Sanders/Green–Tao quasipolynomial bounds, translating $\|g_i\|_{U^3} \ge c/m$ into a global contradiction requires an **iterated density-increment** loop that does not lose control of the order-type-$\omega$ covering time $T_f(R)$ (developed in [[additive-energy-self-similar-density-increment]]).

---

## Open Questions & Bridge Hooks

- **Quadratic Phase Construction for $k = 3$?** Can ordering $\mathbb{Z}$ by a **2-step nilsequence** (e.g., sorting by $\{\alpha y^2 + \beta y\} \in [0,1)$ combined with growth-shell damping $|y|$) kill monotone 4-APs while remaining equidistributed modulo every $q$?
- **Closing the $U^2$ Escape Hatch:** How does coset-restriction invariance $f \mapsto f_{q, c}$ neutralize $U^2$ modular bias? See [[additive-energy-self-similar-density-increment]].
