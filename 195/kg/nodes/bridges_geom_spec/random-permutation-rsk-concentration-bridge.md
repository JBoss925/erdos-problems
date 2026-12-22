---
id: random-permutation-rsk-concentration-bridge
title: "RSK Young Tableaux, Vershik–Kerov Limit Shapes & Probabilistic Thresholds for Monotone 4-APs"
type: concept
domain: probability
status: open
confidence: medium
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/math/9810105"
  - "https://doi.org/10.1016/0001-8708(77)90030-5"
  - "https://eudml.org/doc/205570"
tags: [erdos-195, langlands-bridge, rsk-correspondence, young-tableaux, vershik-kerov, random-permutations, tracy-widom]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Maps finite window restrictions pi_R of f: N -> Z via RSK to Young diagrams whose row/column sums obey Greene's theorem + r_4(N) bounds"
  - to: geom-grid-class-obstruction
    rel: bridges
    note: "RSK row/column statistics directly quantify monotone-curve cover numbers and 2D dominance poset geometry"
  - to: permuton-singular-ap-functional-bridge
    rel: analogous_to
    note: "Compares random permutation baseline (E[monotone 4-APs] = n^2/72, Vershik-Kerov shape) against bit-reversal square compression and 4-AP-free windows"
---

# RSK Young Tableaux, Vershik–Kerov Limit Shapes & Probabilistic Thresholds for Monotone 4-APs

## Source Object & Known Theorems

1. **Erdős–Szekeres Theorem (1935) & Greene's Theorem (1974):** Via the Robinson–Schensted–Knuth (RSK) correspondence $\pi \mapsto (P(\pi), Q(\pi))$ of shape $\lambda(\pi) = (\lambda_1 \ge \lambda_2 \ge \dots)$, for every $k \ge 1$:
   - $\lambda_1 + \dots + \lambda_k$ equals the maximum cardinality of a union of $k$ **increasing** subsequences of $\pi$;
   - $\lambda'_1 + \dots + \lambda'_k$ (conjugate columns) equals the maximum cardinality of a union of $k$ **decreasing** subsequences of $\pi$.
   In particular, $\lambda_1(\pi) \cdot \lambda'_1(\pi) \ge n$.
2. **Logan–Shepp (1977) & Vershik–Kerov (1977):** For a uniform random permutation $\pi \in S_n$, $\lambda_1(\pi)/\sqrt{n} \to 2$ in probability, and the rescaled Young diagram converges to the universal $\Omega$-limit shape.
3. **Baik–Deift–Johansson (1999, *JAMS*):** Fluctuations of $\lambda_1(\pi)$ around $2\sqrt{n}$ converge at scale $n^{1/6}$ to the **Tracy–Widom GUE distribution $F_2$**.
4. **DEGS Finite Avoidance Count (Davis–Entringer–Graham–Simmons, 1977):** The number $M_3(n)$ of monotone-3-AP-free permutations of $[n]$ satisfies $M_3(n) \ge 2^{n-1}$ (via recursive parity-splitting: $M_3(2n) \ge M_3(n)^2$, since placing all evens before all odds kills every cross-parity monotone 3-AP and 4-AP!).

---

## Exact Functor / Translation to Erdős #195

### 1. Random Baseline & Super-Exponential Large Deviation

For a uniform random permutation $\pi \in S_n$, there are $\frac{n^2}{2(k-1)} + O(n)$ $k$-term arithmetic progressions in $\{1, \dots, n\}$, each appearing monotonically with probability $\frac{2}{k!}$. For $k = 4$:
$$\mathbb{E}_{\pi \sim \mathrm{Unif}(S_n)}\bigl[\#\text{monotone 4-APs in } \pi\bigr] = \frac{n^2}{6} \cdot \frac{2}{24} + O(n) = \frac{n^2}{72} + O(n).$$
Because the expected count scales as $\Theta(n^2)$ while the log-cardinality of $S_n$ is only $\log(n!) = n \log n$, avoiding all monotone 4-APs is an **extreme large-deviation event** in $S_n$: the random baseline is destroyed by $\Theta(n^2)$ obstructions, forcing any surviving permutation $\pi \in \mathcal{F}_4([-R, R])$ to lie in an exponentially rare structured pocket (yet still exponentially large in absolute size: $M_4(n) \ge M_3(n) \ge 2^{n-1}$!).

### 2. Greene–RSK Spectral Bounds from Green–Tao $r_4(N)$

Apply RSK to the finite restriction $\pi_R \in S_{2R+1}$ of $f : \mathbb{N} \simeq \mathbb{Z}$ on $[-R, R]$. Because every increasing or decreasing subsequence of $\pi_R$ is a 4-AP-free subset of $[-R, R]$, **Greene's theorem** gives an exact bound on **every** partial sum of rows AND columns of the Young diagram $\lambda(\pi_R)$:
$$\sum_{i=1}^k \lambda_i(\pi_R) \;\le\; k \cdot r_4(2R+1), \qquad \sum_{j=1}^k \lambda'_j(\pi_R) \;\le\; k \cdot r_4(2R+1) \qquad (\forall k \ge 1).$$
Consequently, the **Durfee square size** $d(\pi_R)$ (largest $d$ with $\lambda_d \ge d$) and the **rank / number of rows** $\ell(\lambda(\pi_R))$ satisfy:
$$\min\bigl(\ell(\lambda(\pi_R)),\, \ell(\lambda'(\pi_R))\bigr) \;\ge\; \frac{2R+1}{r_4(2R+1)} \gg (\log R)^c.$$

### 3. The Bit-Reversal Square Compression Benchmark

Contrast the two canonical scaling regimes for $\lambda(\pi)$ on $n = 2^m$ elements:
- **Uniform random $\pi \in S_n$:** Vershik–Kerov $\Omega$-curve with $\lambda_1 \approx 2\sqrt{n}$ and $\lambda'_1 \approx 2\sqrt{n}$ (packed with $\approx n^2/72$ monotone 4-APs!).
- **Bit-reversal (DEGS 3-AP-free) $\sigma_m \in S_{2^m}$:** Every increasing or decreasing subsequence has length at most $2^{\lceil m/2 \rceil} \approx \sqrt{n}$, so its RSK Young diagram is an **exact Erdős–Szekeres square** $\sqrt{n} \times \sqrt{n}$ — compressed by a full factor of $2$ in both axes relative to Vershik–Kerov!

**Structural Hypothesis (RSK Compression & Two-Ray Bimodality):** Test whether monotone-4-AP-free windows $\pi_R$ of infinite bijections $f : \mathbb{N} \simeq \mathbb{Z}$ exhibit **strict RSK compression** ($\lambda_1(\pi_R) / \sqrt{2R+1} < 2$, approaching the $\sqrt{n} \times \sqrt{n}$ square like bit-reversal) OR exhibit a **two-ray bimodal shape** when decomposing $P(\pi_R)$ along positive ($y > 0$) and negative ($y < 0$) entries!

---

## Testable Prediction or Prototype Experiment

1. **RSK Limit-Shape Tomography (Python):** Implement exact $O(n \log n)$ Schensted insertion and compute the full Young diagram $\lambda(\pi_R)$ (plus $\lambda_1/\sqrt{n}$, $\lambda'_1/\sqrt{n}$, Durfee square $d/\sqrt{n}$, and $L^1$-distance to the Vershik–Kerov $\Omega$-curve vs. the $\sqrt{n}\times\sqrt{n}$ square) for:
   - Bit-reversal $\sigma_m$ ($n = 256, 1024, 4096$),
   - Adenwalla's 5-AP-free bijection on $[-R, R]$ ($R = 500, 2000$),
   - Ho's 4-AP-free bijection on $[1, R]$ ($R = 500, 2000$),
   - SAT-discovered monotone-4-AP-free permutations of $[-R, R]$ ($R = 20, 40, 60$).
2. **Second-Moment / Janson Threshold Test:** Compare the empirical **pair-correlation** of monotone 4-APs in random permutations conditioned on matching the RSK shape of $\pi_R$ — testing how much of 4-AP avoidance is captured by RSK shape alone vs. arithmetic phase locking!

---

## Failure Modes & Obstructions

- **Order-Only Invariance of RSK:** RSK depends solely on the relative order of $\pi_R$, not on arithmetic differences $y_2 - y_1 = y_3 - y_2$. A uniformly random permutation conditioned to have square RSK shape $\sqrt{n} \times \sqrt{n}$ still contains $\Theta(n^2)$ monotone 4-APs! Thus RSK shape is a **structural diagnostic and Greene-duality tool** rather than a standalone obstruction to $k = 3$.
- **Parity-Splitting Entropy:** Because $M_4(2n) \ge M_4(n)^2$ already guarantees exponentially many finite monotone-4-AP-free permutations of $[-R, R]$, simple first-moment / probabilistic counting on finite intervals cannot prove $k = 4$; any probabilistic/container proof MUST incorporate the **global order-type-$\omega$ nesting** $P_0 \subset P_1 \subset \dots$ across all scales simultaneously.

---

## Open Questions & Bridge Hooks

- **Additive RSK?** Is there an **arithmetic-weighted version of RSK** (or Schensted bumping weighted by $2$-adic valuation $v_2(y_i - y_j)$) that tracks *both* monotonicity and arithmetic-progression avoidance simultaneously?
- **Monotone-Curve Cover:** See [[geom-grid-class-obstruction]] for how Greene's theorem couples $\lambda(\pi_R)$ with monotone curve decompositions of $\Gamma_f$.
