---
id: flag-sign-pincer-fork3-exact-rational-34708
title: "Outward Sign-Pincer 6-AP, Union-Tail Fork-3, and Exact Rational Q-Certificate (3.4708)"
type: experiment
domain: additive-combinatorics
status: proven
confidence: high
author: track-flag-sdp
created: 2026-12-22
sources: []
tags: [erdos-195, flag-algebras, linear-programming, exact-rational-certificate, sign-pincer, fork-3, martini-bounds]
edges:
  - to: martini-2026-rank-growth-bounds
    rel: analogous_to
    note: "Extends Martini 1D shifted-harmonic LP with Outward Sign-Pincer 6-AP and Union-Tail Fork-3 cuts to exact Q LB 3.4708023376"
  - to: flag-algebra-sdp-rank-certificates
    rel: tests
    note: "First zero-float exact rational dual certificate from Corridor V beating 2+sqrt(2) and Martini v1.0.0 3.4515"
  - to: spectral-hypergraph-3ap-transition-bridge
    rel: bridges
    note: "Translates 6-term Pincer 2-cycle obstruction into the unconditional 1D harmonic cut nu(x>1/3)+nu(x>3/5)<=3/2"
  - to: erdos-195-problem
    rel: implies
    note: "Proves limsup T_f(r)/r >= 3.4708023376 unconditionally via 40 exact rational dual rows"
  - to: sat-wave3-interleaved-twin-nogo-and-minimax-limsup
    rel: bridges
    note: "Compares exact rational 40-row flag-LP dual bound limsup T_f(r)/r >= 3.4708 (Outward Sign-Pincer + Fork-3) against coset-averaged minimax RC2 MaxSAT bound >= 2.96552"
---
# Exact Rational 40-Row Dual Certificate ($\limsup T_f(r)/r \ge 3.4708$) via Outward Sign-Pincer 6-APs & Union-Tail Fork-3

## Headline Result

Using a **100% zero-float exact rational ($\mathbb{Q}$) verifier** (`195/lab/flag_sdp/exp10_exact_rational_certificate.py`, exported to `195/lab/flag_sdp/exact_rational_cert.json`), we prove unconditionally for **every** monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$:
$$\limsup_{r \to \infty} \frac{T_f(r)}{r} \;\ge\; \frac{25408443023\dots}{73206251903\dots} \;=\; \mathbf{3.4708023376\dots}$$
using **ONLY 40 active 1D harmonic exclusion rows** (strictly beating $2 + \sqrt{2} \approx 3.414214$ by $+0.056589$ and strictly beating Martini's v1.0.0 1D Lean certificate `uncondCertR5 = 3.4515` by $+0.019302$, without 2D multiscale potentials!).

### Active Dual Basis Breakdown (`exact_rational_cert.json`, $B = 473$ adaptive bins)
| Family | Active Rows | Role |
|---|---:|---|
| `orig_123` (`(0, 1, 2, 3)`) | 1 | Base origin 4-AP (`y = 183/551`, `beta = 1`) |
| `ap4_3term` (Straddling `(-a, b, a+2b, 2a+3b)`) | 28 | Martini `F3a`-style 3-threshold exclusions (`beta = 2`) |
| **`fork3_46914` (Union-Tail Fork-3)** | **3** | Interlocking `(0,2,4,6)+(0,3,6,9)+(-1,4,9,14)` (`beta = 3`) |
| **`fork3_gen` (General Union-Tail Fork-3)** | **1** | Asymmetric wing `t1 = 10/7, t2 = 3/2` (`beta = 4`) |
| **`sign_pincer_6ap` (NEW Outward Sign-Pincer 6-AP)** | **7** | Pairs `(1,1), (2,3), (3,4), (3,5), (4,5), (5,6), (5,7)` (`y(1,1) = 208/1485`, `beta = 3/2`) |

---

## Four Exact Lean-4-Ready Structural Theorems

### 1. Outward Sign-Pincer 6-AP Theorem (`sign_pincer_6ap`, 5 lines!)
For **any** coprime positive integers $a, b$, consider the 6-AP straddling $0$:
$$\bigl(-3a - 2b,\; -2a - b,\; -a,\; b,\; a + 2b,\; 2a + 3b\bigr) \cdot t + j.$$
Because $f^{-1}$ is strictly antisymmetric (cannot have both $f^{-1}(z_{-a}) < f^{-1}(z_b)$ and $f^{-1}(z_b) < f^{-1}(z_{-a})$), avoiding the two outer 4-APs $(-3a-2b, -2a-b, -a, b)$ and $(-a, b, a+2b, 2a+3b)$ makes it **impossible** to satisfy both $p(z_{-a}) < p(z_{-2a-b}) < p(z_{-3a-2b})$ and $p(z_b) < p(z_{a+2b}) < p(z_{2a+3b})$ simultaneously!
Averaging via Universal Shifted Harmonic Averaging yields, for all $u_L \in (\frac{a}{2a+b}, 1]$ and $u_R \in (\frac{b}{a+2b}, 1]$:
$$\nu\!\left(\frac{a}{2a+b} < x \le u_L\right) + \nu\!\left(x > \frac{2a+b}{3a+2b} u_L\right) + \nu\!\left(\frac{b}{a+2b} < x \le u_R\right) + \nu\!\left(x > \frac{a+2b}{2a+3b} u_R\right) \;\le\; 3.$$
- **Symmetric Special Case ($a = b = 1, u_L = u_R = 1$):**
  $$\nu\!\left(x > \frac{1}{3}\right) + \nu\!\left(x > \frac{3}{5}\right) \;\le\; \frac{3}{2}.$$
  This single 5-line inequality rules out **every** pure symmetric staircase $p(z) = \lambda^{\lfloor \log_\lambda |z| \rfloor}$ with $\lambda < 5$ (forcing $\mathbb{E}[2/x] = \frac{2(\lambda-1)}{\ln \lambda} \ge \frac{8}{\ln 5} \approx 4.97$ on symmetric staircases!) and carries heavy dual weight `y = 208/1485` in our `3.4708` certificate!

### 2. Union-Tail Fork-3 Theorem (`fork3_46914` & `fork3_gen`, 4 lines!)
On the interlocking 7-point configuration `(-1, 2, 3, 4, 6, 9, 14)` combining `(0, 2, 4, 6)`, `(0, 3, 6, 9)`, and `(-1, 4, 9, 14)`:
Whenever $x(6) \in (2/3, u_P]$, `(0, 2, 4, 6)` forces $x(4) \le 1/2$ and `(0, 3, 6, 9)` forces $x(9) \le \frac{2}{3} u_P$. Taking the **union with the forbidden upper tails** $(1/2, 1]$ and $(\frac{2}{3} u_P, 1]$ keeps the inequality strictly 4-term while annihilating the 2-atom extremizer $\frac{1}{2}\delta_{\sqrt{2}-1} + \frac{1}{2}\delta_1$ by a full $+0.5$ margin:
$$\nu\!\left(\frac{2}{3} < x \le u_P\right) + \nu\!\left(\left(\frac{1}{4}, u_4\right] \cup \left(\frac{1}{2}, 1\right]\right) + \nu\!\left(\left(\frac{4}{9} u_4, u_9\right] \cup \left(\frac{2}{3} u_P, 1\right]\right) + \nu\!\left(x > \frac{9}{14} u_9\right) \;\le\; 3.$$

### 3. Exact Injective-Rank Normalization $\tilde{x}(z)$ (Zero Ties!)
Setting $\tilde{x}(z) := \frac{\max(f^{-1}(z), 1)}{C |z|} \in (0, 1]$ (for any $C > \limsup T_f(r)/r$ and $|z| \ge R_0$) satisfies the 1-line harmonic bijection bound $\sum_{z \in \mathrm{Zbox}(N)} \frac{1}{\max(f^{-1}(z), 1)} \le H_{2N}$, yielding the exact credit bound $\mathbb{E}[2/\tilde{x}] \le C$ with **strict order equivalence** $f^{-1}(a) < f^{-1}(b) \iff |a|\tilde{x}(a) < |b|\tilde{x}(b)$ (zero radius-rank ties, and $\tilde{x}(z) \le x(z)$ pointwise!).

### 4. Exact Weighted-Radius Credit Inequality (Peak-to-Average Recovery!)
Multiplying $E_f(r) \le (C - 2) r$ by any nonnegative weight $\phi(r) \ge 0$ before summing over $r$ yields
$$\sum_{r = R_0}^{N} \frac{\phi(r)}{r(r+1)}\,\#\{z : |z| > r,\, p_f(z) \le r\} \;\le\; (C - 2)\sum_{r=R_0}^{N} \frac{\phi(r)}{r+1},$$
passing in the scaling limit to $2\int_1^\infty \mathbb{P}(x(r) \in A,\, x(\alpha r) \le 1/\alpha)\, d\alpha \le (C - 2)\nu(A)$. Unlike unweighted Credit Telescoping ($\phi \equiv 1$), this detects the jump-boundary peak of $E_f(r)/r$, lifting the pure $\lambda=3$ staircase from $3.641 \to 6.000$ and $\frac{1}{2}\delta_{1/2} + \frac{1}{2}\delta_1$ from $3.000 \to 4.000$.
