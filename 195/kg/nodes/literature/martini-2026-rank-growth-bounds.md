---
id: martini-2026-rank-growth-bounds
title: "Martini (Dec 2026, Lean 4): Symmetric Rank-Growth Bounds limsup T(r)/r >= 3.6563 (Lean) and 3.7386 (Dual LP)"
type: theorem
domain: additive-combinatorics
status: formalized
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://erdosproblemaday.com/submission/mzs8b5"
  - "https://github.com/rolottr/erdos-195-rank-growth"
tags: [erdos-195, lean4, rank-growth, cover-time, credit-telescoping, harmonic-averaging, dual-lp]
edges:
  - to: erdos-195-problem
    rel: implies
    note: "Proves unconditionally that every hypothetical 4-AP-free bijection f : N -> Z satisfies limsup T(r)/r >= 3.6563 (Lean 4) and >= 3.7386 (paper + exact Q cert)"
  - to: lopez-sanz-2026-finite-cut-packing
    rel: analogous_to
    note: "Both study the symmetric cover-time function T(r) = max_{|z|<=r} f^{-1}(z); Martini bounds T(r)/r from below, while Lopez Sanz shows polynomial T(r) forces Omega(r) disjoint tail 3-APs"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: analogous_to
    note: "Martini bounds macroscopic cover-time T(r)/r, whereas Roma-Shem Theorem C and Alex Lopez bound pointwise pairwise lag ratios |f(i)| <= lambda |f(j)| + K"
---

# Nicolas Fernando Martini (Dec 2026): Rank-Growth Lower Bounds for 4-AP-Free Bijections of $\mathbb{Z}$

**Citation:** Nicolas Fernando Martini, *Rank-growth lower bounds for monotone 4-AP-free permutations of $\mathbb{Z}$*, `github.com/rolottr/erdos-195-rank-growth` (v1.1.0, Dec 18, 2026; `erdosproblemaday.com/submission/mzs8b5`, `VERIFIED` Dec 19, 2026 in Lean 4.34.1 / Mathlib v4.34.1, zero `sorry`/`native_decide`, standard axioms only).

## Exact Definition of the Rank-Growth Function $T(r)$

For any one-sided bijection $f : \mathbb{N} \simeq \mathbb{Z}$, define the **symmetric occurrence-time / rank-growth function**
$$T_{\mathbb{Z}}(f, r) := \max_{|z| \le r} f^{-1}(z),$$
the last index at which an integer of $[-r, r]$ first appears. (In Lean: `T_Z f r = (Finset.Icc (-r) r).sup f.symm`.)

Since $[-r, r]$ contains $2r + 1$ distinct integers occupying indices in $\{0, \dots, T_{\mathbb{Z}}(f, r)\}$, trivial pigeonhole gives $T_{\mathbb{Z}}(f, r) \ge 2r$ for **every** bijection (`two_mul_le_T_Z`). Define the **excess cover time** $E_f(r) := T_{\mathbb{Z}}(f, r) - 2r \ge 0$, the **radius-rank**
$$p_f(z) := \min\{r \in \mathbb{N} : f^{-1}(z) \le T_{\mathbb{Z}}(f, r)\} \in [0, |z|],$$
and the **normalized radius** $x(z) := \max(p_f(z), 1)/|z| \in (0, 1]$ for $z \neq 0$.

Key monotonicity bridge: if $p_f(a) < p_f(b)$, then $f^{-1}(a) \le T_{\mathbb{Z}}(f, p_f(a)) < f^{-1}(b)$ by minimality of $p_f(b)$. Thus any strictly increasing chain $p_f(a) < p_f(a+d) < p_f(a+2d) < p_f(a+3d)$ ($d \neq 0$) forces a monotone 4-AP!

## Verified Lower Bounds on $\limsup_{r \to \infty} T_{\mathbb{Z}}(f, r)/r$

For **every** bijection $f : \mathbb{N} \simeq \mathbb{Z}$ avoiding monotone 4-APs (with **no** density, limit, or regularity hypothesis):

| Tier / Theorem | Lower Bound on $\limsup T(r)/r$ | Verification Status |
|---|---|---|
| Trivial pigeonhole (`two_mul_le_T_Z`) | $2$ | Lean 4 kernel |
| Elementary `F1(1)` (`erdos_195_rank_growth_ge_three`) | $3$ | Lean 4 kernel |
| v1.0.0 `uncondCertR5` (`erdos_195_rank_growth_ge_6903_2000`) | $6903/2000 = 3.4515 > 2 + \sqrt{2}$ | Lean 4 kernel (28-row cert) |
| **v1.1.0 MultiScale (`erdos_195_rank_growth_ge_36563_10000`)** | **$36563/10000 = 3.6563$** | **Lean 4 kernel (multiscale 2D cert)** |
| Paper Theorem 2 (`cert_multiscale_b_r5.json`) | $> 3.7386045480$ | Paper transfer thm + exact $\mathbb{Q}$ replay (79,794 rows) |
| Unclaimed later cert (`data/attempt_14_cert.json`) | $> 3.7537326836$ | Exact $\mathbb{Q}$ replay only (12 families) |

*(Note: $2 + \sqrt{2} \approx 3.4142$ was an internal development milestone, not a previously published barrier!)*

## Core Proof Machinery (Where $3.6563$ and $3.7386$ Come From)

1. **Lemma 2.1 (Exact Credit Telescoping):** Writing $\mathrm{Zbox}(N) = [-N, N] \setminus \{0\}$ and $H_N = \sum_{k=1}^N 1/k$:
   $$\sum_{z \in \mathrm{Zbox}(N)} \frac{1}{|z|}\left(\frac{1}{x(z)} - 1\right) = \sum_{z \in \mathrm{Zbox}(N)} \left(\frac{1}{\max(p_f(z), 1)} - \frac{1}{|z|}\right) \;\le\; \sum_{r=1}^N \frac{E_f(r)}{r^2}.$$
   *Proof:* The set $S_r = \{z : |z| > r,\, p_f(z) \le r\}$ is disjoint from $[-r, r]$ yet lies in $f([0, T(r)])$, so $|S_r| \le T(r) + 1 - (2r + 1) = E_f(r)$; telescoping $m_z^{-1} - |z|^{-1} \le \sum_{r=m_z}^{|z|-1} r^{-2}$ and exchanging sums is exact!

2. **Dual LP Framework:** Any pointwise inequality
   $$V \;\le\; 2\left(\frac{1}{x} - 1\right) + \sum_i y_i g_i(x) \qquad (x \in (0, 1],\; y_i \ge 0)$$
   paired with harmonic exclusion bounds $\sum_{z \in \mathrm{Zbox}(N)} g_i(x(z))/|z| \le 2\beta_i H_N + C_i$ forces $\sum_{r=1}^N E_f(r)/r^2 \ge (V - \sum_i y_i \beta_i) H_N - O(1)$, immediately giving
   $$\limsup_{r \to \infty} \frac{T_{\mathbb{Z}}(f, r)}{r} \;\ge\; 2 + V - \sum_i y_i \beta_i!$$

3. **Lemma 3.1 (Universal Shifted Harmonic Averaging):** To eliminate congruence bias (such as parity) unconditionally without assuming limiting densities, averaging over all residues $0 \le j < L$ ($c \mid L$) gives:
   $$\sum_{z \in \mathrm{Zbox}(N)} \frac{\varphi(z)}{|z|} \;\le\; 2L + \frac{1}{L}\sum_{j=0}^{L-1}\sum_{t=1}^N \frac{\varphi(ct + j) + \varphi(-(ct+j))}{t}.$$

4. **Pointwise 4-AP Exclusion Families:**
   - **Warm-up ($q = 3$):** Using $2 \le 2(x^{-1}-1) + \mathbf{1}_{x > 1/2} + \mathbf{1}_{x > 2/3}$ and the shifted 4-AP $\sigma(-r, m-r, 2m-r, 3m-r)$, one cannot have both $x(\sigma(2m-r)) > 1/2$ and $x(\sigma(3m-r)) > 2/3$, giving $\limsup T(r)/r \ge 3$.
   - **`F3a_strict` (Prop. 4.1):** For $0 < q < p < 2q$ ($\theta = p/q \in (1, 2)$), the shifted 4-AP $\sigma(-(p-q)t+j,\, qt+j,\, (p+q)t+j,\, (2p+q)t+j)$ forbids all three thresholds $x(z_1) > r_2$, $x(z_2) \in (f_3, U_3)$, $x(z_3) > f_4$ simultaneously, yielding $\sum g(x(z))/|z| \le 4 H_N + C$.
   - **`ChainT1` (Prop. 4.3), `AP4`, `Fork6`, `Glue` (MultiScale v1.1.0):** Odd-cycle frustration chains across powers $(m^k, n^k)$ and two-dimensional multiscale potentials yield the Lean-verified $3.6563$ and 12-family paper bound $3.7386$.

## Critical Clarification: Does $\limsup T(r)/r > 4$ (or $\infty$) Force $k = 4$?

**NO!!** As Martini explicitly emphasizes in `README.md`:
1. **No finite threshold (nor even $\limsup T(r)/r = \infty$!) forces a contradiction on $\mathbb{Z}$!** Any bijection $f : \mathbb{N} \simeq \mathbb{Z}$ can have arbitrarily fast-growing cover time $T(r)$ (indeed, [[ho-2026-four-ap-free-nat]]'s genuine 4-AP-free bijection on $\mathbb{N}_0$ already has **hyper-exponential / super-polynomial** cover time $T_{\mathbb{N}}(r)$!).
2. If $k(\mathbb{Z}) = 4$ (no 4-AP-free bijection exists), Martini's theorem holds **vacuously** (`erdos_195_rank_growth_of_four_eq_sSup`). Conversely, refuting the bound for any $q$ would prove $k = 3$ (`sSup_le_three_of_not_rank_growth`).
3. **Method Ceiling:** A finite relaxation of Martini's current 12 cut families has an atomic feasible solution of value **$\approx 3.81$**, so single-variable / 2D harmonic credit-LP inequalities of this type cannot even push $\limsup T(r)/r$ to $\infty$, let alone prove $k = 4$.

## Open Questions & Bridge Hooks

- **What Martini's Bound DOES Rule Out:** Any hypothetical 4-AP-free bijection of $\mathbb{Z}$ must repeatedly delay some small integer in $[-r, r]$ until **at least position $3.6563 r$** (almost double the $2r$ pigeonhole minimum!). In particular, no tight balanced enumeration (like Adenwalla's 5-AP-free powers-of-8 shells, which have $T(r)/r$ bounded in $[2, 16]$? Wait: Adenwalla's $X_i$ fills $[-8^i, 8^i-1]$ completely at step $2 \cdot 8^i$, so $T(8^i)/8^i = 2$, while right at $r = 8^{i-1}$ it takes until $2 \cdot 8^i = 16r$!) can avoid the harmonic credit penalty.
- **Bridge to `lopez-sanz-2026-finite-cut-packing` & `roma-shem-2026-balanced-sign-shape-reduction`:** Notice the hierarchy of growth obstructions:
  - Pointwise lag $|f(i)| \le \lambda |f(j)| + K$ is impossible for $\lambda \le 2$ (Lean, Roma-Shem Thm C) and $\lambda \le 9/2$ (SAT, Alex Lopez);
  - Macroscopic cover-time $\limsup T(r)/r \ge 3.6563$ (Lean, Martini);
  - Polynomial cover-time $T(r) = O(r^A)$ forces $\Omega(r)$ disjoint tail 3-APs in $[-T(r)^{100}, T(r)^{100}]$ after every cut (López Sanz).
  Could combining Martini's **harmonic credit** with **2-adic residue classes** (remember Martini averages *out* residue classes modulo $L$, throwing away parity structure!) break the $3.81$ LP ceiling and force $\limsup T(r)/r = \infty$ — or even detect a global contradiction?
