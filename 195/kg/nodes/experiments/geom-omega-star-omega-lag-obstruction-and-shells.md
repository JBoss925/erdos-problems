---
id: geom-omega-star-omega-lag-obstruction-and-shells
title: "Doubly-Infinite (omega*+omega) Erdos #195: Exact Lag-Ratio lambda = 2 Impossibility (N_crit = 51, DRAT) and Shell/Parity Obstructions"
type: theorem
domain: order-theory
status: proven
confidence: high
author: track-geom-order
created: 2026-12-22
sources: []
tags: [erdos-195, omega-star-omega, doubly-infinite, lag-ratio, drat, order-types, parity-split]
edges:
  - to: order-type-hierarchy-hirose-saito
    rel: implies
    note: "Proves no 4-AP-free doubly-infinite (omega*+omega) bijection of Z has two-sided lag ratio lambda <= 2 (N_crit = 51, 6905 DRAT lines, all K >= 0)"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: analogous_to
    note: "Lifts Roma-Shem Theorem C (lambda = 2 impossibility, N_crit = 10 for omega) to doubly-infinite omega*+omega (N_crit = 51, 5x survival expansion)"
  - to: adenwalla-2022-five-ap-free-z
    rel: bridges
    note: "Pinpoints the exact 1+1+2 cross-cut leak (-60, 5, 70, 135) separating DEGS 4-AP-free omega*+omega on N from Adenwalla's doubly-infinite Z"
  - to: sat-smt-transducer-and-window-synthesis
    rel: bridges
    note: "Applies pairwise-precedence SAT and DRAT proof certification directly to the intermediate order-type rung omega*+omega"
  - to: sat-multiscale-cut-pi01-phase-transition-and-coset-limsup
    rel: analogous_to
    note: "Lifts Roma-Shem's lambda=2 impossibility from omega (N_crit=10) to doubly-infinite omega*+omega (N_crit=51, 6,905 DRAT lines), while surviving lambda=5/2 models show the same mod-2/3/4 equidistribution as c=4.00 omega survivors"
  - to: fourier-sharp-coset-contraction-and-mod3-selection
    rel: bridges
    note: "Confirms mod-2/3/4 equidistribution on both rays of surviving lambda=5/2 omega*+omega models, extending Coset-Bias Contraction to two-sided order types"
---
# Doubly-Infinite ($\omega^* + \omega$) Erdős #195: Exact Lag-Ratio $\lambda = 2$ Impossibility and Structural Obstructions

**Code & Certificates:** `195/lab/geom_order/test_omega_star_omega_sat.py`, `test_omega_star_omega_deep.py`, `exp_moonshotA_deep_analysis.py`, `export_wsw_certs.py`, plus DIMACS+DRAT certificates `cert_wsw_lam1_N8.{cnf,drat}`, `cert_wsw_lam3_2_N12.{cnf,drat}`, `cert_wsw_lam2_N51.{cnf,drat}`.

## 1. Main Theorem: Lifting Roma-Shem Theorem C ($\lambda = 2$) to Doubly-Infinite $\omega^* + \omega$

Recall that [[roma-shem-2026-balanced-sign-shape-reduction]] Theorem C proves no one-sided ($\omega$) $4$-AP-free bijection $\mathbb{N} \simeq \mathbb{Z}$ can satisfy pointwise lag ratio $\lambda = 2$ ($|y| > 2|x| + K \implies x \prec y$), dying by $N_{\mathrm{crit}} = 10$ on $[-N, N]$ (`164` DRAT lines).

For a **doubly-infinite ($\omega^* + \omega$) bijection** $f : \mathbb{Z} \simeq \mathbb{Z}$ (order type $\omega^* + \omega$, partitioned at any cut into $L \prec R$ where $L$ has type $\omega^*$ and $R$ has type $\omega$), define **two-sided lag ratio $\lambda$** with additive constant $K \ge 0$:
$$\forall x, y \in R,\; |y| > \lambda |x| + K \implies x \prec y, \qquad \forall x, y \in L,\; |y| > \lambda |x| + K \implies y \prec x.$$
(Notice Adenwalla's doubly-infinite $5$-AP-free permutation $T = \dots, Z_4, Z_2, 0, Z_1, -1, Z_3, \dots$ and DEGS's doubly-infinite $4$-AP-free permutation of $\mathbb{N}$ both satisfy this exact bounded two-sided lag-ratio property!)

**Theorem (Two-Sided $\omega^* + \omega$ Lag-Ratio $\lambda = 2$ Impossibility).** *For every $K \ge 0$, there is **no** monotone-$4$-AP-free linear order $(\mathbb{Z}, \prec)$ of order type $\omega^* + \omega$ satisfying two-sided lag ratio $\lambda \le 2$ with additive constant $K$.*

**Proof:**
1. **Reduction from arbitrary $K \ge 0$ to $K = 0$:** Given $(\mathbb{Z}, \prec)$ with constant $K \ge 0$, restrict $\prec$ to the sublattice $(K+1)\mathbb{Z}$ and divide by $K+1$. This preserves $4$-AP avoidance, preserves the $\omega^* + \omega$ cut $(L', R')$, and if $|y'| > \lambda |x'|$ then $|(K+1)y'| \ge \lambda |(K+1)x'| + (K+1) > \lambda |(K+1)x'| + K$, reducing strictly to $K = 0$.
2. **Exact Finite-Radius DRAT Refutation at $K = 0$:** Exhaustive SAT encoding on $[-N, N]$ with CaDiCaL 1.9.5 certifies:

| Order Type on $\mathbb{Z}$ | Lag Ratio $\lambda$ | Max SAT Radius | Exact UNSAT Radius $N_{\mathrm{crit}}$ | Solve Time | DRAT Proof Lines | Certificate |
|---|---|---:|---:|---:|---:|---|
| One-sided $\omega$ (#195) | $2$ | $9$ | **$10$** | `0.001s` | `164` | (Roma-Shem Thm C baseline) |
| Doubly-infinite $\omega^* + \omega$ | $1$ | $7$ | **$8$** | `0.003s` | `247` | `cert_wsw_lam1_N8.{cnf,drat}` |
| Doubly-infinite $\omega^* + \omega$ | $3/2$ | $11$ | **$12$** | `0.015s` | `407` | `cert_wsw_lam3_2_N12.{cnf,drat}` |
| Doubly-infinite $\omega^* + \omega$ | **$2$** | **$50$** | **$51$** | `4.763s` | `6,905` | `cert_wsw_lam2_N51.{cnf,drat}` |
| Doubly-infinite $\omega^* + \omega$ | $5/2$ | $\ge 65$ | $> 65$ | `2.033s` | — | SAT at $N=65$ |
| Two-ended $\omega + \omega^*$ | $2$ | $\ge 60$ | $> 60$ | `44.363s` | — | Steep blowup ($0.18\text{s} \to 44.4\text{s}$) |

Thus allowing a doubly-infinite $\omega^* + \omega$ cut expands the $\lambda = 2$ survival radius by **$5\times$** (from $N = 9$ to $N = 50$), yet **still collapses completely at $N = 51$**!

---

## 2. Structural Anatomy of Surviving $\omega^* + \omega$ Models ($\lambda = 5/2$)

Inspecting the SAT witness for $\omega^* + \omega$ at $\lambda = 5/2, N = 50$ (`|L| = 60, |R| = 41`):
- **Profinite Equidistribution on BOTH Rays (Confirming Corridor III!):**
  - $\bmod 2$: `L = [31, 29]`, `R = [20, 21]`
  - $\bmod 3$: `L = [21, 20, 19]`, `R = [12, 14, 15]`
  - $\bmod 4$: `L = [15, 15, 16, 14]`, `R = [10, 10, 10, 11]`
  - Signs: `L(+/-) = 33/26`, `R(+/-) = 17/24`
- Near-cut behavior: `L[-10:] = [-12, -11, -7, -9, -8, -10, 7, 5, 6, 0]`, `R[:10] = [-1, 1, 3, 4, -3, -2, 2, -6, -4, -5]` — alternating sign micro-shells with bounded internal inversions up to factor $5/2$.

---

## 3. Exact Structural Obstructions Isolated for $\omega^* + \omega$ on $\mathbb{Z}$

1. **Why DEGS (1977) + Adenwalla Works for $\omega^* + \omega$ on $\mathbb{N}$ Yet Breaks on $\mathbb{Z}$:**
   - On $\mathbb{N}$, placing powers-of-$8$ blocks $B_k = [8^k, 8^{k+1})$ with Adenwalla's reversing mod-$8$ order in $\dots, B_4, B_2, B_0 \mid B_1, B_3, B_5, \dots$ is **100% monotone-$4$-AP-free** (with two-sided lag ratio $\lambda = 8$!), because any $a_1, a_2 \in [1, 8^{2k})$ have $|d| < 8^{2k}$ and cannot reach $B_{2k+1} = [8^{2k+1}, 8^{2k+2})$, while decreasing $a_1 \in B_2, a_2 \in B_1$ drops below $0$ off $\mathbb{N}$.
   - On $\mathbb{Z}$, Adenwalla's symmetric annulus layout $T_{\mathrm{Aden}} = \dots, X_4, X_2, \{0,-1\}, X_1, X_3, \dots$ leaks the exact **`1 + 1 + 2` cross-cut $4$-AP** `(-60, 5, 70, 135)` ($a_1 \in X_2$, $a_2 \in X_1$, $a_3, a_4 \in X_3$)! Splitting $X_{k+1}$ radially into $X_{k+1}^{\mathrm{out}} \prec X_{k+1}^{\mathrm{in}}$ kills `(-60, 5, 70, 135)` because $|a_3| < 1.5 R_k < |a_4|$, but regenerates an identical `1 + 1 + 2` leak $(a_1 \in X_k^{\mathrm{in}}, a_2 \in X_k^{\mathrm{out}}, a_3, a_4 \in X_{k+1}^{\mathrm{mid}})$!
2. **Sign-Parity Cut Killing All Odd-$d$ $4$-APs:** Partitioning $\mathbb{Z} = L \sqcup R$ with $L = 2\mathbb{Z}_{<0} \cup (2\mathbb{Z}_{\ge 0} + 1)$ and $R = (2\mathbb{Z}_{<0} + 1) \cup 2\mathbb{Z}_{\ge 0}$ kills **100% of odd-difference $3$-APs inside $L$ and $R$** and **100% of odd-difference $4$-APs across $L \prec R$** (every odd-$d$ $4$-AP has non-monotone membership word in $\{L, R\}^4$), reducing $\omega^* + \omega$ cleanly to even-$d$ cross-zero progressions inside $2\mathbb{Z}$ and $2\mathbb{Z}+1$.
3. **Two-Sided $2$-Adic Completion $\mathcal{C}_2(P) = (\text{unused odds}) \prec P \prec (\text{unused evens})$ Obstruction:** Every `E,O,E,O` $4$-AP lies inside $P$, while every ordered pair $(b \prec c)$ in $P$ with $b$ even and $c$ odd forces either $2b - c \in P$ (after $b$) or $2c - b \in P$ (before $c$); prepending odds $O$ and appending evens $E$ can never rescue an unprotected $(b \prec c)$ pair!
4. **Odd-Symmetric $2$-Scale-Invariant $\omega^* + \omega$ Triviality ($N = 2$):** Requiring $x \prec y \iff -y \prec -x$ together with $2$-scale-invariance ($x \in R \implies x \prec 2x$, $x \in L \implies 2x \prec x$) forces $-2 \prec -1 \prec 1 \prec 2$ (or reverse), creating a monotone $4$-AP with $0$ already on $[-2, 2]$!

## Lean 4 Handoff (`@lean-195-prover`)
- **Scaling-Reduction Lemma (`wsw_lag_reduce_K_zero`, ~15 lines):** Upgrades any $K = 0$ finite-window refutation to all $K \ge 0$.
- **Tiny DRAT Certificates:** `cert_wsw_lam1_N8.drat` (247 lines) and `cert_wsw_lam3_2_N12.drat` (407 lines) are immediately importable; `cert_wsw_lam2_N51.drat` (6,905 lines) proves the full $\omega^* + \omega$ $\lambda = 2$ theorem!
- **Sign-Parity Odd-$d$ Elimination Lemma (~25 lines):** Clean pure-arithmetic lemma showing $L = 2\mathbb{Z}_{<0} \cup (2\mathbb{Z}_{\ge 0}+1) \prec R$ avoids all odd-$d$ $4$-APs.
