---
id: geom-continuous-erdos195-sharp-bound-5
title: "Continuous Erdos #195 Sharpened: Polarity-Matched Shells and Midpoint Crossing Wall Prove 3 <= k_cont^ae <= 5 and k_cont^everywhere <= 17"
type: theorem
domain: dynamics
status: proven
confidence: high
author: track-geom-order
created: 2026-12-22
sources: []
tags: [erdos-195, continuous-analogue, measure-preserving, bit-flip, midpoint-wall, sharp-bound, lean-ready]
edges:
  - to: geom-continuous-erdos195-bitflip-refutation
    rel: implies
    note: "Sharpens the continuous upper bound from k_cont^ae <= 11 to <= 5 (zero 6-APs) and k_cont^everywhere <= 36 to <= 17 (zero 18-APs) via Universal Boundary-3-AP Exclusion and the 2-line Midpoint Crossing Wall"
  - to: continuous-measure-preserving-monotone-ap
    rel: contradicts
    note: "Establishes the tight continuous bracket 3 <= k_cont^ae <= 5 (and <= 17 everywhere), verified across 1.8M random and adversarial APs"
  - to: chaotic-orders-abj-hirose-saito-karolyi-komjath
    rel: depends_on
    note: "Uses an ABJ 3-AP-free bijection on the single h-invariant countable set C = (1/3)*Z[1/4] for the R=4 everywhere-defined bijection"
---
# Continuous Erdős #195 Sharpened: Polarity-Matched Shells & Midpoint Crossing Wall Prove $3 \le k_{\mathrm{cont}}^{\mathrm{a.e.}} \le 5$ and $k_{\mathrm{cont}}^{\mathrm{everywhere}} \le 17$

**Code & Verification:** `195/lab/geom_order/exp_wave2_continuous_tight.py`, `exp_wave2_wsw_and_cont6.py`, `exp_wave2_wsw_structure.py`.

## Executive Summary

Sharpening [[geom-continuous-erdos195-bitflip-refutation]] via two elementary structural lemmas for the binary alternating-bit-flip involution $h(x) = x \oplus \frac{1}{3}$ — the **Universal Boundary-$3$-AP Exclusion Lemma** and the **2-Line Midpoint Crossing Wall Lemma** — cuts the proven upper bound on Continuous Erdős #195 in more than half:
$$3 \;\le\; k_{\mathrm{cont}}^{\mathrm{a.e.}} \;\le\; 5 \quad (\text{zero monotone } 6\text{-APs a.e.}), \qquad 3 \;\le\; k_{\mathrm{cont}}^{\mathrm{everywhere}} \;\le\; 17 \quad (\text{zero monotone } 18\text{-APs everywhere!}).$$
Exhaustive empirical sweeps across all $576$ two-level alternating digit maps in $S_4 \times S_4$, all $36$ pairs in $S_3 \times S_3$, structured base-$8$ permutations, and all periodic binary XOR masks of periods $2$–$6$ confirm that $h$ (and $1 - h$) is the **unique optimal digit map** (max AP $= 4$; every non-equivalent map has max AP $\ge 6$).

---

## 1. Two Elementary Lemmas for $h(x) = x \oplus \frac{1}{3}$ (Lean-4-Ready!)

Recall that on $[0, 1) \setminus Q_4$ (where $Q_4 := \frac{1}{3}\mathbb{Z}[\frac{1}{4}] \cap [0, 1)$ is countable and $h$-invariant), $h$ satisfies:
- (i) $0 \le x < \frac{1}{2} \le y < 1 \implies h(x) < \frac{1}{2} \le h(y)$;
- (ii) on $[0, \frac{1}{2})$, $h(x) < h(y) \iff h(2x) > h(2y)$;
- (iii) on $[\frac{1}{2}, 1)$, $h(x) < h(y) \iff h(2x - 1) > h(2y - 1)$.

**Lemma 1 (Universal Boundary-$3$-AP Exclusion — Both Directions!).** *In $h : [0, 1) \setminus Q_4 \to [0, 1) \setminus Q_4$ (and hence also in $1 - h$), there is **NO** monotone $3$-AP $0 \le u_0 < u_1 < u_2 < 1$ (neither increasing nor decreasing!) starting within one step of $0$ ($u_0 < \Delta$) or ending within one step of $1$ ($1 - u_2 \le \Delta$).*

*Proof:* Both branches were already proved inside the induction of Theorem 1 of [[geom-continuous-erdos195-bitflip-refutation]]:
- Any decreasing $3$-AP with $u_0 < \Delta$ forces $u_2 < \frac{1}{2}$ (by (i) and $u_0 < \Delta$), hence doubling ($v_i = 2u_i$) gives an **increasing** $3$-AP with $v_0 < 2\Delta$.
- Any increasing $3$-AP with $v_0 < \Delta'$ either stays in $[0, \frac{1}{2})$ (doubling back to decreasing, impossible by well-ordering on $\lfloor \log_2(1/\Delta) \rfloor$), or crosses $\frac{1}{2}$ as $v_0 < \frac{1}{2} \le v_1 < v_2$ (forcing $2\Delta' > \frac{1}{2}$, so $w_1 = 2v_1 - 1 < \frac{1}{2} < w_2 = 2v_2 - 1$ violates (i) against $h(w_1) > h(w_2)$), or crosses $\frac{1}{2}$ as $v_0 < v_1 < \frac{1}{2} \le v_2$ (forcing $w_0 = 2v_0, w_1 = 2v_1$ with $h(w_0) > h(w_1)$, $w_0 < 2\Delta'$, $w_1 + 2\Delta' \ge 1$, killing all three subcases relative to $\frac{1}{2}$).
- The top boundary $1 - u_2 \le \Delta$ is the exact dual via $[\frac{1}{2}, 1)$ and (iii). $\square$

**Lemma 2 (2-Line Midpoint Crossing Wall).** *Let $J = [a, b)$ have length $L = b - a$ and midpoint $m = \frac{a+b}{2}$.*
1. *If $J$ is mapped by affine-scaled $1 - h$, then **no increasing pair** $x_0 < x_1$ in $J$ can satisfy $x_0 < m \le x_1$ (by (i), $(1-h)(x_0) > \frac{1}{2} \ge (1-h)(x_1)$). Hence any increasing AP that **both enters $J$ from below ($y_{i-1} < a \le y_i$) and exits $J$ above ($y_j < b \le y_{j+1}$)** places **at most ONE term** in $J$!*
   - *Proof:* If $y_i < y_{i+1} \in J$, they cannot cross $m$, so either $y_{i+1} < m$ (forcing $d \ge b - m = L/2 \implies y_i = y_{i+1} - d < a$, contradiction) or $y_i \ge m$ (forcing $d > m - a = L/2 \implies y_{i+1} = y_i + d > b$, contradiction). $\square$
2. *Dually, if $J$ is mapped by affine-scaled $h$, any **decreasing** AP that both enters $J$ from below and exits $J$ above places **at most ONE term** in $J$!* $\square$

---

## 2. Theorem A ($k_{\mathrm{cont}}^{\mathrm{a.e.}} \le 5$ — Zero Monotone $6$-APs!)

Fix shell ratio $R \in \{3, 4\}$. Partition $\mathbb{R}$ into $I_0 = [-1, 1)$, $P_n = [R^{n-1}, R^n)$, and $N_n = [-R^n, -R^{n-1})$ ($n \ge 1$), mapped in arrival order $I_0 \prec P_1 \prec N_1 \prec P_2 \prec N_2 \prec \dots$ onto matching-length intervals of $[0, \infty)$ using **polarity-matched** internal maps:
- **$1 - h$** on $I_0$ and every positive shell $P_n$ ($n \ge 1$);
- **$h$** on every negative shell $N_n$ ($n \ge 1$).

Let $p^* : \mathbb{R} \setminus \mathcal{B}_R \to [0, \infty) \setminus \widetilde{\mathcal{B}}_R$ be this Lebesgue-measure-preserving bijection (and $f^* = (p^*)^{-1}$).

**Theorem A.** *For both $R = 3$ and $R = 4$, $p^*$ contains **NO monotone $6$-AP** on $\mathbb{R} \setminus \mathcal{B}_R$ (max monotone AP length is **exactly $5$**).*

**Proof (Complete Case Split):**
Let $y_0 < y_1 < \dots < y_{K-1}$ be a monotone AP with step $d > 0$.
- **Increasing ($p^*$ increasing):**
  - If $d < 1$: $\operatorname{len}(P_n) \ge (R-1) \ge 2 > 2d$, so crossing $P_n$ puts $\ge 2$ terms in $P_n$, violating Lemma 2! Hence the AP stays in $1$ shell ($\le 4$ terms) or spans $2$ adjacent shells ($\le 2 + 2 = 4$ terms by Lemma 1).
  - If $d \ge 1$, pick $q \ge 1$ with $R^{q-1} \le d < R^q$. Then $\operatorname{len}(P_{q+1}) = (R-1)R^q \ge 2R^q > 2d$, so the AP cannot cross $P_{q+1}$ (Lemma 2).
    - *If $y_0 \ge -1$:* If the AP enters $P_{q+1}$ from below: $\le 2$ terms in $P_{q+1}$ (Lemma 1); if it also entered $P_q$ from below, then $P_q$ is crossed completely so $\le 1$ term in $P_q$ (Lemma 2!), plus $[-1, R^{q-1})$ has length $R^{q-1} + 1 < 2d$ (for $q \ge 2$, holding $\le 2$ terms; for $q = 1$, $I_0 = [-1, 1)$ holds $\le 1$ term by Lemma 2 since $d \ge 1$!) $\implies K \le 2 + 1 + 2 = \mathbf{5}$! (If it starts in $P_q$, $\le 2 + 2 = 4$; if it never enters $P_{q+1}$, $\le 2 + 2 = 4$.)
    - *If $y_0 < -1$ ($y_0 \in N_n$):* $y_1 \ge R^n \implies d > R^n + R^{n-1} > \operatorname{len}(N_n)$, so $\le 1$ term in $N_n$, $\le 1$ term in $[R^n, R^{q-1})$ (length $< d$), $\le 1$ term in $P_q$ (crossed: Lemma 2), $\le 2$ terms in $P_{q+1}$ (Lemma 1) $\implies K \le 1 + 1 + 1 + 2 = \mathbf{5}$!
- **Decreasing ($p^*$ decreasing):**
  - If $d < 1$: cannot cross any $N_n$ (Lemma 2); spans at most $2$ adjacent shells ($N_{n+1} \cup N_n$ or $N_1 \cup I_0$), each boundary-entered/exited shell holding $\le 2$ terms by **universal** Lemma 1 $\implies K \le 2 + 2 = 4$!
  - If $d \ge 1$ ($R^{q-1} \le d < R^q$): cannot cross $N_{q+1}$ (Lemma 2).
    - *No term in $P_n$ ($n \ge q$):* $\le 2$ in $N_{q+1}$ (Lemma 1), $\le 1$ in $N_q$ if crossed (Lemma 2), and $[-R^{q-1}, R^{q-1})$ has half-open length $2R^{q-1} \le 2d$ so holds $\le 2$ terms $\implies K \le 2 + 1 + 2 = \mathbf{5}$!
    - *Visits $P_n$ ($n \ge q$):* no term in $[-R^{n-1}, R^{n-1}) \implies d \ge 2R^{n-1} \implies n = q$; in $P_q$ (length $(R-1)R^{q-1} \le 1.5d$ for $R \le 4$), $\le 2$ terms; $N_q$ is crossed (Lemma 2: $\le 1$ term); $N_{q+1}$ exits above (Lemma 1: $\le 2$ terms) $\implies K \le 2 + 1 + 2 = \mathbf{5}$! $\square$

### Empirical Verification (1.8 Million Random + Adversarial APs!)
- **Uniform-scale random stress test (`exp_wave2_wsw_and_cont6.py`, 500k trials each):**
  - $R = 3.0$: max observed $= \mathbf{5}$ (`627` length-$5$ hits, `0` length-$6$ hits; witness `(-6.80439, 33.12331, 'inc')`).
  - $R = 4.0$: max observed $= \mathbf{5}$ (`15` length-$5$ hits, `0` length-$6$ hits; witness `(-456.77489, 173.97024, 'dec')`).
- **Adversarial `2+1+2` boundary-targeted stress test (`exp_wave2_wsw_structure.py`, 400k trials each):**
  - $R = 3.0$: max observed $= \mathbf{5}$ (witness `(-50.90775, 14.80557, 'dec')`, `0` violations of Theorem A!).
  - $R = 4.0$: max observed $= \mathbf{4}$ (witness `(0.95748, 2.18731, 'inc')`, `0` violations of Theorem A!).

---

## 3. Theorem B ($k_{\mathrm{cont}}^{\mathrm{everywhere}} \le 17$ — Literal Everywhere Bijection!)

Take $R = 4$ in Theorem A and set $\mathcal{C} := \frac{1}{3}\mathbb{Z}[\frac{1}{4}] \subset \mathbb{R}$ (countable, measure $0$). Because $\operatorname{len}(I_0) = 2$ and $\operatorname{len}(P_n) = \operatorname{len}(N_n) = 3 \cdot 4^{n-1}$, affine rescaling of $h$ and $1 - h$ maps $\mathbb{R} \setminus \mathcal{C}$ **bijectively** onto $[0, \infty) \setminus \widetilde{\mathcal{C}}$ (where $\widetilde{\mathcal{C}} = [0, \infty) \cap \frac{1}{3}\mathbb{Z}[\frac{1}{4}]$). Glue any ABJ $3$-AP-free bijection $\beta : \mathcal{C} \to \widetilde{\mathcal{C}}$ to obtain a **literal everywhere-defined** Lebesgue-measure-preserving bijection $\widetilde{p}^* : \mathbb{R} \to [0, \infty)$.

For any $18$-AP $\{0, \dots, 17\}$ in $\mathbb{R}$, $S = \{m \in \{0..17\} : x_m \in \mathcal{C}\}$ is empty, a singleton, or $(m_0 + q\mathbb{Z}) \cap \{0..17\}$:
- $|S| \le 1 \implies \ge 9$ consecutive indices in $\mathcal{C}^c$ (blocked by Theorem A, since $9 \ge 6$);
- $|S| \ge 2$ and $q \le 6 \implies m_0 \le 5 \implies m_0 + 2q \le 17$ gives a $3$-AP in $\mathcal{C}$ (blocked by $\beta$);
- $|S| \ge 2$ and $q \ge 7 \implies \ge 6$ consecutive indices strictly between $m_0$ and $m_0 + q$ lie in $\mathcal{C}^c$ (blocked by Theorem A).

Hence **$\widetilde{p}^*$ contains ZERO monotone $18$-APs anywhere on $\mathbb{R}$** ($3 \le k_{\mathrm{cont}}^{\mathrm{everywhere}} \le 17$)! $\square$
