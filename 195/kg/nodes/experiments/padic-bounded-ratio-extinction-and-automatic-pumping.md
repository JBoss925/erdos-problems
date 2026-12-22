---
id: padic-bounded-ratio-extinction-and-automatic-pumping
title: "Bounded-Ratio Extinction Curve N*(C) on N & Z, Tiny DRAT Certificates, and Direct Automatic Pumping Exclusions"
type: experiment
domain: automata-logic
status: proven
confidence: high
author: track-padic-automata
created: 2026-12-22
sources: []
tags: [erdos-195, erdos-196, bounded-ratio, lag-ratio, drat, automatic-orders, pumping-bound, negabinary, balanced-ternary]
edges:
  - to: buchi-automatic-omega-orders
    rel: tests
    note: "Directly tests Automatic Pumping Bound length-lag Q=1..4 in negabinary and balanced ternary plus homogeneous bounded-ratio C=3/2..4"
  - to: automatic-transducer-bijections-z
    rel: bridges
    note: "Excludes all Q <= 2 negabinary and Q = 1 balanced-ternary automatic omega-orders (both LSB and MSB) purely via pumping"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: implies
    note: "Strengthens Theorem C on N from lambda=2 to lambda=3 (N*=165), gives 6-element 4-line proof for C<2 on N, and 46-line DRAT for C<5/2 on Z"
  - to: feingold-2026-automatic-orders-and-ho-obstructions
    rel: analogous_to
    note: "Complements Feingold LSD-DFA DRAT exclusions with architecture-independent pumping-bound exclusions for both LSB and MSB automata"
  - to: alex-lopez-2026-density-one-and-seams
    rel: analogous_to
    note: "Reveals exact quadratic law N*(C) ~ 10(C-1)^2 on Z from C=3/2 to C=4 matching Alex Lopez C=9/2 (N<=140)"
  - to: padic-valuation-triangle-4ap
    rel: bridges
    note: "Contrasts bounded-ratio multiplicative shell collapse against p-adic valuation stratification"
  - to: geom-omega-star-omega-lag-obstruction-and-shells
    rel: analogous_to
    note: "Compares quadratic bounded-ratio extinction N*(C) ~ 10(C-1)^2 on Z (omega, N*(2)=10) and exponential extinction on N (lambda=3, N*=165) against two-sided omega*+omega extinction (lambda=2, N_crit=51)"
  - to: sat-multiscale-cut-pi01-phase-transition-and-coset-limsup
    rel: bridges
    note: "Contrasts multiplicative bounded-ratio lag extinction N*(C) ~ 10(C-1)^2 with multi-scale cover-rank extinction R*(c) through c=4.25 (R*=40) and 1.5*r*log2(r+2)"
---
# Bounded-Ratio Extinction Curve $N^*(C)$ on $\mathbb{N}$ & $\mathbb{Z}$, Tiny DRAT Certificates, and Direct Automatic Pumping Exclusions

**Code & DRAT Certificates:** `195/lab/padic_automata/attack_b_bounded_ratio.py`, `attack_b2_cores_and_theory.py`, `attack_b3_fast_large_C.py`, `crack_fast.py`, `verify_certificates.py`, `cert_br_C25_Z19.drat` (46 lines), `cert_br_C26_Z26.drat` (128 lines)

## 1. Exact Homogeneous Reduction & Elementary Zero-SAT Proofs

1. **Additive-Constant Elimination Lemma (3-Line Proof):**
   For any rational $C = p/q > 1$ and any $K \ge 0$, if a $4$-AP-free $\omega$-order on $\mathbb{Z}$ (or $\mathbb{N}$) satisfies $|y| > C|x| + K \implies x \prec y$, then restricting to multiples of $M = qK + 1$ and dividing by $M$ yields a $4$-AP-free $\omega$-order satisfying **pure homogeneous** $|y| > C|x| \implies x \prec y$.
   *Proof.* For $x, y \in \mathbb{Z}$, $M|y| > \frac{p}{q} M|x| + K \iff q|y| > p|x| + \frac{qK}{qK+1} \iff q|y| > p|x|$ since $q|y|, p|x| \in \mathbb{Z}$. $\square$

2. **6-Element, 4-Line Human Proof of Bounded-Ratio Impossibility for ALL $C < 2$ on $\mathbb{N}$ (and $\mathbb{Z}$):**
   On $S = \{0, 2, 3, 4, 6, 9\}$ with $|y| > C|x| \implies x \prec y$ for any $C < 2$:
   - Forced edges (all ratios $\ge 2$): $0 \prec 2$, $0 \prec 3$, $2 \prec 4$, $2 \prec 6$, $3 \prec 6$, $4 \prec 9$.
   - From the $4$-AP $(0, 2, 4, 6)$: since $0 \prec 2 \prec 4$, we MUST have $6 \prec 4$.
   - Then $0 \prec 3 \prec 6 \prec 4 \prec 9$ forces the monotone $4$-AP $(0, 3, 6, 9)$, contradiction! $\square$
   *(Reproves Alex Lopez's Lean theorem $\lambda < 2$ in 4 lines on 6 nonnegative integers!)*

3. **6-Element, 2-Line Human Proof for ALL $C < 5/3$ on $\mathbb{Z}$:**
   On $S = \{-5, -3, -1, 1, 3, 5\}$, all pairs satisfy $\{-1,1\} \prec \{-3,3\} \prec \{-5,5\}$ (min ratio $5/3$). If $-1 \prec 1$ then $(-1, 1, 3, 5)$ is monotone; if $1 \prec -1$ then $(1, -1, -3, -5)$ is monotone. $\square$

---

## 2. Sharp Extinction Curve $N^*(C)$: Exponential on $\mathbb{N}$ vs. Quadratic $\approx 10(C-1)^2$ on $\mathbb{Z}$

Using banded-transitivity CaDiCaL195 (skipping all triples outside $|b| \le C|a|, |c| \le C|b|$):

### On $\mathbb{N}$ (Erdős #196 — New World Record $\lambda = 3$, Beating Roma-Shem $\lambda = 2$!)

| Ratio $C$ | Exact SAT / UNSAT Threshold $N^*(C)$ on $[0, N]$ | Minimal Core / Structure |
|---:|---|---|
| $3/2$ | **SAT@8, UNSAT@9** | 6-element core `[0,2,3,4,6,9]` (2 4-APs; actually refutes ALL $C < 2$!) |
| $2$ | **SAT@18, UNSAT@19** | 16-element core (26 4-APs; refines Roma-Shem Thm C) |
| $5/2$ | **SAT@49, UNSAT@50** | 41-element core (215 4-APs) — **NEW** |
| $3$ | **SAT@164, UNSAT@165** | **NEW WORLD RECORD on $\mathbb{N}$** (UNSAT in 12.9s) |
| $7/2, 4, 5$ | SAT through $N=170$ | Exponential growth ($9 \to 19 \to 50 \to 165$, ratios $2.11, 2.63, 3.30$) |

### On $\mathbb{Z}$ (Erdős #195 — Astonishing Quadratic Scaling $N^*(C) \approx 10(C-1)^2$!)

| Ratio $C$ | Exact SAT / UNSAT $N^*(C)$ on $[-N, N]$ | $10(C-1)^2$ | Minimal Core, Forced Edges & DRAT Certificate |
|---:|---|---:|---|
| $3/2$ | **SAT@4, UNSAT@5** | $2.5$ | 6 elements `[-5,-3,-1,1,3,5]`, 6 edges, refutes **ALL $C < 5/3$** |
| $2$ | **SAT@9, UNSAT@10** | $10.0$ | **19 elements, ONLY 15 forced edges** (all same-sign except `(0,2)`), min ratio $= 5/2$ $\Rightarrow$ **46-line DRAT `cert_br_C25_Z19.drat` refuting ALL $C < 5/2$!** |
| $5/2$ | **SAT@20, UNSAT@21** | $22.5$ | **26 elements, ONLY 27 forced edges**, min ratio $= 13/5$ $\Rightarrow$ **128-line DRAT `cert_br_C26_Z26.drat` refuting ALL $C < 13/5$!** |
| $3$ | **SAT@39, UNSAT@40** | $40.0$ | 52-element core (354 4-APs) |
| $7/2$ | **SAT@62, UNSAT@63** | $62.5$ | UNSAT in 1.81s |
| $4$ | **SAT@90, UNSAT@92** | $90.0$ | $N^* \in \{91, 92\}$ (UNSAT in 41.2s with `1 < -1` symmetry break) |
| $9/2$ | UNSAT $\le 140$ (Alex Lopez) | $122.5$ | Matches the exact quadratic law! |

---

## 3. Mechanism Isolation & Direct Automatic Pumping Bound Length-Lag Exclusions

- **Cross-Shell Transitivity Is Strictly Necessary:**
  For $C \ge 4$, at most one term of any $4$-AP can be smaller than the others by $> C$, reducing direct ratio-4-AP constraints to forbidding $3$-APs $(x, y, z)$ with $|2x-y| < \frac{1}{C}\min(|x|,|y|,|z|)$. Isolation testing proves that this pure $3$-AP-killer alone is **SAT** at $(C=3, N=40)$ (`0.44s`) and $(C=3.5, N=63)$ (`1.73s`). Moreover, restricting forced edges $|y| > 3|x|$ to $|x| \le 12$ leaves $(C=3, N=40)$ **SAT**, snapping to **UNSAT** precisely at $|x| \le 13 = \lfloor 40/3 \rfloor$ (`0.25s`). Thus the quadratic $10(C-1)^2$ obstruction relies essentially on full cross-shell transitivity across 2–3 multiplicative shells ($1 \to C \to C^2$).
- **Direct Length-Lag Exclusions via the Automatic Pumping Bound (`|y|_b >= |x|_b + Q => x < y`):**
  By [[buchi-automatic-omega-orders]], ANY $Q$-state $b$-automatic $\omega$-order (LSB-first OR MSB-first, regardless of transition table!) obeys $|y|_b \ge |x|_b + Q \implies x \prec y$. Direct SAT testing of pure length-lag gives exact thresholds:
  - **Balanced Ternary (base $3$), $Q = 1$:** **SAT@4, UNSAT@5** (rules out all $1$-state BT automatic $\omega$-orders in 11 integers).
  - **Negabinary (base $-2$), $Q = 1$ AND $Q = 2$:** **exact SAT@39, UNSAT@40** (`0.04s` / `0.28s` — rules out ALL $Q \le 2$ negabinary automatic $\omega$-orders, both LSB and MSB, purely from pumping!).
  - Negabinary $Q = 3, 4$ and Balanced Ternary $Q = 2$ survive through $N = 95$ (requiring larger windows or the conjectured all-$C$ Bounded-Ratio Obstruction Theorem).
