---
id: padic-bounded-ratio-branchfree-proof-1ray-and-v3-sparsity
title: "Branch-Free 7-Line Proof of Bounded Ratio C < 15/7 on Z, 1-Ray Quadratic Reduction, and Thompson-V3 Sparsity Diagnosis"
type: experiment
domain: automata-logic
status: proven
confidence: high
author: track-padic-automata
created: 2026-12-22
sources: []
tags: [erdos-195, bounded-ratio, branch-free-proof, 1-ray-reduction, sign-ablation, thompson-v3, sparsity]
edges:
  - to: padic-bounded-ratio-extinction-and-automatic-pumping
    rel: depends_on
    note: "Dissects the N*(C) ~ 10(C-1)^2 quadratic scaling law via sign-shape ablation and 1-ray positive reduction"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: implies
    note: "Strictly beats Theorem C (lambda=2) to lambda < 15/7 via a 7-line zero-branching proof on 10 integers and shows balanced 2+2 is not needed for quadratic extinction"
  - to: padic-3adic-selective-kill-schreier-and-tail-obstruction
    rel: tests
    note: "Diagnoses 57x-10000x 4-AP drops in asymmetric Thompson-V3 weights as cover-radius sparsity dilution"
  - to: fourier-gabor-soliton-lifting-and-cross-track-spectral-unification
    rel: analogous_to
    note: "Near-extinction bounded-ratio models spontaneously form sign-alternating decreasing-magnitude shells matching the (3,1,0,2) wave"
---
# Branch-Free 7-Line Proof of Bounded Ratio $C < 15/7$ on $\mathbb{Z}$, 1-Ray Quadratic Reduction, and Thompson-$V_3$ Sparsity Diagnosis

**Code:** `195/lab/padic_automata/wave2_target2_bounded_ratio.py`, `wave2_breakthrough.py`, `wave2_deep_crack.py`, `extract_symbolic_joint23.py`, `wave2_target3_thompson_v3.py`

## 1. Branch-Free, 7-Line, Zero-SAT Proof of Bounded Ratio $C < 15/7$ on $\mathbb{Z}$ (Lean-Ready!)

**Theorem (Zero-Branching Refutation of Bounded Ratio $C < 15/7$ on $\mathbb{Z}$).**
*For every rational $C < \frac{15}{7} \approx 2.1429$ and every $K \ge 0$, NO monotone-$4$-AP-free $\omega$-order on $\mathbb{Z}$ satisfies $|y| > C|x| + K \implies x \prec y$.*

*Proof (7 lines, ZERO case splits, ZERO `decide`!).* By our 3-line rational $K$-elimination lemma (restricting to $(qK+1)\mathbb{Z}$), assume $K = 0$. On the **10-element set** $S_{10} = \{-1, 0, 1, 3, 4, 5, 7, 10, 11, 15\}$, all 10 inequalities below have ratio $|y|/|x| \ge \frac{15}{7} > C$ (minimum at $15/7$), so they are forced in $\prec$:
$$0 \prec 5,\;\; -1 \prec 3,\;\; 1 \prec 3,\;\; 1 \prec 4,\;\; 3 \prec 7,\;\; 3 \prec 10,\;\; 3 \prec 11,\;\; 4 \prec 11,\;\; 5 \prec 11,\;\; 7 \prec 15.$$
Using ONLY **4** arithmetic progressions:
1. $(-1, 3, 7, 11)$ with $-1 \prec 3 \prec 7, 11 \implies 11 \prec 7$.
2. Transitivity $4 \prec 11 \prec 7 \implies 4 \prec 7$.
3. $(1, 4, 7, 10)$ with $1 \prec 4 \prec 7 \implies 10 \prec 7$.
4. Transitivity $10 \prec 7 \prec 15 \implies 10 \prec 15$.
5. $(0, 5, 10, 15)$ with $0 \prec 5$ and $10 \prec 15 \implies 10 \prec 5$.
6. Transitivity $3 \prec 10 \prec 5 \implies 3 \prec 5$, and $5 \prec 11 \prec 7 \implies 5 \prec 7$.
7. Then $1 \prec 3 \prec 5 \prec 7$ is a monotone $4$-AP! Contradiction. $\square$

*(Strictly improves Roma-Shem Theorem C from $\lambda = 2$ to $\lambda < 15/7$ with a completely branch-free 7-line linear deduction!)*

---

## 2. Exact Sign-Shape Ablation & 1-Ray Positive Reduction Explaining $N^*(C) \approx 10(C-1)^2$

### A. Sign-Shape Ablation on $\mathbb{Z}$
Across ALL four exact UNSAT thresholds $(C, N^*) \in \{(2, 10), (5/2, 21), (3, 40), (7/2, 63)\}$:
- **Dropping ALL balanced `(--++)` 4-APs (`{0, 1, 3, 4}` only):** **STILL UNSAT AT THE EXACT SAME $N^*(C)$!**
- **Dropping `(1+3)`/`(3+1)` (`{0, 2, 4}`), or keeping only `{0, 4}`, `{1, 2, 3}`, or `{2}`:** **SAT in every single case!**
- **Same-sign ratio edges ONLY (no cross-sign forced edges):** STILL UNSAT at $(2, 10)$ and $(3, 40)$!

### B. 100% Sound 1-Ray Positive Reduction (`[0, N]` Alone!)
Restricting any bounded-ratio $\omega$-order on $\mathbb{Z}$ to $[0, N]$ yields a total order on $[0, N]$ obeying:
1. $y > C x \implies x \prec y$,
2. No monotone $4$-AP in $[0, N]$, and
3. **Negative-Anchor $3$-AP Ban Band:** for every $1 \le b < c < 2c - b \le N$ with $2b < c < (2 + \frac{1}{C}) b$, forbid $b \prec c \prec 2c - b$ (since $a = 2b - c < 0$ satisfies $|a| < b/C$, forcing $a \prec b, c, 2c-b$ in $\mathbb{Z}$!).

This purely positive 1-ray system **reproduces the exact quadratic extinction law** at $N^*_{\text{1-ray}}(C) \approx 16(C - 1)^2$ (vs. exponential on pure $\mathbb{N}$ without the ban band!):

| Ratio $C$ | Pure $\mathbb{N}$ $N^*(C)$ | **1-Ray + Ban Band $N^*(C)$** | Full $\mathbb{Z}$ $N^*(C)$ | 1-Ray Minimal Core |
|---:|---:|---:|---:|---|
| $2$ | $19$ | **$15$** (`0.00s`) | $10$ | **9 elts** `[0,1,3,4,5,7,10,11,15]` (yields our 7-line proof!) |
| $5/2$ | $50$ | **$28$** (`0.01s`) | $21$ | 22 elts `[0..11,13..18,20,21,23,28]` |
| $3$ | $165$ | **$67$** (`0.20s`) | $40$ | UNSAT in 0.20s |
| $4$ | $>170$ | **$\le 150$** (`SAT@120, UNSAT@150`) | $91\text{–}92$ | Matches $16(4-1)^2 = 144$! |

### C. Why $N^*(C) = \Theta(C^2)$ and Near-Extinction Morphology
- **Quadratic Scaling Mechanism:** Triggering even ONE negative anchor ($a = -1$) requires $b > C$; generating a band of $\Theta(C)$ banned $3$-APs around $2b$ wide enough to pinch a full ratio-$C$ shell requires $b = \Theta(C^2)$, hence $N^*(C) = \Theta(C^2)$!
- **Near-Extinction Models (`C=2@9, 5/2@20, 3@39, 7/2@62`):** Every near-extinction survivor is forced into **sign-alternating decreasing-magnitude shells** (`C=7/2@62`: `[0,1,-2,3,-1,4,2] -> [-8,-6,-9,-5,-7,-3,-4] -> [15,17,14,16,10,9,12,13,7,8,6]`, exact `mod2 = [31, 31]`), independently matching the `(3,1,0,2)` macroscopic wave of [[fourier-gabor-soliton-lifting-and-cross-track-spectral-unification]]!

---

## 3. Asynchronous Thompson-$V_3$ Dissection: Sparsity Dilution Diagnosis

Dissecting `Async V_3 (1,3,5)` (`1,862` 4-APs) and sweeping non-stationary/asymmetric weights on $N = 1500$:
- `Async V_3 (1, 4, 9)` drops to `389` 4-APs (`22` 5-APs, `full_ball = [-12, 12]`, `range = [-1.43e7, 3.49e9]`).
- `Async V_3 (1, 2, 11)` drops to **`10` 4-APs (`0` 5-APs!)**, earliest `(9, 4, -1, -6)` at `(3, 4, 144, 527)` — **HOWEVER**, `full_ball = [-3, 3]` over $N = 1500$ (`range = [-243, 4.78e6]`).
- **Diagnostic Verdict:** The $57\times$–$10{,}000\times$ 4-AP drop of heavily asymmetric static weights is driven primarily by **exponential cover-radius sparsity dilution** (high negative-trit cost pushes negative integers exponentially late so few APs fit inside the first $1500$ elements). Non-stationary position-growing weights (`(i+1)^2 * w(t)`, `1.6^i * w(t)`, alternating-sign pos) restore compact `full_ball = [-364, 364]` and 4-APs immediately rebound to `11,622–27,618`.
