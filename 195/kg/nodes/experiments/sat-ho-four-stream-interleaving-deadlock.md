---
id: sat-ho-four-stream-interleaving-deadlock
title: "Complete Refutation of 4-Stream Ho-Interleaving (E+, E-, O+, O-): 6-Element Elementary Deadlock & 25/25 Mirror Crossing Table"
type: obstruction
domain: computation
status: proven
confidence: high
author: track-sat-tworay
created: 2026-12-22
sources: []
tags: [erdos-195, sat, ho-interleaving, four-stream, crossing-rectangle, deadlock, refutation]
edges:
  - to: self-similar-block-grammars-l-systems
    rel: contradicts
    note: "Refutes the 4-stream Ho-interleaving ansatz via a 6-element elementary deadlock for standard offsets and 25/25 finite mirror deadlocks"
  - to: ho-2026-four-ap-free-nat
    rel: tests
    note: "Implements Ho's exact pi_Ho through stage 4 (354 terms) and extracts finite cross-zero 4-AP crossing rectangles"
  - to: feingold-2026-automatic-orders-and-ho-obstructions
    rel: witnesses
    note: "Provides explicit finite crossing-rectangle deadlocks complementing Feingold's Theorem 1 on Ho non-extendability"
  - to: marquez-2026-two-ray-no-cross
    rel: tests
    note: "Exhibits explicit finite crossing rectangles violating NoCross(pi_Ho^-1, pi_Ho^-1) across all 25 mirror offsets"
---
# Complete Refutation of the 4-Stream Ho-Interleaving Ansatz (`E+, E-, O+, O-`)

## 1. Exact Implementation & Verification of Ho's $\pi_{\mathrm{Ho}}$ (`arXiv:2609.12780`)

We implemented Boon Suan Ho's exact recursive algorithm `Extend(P, T)` (`195/lab/sat_tworay/attack_b_ho4stream.py`), reproducing the published stages digit-for-digit:
- Stage 0 (`T={0}`): `[0]` (len 1)
- Stage 1 (`T={1}`): `[0, 1]` (len 2)
- Stage 2 (`T={2}`): `[0, 1, 3, 2]` (len 4)
- Stage 3 (`T={4}`): `[0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4]` (len 11, max 15)
- Stage 4 (`T={8}`): length 354, max 2,623, starting `[0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4, 2063, 1039, 527, 2575, 1551, ...]`.
Direct exhaustive checking confirmed **0 monotone 4-APs** on `pi_Ho[:300]`.

---

## 2. Zero-SAT 6-Element Elementary Deadlock for Standard 4-Stream Ho Interleaving

Consider the canonical 4-stream Ho-interleaving ansatz partitioning $\mathbb{Z} = E_+ \sqcup E_- \sqcup O_+ \sqcup O_-$:
$$E_+(n) = 2\pi_{\mathrm{Ho}}(n),\quad E_-(n) = -2 - 2\pi_{\mathrm{Ho}}(n),\quad O_+(n) = 1 + 2\pi_{\mathrm{Ho}}(n),\quad O_-(n) = -1 - 2\pi_{\mathrm{Ho}}(n).$$

**Theorem (6-Element Deadlock — Ready for 15-Line Lean 4 Formalization):** *No interleaving schedule $W \in \{E_+, E_-, O_+, O_-\}^*$ reaching index 4 in both $E_+$ and $E_-$ is monotone-4-AP-free.*

*Proof:* In $\pi_{\mathrm{Ho}}$, positions satisfy $\operatorname{pos}(0) = 0 < \operatorname{pos}(1) = 1 < \operatorname{pos}(2) = 3$. Therefore:
- Inside $E_+$, we have $0 \prec 2 \prec 4$.
- Inside $E_-$, we have $-2 \prec -4 \prec -6$.

In any merged total order extending $E_+$ and $E_-$:
- If $0 \prec -2$, then $(0, -2, -4, -6)$ is a monotone 4-AP (common difference $d = -2$).
- If $-2 \prec 0$, then $(-2, 0, 2, 4)$ is a monotone 4-AP (common difference $d = +2$).

Contradiction on **just 6 integers** $\{-6, -4, -2, 0, 2, 4\}$! $\square$

More generally, **any** offset $\delta \ge 1$ for which $0 \prec \delta \prec 2\delta$ in $\pi_{\mathrm{Ho}}$ yields the identical 6-element deadlock $\{-3\delta, -2\delta, -\delta, 0, \delta, 2\delta\}$; inside `pi_Ho[:354]` this alone immediately kills $\delta \in \{1, 2, 3, 4, 5, 6, 7, 9, 11, 15\}$!

---

## 3. Exhaustive 2-Stream Mirror & Shifted 4-Stream Deadlock Tables

### A. 2-Stream Mirror Interleaving ($\pi_{\mathrm{Ho}}$ vs. $-\text{offset} - \pi_{\mathrm{Ho}}$, offsets $1 \dots 25$)
Noting that 2-stream interleaving with fixed internal orders is exact polynomial-time rectangle-crossing detection (every cross-stream 4-AP is a unit forcing clause on the interleaving matrix $X_{i,j}$), **25 out of 25 mirror offsets $\text{offset} \in \{1, \dots, 25\}$ deadlock finitely within prefix length $M \le 327$** (`attack_b_deep.py`):

| Offset | Deadlock Prefix $M$ | Mechanism | Crossing 4-AP Pair |
|---:|---:|---|---|
| 1 | **4** | `1+3_inc` vs `1+3_dec` | `(-1, 0, 1, 2)` vs `(0, -1, -2, -3)` |
| 2 | **11** | `1+3_inc` vs `1+3_dec` | `(-2, 0, 2, 4)` vs `(0, -2, -4, -6)` |
| 3 | **10** | `1+3_inc` vs `1+3_dec` | `(-3, 0, 3, 6)` vs `(0, -3, -6, -9)` |
| 4, 5 | **308** | `1+3_inc` vs `1+3_dec` | `(-5, 3, 11, 19)` vs `(1, -7, -15, -23)` / `(0, -8, -16, -24)` |
| 6 | **237** | `1+3_inc` vs `1+3_dec` | `(-17, 7, 31, 55)` vs `(11, -13, -37, -61)` |
| 10 | **217** | **`2+2_inc` vs `2+2_dec`** | `(-1305, -521, 263, 1047)` vs `(623, 63, -497, -1057)` |
| 18 | **135** | **`2+2_inc` vs `2+2_dec`** | `(-2593, -1025, 543, 2111)` vs `(1231, 111, -1009, -2129)` |
| All $7..25$ | **$\le 327$** | 23 `1+3` + 2 `2+2` | **25/25 deadlocked, 0 survivors!** |

### B. Full 4-Stream Shifted & Asymmetric SAT Sweep (`attack_b_ho4stream.py`, `attack_b_deep.py`)
- Standard `(0, -2, 1, -1)`, Shifted-E `(0, -4, 1, -1)`, and Asymmetric-Scale `(2, -2, 4, -4)`: all **UNSAT at $K = 4$ ($L = 16$)** in `0.005s`.
- Shifted grid $E_- = -2a - 2\pi_{\mathrm{Ho}}, O_- = -(2c-1) - 2\pi_{\mathrm{Ho}}$ for $(a, c) \in \{1..5\} \times \{1..4\}$: **18/20 UNSAT already at $K \le 12$** ($L \le 48$); the remaining two (`(4,4)` and `(5,4)`) already deadlock inside the $E_+ \leftrightarrow E_-$ sub-pair at $M = 308$.
- **Global Synthesis with Feingold (Dec 2026):** Because $x \mapsto 2x$ is an affine isomorphism $\mathbb{N}_0 \to E_+$, Feingold's Theorem 1 (`feingold-2026-automatic-orders-and-ho-obstructions`) rules out **any** 4-AP-free bijection of $\mathbb{Z}$ restricting to $\pi_{\mathrm{Ho}}$ on $E_+$ regardless of the remaining 3 streams. Our experiments confirm this hypothesis is completely falsified even on finite prefixes (and for the standard ansatz, on just 6 integers!).
