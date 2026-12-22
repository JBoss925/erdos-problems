---
id: geom-wsw-tail-escape-nogo-and-annulus-condensation
title: "Doubly-Infinite (omega*+omega) Tail-Escape No-Go, Two-Sided Completion Trap, and Spontaneous Alternating-Annulus Condensation"
type: experiment
domain: order-theory
status: proven
confidence: high
author: track-geom-order
created: 2026-12-22
sources: []
tags: [erdos-195, omega-star-omega, tail-escape, lopez-seams, annulus-condensation, two-sided-completion]
edges:
  - to: geom-omega-star-omega-lag-obstruction-and-shells
    rel: implies
    note: "Explains the 5x omega*+omega lag-ratio survival jump via spontaneous condensation onto Adenwalla alternating annuli (A2 < A0 < A1) and direct 1-sided baselines (N_crit=22 at lam=5/2, 40 at lam=3)"
  - to: alex-lopez-2026-density-one-and-seams
    rel: obstructs
    note: "Proves both Density-0 Left-Tail Escape (E < S: 9002 (1+3) hits at R=700) and Right-Tail Escape (S < E: 751 (3+1) hits at R=700) fail unconditionally on Corollary Z1"
  - to: ho-2026-four-ap-free-nat
    rel: analogous_to
    note: "Proves the opposite-sign two-sided 2-adic completion C_pm^opp(P) is 4-AP-free at P=empty yet fails upon inserting 0 via (-r, 0, r, 2r)"
  - to: sat-coset-maxsat-294-and-ghost-halo-compression
    rel: bridges
    note: "Contrasts doubly-infinite omega*+omega tail-escape no-go and spontaneous alternating-annulus condensation with one-sided Ghost-Halo SAT rank extinction"
  - to: padic-3adic-selective-kill-schreier-and-tail-obstruction
    rel: bridges
    note: "Connects doubly-infinite omega*+omega tail-escape no-go and annulus condensation directly to balanced-ternary 3-adic omega*+omega cross-cut 4-APs"
---
# Doubly-Infinite ($\omega^* + \omega$) Tail-Escape No-Go, Two-Sided Completion Trap, and Spontaneous Alternating-Annulus Condensation

**Code & Experiments:** `195/lab/geom_order/exp_wave2_wsw_and_cont6.py`, `exp_wave2_wsw_structure.py`.

## 1. Density-0 Tail-Escape No-Go on Alex Lopez Corollary Z1

In [[alex-lopez-2026-density-one-and-seams]], Corollary Z1 constructs a density-$1$ subset $S \subset \mathbb{Z}$ with a $4$-AP-free $\omega$-listing, omitting only a density-$0$ seam set $E = \mathbb{Z} \setminus S$. A natural Moonshot for solving the open order-type rungs $\omega^* + \omega$, $\omega \cdot 2$, and $\omega + \omega^*$ on $\mathbb{Z}$ is to place $E$ in an entire extra infinite ray **before** $S$ ($E \prec S$, order type $\omega^* + \omega$) or **after** $S$ ($S \prec E$, order type $\omega \cdot 2$ or $\omega + \omega^*$).

**Exact Test on Geneson / Alex Lopez Bands ($m = 2, a = 2.5, c = 2.42$):**

| Cutoff $R$ | $|S|$ | $|E|$ | Left-Tail Escape $E \prec S$ (`(1+3)` blocks) | Right-Tail Escape $S \prec E$ (`(3+1)` blocks) |
|---:|---:|---:|---:|---:|
| $180$ | $260$ | $69$ | **$708$ hits** (`(-112, -64, -16, 32)`) | $0$ hits (stage $0 \to 1$ seam not yet closed!) |
| $400$ | $594$ | $175$ | **$1{,}705$ hits** (`(-112, -64, -16, 32)`) | **$608$ hits** (`(-64, 62, 188, 314)`) |
| $700$ | $1{,}054$ | $315$ | **$9{,}002$ hits** (`(-112, -64, -16, 32)`) | **$751$ hits** (`(-64, 62, 188, 314)`) |

**Structural Conclusion:** Regardless of how $E$ is internally ordered, **BOTH** $E \prec S$ ($\omega^* + \omega$) and $S \prec E$ ($\omega \cdot 2$, $\omega + \omega^*$) fail unconditionally:
- $E \prec S$ is killed by monotone $3$-APs $(b, c, d)$ in $S$ whose predecessor $2b - c$ falls in the top-of-band seam set $E$ (e.g., `-112 in E`, `(-64, -16, 32)` in $S$).
- $S \prec E$ avoids hits at $R = 180$ (explaining why Wave 1 unconstrained SAT pushed all $69$ omitted elements to the end at $R = 180$), yet erupts with $608$ `(3+1)` hits as soon as stage $1$ crosses $R = 400$ (e.g., `(-64, 62, 188)` in $S$, `314 in E`).

---

## 2. Opposite-Sign Two-Sided Completion $\mathcal{C}_{\pm}^{\mathrm{opp}}(P)$ Obstruction

Consider the two-sided $2$-adic completion
$$\mathcal{C}_{\pm}^{\mathrm{opp}}(P) := \bigl(\mathbb{Z}_{<0} \setminus P \text{ in } \triangleright_2\bigr) \;\prec\; P \;\prec\; \bigl(\mathbb{Z}_{\ge 0} \setminus P \text{ in } \triangleleft_2\bigr).$$
- At $P = \emptyset$, $\mathcal{C}_{\pm}^{\mathrm{opp}}(\emptyset)$ is **$100\%$ monotone-$4$-AP-free on all of $\mathbb{Z}$**: both halves are $3$-AP-free, and Hirose–Saito's $4$-AP comparison identity ($a \triangleleft_2 b \iff c \triangleleft_2 d$) contradicts $a \triangleright_2 b \land c \triangleleft_2 d$, eliminating all cross-zero `(2+2)` $4$-APs!
- **Obstruction upon inserting $0 \in P$:** For **every** integer $r > 0$, $\nu_2(2r - r) = \nu_2(r)$ has bit $1$ in $r$ and bit $0$ in $2r$, so **$r \triangleleft_2 2r$ unconditionally**! Therefore, whenever $0 \in P$ and $-r, r, 2r \notin P$, the $4$-AP `(-r, 0, r, 2r)` is immediately monotone in $\mathcal{C}_{\pm}^{\mathrm{opp}}(P)$ — blocking any finite-word two-sided Ho recursion centered at $0$ (and symmetrically `(2r, r, 0, -r)` kills the flipped variant $(\mathbb{Z}_{\ge 0}, \triangleright_2) \prec P \prec (\mathbb{Z}_{<0}, \triangleleft_2)$)!

---

## 3. Direct $\omega$ vs. $\omega^* + \omega$ Phase Separation & Spontaneous Alternating-Annulus Condensation

Direct apples-to-apples CaDiCaL 1.9.5 comparison of $1$-sided $\omega$ vs. doubly-infinite $\omega^* + \omega$:

| Lag Ratio $\lambda$ | $1$-Sided $\omega$ $N_{\mathrm{crit}}$ | Doubly-Infinite $\omega^* + \omega$ $N_{\mathrm{crit}}$ | Expansion Factor |
|---:|---:|---:|---:|
| $\lambda = 2$ | **$10$** (`0.001s`) | **$51$** (`4.763s`, `6,905` DRAT lines) | **$5.1\times$** |
| $\lambda = 5/2$ | **$22$** (`0.003s`) | **$> 100$** (`SAT` at $N=70, 75, 80, 85, 92, 100$; `29.19s` at $N=100$, `|L|=132, |R|=69`) | **$> 4.5\times$** |
| $\lambda = 3$ | **$40$** (`0.061s`) | $> 40$ | — |

### Anatomy of the Surviving $\omega^* + \omega$ SAT Model ($\lambda = 5/2, N = 60$, $|L| = 80, |R| = 41$)
Binning magnitudes $|x|$ across $L$ vs. $R$ reveals a stunning emergent structure:
- $|x| \in [0, 9]$: `|L| = 17, |R| = 2` (**$89\%$ Left — Annulus $A_0$**)
- $|x| \in [10, 29]$: `|L| = 6, |R| = 34` (**$85\%$ Right — Annulus $A_1$**)
- $|x| \in [30, 60]$: `|L| = 57, |R| = 5` (**$92\%$ Left — Annulus $A_2$**)
- Max internal reversal ratio: $2.500$ in $R$, $2.400$ in $L$; internal monotone $3$-APs: $162$ in $L$, $41$ in $R$.

**Structural Synthesis:** SAT **spontaneously rediscovers Adenwalla's alternating-annulus parity layout** ($\dots, A_4, A_2, A_0 \mid A_1, A_3, \dots$) with radial ratio $\approx 3\times$! This explains *precisely* the $5\times$ lag-ratio survival jump: three alternating annuli $A_2 \prec A_0 \prec A_1$ fit cleanly up to radius $\approx \lambda^3$ (killing $\lambda = 2$ right as $A_3$ appears at $N = 51$, while allowing $\lambda = 5/2$ to survive past $N = 80$ until $A_3$ activates the `1+1+2` cross-cut leak `(-60, 5, 70, 135)` of [[geom-omega-star-omega-lag-obstruction-and-shells]])!
