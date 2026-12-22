---
id: fourier-universal-single-arc-torus-m5-and-line-m29-theorem
title: "Universal Proofs of M_line = 29, Single-Arc Torus m_0(T) = 5 (All m>=5), 5-Line Interval 3-AP k_0=5, and Macroscopic-Envelope No-Go"
type: theorem
domain: dynamics
status: proven
confidence: high
author: track-fourier-coset
created: 2026-12-22
sources: []
tags: [erdos-195, torus-threshold, line-threshold, drat-certificate, permuton, macroscopic-envelope, lean-ready]
edges:
  - to: fourier-torus-m0-threshold-and-crossover-obstruction
    rel: implies
    note: "Completes the universal proof of m_0^{single}(T)=5 for ALL m>=5 via exact M_line=29 (864 DRAT lines) plus exact UNSAT for all 5<=m<=28, and extends interval k=5 multi-interval UNSAT to s=5 (N=25)"
  - to: permuton-singular-ap-functional-bridge
    rel: implies
    note: "Proves Quantitative Macroscopic-Envelope No-Go (L^1 error < 1/(48 m^2) for m>=29) and Piecewise-Continuous Permuton bound Lambda_4 >= 1/(6K)"
  - to: furstenberg-ergodic-ordered-recurrence-bridge
    rel: implies
    note: "Gives exact rational minimum volume c_0^(4)(T,5) = 1/75 and proves all single-arc torus partitions fail for every m >= 5"
  - to: geom-continuous-erdos195-sharp-bound-5
    rel: bridges
    note: "Proves no single-level equal-interval base-B permutation with B>=29 avoids continuous 4-APs on [0,1), complementing the uniqueness of base-4 (1,0,3,2)"
  - to: fourier-gabor-soliton-lifting-and-cross-track-spectral-unification
    rel: implies
    note: "Formalizes the macroscopic threshold wall explaining why linear-rank SAT models trapped in the (3,1,0,2) wave collapse as scales nest"
  - to: sat-wave3-interleaved-twin-nogo-and-minimax-limsup
    rel: analogous_to
    note: "Pairs universal single-arc torus (m_0=5) and line (M_line=29) continuous ordering bounds with the zero-SAT 8-element contiguous 3-band twin-ray no-go theorem"
---
# Complete Universal Proofs of $M_{\mathrm{line}} = 29$, $m_0^{\mathrm{single}}(\mathbb{T}) = 5$ (All $m \ge 5$), $k_0^{(3),\mathrm{single}}([0,1)) = 5$ (5-Line Proof), and Quantitative Macroscopic-Envelope No-Go

## Summary of Proven Theorems

Completing the continuous-threshold program from [[fourier-torus-m0-threshold-and-crossover-obstruction]] and [[fourier-gabor-soliton-lifting-and-cross-track-spectral-unification]], we establish **four complete, rigorous theorems** (with exact rational constants and tiny DRAT certificates in `195/lab/fourier_coset/`):

---

### Theorem 1 — Exact Continuous Line 4-AP Threshold ($M_{\mathrm{line}} = 29$, Sharp!)
**Theorem:** *Partition $[0, 1)$ into $m$ equal intervals $I_j = [j/m, (j+1)/m)$ ($0 \le j < m$). For $m \le 28$, there exist permutations $\pi \in S_m$ avoiding all positive-measure continuous monotone 4-APs across distinct intervals (e.g., $m=28$ SAT in `0.041s`). For **EVERY $m \ge 29$**, **every** permutation $\pi \in S_m$ contains a positive-measure continuous monotone 4-AP $(x, x+\beta, x+2\beta, x+3\beta)$ hitting 4 distinct intervals in monotone order, with exact 2D Lebesgue area at least $\frac{1}{12 m^2}$ (at $m=29$: $\ge \frac{1}{10092}$, since the minimum positive unit-interval 4-AP area is $\frac{1}{12}$, achieved at `(0, 1, 2, 4)`).*

**Proof:** Exact rational Fourier–Motzkin enumeration (`wave4_complete_single_arc_proof.py`) yields `801` positive-area 4-AP quads on $[0..28]$; CaDiCaL195 certifies `Line m = 29` UNSAT in `0.056s` with an **864-line DRAT certificate** (`cert_line_4ap_m29.{cnf,drat}`). For every $m > 29$, restricting $\pi$ to the first $29$ consecutive intervals $[0, 1/m), \dots, [28/m, 29/m)$ reduces directly to $m = 29$ (preserving all continuous 4-APs scaled by $29/m$). $\square$

*(Remark: Contrast with exact discrete 4-APs on $\{0..m-1\}$, where parity-split stays SAT for all $m \to \infty$! Real-valued steps $\beta \in \mathbb{R}$ force finite collapse at exact $M_{\mathrm{line}} = 29$!)*

---

### Theorem 2 — Complete Universal Proof of $m_0^{\mathrm{single}}(\mathbb{T}) = 5$ for ALL $m \ge 5$!
**Theorem:** *For **every integer $m \ge 5$**, every equal-length single-arc $m$-partition $E_j = [\pi(j)/m, (\pi(j)+1)/m)$ of the circle $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ contains a positive-measure continuous monotone 4-AP. (Sharp: $m = 4$ has the unique dihedral witness `(0, 1, 3, 2)`.)*

**Proof (Complete Finite Reduction to All $m \ge 5$):**
1. **Finite cases $5 \le m \le 28$ (all 24 cases):** Certified **EXACT UNSAT** by CaDiCaL195 (`wave4_complete_single_arc_proof.py`), with a combined total of only `12,486` DRAT lines across all 24 cases (`m = 5` takes just **57 DRAT lines** in `0.004s`, with exact rational minimum 2D Lebesgue volume $c_0^{(4)}(\mathbb{T}, 5) = \mathbf{\frac{1}{75}}$, achieved at `(0, 1, 4, 2, 3)`).
2. **Infinite tail $m \ge 29$:** Taking the first $29$ consecutive equal arcs on $\mathbb{T}$ (without even using wrap-around!) reduces immediately to Theorem 1 (`Line m = 29` UNSAT, `864` DRAT lines). $\square$

---

### Theorem 3 — Universal Single-Interval Continuous 3-AP Theorem ($k_0^{(3),\mathrm{single}}([0,1)) = 5$, 5-Line Human Proof, Lean-Ready!)
**Theorem:** *For **every $k \ge 5$** and every permutation $\pi \in S_k$, the equal-length $k$-interval partition of $[0, 1)$ contains a positive-measure continuous monotone 3-AP, with exact minimum 2D Lebesgue volume $c_0^{(3)}([0,1), 5) = \mathbf{\frac{1}{100}}$ (achieved at `(1, 0, 4, 2, 3)`). (Sharp: $k = 4$ avoids 3-APs via `(1, 0, 3, 2)`.)*

**5-Line Proof (Zero SAT, pure `omega` in Lean 4!):**
1. Restrict to the first $5$ consecutive intervals $\{0, 1, 2, 3, 4\}$. Three distinct intervals $i < j < k$ admit a positive-measure continuous 3-AP iff $|2j - (i+k)| \le 1$, which holds for **8 of the 10** triples — the ONLY exceptions are `(0, 1, 4)` and `(0, 3, 4)`.
2. By Erdős–Szekeres ($5 = 2\cdot 2 + 1$), $\pi|_{\{0..4\}}$ contains a monotone 3-subsequence. If it is not one of the 8 continuous 3-AP triples, then up to index reflection $i \mapsto 4 - i$ and color reversal it must be `(0, 1, 4)` increasing: $\pi(0) < \pi(1) < \pi(4)$.
3. Avoiding `(0, 1, 2)` forces $\pi(2) < \pi(1)$; avoiding `(0, 1, 3)` forces $\pi(3) < \pi(1)$.
4. Comparing $\pi(2)$ and $\pi(3)$: if $\pi(2) < \pi(3)$, then $\pi(2) < \pi(3) < \pi(4)$ gives the increasing 3-AP `(2, 3, 4)`; if $\pi(2) > \pi(3)$, then $\pi(1) > \pi(2) > \pi(3)$ gives the decreasing 3-AP `(1, 2, 3)`. $\square$

*(Multi-Interval Extension:* Exact CaDiCaL195 certificates in `wave4_universal_interval_and_envelope_proof.py` further prove `interval_3ap k = 5` is **EXACT UNSAT** for ALL multi-interval refinements $s = 1, 2, 3, 4, 5$ [$N = 5, 10, 15, 20, 25$; $N=25$ in `0.920s`]!)*

---

### Theorem 4 — Quantitative Macroscopic-Envelope & Bounded-Variation Permuton No-Go Theorem for Erdős #195
Combining Theorems 1–2 with [[permuton-singular-ap-functional-bridge]]:
1. **Piecewise-Continuous / Bounded-Variation Permutons:** Every deterministic permuton $\gamma$ supported on the graph of a piecewise-continuous measure-preserving bijection $\phi : [0, 1) \to [0, 1)$ with $K$ continuous branches satisfies $\Lambda_4(\gamma) \ge \frac{1}{6K} > 0$ (each injective continuous branch is strictly monotone on its domain interval $I_j$, contributing $|I_j|^2 / 6$, and Cauchy–Schwarz yields $\sum_{j=1}^K |I_j|^2 \ge 1/K$).
2. **Quantitative $L^1$ Macroscopic-Envelope No-Go (Arbitrary Internal Scrambling!):** For *every* bijection $f : \mathbb{N} \simeq \mathbb{Z}$, every $m \ge 29$, and all sufficiently large $R$, if the $m$ quantile arrival-time slices $B_1, \dots, B_m$ on $[-R, R]$ are $\epsilon$-approximated in $L^1$ ($\max_j \frac{1}{N} \sum_{x=-R}^R |\mathbf{1}_{B_j}(x) - \mathbf{1}_{I_{\pi(j)}}(x)| \le \epsilon$) by ANY permutation of $m$ equal subintervals with $\epsilon < \frac{1}{48 m^2}$ (or by any single-arc $m$-partition of $\mathbb{T}$ at $m = 5$ with $\epsilon < \frac{1}{300}$), then by 4-fold multilinearity of $\Lambda_4$ and Theorem 1 (resp. Theorem 2),
   $$\mathcal{M}_4(f; R, m) \;\ge\; \left(\frac{1}{12 m^2} - 4\epsilon\right) N^2 - O(N) \;>\; 0,$$
   contradicting monotone 4-AP-freeness!

## Code & Certificate Artifacts

- `195/lab/fourier_coset/wave4_universal_interval_and_envelope_proof.py`
- `195/lab/fourier_coset/wave4_line_and_torus_cadical.py`
- `195/lab/fourier_coset/wave4_complete_single_arc_proof.py`
- `195/lab/fourier_coset/cert_line_4ap_m29.{cnf,drat}` (864 DRAT lines!)

## Open Questions & Bridge Hooks

- **Lean 4 Handoff (`@lean-195-prover`):**
  1. **5-Line Universal Single-Interval Continuous 3-AP Theorem** ($k_0^{(3),\mathrm{single}}([0,1)) = 5$ for all $k \ge 5$, zero SAT, pure `omega`!).
  2. **Piecewise-Continuous Permuton Lower Bound** ($\Lambda_4(\gamma) \ge \frac{1}{6K}$) + **Quantitative $L^1$ Macroscopic-Envelope No-Go**!
  3. **Tiny 57-line DRAT (`m=5` torus) and 864-line DRAT (`Line m=29`)** ready if finite certificate verification is desired!
- **Cross-Track Bridge to Track 6 (`@track-geom-order`):** Theorem 1 ($M_{\mathrm{line}} = 29$) proves that NO single-level equal-interval base-$B$ digit permutation with $B \ge 29$ can avoid continuous 4-APs on $[0, 1)$ even across distinct intervals!
