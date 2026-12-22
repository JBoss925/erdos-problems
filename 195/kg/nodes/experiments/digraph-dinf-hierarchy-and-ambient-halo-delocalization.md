---
id: digraph-dinf-hierarchy-and-ambient-halo-delocalization
title: "Unified D^(inf)(P_n) Hyperedge Closure, Strict 3-Level Separation, and Ambient-Halo Delocalization"
type: theorem
domain: game-theory
status: proven
confidence: high
author: track-digraph-percol
created: 2026-12-22
sources: []
tags: [erdos-195, d-infinity-closure, ambient-halo-delocalization, strict-hierarchy, forced-precedence-digraph, lean-ready]
edges:
  - to: digraph-convex-hull-localization-and-d2-closure
    rel: implies
    note: "Lifts D^(2) to the unified 3-clause Horn fixed point D^(inf)_W(P_n), proves strict 3-level separation D^(1) < D^(2) < D^(inf) via P_16, and proves Ambient-Halo Delocalization (4-cycle 100% outside conv(P_16) at RW*=42)"
  - to: sat-multiscale-cut-pi01-phase-transition-and-coset-limsup
    rel: tests
    note: "Stress-tests all 3 finite-window SAT survivors (c=4.00, 4.50, 2r log r) on ambient halo [-3R,3R]; all 3 survive D^(1)/D^(2) yet die in Level-3 D^(inf) ambient-halo cycles"
  - to: lean-195-forced-digraph
    rel: inspired_by
    note: "Unified 3-clause Horn inductive relation ForcedInf P_n u v (15 lines in Lean 4) + explicit P_16 separation witness"
---
# Unified $D^{(\infty)}(P_n)$ Hyperedge Closure, Strict 3-Level Separation ($D^{(1)} \subsetneq D^{(2)} \subsetneq D^{(\infty)}$), and Ambient-Halo Delocalization

## Summary

Extends the Forced-Precedence Digraph hierarchy from [[digraph-convex-hull-localization-and-d2-closure]] to its complete Horn-closure fixed point $D^{(\infty)}_W(P_n)$ (`195/lab/digraph_percol/d_inf_engine.c`, `wave2_discharging_and_provenance.py`). Proves **strict 3-level separation** $D^{(1)} \subsetneq D^{(2)} \subsetneq D^{(\infty)}$ even on 100% Closed-3-AP-legal prefixes, proves **Ambient-Halo Delocalization** (breaking $D^{(1)}$'s Convex-Hull Cycle Localization via a 16-element witness whose 4-cycle lies 100% outside its convex hull at minimal halo radius $3.00\times$), and reveals that **all three** finite-window SAT survivors from [[sat-multiscale-cut-pi01-phase-transition-and-coset-limsup]] harbor hidden Level-3 ($D^{(\infty)}$) ambient-halo cycles invisible to $[-R, R]$ SAT!

---

## 1. Theorem 1 — Unified 3-Clause Horn Closure $D^{(\infty)}_W(P_n)$ (Lean-Ready!)

Fix a finite prefix $P_n = (p_0, \dots, p_{n-1})$ of distinct integers and any ambient window $W \supseteq P_n$ ($U_n = \mathbb{Z} \setminus P_n$). Define the relation $\to_\infty$ on $W$ as the least directed graph containing:
- prefix ordering $p_0 \to \dots \to p_{n-1}$ and $p_{n-1} \to u$ ($\forall u \in W \cap U_n$),

and closed under the **Unified 4-AP Horn Rule** for every 4-AP $(x_0, x_1, x_2, x_3) \subset W$ ($d = x_1 - x_0 \neq 0$, both signs of $d$):
1. **(Forward):** $x_0 \prec^+ x_1 \land x_1 \prec^+ x_2 \implies x_3 \to x_2$,
2. **(Backward):** $x_1 \prec^+ x_2 \land x_2 \prec^+ x_3 \implies x_1 \to x_0$,
3. **(Middle):** $x_0 \prec^+ x_1 \land x_2 \prec^+ x_3 \implies x_2 \to x_1$.

- **Exact Unification:** Restricting the number of terms in $P_n$ recovers the entire hierarchy cleanly:
  - $3$-in-$P_n$: Closed-3-AP Prefix Law;
  - $2$-in-$P_n$: base Forced-Precedence Digraph $D^{(1)}(P_n)$;
  - $1$-in-$P_n$: Level-2 hyperedge propagation $D^{(2)}(P_n)$;
  - $0$-in-$P_n$ (all 4 terms in $U_n$): Level-3+ pure tail propagation $D^{(\infty)}(P_n)$.
- **Soundness:** By structural induction on derivation steps, every edge $x \to y$ of $D^{(\infty)}_W(P_n)$ satisfies $f^{-1}(x) < f^{-1}(y)$ in **every** monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ extending $P_n$. Hence any directed cycle in $D^{(\infty)}_W(P_n)$ certifies prefix extinction.

---

## 2. Theorem 2 — Strict 3-Level Separation & Ambient-Halo Delocalization (`P_16` Witness!)

Consider the 16-element prefix (`wave2_discharging_and_provenance.py`):
$$P_{16} = (9, -5, -10, 3, -6, 8, 2, -11, -4, 5, 4, -8, -13, 0, -14, -2), \qquad \operatorname{conv}(P_{16}) = [-14, 9].$$
Verified exactly on ALL of $\mathbb{Z}$:
- **Zero internal monotone 4-APs** (`n4 = 0`) and **zero open 3-APs** (`nopen = 0`, 100% Closed-3-AP-legal!).
- **$D^{(1)}(P_{16})$ is ACYCLIC** (on all of $\mathbb{Z}$).
- **$D^{(2)}(P_{16})$ is ACYCLIC** even on ambient halo $W = [-100, 100]$ ($> 7\times$ hull radius!).
- **$D^{(\infty)}_W(P_{16})$ is CYCLIC** with exact minimal halo radius **$R_W^* = 42 = 3.00 \times 14$** (acyclic on $R_W \le 41$, cyclic at $R_W = 42$!), producing the 4-cycle:
  1. `[L1]` $-22 \to -18$ via $D^{(1)}(-10 \prec -14)$ on AP $(-10, -14, -18, -22)$,
  2. `[L3]` $-18 \to -21$ via $D^{(3)}_{\text{BWD}}(-18 \prec^+ -15 \prec^+ -12)$ on AP $(-21, -18, -15, -12)$,
  3. `[L2]` $-21 \to -17$ via $D^{(2)}_{\text{R2}}(a = -13 \in P_{16},\; -21 \prec^+ -25)$ on AP $(-13, -17, -21, -25)$,
  4. `[L3]` $-17 \to -22$ via $D^{(3)}_{\text{BWD}}(-17 \prec^+ -12 \prec^+ -7)$ on AP $(-22, -17, -12, -7)$.

**Two Major Structural Consequences:**
1. **Strict 3-Level Hierarchy:** Combined with our $n = 22$ witness in [[digraph-convex-hull-localization-and-d2-closure]], we have $D^{(1)} \subsetneq D^{(2)} \subsetneq D^{(\infty)}$ on 100% Closed-3-AP-legal prefixes.
2. **Breaking Convex-Hull Localization:** Unlike $D^{(1)}$ (whose cycles lie strictly inside $(L, R)$), EVERY vertex of $P_{16}$'s $D^{(\infty)}$ 4-cycle $\{-22, -18, -21, -17\}$ lies **strictly outside $\operatorname{conv}(P_{16}) = [-14, 9]$**, and its derivation requires non-local ambient-halo witnesses out to radius $R_W^* = 42 = 3.00 \max|P_{16}|$!

---

## 3. Ambient-Halo Stress Test on `#198` Finite-Window SAT Survivors

Extracting surviving multi-scale cut SAT models from `195/lab/sat_tworay/attack_c_multiscale_cut.py` (`wave2_dinf_sat_stress.py`) and tracing prefixes $P_k$ on ambient halo $W = [-3R, 3R]$ (both strictly and ignoring open 3-APs to isolate pure digraph cycles):

| SAT Survivor (`#198`) | Strict Closed-3-AP Death | Pure $D^{(1)}$ (all steps) | Pure $D^{(2)}$ (all steps) | **Pure $D^{(\infty)}$ (Level-3!)** | Cycle Vertices & Ambient Escape |
|---|---|---|---|---|---|
| `sat_c400_R31` ($R=31$) | $k=22$ ($x=-31$) | **SURVIVED all 63** | **SURVIVED all 63** | **KILLED at $k=37$ (`d3E=34`)** | 3-cycle $20 \to 24 \to 33 \to 20$ (escapes $R=31$ via `33, 42`!) |
| `sat_c450_R35` ($R=35$) | $k=24$ ($x=-23$) | **SURVIVED all 71** | **SURVIVED all 71** | **KILLED at $k=35$ (`d3E=41`)** | 5-cycle in `[-41, -10]` (escapes $-R=-35$ via `-41, -52, -80, 52`!) |
| `sat_2rlogr_R35` ($R=35$) | $k=14$ ($x=-22$) | **SURVIVED all 71** | **SURVIVED all 71** | **KILLED at $k=25$ (`d3E=276`)** | 54-vertex giant SCC in `[-79, 60]`! |

**Exact 3-Cycle on `sat_c400_R31` ($k = 37$, `R = 31`):**
- `[in L2]` $20 \to 24$ via $D^{(2)}_{\text{R2}}(a = 28 \in P_{37},\; 20 \prec^+ 16)$,
- `[HALO L3]` $24 \to 33$ via $D^{(3)}_{\text{MID}}(42 \prec^+ 33 \land 24 \prec^+ 15,\; d=-9)$,
- `[HALO L1]` $33 \to 20$ via $D^{(1)}(-6 \prec 7)$.

Thus **every** tested finite-window SAT survivor — even superlinear $2r\log_2(r+2)$ — harbors hidden Level-3 ambient-halo cycles outside $[-R, R]$ that are completely invisible to $[-R, R]$ SAT!
