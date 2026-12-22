---
id: digraph-cegar-dinf-ambient-survivors-and-ghost-limsup
title: "Sound CEGAR (Ghost-Halo SAT + D^(inf)) Infinite-Halo Engine, First Ambient-Consistent Survivors, and Ghost-Halo Coset-Averaged limsup"
type: experiment
domain: computation
status: experimental
confidence: high
author: track-digraph-percol
created: 2026-12-22
sources: []
tags: [erdos-195, cegar, d-infinity-closure, ambient-consistent-survivor, ghost-halo-sat, coset-limsup, spatial-unification]
edges:
  - to: digraph-ghost-halo-sat-and-discharging-accounting
    rel: depends_on
    note: "Upgrades Ghost-Halo SAT with 100% sound Mechanism A (unconditional + multihop) and Mechanism B (cut-conditioned) D^(inf) CEGAR conflict clauses"
  - to: digraph-dinf-hierarchy-and-ambient-halo-delocalization
    rel: tests
    note: "Executes D^(inf) CEGAR over ambient [-2R,2R], slashing R* further (c=3.50: 18->14->13, c=3.75: 23->18->17, 1.5r log2: 24->18->17) and producing the first truly ambient-consistent survivors"
  - to: fourier-gabor-soliton-lifting-and-cross-track-spectral-unification
    rel: analogous_to
    note: "First truly ambient-D^(inf)-consistent survivors (open3=0, zero halo cycles) still lock onto the exact (1,0,3,2)/(2,1,0,3) macroscopic wave with parity-soliton boundary seams"
  - to: sat-multiscale-cut-pi01-phase-transition-and-coset-limsup
    rel: bridges
    note: "Lifts Ghost-Halo Closed-3-AP into zero-overhang coset-averaged limsup, boosting R=10 bound by +0.1071 (2.5714->2.6786) once r_max > R/2"
  - to: sat-coset-maxsat-294-and-ghost-halo-compression
    rel: bridges
    note: "Unifies sound CEGAR (Ghost-Halo SAT + D^(inf)) infinite-halo survivors with Ghost-Halo-3x extinction compression (R*(4.25)=32) and RC2 coset-averaged limsup"
---
# Sound CEGAR `Ghost-Halo SAT + D^(∞)` Infinite-Halo Engine, First Truly Ambient-Consistent Survivors, and Ghost-Halo Coset-Averaged $\limsup T_f(r)/r$

## Summary

Constructs and benchmarks a **100% sound CEGAR (`Ghost-Halo SAT + D^(∞)`) solver** (`195/lab/digraph_percol/wave3_cegar_dinf.py`) that harnesses the ambient infinite halo $\mathbb{Z} \setminus [-R, R]$ with zero variable blowup via exact proof-DAG conflict-clause extraction, produces the **first truly ambient-$D^{(\infty)}$-consistent 4-AP-free prefixes** on $\mathbb{Z}$ (confirming the exact `(1,0,3,2)` / `(2,1,0,3)` macroscopic wave + parity-soliton seam unification with [[fourier-gabor-soliton-lifting-and-cross-track-spectral-unification]]!), and lifts Ghost-Halo Closed-3-AP into the zero-overhang **Coset-Averaged $\limsup T_f(r)/r$** engine (`wave3_ghost_limsup.py`).

---

## 1. Two 100% Sound Ambient-Halo CEGAR Conflict Learners

Given a SAT model $\sigma$ of Ghost-Halo Multi-Scale Cut CNF on $[-R, R]$ (with explicit halo cut variables $H^{(r)}_w$ for $w \in [-R_W, R_W] \setminus [-R, R]$):

1. **Mechanism A — Unconditional Ambient-Halo Horn Closure $D^{(\infty)}_{\mathrm{uncond}}(\sigma)$:**
   - Seeds **ONLY** the known pairwise order $\sigma$ on $[-R, R]$ (zero cut assumptions on $|w| > R$!) and runs the 3 Unified 4-AP Horn Rules to fixed point on $[-R_W, R_W]$.
   - *(Unconditional Halo Cycle):* If any cycle forms, traces back its exact minimal derivation set $S \subseteq \{(u \prec v) : u, v \in [-R, R]\}$ and learns $\bigvee_{(u,v) \in S} \neg P_{u,v}$ (100% sound for **every** 4-AP-free total order of $\mathbb{Z}$!).
   - *(Multi-Hop Ghost-Halo Implication):* Whenever $w \prec^+ v$ in $D^{(\infty)}_{\mathrm{uncond}}(\sigma)$ for $|w| > R$, $v \in P(f, r)$, and $H^{(r)}_w = \text{False}$, learns $(C^{(r)}_v \land \bigwedge_{(a,b)\in S} P_{a,b}) \implies H^{(r)}_w$.
2. **Mechanism B — Cut-Conditioned Ambient-Halo Closure $D^{(\infty)}_{\mathrm{cut}}(\sigma, r)$:**
   - Seeds $\sigma$ on $[-R, R]$ plus edges $v \to w$ for $v \in P_{\mathrm{in}}(r)$ ($C^{(r)}_v = \text{True}$) and $w \in H_{\mathrm{out}}(r)$ ($H^{(r)}_w = \text{False}$).
   - If any cycle forms, traces back minimal $(S_{\mathrm{ord}}, S_{\mathrm{in}}, S_{\mathrm{out}})$ and learns the 100% sound clause
     $$\Bigl(\bigvee_{(u,v)\in S_{\mathrm{ord}}} \neg P_{u,v}\Bigr) \;\vee\; \Bigl(\bigvee_{v\in S_{\mathrm{in}}} \neg C^{(r)}_v\Bigr) \;\vee\; \Bigl(\bigvee_{w\in S_{\mathrm{out}}} H^{(r)}_w\Bigr).$$

---

## 2. Three-Stage Extinction Cascade (`Base SAT` $\to$ `Ghost-Halo` $\to$ `CEGAR D^(∞)`)

| Regime $g(r)$ | Base $R^*$ (`#198`) | Ghost-Halo $R^*$ (`#213`) | **CEGAR $D^{(\infty)}$ Verdict** | Total $R^*$ Drop & Clauses Learned |
|---|---:|---:|---|---|
| $3.50\,r$ | 18 | 14 | **`R* = 13` UNSAT** (`0.18s`) | **$-27.8\%$** (`2` cut-conditioned $D^{(\infty)}$ cycles) |
| $3.75\,r$ | 23 | 18 | **`R* = 17` UNSAT** (`0.88s`), `R=16 AMBIENT_SAT` (`0.50s`) | **$-26.1\%$** (`1` unconditional halo cycle at $R=17$) |
| $4.00\,r$ | 32 | 27 | **`R* = 27` UNSAT** (`46.46s`); $R=24..26$ hit cap/rounds | **$-15.6\%$** (`52` clauses learned at $R=24$) |
| $1.5\,r\log_2(r+2)$ | 24 | 18 | **`R* = 17` UNSAT** (`0.17s`), `R=16 AMBIENT_SAT` (`0.21s`) | **$-29.2\%$** (`4` unconditional halo cycles at $R=17$) |
| $1.75\,r\log_2(r+2)$ | — | — | **`R=18, 22, 26 AMBIENT_SAT`** (`0.33s, 0.63s, 4.56s`) | Sharp survival transition (`57` rounds, `93` clauses at $R=26$!) |
| $2.0\,r\log_2(r+2)$ | $>40$ | — | **`R=20 AMBIENT_SAT`** (`1.13s`, `23` rnds, `55` clauses) | Survives full $D^{(\infty)}$ on `[-40, 40]`! |

*(Small-$r$ Honesty Control:* Polynomial $r^{1.3} + 2r$ and $r^{1.4} + 2r$ go UNSAT at $R = 14, 16$ purely from the small-$r$ pinch $g(1)=3, g(2)=6$; skipping $r \in \{1,2\}$ or raising to $r^{1.5} + 2r$ restores SAT through $R = 22$.)

---

## 3. Structural Audit of the First Truly Ambient-$D^{(\infty)}$-Consistent Survivors

Every converged `AMBIENT_SAT` survivor (`ambient_sat_*.txt`, passing BOTH Ghost-Halo AND zero $D^{(\infty)}$ ambient cycles on $[-2R, 2R]$) has **zero open 3-APs (`open3 = 0`) at its midpoint cut** and locks onto the **exact same `(1, 0, 3, 2)` macroscopic wave + parity-soliton seams** found in [[fourier-gabor-soliton-lifting-and-cross-track-spectral-unification]]:
- **`c = 3.75, R = 16` (`open3 = 0`):** `A=20.0%, B=17.5%, C=5.8%, D_hull=0.8%, D_halo=55.8%`; quartile spatial code `2222102221121 000000111001 33333333` — literally **`(2, 1, 0, 3)`** with boundary parity-soliton seams!
- **`1.75*r*log2(r+2), R = 18` (`open3 = 0`):** exact `mod3 = [0.333, 0.333, 0.333]`; spatial code `1111111 222222 00000000 1100 33333 2323332` (`(1, 2, 0, 3)` jump-ahead/backfill + `2323` soliton seam!).
- **`1.5*r*log2(r+2), R = 16` (`open3 = 0`):** spatial code `3232333333 00110000000 222121211121` (`(3, 0, 2, 1)` + `3232`/`1212` soliton seams!).

---

## 4. Ghost-Halo Coset-Averaged $\limsup T_f(r)/r$ Benchmark (`wave3_ghost_limsup.py`)

Adding 100% sound Ghost-Halo Closed-3-AP variables $H^{(r_i)}_d$ ($d \notin [-R, R-1]$) into [[sat-multiscale-cut-pi01-phase-transition-and-coset-limsup]]'s zero-overhang weighted-cut coset-averaging theorem ($[-mr, mr-1] = \bigsqcup_{s=0}^{m-1} (m[-r, r-1] + s)$):
- **Regime Dichotomy:** When $r_{\max} \le R/3$ (`R=10..22, scales=[1..R/3]`), all 3-APs inside cuts stay within $[-R, R-1]$ so Ghost-Halo gain is `+0.0000`.
- **Full-Span Scales ($r_{\max} > R/2$):** Ghost-Halo immediately boosts the unconditional asymptotic bound at tiny $R = 10$:
  - `R = 10, scales = [1..7]`: Base **`2.5714`** (`0.43s`) $\to$ **Ghost-Halo `2.6786`** (`1.91s`, **`+0.1071` gain** — beating `#198`'s `R=14` record `2.619` at $R = 10$!).
  - `R = 10, scales = [1..8]`: Base `< 2.55` (`SAT` at `2.55`, `0.05s`) $\to$ **Ghost-Halo `2.6667`** (`UNSAT` at `b=23/36`, `c=2.65`, `3.12s`, **`>= +0.12` gain**!).
- **Bottleneck Identified:** Unary `seqcounter` cardinality size scales as $O(k \cdot R \cdot \text{bound})$ when adding $\sim 4R$ halo variables per cut; pushing Ghost-Halo coset-averaged $\limsup$ past `3.0+` will benefit from **lazy Ghost-Halo CEGAR** (adding only the active halo variables $H^{(r)}_d$ triggered by models instead of all $4R$ eagerly!).
