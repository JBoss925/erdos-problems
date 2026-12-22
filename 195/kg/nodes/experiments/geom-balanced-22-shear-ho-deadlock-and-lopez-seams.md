---
id: geom-balanced-22-shear-ho-deadlock-and-lopez-seams
title: "Balanced (2+2) Crossing-Rectangle Deadlock of Twin Ho Rays, Bounded-Horizon Lopez Seam Obstruction, and 2D Mirsky/Zarankiewicz Diagnostics"
type: experiment
domain: geometry
status: proven
confidence: high
author: track-geom-order
created: 2026-12-22
sources: []
tags: [erdos-195, balanced-sign-shape, mutual-rescue, crossing-rectangles, lopez-seams, mirsky-layers, zarankiewicz, ho-2026]
edges:
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: bridges
    note: "Exhibits an explicit 6-element purely balanced (2+2) crossing-rectangle deadlock in twin Ho rays via (-16,-5,6,17) and (15,5,-5,-15)"
  - to: alex-lopez-2026-density-one-and-seams
    rel: bridges
    note: "Proves bounded-horizon SAT seam-reinsertion UNSAT (0.000s) and falsifies Golden-ratio/Sturmian/Fibonacci endpoint seam-closing on Lopez valuation bands"
  - to: crossing-rays-circle-graph-bridge
    rel: bridges
    note: "Measures the cross-ray Zarankiewicz matrix M_T (13.9% density, 5 past-trapped vs 1 future-inverted) and 2D mutual-rescue matrix W(s,t)"
  - to: sturmian-ostrowski-toeplitz-bijections
    rel: bridges
    note: "Benchmarks periodic, Sturmian, Thue-Morse, and growing-block twin Ho interleavings and Sturmian/Fibonacci valuation-band endpoints"
  - to: poset-dimension-erdos-szekeres-4ap
    rel: bridges
    note: "Computes the 2D Mirsky rank cloud (15x14, max layer size 10/11) on SAT 4-AP-free [-40, 40]"
  - to: forced-precedence-digraph-and-potential
    rel: bridges
    note: "Maps cross-ray Zarankiewicz M_T future inversions onto forced-precedence digraph D(P_T) edges and past-trapping constraints"
  - to: sat-ho-four-stream-interleaving-deadlock
    rel: analogous_to
    note: "Twin Ho rays deadlock via a 4-line purely balanced (2+2) crossing rectangle ((-16,-5,6,17) vs (15,5,-5,-15)), complementing the 6-element (1+3)/(3+1) deadlock refuting 4-stream Ho interleaving across 25/25 mirror offsets"
  - to: digraph-dinf-hierarchy-and-ambient-halo-delocalization
    rel: bridges
    note: "Connects bounded-horizon Alex Lopez seam UNSAT and balanced (2+2) shear crossing rectangles to D^(inf) ambient-halo delocalization"
  - to: padic-bounded-ratio-branchfree-proof-1ray-and-v3-sparsity
    rel: bridges
    note: "Links balanced (2+2) crossing-rectangle shear deadlocks with the 1-ray quadratic bounded-ratio reduction and 7-line branch-free C < 15/7 proof"
---
# Balanced `(2+2)` Crossing-Rectangle Deadlock of Twin Ho Rays, Bounded-Horizon Lopez Seam Obstruction, and 2D Mirsky/Zarankiewicz Diagnostics

**Code & Experiments:** `195/lab/geom_order/exp_moonshotB_balanced_and_seams.py`, `exp_moonshotB_seams_and_shear.py`, `exp_moonshotB_seam_analysis.py`, `exp_seam_horizon_and_ho.py`.

## 1. Theorem: Purely Balanced `(2+2)` 6-Element Crossing-Rectangle Deadlock of Twin Ho Rays

Following [[roma-shem-2026-balanced-sign-shape-reduction]] and [[marquez-2026-two-ray-no-cross]], every balanced cross-zero $4$-AP has the rigid 2D lattice-shear parameterization
$$(s, t) \in \mathbb{Z}_{\ge 1} \times \mathbb{Z}_{\ge 0} \;\longmapsto\; \bigl(-(2s + t),\; -s,\; t,\; 2t + s\bigr),$$
with internal-ray reversal indicators $X(s, t) := [-(2s+t) \prec_{L_-} -s]$ and $Y(s, t) := [t \prec_{L_+} 2t+s]$ defining the **2D Mutual-Rescue Matrix** $W(s, t) \in \{+1, 0, -1\}$:
- $W(s, t) = +1$ ($X \land Y$): forces $t \prec -s$;
- $W(s, t) = -1$ ($\neg X \land \neg Y$): forces $-s \prec t$;
- $W(s, t) = 0$ ($X \neq Y$): mutual rescue (no cross-ray demand).

A purely balanced `(2+2)` crossing rectangle exists iff there are $s_1, s_2 \ge 1$ and $t_1, t_2 \ge 0$ with $-s_1 \preceq_{L_-} -s_2$, $t_1 \preceq_{L_+} t_2$, $W(s_1, t_2) = +1$, and $W(s_2, t_1) = -1$ (non-separability of $+1$ and $-1$ entries by a monotone staircase in $(L_-, L_+)$).

**Theorem (Purely Balanced `(2+2)` Deadlock of Twin Ho Rays — Lean-Ready!).** *Let $L_+ = \pi_{\mathrm{Ho}}$ on $\mathbb{Z}_{\ge 0}$ and $L_- = -1 - \pi_{\mathrm{Ho}}$ on $\mathbb{Z}_{< 0}$ (whose first $11$ terms are `[0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4]`, with $\mathrm{pos}(15)=6, \mathrm{pos}(5)=8, \mathrm{pos}(6)=9, \mathrm{pos}(4)=10$, and $\mathrm{pos}(17)=345, \mathrm{pos}(14)=348 > 10$). Then **NO** interleaving of $L_+$ and $L_-$ can even avoid purely balanced `(-,-,+,+)` $4$-APs!*

**Proof (4 Lines — Zero `(1+3)` or `(3+1)` Clauses Used!):**
1. Balanced $4$-AP `(-16, -5, 6, 17)` (step $+11$): since $-16 = -1 - 15 \prec_{L_-} -1 - 4 = -5$ (`6 < 10`) and $6 \prec_{L_+} 17$ (`9 < 345`), avoiding `(-16, -5, 6, 17)` forces **$6 \prec -5$** ($W(5, 6) = +1$).
2. Balanced $4$-AP `(15, 5, -5, -15)` (step $-10$): since $15 \prec_{L_+} 5$ (`6 < 8`) and $-5 = -1 - 4 \prec_{L_-} -1 - 14 = -15$ (`10 < 348`), avoiding `(15, 5, -5, -15)` forces **$-5 \prec 5$** ($W(5, 5) = -1$).
3. Inside $L_+$, **$5 \prec 6$** (`8 < 9`). Hence $-5 \prec 5 \prec 6 \prec -5$, contradiction! $\square$

*(Over the first $400$ terms of Ho's permutation — length $354$ covering $[0..8]$ — the defined entries of $W$ split as $W=+1: 47$, $W=-1: 47$, $W=0$ (mutual rescue): $106$, with `((6, 4), (5, 4))` in Márquez coordinates $(x, y) = (t, s-1)$ already realizing the minimal crossing rectangle!)*

### Two-Ray Interleaving Benchmark on Ho's #196 Prefix ($K = 300$ per ray)
Testing all four interleaving schedules proposed in [[sturmian-ostrowski-toeplitz-bijections]]:
- `periodic (+-)` (len 599): $4$-APs by `#negatives` $= \{1: 2,\; 3: 3\}$, first $= (0, -1, -2, -3)$
- `sturmian_phi` (len 486): $\{1: 3,\; 3: 1\}$, first $= (-1, 0, 1, 2)$
- `thue_morse` (len 599): $\{1: 2,\; 3: 3\}$, first $= (0, -1, -2, -3)$
- `growing_blocks` (len 470): $\{1: 2,\; 3: 2\}$, first $= (0, -1, -2, -3)$

---

## 2. Isolating `(2+2)` vs. `(1+3)+(3+1)` in Twin-Ray `Leads(A, A)`

Testing SAT on $[0..N]$ with lag ratio $\lambda \in \{2, 3, 4\}$ comparing `clean_only` (internal $4$-AP-free on $\mathbb{N}_0$), `22_only` (`Clean` + middle `(2+2)` clause of `Leads(A, A)`), and `full` (`Clean` + all three clauses of `Leads(A, A)`):

| Lag Ratio $\lambda$ | `clean_only` | `22_only` | `full` `Leads(A, A)` |
|---:|---|---|---|
| $\lambda = 2$ | UNSAT at $N=20$ (`0.001s`) | UNSAT at $N=20$ (`0.001s`) | UNSAT at $N=10$ (`0.000s`) |
| $\lambda = 3$ | SAT to $N=60$ | SAT to $N=60$ | **UNSAT at $N=25$ (`0.000s`)** |
| $\lambda = 4$ | SAT to $N=60$ | SAT to $N=60$ | **UNSAT at $N=60$ (`0.008s`)** |

**Diagnosis:** Under bounded lag ratios $\lambda \in \{3, 4\}$, the `(2+2)` balanced clause alone is dramatically more permissive than the coupled `(1+3)+(2+2)+(3+1)` system — directly quantifying why Roma-Shem Theorem A′ needed to eliminate `(1+3)`/`(3+1)` *without* losing control of reversals before attacking `(2+2)`!

---

## 3. Alex Lopez / Geneson Seam-Closing Tests & Bounded-Horizon UNSAT

Implementing the exact palindromic residue-staggered valuation bands ($N_{s,i}, P_{s,i}$) from [[geneson-2019-and-2026-density-bounds]] and [[alex-lopez-2026-density-one-and-seams]] ($m = 2$, $a = 2.5 > 1 + \sqrt{2}$, covering stages $0 \to 1$ up to $|x| \le 700$):

| Endpoint Regime ($m=2$, $|x| \le 700$) | $|S|$ | $|E|$ | Total $4$-APs | $v_2(d)$ Spectrum | Stage Shapes |
|---|---:|---:|---:|---|---|
| **Truncated ($c = 2.42$, Cor. Z1)** | $1054$ | $315$ | **$0$** | `{}` | `{}` |
| **Untruncated ($c = 1.0$, Thm G)** | $1369$ | $0$ | $3146$ | `{1:1585, 2:835, 3:399, 4:196, 5:112, 6:19}` | `(0,0,1,1): 2270`, `(0,0,0,1): 876` |
| **Golden-Ratio $\phi^{1.904k}$ ($c=1.0$)** | $1369$ | $0$ | $3146$ | identical (`0` odd-$d$!) | `(0,0,1,1): 2270`, `(0,0,0,1): 876` |
| **Sturmian-Jittered ($c=1.0$)** | $1367$ | $0$ | $3031$ | `{1:1557, 2:780, 3:413, ...}` | `(0,0,1,1): 2341`, `(0,0,0,1): 690` |
| **Fibonacci $F_{2k}$ ($c=1.0$)** | $1359$ | $0$ | $6619$ | leaks `v2=0` (`1156` odd-$d$!) | `(0,0,1,1): 5305`, `(0,0,0,1): 1314` |

**Result 1 (Non-Uniform/Irrational Endpoint Invariance):** Golden-ratio and Sturmian-jittered band endpoints preserve the exact $100\%$ odd-$d$ kill yet fail completely to remove the $\Theta(B_s^2/m^2)$ seam-crossing `(0,0,1,1)` / `(0,0,0,1)` $4$-APs (e.g., `(-128, -192, -256, -320)`).

**Result 2 (Bounded-Horizon SAT Seam-Closing Obstruction):** Keeping the truncated $4$-AP-free set $S$ (`c = 2.42`) fixed and asking SAT to reinsert the omitted stage-$0$ seam elements $E_0$:
- **Unconstrained horizon ($R = 120, 150, 180$; $|E| = 39, 54, 69$):** SAT (`0.042s–0.252s`), **but 100% of omitted elements (`39/39`, `54/54`, `69/69`) are pushed past the entire end of stage 1 (`0` spliced inside!)**.
- **Bounded horizon (`R = 140`: $|S|=200, |E_0|=49$; `R = 165`: $|S|=238, |E_0|=61$):**
  - Forcing $E_0$ before stage $1$ begins: **instant `UNSAT (0.000s)`** at both $R = 140$ and $R = 165$!
  - Forcing $E_0$ before the last $10$ elements of stage $1$: **instant `UNSAT (0.000s)`** at both $R = 140$ and $R = 165$!
  - Allowing $E_0$ to cram right before the final element of stage $1$: SAT (`0.082s` / `0.332s`), confirming that seam elements can only be absorbed by **deferring them past the entire next stage** (which cannot preserve fixed stage-$s$ blocks globally without restructuring stage $s+1$!).

---

## 4. 2D Mirsky Rank Cloud & Cross-Ray Zarankiewicz Matrix $M_T$

On a SAT-certified $4$-AP-free permutation of $[-40, 40]$ ($\lambda = 5$, $M = 81$):
- **2D Mirsky Poset Cloud $\Phi_f(x) = (h_f(x), d_f(x))$:** $\max h_f = 15$, $\max d_f = 14$ ($h \cdot d = 210 \ge 81$, nearly symmetric $\approx 1.6\sqrt{M}$), with $\max_r |A_r| = 10$ and $\max_s |B_s| = 11$ (confirming the $4$-AP-free layer sparsity of [[poset-dimension-erdos-szekeres-4ap]]).
- **Cross-Ray Zarankiewicz Matrix $M_T$ at cut $T = 40$** ($|N_T| = 10$, $|P_T^+| = 29$): $230$ active $u \prec v$ cross-sign pairs produce $32$ active $M_T$-ones ($w = 2v - u \in U_T \cap [-40, 40]$, density $13.9\%$), resolved inside $[-40, 40]$ predominantly by **past trapping** ($5$ with $z \in P_T^+$) vs. **future inversion** ($1$ edge $z \to w$ in the forced-precedence digraph $D(P_T)$ of [[forced-precedence-digraph-and-potential]]).
