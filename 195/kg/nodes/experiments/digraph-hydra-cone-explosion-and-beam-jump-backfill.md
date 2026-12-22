---
id: digraph-hydra-cone-explosion-and-beam-jump-backfill
title: "Hydra Theta(n^2) Ancestor-Cone Explosion, Early D^(2) Hidden Death, N_0 vs Z Control, and Emergent Jump-Ahead/Backfill Shells"
type: experiment
domain: computation
status: experimental
confidence: high
author: track-digraph-percol
created: 2026-12-22
sources: []
tags: [erdos-195, hydra-explosion, ancestor-cone, d2-hidden-death, beam-search, jump-ahead-backfill, game-pruning]
edges:
  - to: forced-precedence-digraph-and-potential
    rel: tests
    note: "Measures quadratic Hydra ancestor-cone explosion (|Anc(-7)| ~ 0.193 n^2) and 92.5% ancestor-cone rank pruning in G_195^can"
  - to: digraph-convex-hull-localization-and-d2-closure
    rel: tests
    note: "Demonstrates all 7 greedy D^(1)-acyclic builders die secretly in D^(2)(P_n) by n=22..60 while staying D^(1)-acyclic"
  - to: gale-stewart-pi02-determinacy-game
    rel: tests
    note: "Certifies exact Spoiler win in G_195^can at c=2.5, b=2, R=3 in 4,660 nodes using D^(1)+D^(2)+ancestor-cone pruning"
  - to: sat-twin-ray-diagonal-and-rank-phase-transition
    rel: analogous_to
    note: "Independently rediscovers the ~3x Skip-1 Jump-Ahead/Backfill shell architecture via Anti-Hydra D(P_n) Beam Search on both N_0 and Z"
  - to: sat-multiscale-cut-pi01-phase-transition-and-coset-limsup
    rel: bridges
    note: "Shows exact D^(2) hidden-death clauses and ancestor-cone bounds complement multi-scale cut CDCL SAT"
---
# The Hydra $\Theta(n^2)$ Ancestor-Cone Explosion, Early $D^{(2)}$ Hidden Death, $\mathbb{N}_0$ vs. $\mathbb{Z}$ Control, and Emergent Jump-Ahead/Backfill Shells

## Summary

To test whether smart online source-peeling on $D(P_n)$ can construct a monotone-$4$-AP-free bijection covering $[-R, R]$ on $\mathbb{Z}$, we benchmarked 8 greedy/Beck/DPSP builders, a crucial $\mathbb{N}_0$ vs. $\mathbb{Z}$ control (since Ho 2026 proved $k(\mathbb{N}_0) = 3$), Anti-Hydra Beam Search, Skip-1 Jump-Ahead/Backfill shells, and exact multi-scale game search $\mathcal{G}_{195}^{\mathrm{can}}$ (`195/lab/digraph_percol/`).

---

## 1. The Hydra Ancestor-Cone Explosion & Early $D^{(2)}$ Hidden Death

### Dynamic Prerequisite Source-Peeling (`dpsp_min_abs`)
Attempting to peel mandatory sources $S(t^*) \subset \operatorname{Anc}_{D(P_n)}(t^*)$ of the smallest uncovered integer $t^* = -7$ triggers a **supercritical branching process ("Hydra effect")**:
- At step $n = 19$, Cycle Pre-Defusal switches target to $-7$ with $|\operatorname{Anc}(-7)| = 27$.
- Every single peeled source $s \in S(-7)$ injects $n$ new edges $(3s - 2a) \to (2s - a)$, of which $> 1$ lands back inside $\operatorname{Anc}(-7)$, expanding the cone faster than 1 vertex per step:
  - $n = 19$: $|\operatorname{Anc}(-7)| = 27$
  - $n = 30$: $|\operatorname{Anc}(-7)| = 49$
  - $n = 200$: $|\operatorname{Anc}(-7)| = 8{,}122$ ($0.203\,n^2$)
  - $n = 400$: $|\operatorname{Anc}(-7)| = 31{,}032$ ($0.194\,n^2$)
  - $n = 600$: $|\operatorname{Anc}(-7)| = 69{,}315$ ($0.193\,n^2$)
- Thus $|\operatorname{Anc}(-7)| \sim 0.193\,n^2$ explodes quadratically while `covered_r` freezes permanently at $3$.

### All 7 Global Direct / Beck / Hybrid $D^{(1)}$-Acyclic Builders ($n = 300$, $\mathbb{Z}$)

| Strategy | `n_placed` | `covered_r` | `max_abs` | `rem_target` | `rem_anc` | `D^(1)` Acyclic | **`D^(2)` Acyclic** | First $D^{(2)}$ Death |
|---|---:|---:|---:|---:|---:|---|---|---|
| `direct_min_abs` | 300 | **4** | 2,933 | `5` | 5,020 | YES | **NO (DEAD)** | $n = 25$ (5-cycle) |
| `direct_beck` | 300 | **1** | 2,969 | `2` | 16,490 | YES | **NO (DEAD)** | $n = 22$ (3-cycle) |
| `direct_beck_tight` | 300 | **1** | 3,226 | `-2` | 8,223 | YES | **NO (DEAD)** | $\le 60$ |
| `direct_2adic_hybrid` | 300 | **0** | 2,288 | `1` | 6,749 | YES | **NO (DEAD)** | $n = 60$ (3-cycle) |
| `direct_3adic_hybrid` | 180 (dl) | **0** | 1,001 | `-1` | 3,246 | YES | **NO (DEAD)** | $\le 60$ |
| `direct_unlock_target` | 300 | **1** | 2,487 | `2` | 7,561 | YES | **NO (DEAD)** | $n = 42$ (6-cycle) |
| `direct_max_outdeg` | 300 | **1** | 2,280 | `-2` | 10,381 | YES | **NO (DEAD)** | $\le 60$ |

**Key Diagnostic:** Every single greedy $D^{(1)}$-acyclic builder gets expelled outward (`max_abs ~ 2,280–3,226`), fails to cover even $[-5, 5]$, and is **already mathematically dead in $D^{(2)}(P_n)$ by $n = 22\text{–}60$**! Notice `direct_min_abs` organically generates alternating-sign exponential shells (`[0,1,-1,3,2] → [-4,-5,-3,-2] → [8,9,6,4] → [-14..-10] → [24..31] → [-44..-51] → [80..]`), trapping interior gaps (`5, 7, -6..-9`) inside the convex hull where opposite-sign arrows close $D^{(2)}$ cycles.

---

## 2. Crucial $\mathbb{N}_0$ vs. $\mathbb{Z}$ Control & Anti-Hydra Beam Search

Running the exact same algorithms on $\mathbb{N}_0$ (where Ho 2026 proved $k(\mathbb{N}_0) = 3$) vs. $\mathbb{Z}$ (`control_and_spectral.exe`, `beam_and_game.exe`):

| Experiment | $\mathbb{N}_0$ (`nat_only=1`) | $\mathbb{Z}$ (`nat_only=0`) | Takeaway |
|---|---|---|---|
| Greedy `D1` (`n=80`) | `cov_r=3`, `rem_anc=1276`, **`D2=DEAD`** | `cov_r=4`, `rem_anc=270`, **`D2=DEAD`** | Local myopic greedy dies even on $\mathbb{N}_0$! |
| Greedy `D2`-guarded | Deadlocks at `n=28` (`cov_r=3`, 190 rejects) | Deadlocks at `n=33` (`cov_r=4`, 186 rejects) | Local $D^{(2)}$ lookahead alone is insufficient |
| **Anti-Hydra Beam (`D1`, $W=20$)** | **`cov_r=21` (`T(21)/21 = 1.19` at $n=25$!)** | **`cov_r=5`** (stalls through $n=100$) | **$4.2\times$ cover-radius separation!** |
| **Anti-Hydra Beam (`D2`, $W=12$)** | `cov_r=9` (`T/r=1.43` at $n=10$, extinct at 38) | `cov_r=5` (`T/r=3.33` at $n=10$, extinct at 43) | Narrow-window beam runs out of jump-ahead sources |

**Independent Convergence on Skip-1 Jump-Ahead / Backfill Shells:**
Both the $\mathbb{N}_0$ beam (`[0,4,2,1,3] → [9,7,5,6] → [21,19,27,23,25] → [15..20] → [11,10,12,8] → [55..81]`) and the $\mathbb{Z}$ $D^{(2)}$-beam (`[-5..5] → [12..16] → [-25..-16] → backfill [6..11, -15..-10] → [52..67, -68..-67]`) **independently rediscover the exact $\sim 3\times$ jump-ahead / backfill shell architecture** discovered via SAT in [[sat-twin-ray-diagonal-and-rank-phase-transition]]! The $D(P_n)$ mechanism is transparent: pairs in $[-r, r]$ fire forced edges $(3b-2a) \to (2b-a)$ from $[2r, 5r]$ into $[r, 2r]$, so jumping $\sim 3\times$ outward before backfilling $[r, 2r]$ is dynamically mandatory. Testing strict monolithic Skip-1 shells $S_0, S_2, S_1, \dots$ (`test_jump_backfill.py`) shows $S_2$ cannot be finished monolithically before touching $S_3/S_4$ (peeling $S_2$ stalls halfway at $10\text{–}19$ of $14\text{–}34$ elements), confirming that outer jumps must be **partial / interleaved** rather than monolithic.

---

## 3. Exact Multi-Scale Game $\mathcal{G}_{195}^{\mathrm{can}}$ & Ancestor-Cone Rank Pruning

In the closed canonical game $\mathcal{G}_{195}^{\mathrm{can}}$ with multi-scale surjectivity deadlines $T(r) \le \lfloor c r \rfloor + b$ ($\forall r \le R$, box $[-3R, 3R]$), combining $D^{(1)} + D^{(2)}$ cycle pruning with the exact **Ancestor-Cone Rank Bound** $n + 1 + |\operatorname{Anc}_{D(P_n)}(v)| \le \lfloor c r \rfloor + b$ ($\forall v \in [-r, r] \cap U_n$):
- At $c = 2.5, b = 2, R = 3, M = 9$: **exact Spoiler-win certificate in just 4,660 nodes**, with **4,310 / 4,660 (92.5%) of all search nodes pruned directly by the Ancestor-Cone Rank Bound** (and 27 by $D^{(1)}$ cycles)!
- For $c \in \{3.0, 3.5, 4.0\}$ ($R = 3 \dots 7$), DFS hits the 80,000-node cap with $> 91\%$ ancestor-cone rank pruning and $1{,}000\text{–}3{,}200$ $D^{(1)}/D^{(2)}$ cycle prunings — confirming that injecting $D^{(1)}/D^{(2)}$ acyclicity + ancestor-cone bounds into CDCL SAT ([[sat-multiscale-cut-pi01-phase-transition-and-coset-limsup]]) is far more scalable than pure DFS.
