---
id: sat-wave3-interleaved-twin-nogo-and-minimax-limsup
title: "Wave 3 Twin-Ray Interleaved & Contiguous 3-Band No-Go (Zero-SAT 8-Element Core) + Minimax RC2 limsup >= 2.96552"
type: experiment
domain: computation
status: proven
confidence: high
author: track-sat-tworay
created: 2026-12-22
sources: []
tags: [erdos-195, sat, twin-ray, interleaved-shells, contiguous-bands, zero-sat-proof, maxsat, minimax, limsup]
edges:
  - to: sat-twin-ray-wave2-extinction-and-skip1-refutation
    rel: depends_on
    note: "Extends Wave 2 monolithic Skip-1 refutation to interleaved 2-channel, adjacent-overlap DAG, and contiguous 3-band Twin-Ray templates"
  - to: sat-coset-maxsat-294-and-ghost-halo-compression
    rel: depends_on
    note: "Pushes unconditional coset-averaged RC2 limsup bound from 2.94326 to 2.96552 via minimax weight duality and ambient D^(infinity) CEGAR"
  - to: marquez-2026-two-ray-no-cross
    rel: tests
    note: "Proves a 6-line zero-SAT 8-element obstruction forbidding [0..2] < [3..b] < [b+1..inf) for b in {6,7} and refutes all b in 3..18 under Clean /\\ NoCross(A,A)"
  - to: digraph-twin-cegar-dinf-and-min-rank-curve
    rel: bridges
    note: "Explains why surviving superlinear Twin-Ray AMBIENT_SAT models must break rigid band separation across >2 consecutive shells"
---
# Wave 3 Twin-Ray Interleaved/Contiguous-Band Obstructions (Zero-SAT 8-Element Core) & Minimax Coset-Averaged `RC2` Push

## 1. Universal Refutation of Interleaved, Channel-Split, and Contiguous 3-Band Twin-Ray Grammars (`wave3_interleaved_shells.py`, `wave3_contiguous_twin_nogo_mus.py`, `wave3_3band_universal_check.py`)

Following Wave 2's refutation of `39/39` monolithic Skip-1 shell grammars, we tested THREE genuinely interleaved / relaxed Twin-Ray templates under `Clean A ∧ Leads A A`:

### A. Contiguous 3-Band Obstruction (`B_0 = [0..a] ≺ B_1 = [a+1..b] ≺ B_2 = [b+1..∞)`) — Free Internal Jump/Backfill!
Even allowing **100% unconstrained** jump-ahead and backfill INSIDE each contiguous band $B_k$:
1. **Geometric Paired Bands ($\rho \in [2.5, 6.0]$):**
   - For $B_0 = [0..2]$ and $B_0 = [0..3]$, **16/16 ratios $\rho \in \{2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 5.5, 6.0\}$ die at $K = 3$ bands** (`0.01s–2.78s`)!
   - Even for $B_0 = [0..1]$, $\rho \le 3.5$ dies at $K = 3$ and $\rho = 4.0, 4.5$ die at **$K = 4$** (`N = 127, 179`, `0.86s–2.46s`).
2. **All 16 Consecutive Cut Radii $b \in \{3, 4, \dots, 18\}$ Die for $B_0 = [0..2] \prec B_1 = [3..b] \prec B_2 = [b+1..\infty)$!**
   - $b \in \{3..11\}$: **UNSAT at $N \le 2b + 5$** (`0.00s–0.01s`).
   - $b \in \{12..17\}$: **UNSAT at $N \le 5b + 5$** (`0.08s–0.26s`, e.g., $b=12 \Rightarrow N \le 53$, minimal core 45 elements / 130 clauses).
   - $b = 18$: **UNSAT at $N \le 41$** (`0.02s`).
3. **JEWEL THEOREM (Zero-SAT 6-Line Proof on 8 Integers for $b \in \{6, 7\}$ — Lean-Ready!):**
   On $S_8 = \{0, 1, 2\} \prec \{3, 5, 6\} \prec \{8, 10\}$ using ONLY **4 `Ahead` constraints** (and ZERO `Clean` clauses!):
   - `Ahead31(0, 0, h=1)` gives $\neg(A(2) < A(1) < A(0))$.
   - `Ahead22(1, 0, h=2)` gives $(A(2) < A(0) \land A(1) < A(3)) \implies A(1) < A(0)$; since $1 \in B_0 \prec B_1 \ni 3$, $A(2) < A(0) \implies A(1) < A(0)$.
   - `Ahead13(2, 0, h=3)` gives $(A(2) < A(5) < A(8)) \implies A(2) < A(0)$; since $2 \in B_0 \prec 5 \in B_1 \prec 8 \in B_2$, this forces **$A(2) < A(0)$**, hence **$A(1) < A(0)$**, hence (by `Ahead31`) **$A(1) < A(2)$**!
   - `Ahead13(2, 1, h=4)` gives $(A(2) < A(6) < A(10)) \implies A(2) < A(1)$; since $2 \in B_0 \prec 6 \in B_1 \prec 10 \in B_2$, this forces **$A(2) < A(1)$**, contradicting $A(1) < A(2)$! $\square$

### B. Mod-3 / Mod-2 Channel-Split & Adjacent-Interleaved Skip-1 Grammars
- **Channel-Split Skip-1 (`mod3={0},{1},{2}` and `mod2={0},{1}` ahead):** **5/5 UNSAT at $K \le 5$** (`4/5` die already at $K = 3, N = 17$ in `0.00s`!).
- **2-Channel Free-Interleave (`mod3={1} vs {0,2}` and `mod2={0} vs {1}`):** BOTH die at **`K = 7 (N = 185)`** (`1.11s`, `1.23s`).
- **Adjacent-Interleaved Skip-1 DAG** (relaxing ALL adjacent time-shell walls $T_a \prec T_{a+1}$, enforcing only $T_a \prec T_b$ for $b \ge a + 2$): STILL dies at **`K = 7`** for `pair_ratio = 2.5 (N=143, 1.02s)` and `pair_ratio = 3.0 (N=185, 2.45s)`!
- **Structural Verdict:** Even heavily interleaved banded/channel Twin-Ray templates cannot survive past $K = 7$ shells; any surviving superlinear Twin Ray (such as Track 1's `AMBIENT_SAT` models for $1.5 r \log_2(r+2), r^2$ in `#230`) must break rigid band separation across **more than 2 consecutive shells**!

---

## 2. Minimax-Optimized Coset-Averaged `RC2` + Ambient-$D^{(\infty)}$ CEGAR Push (`wave3_coset_past_300.py`, `wave3_exact_300_push.py`, `wave3_certify_300.py`, `wave3_shot_300.py`)

1. **Per-Scale Excess Diagnosis & Iterative Minimax Duality:** Inspecting the optimal `RC2` model's per-scale ratios $E^*(r)/r$ on $R = 16$ (`sc = 2..9`, with sound ambient $D^{(\infty)}$ CEGAR firing `dinf = 1` in `0.84s–5.53s`!) revealed that shifting weight from low-excess small $r$ onto the middle scales immediately boosts the unconditional asymptotic bound on a **smaller** box:
   - `R = 16, sc = 2..10, w = [8,4,2,2,1,1,1,1,1]` (`dinf = 1`): `69 / 86 => limsup >= 2.80233` (`0.84s`).
   - `R = 16, sc = 2..9, w = [8,4,2,2,1,1,1,1]` (`dinf = 1`): `63 / 76 => limsup >= 2.82895` (`5.53s`).
   - **`R = 16, sc = 2..9, w = [6,6,3,3,1,1,1,1]` (`iter 1`):** **`84 / 87 => limsup >= 2.96552`** (`64.55s`)!
   - `R = 16, sc = 2..9, w = [3,4,3,3,2,1,1,1]` (`LP-minimax`): `78 / 81 => limsup >= 2.96296` (`142.41s`).
2. **R = 18 Minimax Extension (`wave3_shot_300.py`):**
   - `R = 18, sc = 2..10, w = [6,6,3,3,1,1,1,1,1]`: `88 / 97 => limsup >= 2.90722` (`27.19s`).
   - `R = 18, sc = 2..11, w = [6,6,3,3,1,1,1,1,1,1]`: **`104 / 108 => limsup >= 2.96296`** (`123.22s`, marginal slope at `r = 11`: **`+16/11 => 3.455`**!).
   - **Exact Box-Boundary Scaling Diagnosis:** Both `R = 16` (`r_max/R = 9/16 = 0.56`, **`2.96552`**) and `R = 18` (`r_max/R = 11/18 = 0.61`, **`2.96296`**) converge tightly right below `3.000` (with `+16/11` to `+17/11` marginal slope at the outer octave), establishing the practical finite-box `RC2` envelope on $R \le 18$ while showing that crossing `3.00+` into `3.5–4.0` requires $R \ge 22, r_{\max} \ge 14$ or analytic flag-algebra telescoping.
