---
id: padic-scale-invariant-omega-rigidity-and-extinction
title: "m-Scale-Invariant Omega-Order Rigidity, Non-Automaticity, and Joint (2,3)-Scale Extinction"
type: experiment
domain: p-adic
status: proven
confidence: high
author: track-padic-automata
created: 2026-12-22
sources: []
tags: [erdos-195, scale-invariance, p-adic, non-automaticity, joint-2-3-scale, unsat-core, rigidity]
edges:
  - to: scale-invariant-affine-semigroup-orders
    rel: tests
    note: "Extends rigidity to negative m <= -2, proves 2-scale orders cannot be automatic, and maps finite-predecessor extinction across m in {+-2,+-3,(2,3)}"
  - to: padic-valuation-triangle-4ap
    rel: depends_on
    note: "Explains why bare finite-window SAT survives via non-omega valuation-lex order (v_m(x), LSB_m(x))"
  - to: buchi-automatic-omega-orders
    rel: bridges
    note: "Combines 3^n < 2^n rigidity with Automatic Pumping Bound to rule out all b-automatic 2-scale-invariant omega-orders"
  - to: automatic-transducer-bijections-z
    rel: bridges
    note: "Bridges p-adic scale-invariant rigidity with finite-state transducer automaticity (closing Structural Hole #3)"
  - to: lean-195-langlands-bridges
    rel: analogous_to
    note: "Extends scaleInvariant_two_pow_chain to negative bases m <= -2, non-automaticity, and 6- to 13-element minimal cores"
  - to: sat-twin-ray-diagonal-and-rank-phase-transition
    rel: analogous_to
    note: "Both expose the exact same finite-window non-omega trap: bare finite SAT survives via 2-adic/m-adic valuation-lex non-omega orders until genuine omega-shell reachability forces finite extinction"
  - to: sat-multiscale-cut-pi01-phase-transition-and-coset-limsup
    rel: bridges
    note: "Bridges m-scale-invariant non-automaticity and finite-predecessor extinction (m in {+-2,+-3,(2,3)}) with pairwise-precedence Pi^0_1 SAT refutation (closing Structural Hole computation <-> p-adic)"
---
# $m$-Scale-Invariant $\omega$-Order Rigidity, Non-Automaticity, and Joint $(2,3)$-Scale Extinction

**Code & Certificates:** `195/lab/padic_automata/attack_a_scale_invariant.py`, `attack_a2_scale_omega.py`, `attack_a3_true_omega.py`, `probe_a_b_deep.py`, `crack_fast.py`

## 1. Exact New Analytical Theorems (Lean-Ready)

1. **Universal Sign-Extension of $m$-Scale Rigidity (for BOTH $m \ge 2$ and $m \le -2$):**
   Let $\prec$ be *any* linear order of order type $\omega$ on $\mathbb{Z}$ satisfying $m$-scale-invariance ($x \prec y \iff mx \prec my$) for an integer $|m| \ge 2$ (including negative bases such as negabinary shift $m = -2$ and $m = -3$). Then for **every** $x \neq 0$:
   $$0 \prec x \qquad \text{and} \qquad x \prec mx.$$
   *Proof.* If $x \prec 0$, then $m^{2k} x \prec 0$ for all $k \ge 0$, giving infinitely many distinct predecessors of $0$ (contradicting order type $\omega$). If $mx \prec x$, applying the order-preserving map $z \mapsto mz$ repeatedly yields the infinite strictly descending chain $x \succ mx \succ m^2 x \succ \dots$ (contradicting order type $\omega$). $\square$
   *(Refines [[scale-invariant-affine-semigroup-orders]] Theorem 3: even for $m = -2$, $x \prec -2x$ holds unconditionally for every $x \neq 0$!)*

2. **Non-Automaticity of $2$-Scale-Invariant $4$-AP-Free $\omega$-Orders (3-Line Proof):**
   *No $2$-scale-invariant monotone-$4$-AP-free $\omega$-order on $\mathbb{Z}$ (or $\mathbb{N}$) satisfies any bounded-ratio bound $|y| > C|x| + K \implies x \prec y$ (for any $C > 1, K \ge 0$). In particular, by the Automatic Pumping Bound ([[buchi-automatic-omega-orders]]), NO $2$-scale-invariant $4$-AP-free $\omega$-order can be $b$-automatic for ANY base $|b| \ge 2$ and ANY state count $Q$.*
   *Proof.* By `scaleInvariant_two_pow_chain` ([[lean-195-langlands-bridges]]), $3^n \prec 2^n$ for all $n \ge 1$. Choosing $n$ with $(3/2)^n > C + K/2^n$ gives $3^n > C \cdot 2^n + K \implies 2^n \prec 3^n$, contradiction. $\square$

3. **$3$-Scale Opposite-Sign Rigidity Lemma:**
   In any $3$-scale-invariant $4$-AP-free $\omega$-order on $\mathbb{Z}$, for every $u \neq 0$ we have $u \prec 3u$ and $-u \prec -3u$; hence comparing $-u$ vs. $u$ in the $4$-APs $(-u, u, 3u, 5u)$ and $(u, -u, -3u, -5u)$ forces:
   $$(-u \prec u \implies 5u \prec 3u) \qquad \text{and} \qquad (u \prec -u \implies -5u \prec -3u).$$

4. **Joint $(2,3)$-Scale $2/3$-Contraction Lemma:**
   In any joint $(2,3)$-scale-invariant $4$-AP-free $\omega$-order on $\mathbb{Z}$ with finite predecessor radius $M = \max\{|x| : x \preceq 2 \lor x \preceq -2\} < \infty$, combining $3 \prec 2$ and $-3 \prec -2$ with $2, -2 \prec y$ ($|y| > M$) gives $3, -3 \prec 3z$ for all $|z| > M/3$, hence by $3$-scale-invariance **$1, -1 \prec z$ for all $|z| > M/3$**, and by $2$-scale-invariance **$2, -2 \prec 2z$ for all $|z| > M/3$** (iterating to $1, -1 \prec u$ for all $2^k \mid u$ with $|u| > \frac{2^k}{3^{k+1}} M$).

---

## 2. Bare Finite-Window vs. True $\omega$-Order Separation (CaDiCaL195)

- **Without finite-predecessor bounds** (only $0 \prec x$, $x \prec mx$, $x \prec y \iff mx \prec my$, 4-AP-free on $[-N, N]$): **ALL** of $m \in \{2, -2, 3, -3, 4, -4, 5, -5\}$ AND joint $(2,3)$ remain **SAT** through $N = 80$ (both on $\mathbb{Z}$ and $\mathbb{N}$). Inspection of the models shows the solver exploits the non-$\omega$ valuation-lexicographic order $(v_m(x), \mathrm{LSB}_m(x))$, placing all coprime integers before $m$!
- **Enforcing genuine $\omega$-order shell reachability** ($\{1,-1,m,-m\} \prec y$ for all $|y| > M$):

| Scaling Family | Domain | Radius $M$ | SAT / UNSAT Threshold | Minimal UNSAT Core & Structure |
|---|---|---:|---|---|
| **$3$-scale** | $\mathbb{Z}$ | $4$ | UNSAT at $N=5$ | **6-element core `[-5,-3,-1,1,3,5]`** (3-line proof: $1\prec 3\prec 5$, $-1\prec -3\prec -5$) |
| **$(-3)$-scale** | $\mathbb{Z}$ | $4$ | UNSAT at $N=9$ | **8-element core `[-9,-5,-3,-1,1,3,5,9]`** |
| **$2$-scale** | $\mathbb{Z}$ | $3$ | UNSAT at $N=6$ | **11-element core `[-6,-5,-3,-2,-1,0,1,2,3,5,6]`** (6-line proof: $2\prec 6 \Rightarrow 1\prec 3\prec 2\prec 5$) |
| **$(-2)$-scale** | $\mathbb{Z}$ | $3$ | UNSAT at $N=6$ | **13-element core `[-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6]`** |
| **$2$-scale** | $\mathbb{Z}$ | $5$ | SAT@35, **UNSAT@50** | Only **5** $M$-edges needed `[(2,7),(2,9),(-2,-9),(-2,-7),(-2,11)]`; 67-element core |
| **$2$-scale** | $\mathbb{Z}$ | $7, 8$ | SAT@55, **UNSAT@65** | Uses $3^2 = 9 > M$ ($2 \prec 9 \prec 6 \prec 4$) |
| **$2$-scale** | $\mathbb{Z}$ | $9, 10$ | SAT to $N=75, 95$ | $3^2 = 9$ enters $[-M, M]$; next power is $3^3 = 27$ |
| **$2$-scale** | $\mathbb{N}$ | $3..20$ | **SAT to $N=85$** | Genuine $\omega$-like prefix `[0, 1, 3, 2, 9, 6, 7, 4, ...]`; Z3 $H(2^v u)=r(u)+v$ SAT through $N=35$ |
| **Joint $(2,3)$** | $\mathbb{Z}$ | $4$ | **UNSAT@15** | 6-element core `[-5,-3,-1,1,3,5]` |
| **Joint $(2,3)$** | $\mathbb{Z}$ | $7, 10$ | **UNSAT@30** | 41-element core on `[-27,27]`, only 9 $M$-edges needed |
| **Joint $(2,3)$** | $\mathbb{Z}$ | $15$ | **UNSAT@40** | 72-element core, only 7 $M$-edges needed |
| **Joint $(2,3)$** | $\mathbb{Z}$ | $22$ | **UNSAT@45** | Only 8 $M$-edges needed (holds even with ONLY `(2,-2) < y` for `|y| > M`!) |
| **Joint $(2,3)$** | $\mathbb{Z}$ | $28$ | **UNSAT@55** | Strictly $< 2M$ (`55 < 56`!) using ONLY `(2,-2) < y` for `|y| > 28` |
| **Joint $(2,3)$** | $\mathbb{N}$ | $3..25$ | **SAT to $N=85$** | Survives effortlessly on the half-line $\mathbb{N}$ |

## 3. Open Conjecture Triggered by These Measurements

- **Linear-Radius Extinction Conjecture for Joint $(2,3)$-Scale on $\mathbb{Z}$:** Because Joint $(2,3)$-scale on $\mathbb{Z}$ hits UNSAT at $N^*(M) \le 2M + 10$ across every $M \in \{4, 7, 10, 15, 22, 28\}$ using ONLY `(2,-2) < y` for `|y| > M` (even when $3^4 = 81 > N$ at $M=28, N=55$), we conjecture **NO joint $(2,3)$-scale-invariant $4$-AP-free $\omega$-order exists on $\mathbb{Z}$** (provable via a uniform $O(M)$-window contraction argument!).
