---
id: scale-invariant-affine-semigroup-orders
title: "Scale-Invariant and Self-Similar Omega-Orders under the Affine Semigroup Aff+(Z)"
type: hypothesis
domain: additive-combinatorics
status: conjectured
confidence: medium
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://www.erdosproblems.com/195"
  - "https://arxiv.org/abs/2211.04451"
tags: [erdos-195, langlands-bridge, scale-invariance, self-similar-orders, affine-semigroup, rigidity-lemma, dyadic-orbits, negabinary-scaling]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Studies fixed points of the multiplicative scaling action x -> m*x inside Omega_4^omega and proves exact algebraic rigidity constraints"
  - to: stone-space-orbit-closure-obstruction
    rel: depends_on
    note: "Exploits the fact that while translation x -> x+c has no fixed point in Omega_4^omega, scaling x -> m*x fixes 0 and CAN act on omega-orders"
  - to: negabinary-balanced-ternary-numeration
    rel: analogous_to
    note: "Scaling by (-2) is the exact shift operator of negabinary, and scaling by 3 is the exact shift operator of balanced ternary"
  - to: padic-valuation-triangle-4ap
    rel: bridges
    note: "Decomposes any 2-scale-invariant order onto the valuation cylinder Z_odd x N via x = 2^v * u"
---

# Scale-Invariant and Self-Similar $\omega$-Orders under the Affine Semigroup $\mathrm{Aff}^+(\mathbb{Z})$

## Source Object & Known Theorems

As noted in [[erdos-195-problem]], the set $\Omega_4^\omega$ of monotone-$4$-AP-free bijections $f : \mathbb{N} \simeq \mathbb{Z}$ (order-type-$\omega$ linear orders on $\mathbb{Z}$) is closed under the full **affine pullback monoid**:
$$\mathrm{Aff}^+(\mathbb{Z}) = \big\{ \alpha_{m, r}(x) = mx + r : m \in \mathbb{Z} \setminus \{0\},\; r \in \mathbb{Z} \big\}.$$
Specifically, if $\prec \in \Omega_4^\omega$, then pulling back $\prec$ along $x \mapsto mx + r$ (restricting $\prec$ to the infinite arithmetic progression $m\mathbb{Z} + r$ and reindexing by $\mathbb{Z}$) ALWAYS yields another element $R_{m,r}(\prec) \in \Omega_4^\omega$!

While [[stone-space-orbit-closure-obstruction]] proves that **translation** $R_{1, c}$ ($c \neq 0$) can NEVER have a fixed point (or even an invariant probability measure!) in $\Omega_4^\omega$, **pure multiplicative scaling** $R_{m, 0}$ ($|m| \ge 2$, i.e., $x \prec y \iff mx \prec my$) fixes $0 \in \mathbb{Z}$ and **DOES** admit abundant order-type-$\omega$ fixed points in $\mathcal{L}_\omega(\mathbb{Z})$!

---

## Exact Functor / Translation to Erdős #195

We call a linear order $\prec \in \mathcal{L}_\omega(\mathbb{Z})$ **$m$-scale-invariant** (for an integer $m$ with $|m| \ge 2$) if
$$\forall x, y \in \mathbb{Z}, \qquad x \prec y \iff mx \prec my.$$
This reduces a 1D global order on $\mathbb{Z}$ to a **shift-invariant order on the valuation cylinder**! For $m = 2$, write every $x \in \mathbb{Z} \setminus \{0\}$ uniquely as $x = 2^v u$ with $v = v_2(x) \in \mathbb{N}$ and $u \in \mathbb{Z}_{\text{odd}}$. Then $2$-scale-invariance says:
$$(u, v) \prec (u', v') \iff (u, v + 1) \prec (u', v' + 1) \qquad \forall u, u' \in \mathbb{Z}_{\text{odd}},\; \forall v, v' \in \mathbb{N}!$$

### Exact Algebraic Rigidity Theorems (Proven Here!)

**Theorem 1 (Absolute Minimum & Orbit Monotonicity for $m$-Scale-Invariant $\omega$-Orders):**
Let $\prec \in \mathcal{L}_\omega(\mathbb{Z})$ be $m$-scale-invariant with $m \ge 2$ (e.g., $m = 2$ or $m = 3$). Then:
1. **$0$ is the absolute minimum element:** $0 \prec x$ for every $x \neq 0$.
   *Proof.* If $x \prec 0$ for some $x \neq 0$, then by $m$-scale-invariance $m^k x \prec m^k \cdot 0 = 0$ for all $k \ge 0$, giving infinitely many distinct predecessors of $0$ — contradicting order type $\omega$! $\square$
2. **Every nonzero multiplicative ray is strictly increasing:** $x \prec mx \prec m^2 x \prec \dots$ for every $x \neq 0$.
   *Proof.* If $mx \prec x$, then $m^{k+1} x \prec m^k x$ for all $k \ge 0$, an infinite strictly descending chain — impossible in order type $\omega$! $\square$

**Theorem 2 (The $3x \prec 2x$ Rigidity Law for $2$-Scale-Invariant $4$-AP-Free $\omega$-Orders!):**
Suppose $\prec \in \Omega_4^\omega$ is **$2$-scale-invariant** ($x \prec y \iff 2x \prec 2y$) AND avoids monotone $4$-APs. Then for **EVERY** $x \in \mathbb{Z} \setminus \{0\}$:
$$3x \prec 2x \qquad \text{and hence} \qquad 3^n \cdot x \prec 3^{n-1} \cdot 2 x \prec \dots \prec 3 \cdot 2^{n-1} x \prec 2^n x \quad (\forall n \ge 1)!$$
*Proof.* By Theorem 1, $0 \prec x \prec 2x$. Consider the $4$-AP $(0, x, 2x, 3x)$. If $2x \prec 3x$, then $0 \prec x \prec 2x \prec 3x$ is a monotone $4$-AP, contradiction! Hence $3x \prec 2x$ for EVERY $x \neq 0$. Iterating $3y \prec 2y$ on $y = 3^{k-1} 2^{n-k} x$ yields the descending chain of length $n + 1$ below $2^n x$! $\square$

*Immediate Geometric Corollary:* **NO $2$-scale-invariant $4$-AP-free $\omega$-order can be asymptotically monotone in $|x|$!** Even more sharply, if $\prec$ is induced by a multiplicative height $H(x) = \sum_p c_p v_p(x)$ (as tested in Python), $3x \prec 2x$ forces $c_3 < c_2$, reversing the natural Archimedian inequality $\log 3 > \log 2$! (Note: pure additive-in-$v_p$ heights fail immediately on $(1, 5, 9, 13)$ when $c_5 < c_9 < c_{13}$, so the odd-part rank $r(u)$ MUST be non-monotone!)

**Theorem 3 (Sign-Alternating $(-2)$-Scale-Invariance — The Negabinary Shift Symmetry!):**
Now consider **$m = -2$** ($x \prec y \iff -2x \prec -2y$). Since $(-2)^2 = 4$, any $(-2)$-scale-invariant $\omega$-order is automatically $4$-scale-invariant, so:
1. $0 \prec x$ for all $x \neq 0$, and $x \prec 4x \prec 16x \prec \dots$ for all $x \neq 0$.
2. **NO constraint forces $x \prec 2x$!!** Instead, $x$ and $-2x$ have **OPPOSITE SIGNS**, and we are FREE to have **$x \prec -2x \prec 4x \prec -8x \prec \dots$** (alternating $+, -, +, -$!), which breaks the $(0, x, 2x, 3x)$ trap completely if $2x \prec x$? Wait — check!
   - If $2x \prec x$ for ALL $x \neq 0$, then $x \succ 2x \succ 4x$ contradicts $x \prec 4x$!
   - So for each nonzero $x$, **at least one** of $x \prec 2x$ or $2x \prec 4x$ holds (actually, by $(-2)$-invariance: $x \prec -x$ vs $-x \prec x$ flips sign on every multiplication by $-2$!).
   - Specifically, if $x \prec -2x$, then multiplying by $-2$ gives $-2x \prec 4x \prec -8x \prec \dots$; multiplying by $-1$ gives $-x \prec 2x \prec -4x \prec \dots$? Wait: **sign-flip symmetry** ($x \mapsto -x$) need NOT preserve $\prec$! If $x \prec -x$ for $x > 0$ AND $-2x \prec 2x$? No, multiplying $x \prec -x$ by $-2$ forces **$-2x \prec 2x$** — automatically flipping sign preference at every odd power of $2$!
   - Check the $4$-AP $(0, x, 2x, 3x)$ under $(-2)$-scale-invariance: $0 \prec x$ and $0 \prec 2x$ still hold, and we CAN have $2x \prec x$ on one parity of $v_2(x)$ (Wait: $x \prec 4x$ allows $2x \prec x \prec 4x$ for even $v_2(x)$, which then forces $-4x \prec -2x \prec -8x$ for odd $v_2$)!

### The Wild Scale-Invariance Dichotomy Hypothesis

We propose two concrete, mutually exclusive hypotheses for Phase 2:
- **Hypothesis 3A (Self-Similar Witness Construction):** Does there exist a **$2$-scale-invariant** or **$(-2)$-scale-invariant** (or **$3$-scale-invariant**!) monotone-$4$-AP-free $\omega$-order on $\mathbb{Z}$?
  - *Why this is astonishingly powerful:* A $2$-scale-invariant $\omega$-order is completely determined by a **single real-valued potential** $r : \mathbb{Z}_{\text{odd}} \to \mathbb{R}_{\ge 0}$ (with finite sublevel sets!) via:
    $$H(2^v u) := r(u) + v \cdot \alpha \qquad (\alpha > 0, \; \text{with } H(0) = -\infty),$$
    breaking ties by a fixed tie-breaker! Under this ansatz, $2$-scale-invariance is AUTOMATIC, order type $\omega$ is AUTOMATIC (as soon as $r(u) \to +\infty$ as $|u| \to \infty$!), AND Theorem 2 simply requires **$r(3u) < r(u) + \alpha$** for all odd $u$!
  -Wait — **CHECK THAT EQUATION!!** $r(3u) < r(u) + \alpha$ for ALL odd $u$ implies $r(3^k u) < r(u) + k\alpha$, so $r(u)$ can grow at most like $\frac{\alpha}{\log 3} \log |u|$ along powers of $3$! What about **5-APs** or **$4$-APs** on $r(u)$?!
    - Look at $4$-APs of the form $(u, 2u, 3u, 4u)$: $H(u) < H(3u) < H(2u) < H(4u)$ — **AUTOMATICALLY KILLED** by $r(3u) < r(u) + \alpha$!
    - Look at $4$-APs of the form $(0, u, 2u, 3u)$: **AUTOMATICALLY KILLED** by $r(3u) < r(u) + \alpha$!
    - Look at $4$-APs $(2u, 3u, 4u, 5u)$: **AUTOMATICALLY KILLED** because $H(3u) < H(2u) < H(4u)$!
    - Look at $4$-APs of **odd terms with step $d = 2$** (like $(1, 3, 5, 7)$): here $v = 0$ for all four terms, so $H = r$ on $\mathbb{Z}_{\text{odd}}$ — meaning **$r$ restricted to $\mathbb{Z}_{\text{odd}}$ must itself avoid monotone $4$-APs**, PLUS satisfy the cross-valuation constraints $r(3u) < r(u) + \alpha$!
- **Hypothesis 3B (Scale-Invariance Obstruction Theorem):** Conversely, does $2$-scale-invariance (or $3$-scale-invariance) **FORCE** a monotone $4$-AP in finitely many steps (e.g., on the finite multiplicative-additive closure of $\{0, \pm 1, \pm 2, \dots, \pm M\}$)?!
  - Notice: if $2$-scale-invariance forces a $4$-AP, that gives an **exact finite SAT/Lean obstruction certificate** ruling out ALL $2$-scale-invariant $\omega$-orders! And if it does NOT — i.e., if a SAT solver finds $r : \mathbb{Z}_{\text{odd}} \cap [-M, M] \to \mathbb{R}$ satisfying all $4$-AP constraints with $H(2^v u) = r(u) + v\alpha$ for large $M$ — we may have stumbled onto a **Brand-New Self-Similar Candidate for $k = 3$**!!

---

## Testable Prediction or Prototype Experiment

1. **Immediate Phase-2 SAT/LP Test for $2$-Scale-Invariant & $(-2)$-Scale-Invariant $\omega$-Orders (Python + CaDiCaL / Z3):**
   - **Test 1 (Pure $2$-Scale-Invariant Total Order on $[-N, N]$):**
     Encode boolean variables $x \prec y$ on $[-N, N]$ with constraints:
     (i) Strict total order with $0$ minimum,
     (ii) $x \prec 2x$ whenever $|2x| \le N$,
     (iii) $x \prec y \iff 2x \prec 2y$ whenever $|2x|, |2y| \le N$,
     (iv) No monotone $4$-AP in $[-N, N]$.
     Sweep $N = 10, 20, 40, 60, 100$! Check whether it hits **UNSAT** (proving a finite rigidity obstruction theorem!) OR stays **SAT** with a clean recognizable odd-part potential $r(u)$!
   - **Test 2 (Linear-Program / Difference-Logic Potential $H(2^v u) = r(u) + v$):**
     Test the even tighter real-potential ansatz $H(2^v u) = r(u) + v$ (normalized $\alpha = 1$) on $[-N, N]$ via Z3 (`QF_LRA` / `QF_IDL`), and repeat for **$(-2)$-scale-invariance** ($H((-2)^v u) = r(u) + v$) and **$3$-scale-invariance** ($H(3^v u) = r(u) + v$ for $3 \nmid u$)!
   - **Test 3 (Coset-Self-Similarity $R_{2,0}(\prec) = \prec$ AND $R_{2,1}(\prec) = \prec$?):**
     Check whether an $\omega$-order can be simultaneously invariant under $x \mapsto 2x$ AND $x \mapsto 2x + 1$ (Wait: $x \mapsto 2x+1$ fixes $-1$, so $-1$ would ALSO have to be the absolute minimum, contradicting $0 \prec -1$!! **Instant 2-line obstruction theorem:** NO $\omega$-order can be simultaneously $R_{2,0}$-invariant and $R_{2,1}$-invariant!!).

---

## Failure Modes / Obstructions

- **Simultaneous Fixed-Point Collision:** As just proven, any affine map $x \mapsto mx + r$ ($|m| \ge 2$) with an integer fixed point $x_* = \frac{-r}{m-1} \in \mathbb{Z}$ forces $x_*$ to be the **unique absolute minimum** of any invariant $\omega$-order! Thus an $\omega$-order can be invariant under at most ONE affine map with a given fixed point (you can combine $x \mapsto 2x$ and $x \mapsto 3x$ since both fix $0$, but NEVER $x \mapsto 2x$ and $x \mapsto 2x + 1$!).
- **Combined $2$- and $3$-Scale-Invariance Instant Refutation:** Watch! Can an $\omega$-order in $\Omega_4^\omega$ be **BOTH** $2$-scale-invariant AND $3$-scale-invariant?!
  - By Theorem 2, $2$-scale-invariance forces $3x \prec 2x$ for all $x \neq 0$.
  - What does $3$-scale-invariance force on $(0, x, 2x, 3x)$? Since $0 \prec x \prec 3x$, we need EITHER $2x \prec x$ OR $3x \prec 2x$ (already satisfied by $3x \prec 2x$!).
  - **NOW CHECK $(0, 3x, 6x, 9x)$:** $3x \prec 6x$ (by $2$-invariance), $9x \prec 6x$ (by $3y \prec 2y$ at $y=3x$), OK.
  - **NOW CHECK $(x, 3x, 5x, 7x)$ vs $(2x, 4x, 6x, 8x)$:** Wait — if BOTH $2$- and $3$-scale-invariance hold, then $3^n \prec 2^n$ for all $n$, AND by $3$-invariance $3 \prec 2 \implies 9 \prec 6 \prec 4$, wait: what about **$3^a \prec 2^b$**? Since $\log 3 / \log 2$ is irrational, there exist integers $a, b$ with $2^b < 3^a$ and $3^a \prec 2^b$, AND wait: for ANY $k$, $3^k \prec 2^k$, what about **$3^a$ vs $2^b$ when $a > b$**? By $3$-invariance, $1 \prec 3$, so $3^a \prec 2^b$ might STILL hold for a multiplicative homomorphism $c_2 > c_3 > 0$ (e.g., $c_2 = 10, c_3 = 6$)! So $(2, 3)$-joint scale invariance is NOT trivially refuted by $(0, x, 2x, 3x)$ alone — making the SAT test on $[-N, N]$ genuinely informative!

---

## Open Questions & Bridge Hooks

1. **Finite-Rigidity Threshold for $2$-Scale-Invariance:** Is there a finite $N_0$ such that NO $2$-scale-invariant order on $[-N_0, N_0]$ avoids monotone $4$-APs? If so, extracting its Lean 4 proof is an immediate formal milestone!
2. **Additive-Multiplicative Synthesis:** If $H(2^v u) = r(u) + v\alpha$ succeeds on large $[-N, N]$, how does the required odd-part potential $r(u)$ relate to **Kohlmeyer–Kruer's binary residue ranks** or **van der Put coefficients** ([[anashin-van-der-put-mahler-bijections]])?
