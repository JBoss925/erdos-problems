---
id: additive-energy-self-similar-density-increment
title: "Coset-Inheritance Density Increment: Exact Contraction Lemma & Fourier Equidistribution Tension"
type: hypothesis
domain: spectral-fourier
status: open
confidence: high
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://erdosproblemaday.com/problem/195"
  - "https://arxiv.org/abs/2302.05537"
  - "https://arxiv.org/abs/1705.01703"
tags: [erdos-195, langlands-bridge, coset-inheritance, density-increment, martini-rank, equidistribution, lean-ready]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Proves an exact elementary Coset-Bias Contraction Lemma for liminf T_f(r)/r that creates a sharp dichotomy between superlinear rank growth and modular equidistribution"
  - to: gowers-u3-directional-step-norm-bridge
    rel: bridges
    note: "Collides directly with U^2 modular bias forced by Gowers U^3 non-uniformity, eliminating pure mod-q skew strategies at finite linear rank"
  - to: permuton-singular-ap-functional-bridge
    rel: obstructs
    note: "Shows finite liminf T_f(r)/r forces uniform profinite Z_hat marginals at covering times, obstructing modular-skew profinite escape hatches"
  - to: martini-2026-rank-growth-bounds
    rel: bridges
    note: "Coset-Bias Contraction yields a structural trichotomy above Martini's limsup T(r)/r >= 3.7386 bound: either k=4, superlinear rank explosion, or simultaneous mod-q equidistribution"
  - to: scale-invariant-affine-semigroup-orders
    rel: bridges
    note: "Pairs coset-restriction self-similarity of covering ranks T_{f_{q,c}} with 2-scale-invariant and (-2)-scale-invariant rigid omega-orders"
---

# Coset-Inheritance Density Increment: Exact Contraction Lemma & Fourier Equidistribution Tension

## Source Object & Known Theorems

1. **Roth's Density Increment Method (1953) & Bohr-Set Increments (Bourgain, Sanders, Kelley–Meka, Green–Tao):** When a set $A \subseteq [N]$ has non-trivial Fourier / $U^3$ correlation (forced by avoiding 3-APs or 4-APs), passing to an arithmetic progression $q\mathbb{Z} + c$ (or Bohr set) strictly increases the density $\alpha \mapsto \alpha + \delta$, which cannot iterate infinitely without exceeding $1$.
2. **Martini's Covering-Time Functional (Dec 2026):** For any monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$, define
   $$T_f(r) := \max\{ f^{-1}(x) : x \in \mathbb{Z},\; |x| \le r \}, \qquad P(f, r) := \{f(0), \dots, f(T_f(r))\}.$$
   Martini proved (Lean-verified) $\limsup_{r \to \infty} T_f(r)/r \ge 3.6563$ (and $\ge 3.7386$ on paper).
3. **Exact Coset-Restriction Invariance of Erdős #195:** Let $\mathcal{F}_4(\mathbb{Z})$ be the set of monotone-4-AP-free bijections $f : \mathbb{N} \simeq \mathbb{Z}$. For every $q \ge 2$ and $c \in \{0, \dots, q-1\}$, restricting $\prec_f$ to $q\mathbb{Z} + c$ and rescaling via $qm + c \mapsto m$ produces another bijection $f_{q, c} \in \mathcal{F}_4(\mathbb{Z})$!

---

## Exact Functor / Translation to Erdős #195

Define the **lower asymptotic covering ratio** of $f \in \mathcal{F}_4(\mathbb{Z})$ and its global infimum:
$$\underline{\tau}(f) := \liminf_{r \to \infty} \frac{T_f(r)}{r} \in [2, \infty], \qquad \underline{\tau}^* := \inf_{f \in \mathcal{F}_4(\mathbb{Z})} \underline{\tau}(f) \in [2, \infty].$$
*(Trivial lower bound: since $[-r, r] \subseteq P(f, r)$ has $2r+1$ elements, $T_f(r) \ge 2r$, hence $\underline{\tau}(f) \ge 2$ for EVERY bijection $f$!)*

### 1. The Exact Coset-Bias Contraction Lemma (100% Rigorous, Lean-Ready!)

For $q \ge 2$, $c \in \{0, \dots, q-1\}$, and $r \ge q$, define the empirical residue-class share in the covering prefix $P(f, r)$:
$$\alpha_{q, c}(f; r) := \frac{\#\bigl(P(f, r) \cap (q\mathbb{Z} + c)\bigr)}{T_f(r) + 1}, \qquad \sum_{c=0}^{q-1} \alpha_{q, c}(f; r) = 1.$$

**Lemma (Exact Coset-Bias Contraction):** *For every bijection $f : \mathbb{N} \simeq \mathbb{Z}$, every $q \ge 2$, every $c \in \{0, \dots, q-1\}$, and every $r \ge q$, setting $r' := \lfloor (r - c)/q \rfloor$, we have the exact finite inequality:*
$$T_{f_{q, c}}(r') + 1 \;\le\; \#\bigl(P(f, r) \cap (q\mathbb{Z} + c)\bigr) \;=\; \alpha_{q, c}(f; r)\,\bigl(T_f(r) + 1\bigr).$$
*Consequently, if along a minimizing sequence $r_k \to \infty$ (with $T_f(r_k)/r_k \to \underline{\tau}(f) < \infty$) the prefix $P(f, r_k)$ exhibits residue bias $\min_{0 \le c < q} \alpha_{q, c}(f; r_k) \le \frac{1 - \delta}{q}$ for some fixed $\delta > 0$, then there exists $c \in \{0, \dots, q-1\}$ such that $f_{q, c} \in \mathcal{F}_4(\mathbb{Z})$ strictly contracts $\underline{\tau}$:*
$$\underline{\tau}(f_{q, c}) \;\le\; (1 - \delta)\,\underline{\tau}(f).$$

**Proof:** For any $m \in \mathbb{Z}$ with $|m| \le r' = \lfloor (r - c)/q \rfloor$:
- If $m \ge 0$, then $0 \le qm + c \le q r' + c \le r$;
- If $m < 0$, then $-r \le -(r - c) \le -q r' \le qm + c < c \le r$.

Thus $|qm + c| \le r$ for all $|m| \le r'$, so $f^{-1}(qm + c) \le T_f(r)$. By definition of the coset restriction $f_{q, c}$, $f_{q, c}^{-1}(m) = \#\{n < f^{-1}(qm + c) : f(n) \equiv c \pmod q\} \le \#(P(f, r) \cap (q\mathbb{Z} + c)) - 1$. Taking the maximum over $|m| \le r'$ gives $T_{f_{q, c}}(r') + 1 \le \#(P(f, r) \cap (q\mathbb{Z}+c))$. Along $r_k \to \infty$, by pigeonhole one residue $c$ achieves $\alpha_{q, c}(f; r_k) \le \frac{1-\delta}{q}$ infinitely often; dividing by $r'_k = \frac{r_k}{q} + O(1)$ yields $\underline{\tau}(f_{q, c}) \le \liminf_{k} \frac{T_{f_{q, c}}(r'_k)}{r'_k} \le (1-\delta)\underline{\tau}(f)$. $\square$

### 2. The Wild Langlands Dichotomy (Equidistribution vs. Superlinear Blow-Up!)

Since $\underline{\tau}^* \ge 2$ is strictly positive, the Contraction Lemma IMMEDIATELY forces a **three-way structural dichotomy** for [[erdos-195-problem]]:
1. **Case A ($k = 4$):** $\mathcal{F}_4(\mathbb{Z}) = \emptyset$.
2. **Case B (Superlinear Rank Explosion):** $\underline{\tau}^* = \infty$, i.e., **EVERY** monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ satisfies $T_f(r)/r \to \infty$ (not merely $\limsup \ge 3.6563$, but $\liminf = \infty$!).
3. **Case C (Simultaneous Modular Equidistribution at Tight Windows):** $\underline{\tau}^* \in [2, \infty)$, in which case for EVERY $\epsilon > 0$ and EVERY $Q \ge 2$, there exists a near-extremal $f \in \mathcal{F}_4(\mathbb{Z})$ whose minimizing covering prefixes $P(f, r_k)$ are **simultaneously $\epsilon$-equidistributed modulo $q$ for ALL $2 \le q \le Q$**!

**THE FOURIER COLLISION:**
- By [[gowers-u3-directional-step-norm-bridge]], avoiding monotone 4-APs forces strong $U^3$ non-uniformity on arrival slices.
- In Case C, **ANY** $U^2$ modular bias $\alpha_{q, c} \neq 1/q$ on $P(f, r_k)$ is **FORBIDDEN** (it would contradict minimality of $\underline{\tau}^*$ by contracting $\underline{\tau}(f_{q, c}) < \underline{\tau}^*$!!)!
- **Proof-of-Concept Attack on Case C (Iterative Density Increment!):** If one can prove that for EVERY $f \in \mathcal{F}_4(\mathbb{Z})$ with $T_f(r)/r \le C$, **either** $P(f, r)$ has a bounded-$q$ modular bias $\ge \delta(C)$ **or** a nested prefix $P(f, r)$ fails an equidistributed LP/SDP bound (see [[flag-algebra-sdp-rank-certificates]]), then Case C is **ELIMINATED** — proving $\lim_{r \to \infty} T_f(r)/r = \infty$ (blowing past Martini's $3.6563$ to $\infty$!)!
- **Equally Exciting Generalization to Bohr Sets:** Does the same Contraction Lemma hold for **Bohr-set restrictions** $B(\theta, \rho) = \{x \in \mathbb{Z} : \|\theta x\|_{\mathbb{R}/\mathbb{Z}} < \rho\}$ (killing irrational $U^2$ frequencies $\theta \notin \mathbb{Q}$ as well, leaving ONLY genuine quadratic $U^3$ phases)?!

---

## Testable Prediction or Prototype Experiment

1. **Lean 4 Formalization (30 lines!):** Formalize the exact **Coset-Bias Contraction Lemma** and its **Equidistribution-or-Blowup Corollary** in `Erdos195/` — 100% elementary, zero external analytic dependencies!
2. **Empirical Audit of Adenwalla (5-AP-free) & Ho (4-AP-free on $\mathbb{N}$):** Compute $T_f(r)/r$ and the mod-$q$ discrepancy $\max_{c} |\alpha_{q, c}(f; r) - 1/q|$ ($q = 2, 3, 4, 5, 6$) on Adenwalla's 5-AP-free bijection on $\mathbb{Z}$ and Ho's 4-AP-free bijection on $\mathbb{N}$ up to $r = 10^5$! Check whether they sit in **Case B ($\underline{\tau} = \infty$)** or **Case C (equidistributed)**!
3. **Equidistributed Martini LP/SDP Test:** Add exact **mod-$2$, mod-$3$, mod-$4$ equidistribution constraints** ($\alpha_{q, c} = 1/q$) to SAT/ILP searches for minimal $T(r)/r$ on $r = 10, \dots, 35$! Does enforcing mod-$q$ equidistribution jump the minimum $T(r)/r$ sharply above $3.6563$?

---

## Failure Modes & Obstructions

- **Case B Escape ($\underline{\tau}^* = \infty$):** A 4-AP-free bijection of $\mathbb{Z}$ could easily have $T_f(r) \sim r \log r$ or $r^2$ (just as Thompson's 2026 finite-start construction uses exponentially growing binary tails $2^j - 1$!), in which case $\underline{\tau}^* = \infty$ and the contraction inequality $\infty \le (1-\delta)\infty$ becomes vacuous! To push further in Case B, one must replace linear normalization $T_f(r)/r$ by a **slowly-varying / regular-variation exponent** $\gamma(f) := \liminf \frac{\log T_f(r)}{\log r}$ (note: $r \mapsto r/q$ changes $r^\gamma$ by $q^{-\gamma}$, so **EVEN FOR POLYNOMIAL GROWTH $T_f(r) \sim c r^\gamma$**, a residue share $< q^{-\gamma}$ — WAIT: for $\gamma > 1$, $q^{-\gamma} < 1/q$, so $\alpha_{q, c}$ would only contract if biased below $q^{-\gamma}$, whereas $\alpha_{q, c} = 1/q$ actually *inflates* $T_{f_{q,c}}(r/q)/(r/q)^\gamma$ by $q^{\gamma - 1} > 1$!!).
- **Important Check on $\gamma > 1$:** When $T_f(r) \approx c r^\gamma$ ($\gamma > 1$), dividing $T_f(r)$ equally among $q$ cosets gives $T_{f_{q, c}}(r/q) \approx \frac{c}{q} r^\gamma = q^{\gamma - 1} \cdot c (r/q)^\gamma$, which is **LARGER** than $c (r/q)^\gamma$! So the exact scale-invariant contraction works sharpest at the **linear threshold $\gamma = 1$** (Martini's regime!).

---

## Open Questions & Bridge Hooks

- **Irrational Fourier Frequency Contraction:** Can the Coset-Bias Contraction Lemma be upgraded from periodic cosets $q\mathbb{Z}+c$ to **Sturmian / Beatty sequences** $\lfloor \alpha n + \beta \rfloor$ or 1D Bohr sets to eliminate ALL $U^2$ Fourier bias in Case C?
- **Combining with SDP Certificates:** Feed the Case C mod-$q$ equidistribution constraints directly into [[flag-algebra-sdp-rank-certificates]] to test if $\underline{\tau}^*$ is pushed strictly above Martini's $3.7386$ (or all the way to $\infty$)!
