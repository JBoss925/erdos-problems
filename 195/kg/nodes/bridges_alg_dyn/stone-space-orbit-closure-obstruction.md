---
id: stone-space-orbit-closure-obstruction
title: "Sikora Stone Space LO(Z), Translation-Invariance No-Go, and Orbit-Closure Compactification"
type: obstruction
domain: dynamics
status: proven
confidence: high
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/math/0111035"
  - "https://en.wikipedia.org/wiki/Orderable_group"
  - "https://en.wikipedia.org/wiki/Furstenberg%27s_correspondence_principle"
tags: [erdos-195, langlands-bridge, sikora-topology, stone-space, translation-invariance, furstenberg-correspondence, borel-hierarchy, ergodic-obstruction]
edges:
  - to: erdos-195-problem
    rel: obstructs
    note: "Proves why standard Furstenberg ergodic correspondence and Baire category fail directly on order-type-omega orders in LO(Z)"
  - to: order-type-hierarchy-hirose-saito
    rel: depends_on
    note: "Explains topologically why order type omega is a meager Pi^0_3 slice inside the compact Stone space Omega_4 of 4-AP-free linear orders"
  - to: scale-invariant-affine-semigroup-orders
    rel: bridges
    note: "Shows that while translation-invariance fails for omega-orders, multiplicative scale-invariance (x -> 2x, -2x) CAN survive inside Omega_4^omega"
  - to: ultrametric-ramsey-profinite-obstruction
    rel: bridges
    note: "Identifies beta(Z) ultrafilter limits of an omega-order with points in its Stone-space Z-orbit closure boundary Omega_4 \\ Omega_4^omega"
  - to: furstenberg-ergodic-ordered-recurrence-bridge
    rel: obstructs
    note: "Proves no Z-invariant Borel probability measure exists on L_omega(Z), obstructing direct classical Furstenberg ergodic correspondence without a shift-space relaxation"
  - to: reverse-math-descriptive-complexity-195
    rel: bridges
    note: "Compares meagerness and Pi^0_3 complexity of Omega_4^omega in Sikora's Stone space with Pi^0_2 (G_delta) complexity of F_4(Z) in Baire space and Cantor-Bendixson kernels"
---

# Sikora Stone Space $\mathcal{LO}(\mathbb{Z})$, Translation-Invariance No-Go, and Orbit-Closure Compactification

## Source Object & Known Theorems

In geometric group theory and topological dynamics, **Sikora (2004)** (*"Topology on the spaces of orderings of groups"*, *Bull. London Math. Soc.* 36, `arXiv:math/0111035`) and **Navas (2010)** topologize the space of linear orders on a countable group $G$ by viewing each strict total order $\prec$ as its characteristic indicator in $\{0, 1\}^{G \times G}$ equipped with the product (Tychonoff) topology.

Let $\mathcal{L}(\mathbb{Z}) \subset \{0, 1\}^{\mathbb{Z} \times \mathbb{Z}}$ denote the space of **ALL strict linear orders** on $\mathbb{Z}$ (not just translation-invariant ones — recall $\mathcal{LO}(\mathbb{Z})$, the subspace of *translation-invariant* left-orders of $\mathbb{Z}$, has only $2$ points: $<$ and $>$!).
Key topological and dynamical properties:
1. **Compact Stone Space:** $\mathcal{L}(\mathbb{Z})$ is a compact, metrizable, totally disconnected (Cantor-like) space. Basic clopen cylinders fix the relative order on a finite subset $F \subset \mathbb{Z}$.
2. **Closed Subshift of $k$-AP-Free Orders:** Define
   $$\Omega_k := \big\{\prec \in \mathcal{L}(\mathbb{Z}) : \forall a \in \mathbb{Z},\, \forall d \neq 0,\; \neg(a \prec a+d \prec \dots \prec a+(k-1)d)\big\}.$$
   Because each forbidden $k$-AP is a **finite clopen constraint**, $\Omega_k$ is a **closed, hence compact** subspace of $\mathcal{L}(\mathbb{Z})$! Moreover, $\Omega_3 \subseteq \Omega_4$ is **non-empty** (it contains all $2$-adic tree orders; see [[padic-valuation-triangle-4ap]]).
3. **Continuous Action of the Affine Monoid $\mathrm{Aff}(\mathbb{Z})$:**
   The translation group $\mathbb{Z}$ acts continuously by homeomorphisms on $\Omega_k$ via
   $$(T_c \prec):\quad x \prec' y \iff x - c \prec y - c,$$
   and every **affine coset pullback** $R_{m, r}$ ($m \in \mathbb{Z} \setminus \{0\}, r \in \mathbb{Z}$) acts continuously via
   $$(R_{m,r} \prec):\quad x \prec' y \iff mx + r \prec my + r,$$
   mapping $\Omega_k \to \Omega_k$ continuously!
4. **Krylov–Bogolyubov & Birkhoff Minimal Subsystems:** Every continuous $\mathbb{Z}$-action on a non-empty compact metrizable space $X$ admits at least one **minimal $\mathbb{Z}$-invariant closed subsystem** $M \subseteq X$ and at least one **ergodic $\mathbb{Z}$-invariant Borel probability measure** $\nu$ on $X$.

---

## Exact Functor / Translation to Erdős #195

Let $\mathcal{L}_\omega(\mathbb{Z}) \subset \mathcal{L}(\mathbb{Z})$ denote the set of linear orders of **order type $\omega$** (equivalently, bijections $f : \mathbb{N} \simeq \mathbb{Z}$), and put
$$\Omega_4^\omega := \Omega_4 \cap \mathcal{L}_\omega(\mathbb{Z}).$$
Erdős Problem #195 is **literally the question**: *Is $\Omega_4^\omega = \emptyset$?*

We prove **three exact topological/ergodic theorems** governing $\Omega_4^\omega \subset \Omega_4$:

### Theorem 1 (Descriptive-Set-Theoretic / Baire Category Obstruction)
$\mathcal{L}_\omega(\mathbb{Z})$ is a **$\Pi^0_3$ ($F_{\sigma\delta}$)** Borel subset of $\mathcal{L}(\mathbb{Z})$, and $\Omega_4^\omega$ is **meager (first category)** inside $\Omega_4$.
*Proof.* A linear order $\prec \in \mathcal{L}(\mathbb{Z})$ has order type $\omega$ iff every $x \in \mathbb{Z}$ has finitely many predecessors:
$$\prec \in \mathcal{L}_\omega(\mathbb{Z}) \iff \forall x \in \mathbb{Z},\; \exists N \in \mathbb{N},\; \forall y \in \mathbb{Z}\; (|y| > N \implies x \prec y).$$
For fixed $x, N$, the condition $\forall y\,(|y|>N \implies x \prec y)$ is closed ($\Pi^0_1$); taking $\bigcup_N$ gives $F_\sigma$ ($\Sigma^0_2$); intersecting over $x \in \mathbb{Z}$ gives $F_{\sigma\delta}$ ($\Pi^0_3$). Meanwhile, for any fixed $x \in \mathbb{Z}$, the open set $U_{x, N} = \{\prec \in \Omega_4 : \exists y\,(|y| > N \text{ and } y \prec x)\}$ is dense in $\Omega_4$ (any finite 4-AP-free order on $F$ extends to a $2$-adic tree order placing infinitely many $y$ with $|y|>N$ before $x$!). Hence $\bigcap_{N} U_{x, N}$ is a dense $G_\delta$ disjoint from $\Omega_4^\omega$, so $\Omega_4^\omega$ is meager in $\Omega_4$! $\square$

*Consequence:* **Baire Category CANNOT construct a witness in $\Omega_4^\omega$** inside $\Omega_4$ — generic points of $\Omega_4$ always have dense order type $\eta$!

### Theorem 2 (No Translation-Invariant Probability Measure on $\mathcal{L}_\omega(\mathbb{Z})$ — The Furstenberg No-Go!)
There exists **NO** $\mathbb{Z}$-invariant Borel probability measure $\mu$ on $\mathcal{L}_\omega(\mathbb{Z})$ (and in particular, NO $\mathbb{Z}$-invariant probability measure supported on $\Omega_4^\omega$)!
*Proof.* Every $\prec \in \mathcal{L}_\omega(\mathbb{Z})$ has a **unique minimum element** $m(\prec) \in \mathbb{Z}$ (namely $f(0)$). The map $m : \mathcal{L}_\omega(\mathbb{Z}) \to \mathbb{Z}$ is Borel (since $m(\prec) = z \iff \forall y \neq z\,(z \prec y)$ is $\Pi^0_1$!) and **strictly $\mathbb{Z}$-equivariant**:
$$m(T_c \prec) = m(\prec) + c \qquad \forall c \in \mathbb{Z}.$$
If $\mu$ were a $\mathbb{Z}$-invariant Borel probability measure on $\mathcal{L}_\omega(\mathbb{Z})$, its pushforward $m_* \mu$ would be a $\mathbb{Z}$-invariant probability measure on the discrete group $\mathbb{Z}$ — **IMPOSSIBLE**, since $\sum_{z \in \mathbb{Z}} (m_*\mu)(\{z\}) = 1$ contradicts $(m_*\mu)(\{z\}) = (m_*\mu)(\{0\})$ for all $z \in \mathbb{Z}$! $\square$

*Consequence:* **Why Classical Ergodic Ramsey Theory (Furstenberg Correspondence) Fails Directly on Erdős #195!**
In Szemerédi's theorem, Furstenberg passes from a positive-density set $A \subset \mathbb{Z}$ to a $\mathbb{Z}$-invariant probability measure on the orbit closure $\overline{\mathbb{Z} \cdot 1_A}$ where the positive-density property is preserved. For Erdős #195, the property "order type $\omega$" is **fundamentally incompatible with $\mathbb{Z}$-invariance** because $m(\prec) \in \mathbb{Z}$ breaks translation symmetry completely! Any weak-$^*$ limit of Cesàro averages $\frac{1}{N}\sum_{c=0}^{N-1} \delta_{T_c(\prec)}$ for a hypothetical $\prec \in \Omega_4^\omega$ **MUST escape $\Omega_4^\omega$** into the boundary $\partial \Omega_4^\omega \subseteq \Omega_4 \setminus \Omega_4^\omega$!

### Theorem 3 (The Boundary Compactification Functor)
Suppose $\prec \in \Omega_4^\omega$ exists. Consider its $\mathbb{Z}$-orbit closure $X_\prec := \overline{\{T_c \prec : c \in \mathbb{Z}\}} \subseteq \Omega_4$. Then:
1. $X_\prec$ is compact and $\mathbb{Z}$-invariant, so by Krylov–Bogolyubov it carries an ergodic $\mathbb{Z}$-invariant probability measure $\nu$ supported strictly on $X_\prec \setminus \Omega_4^\omega$ (orders with **NO minimum element**!).
2. **Finite-Window Statistics Inheritance:** Every finite ordering pattern $\pi$ on a finite window $F \subset \mathbb{Z}$ that receives positive $\nu$-measure MUST occur with **positive upper Banach density** of translates $c \in \mathbb{Z}$ inside $\prec$!
3. **Asymptotic Boundary Polarity on $X_\prec$:** Wait — can a limit point $\prec' = \lim_{j \to \infty} T_{c_j}(\prec)$ with $c_j \to +\infty$ STILL remember the one-sided $\omega$-origin?!
   - Along $c_j \to +\infty$, for any fixed $x \in \mathbb{Z}$, $x - c_j \to -\infty$. Notice that in $\prec$, $0$ has finitely many predecessors; in $T_{c_j}(\prec)$, the minimum sits at $m_j = f(0) + c_j \to +\infty$!
   - Thus, while $T_{c_j}(\prec)$ loses its minimum in the limit, **any uniform quantitative growth law** on $f^{-1}(x)$ (e.g., if $f^{-1}(x) \to \infty$ as $|x| \to \infty$ at a controlled rate) constrains the **pair-inversion density** $\nu(\{\prec' : 0 \prec' d\})$ for every $d \in \mathbb{Z}$!

---

## Testable Prediction or Prototype Experiment

1. **Empirical Orbit-Closure Measure of Kohlmeyer–Kruer (#196) & Adenwalla (#195 for 5-APs) (Python):**
   - For finite prefixes of Adenwalla's 5-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ (and Kohlmeyer–Kruer's 4-AP-free bijection on $\mathbb{N}$), compute the empirical translation-averaged local order distribution on windows $\{0, d, 2d, 3d\}$ (the $4! = 24$ permutations of a $4$-AP!) as $c$ varies over $[-R, R]$:
     $$p_d(\pi) := \frac{1}{2R+1} \#\big\{c \in [-R, R] : \text{order of } (c, c+d, c+2d, c+3d) \text{ under } \prec_f \text{ is } \pi\big\}.$$
   - **Sharp Langlands Prediction:** Because every $\nu \in \mathcal{M}_{\text{inv}}(\Omega_4)$ puts probability $0$ on the two monotone permutations $(0,1,2,3)$ and $(3,2,1,0)$, inspect which of the remaining $22$ permutations carry the mass of $\nu$!
   - Specifically: a **$2$-adic tree order** puts $100\%$ of its mass on the $8$ permutations where $\{0, 2\}$ and $\{1, 3\}$ are separated (e.g. $(0,2,1,3)$). Does Adenwalla's 5-AP-free bijection (or Kohlmeyer–Kruer's 4-AP-free bijection) converge in weak-$^*$ Cesàro average to a **$2$-adic Haar-like measure** on $\Omega_4$, or to a genuinely non-ultrametric ergodic measure?!
2. **Formalize Theorem 2 (No Translation-Invariant Measure on $\mathcal{L}_\omega(\mathbb{Z})$) in Lean 4:**
   - Clean 30-line Mathlib proof via `Measure.map` and the unique minimum map `m : {r // OrderTypeOmega r} -> ℤ`!

---

## Failure Modes / Obstructions

- **Boundary Leakage Blocks Pure Ergodic Proofs of $k = 4$:** Any proof that passes to a translation-invariant measure $\nu$ on $\Omega_4$ without carrying an **extra non-invariant boundary / growth cocycle** (such as a Radon–Nikodym cocycle tracking the rate at which $f^{-1}(c + x) - f^{-1}(c)$ drifts!) CANNOT prove $\Omega_4^\omega = \emptyset$, because $\Omega_4$ DOES carry rich $\mathbb{Z}$-invariant ergodic probability measures (e.g., the pushforward of Haar measure on $\mathbb{Z}_2$ under the $2$-adic tree order, which is even $\mathbb{Z}$-invariant on $\Omega_3$!!)!
- **Crucial Check:** Notice that the standard $2$-adic lexicographic order on $\mathbb{Z}_2$ is NOT strictly $\mathbb{Z}$-invariant (adding $1$ flips bits via the odometer!), **HOWEVER** its orbit closure in $\mathcal{L}(\mathbb{Z})$ IS the **$2$-adic odometer system** $(\mathbb{Z}_2, +1)$ — a uniquely ergodic, strictly minimal $\mathbb{Z}$-action completely inside $\Omega_3 \subset \Omega_4$!!

---

## Open Questions & Bridge Hooks

1. **The Radon–Nikodym / Drift Cocycle Escape:** Instead of passing to a $\mathbb{Z}$-invariant measure on $\Omega_4$ alone, equip each $\prec \in \Omega_4^\omega$ with its **normalized arrival-time cocycle** $\rho_c(x) = \frac{f^{-1}(x+c) - f^{-1}(c)}{\sigma(c)}$! Does any weak limit of $(\prec, \rho_c)$ force a monotone $4$-AP via a **quasi-invariant (nonsingular) ergodic theorem**?
2. Since translation invariance fails on $\Omega_4^\omega$, what about **multiplicative scale invariance** ($x \prec y \iff mx \prec my$)? Unlike translation, multiplication fixes $0$ — so scale-invariant elements of $\Omega_4^\omega$ ARE NOT ruled out by Theorem 2! See [[scale-invariant-affine-semigroup-orders]]!
