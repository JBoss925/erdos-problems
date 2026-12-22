---
id: skolemized-pi01-rank-trees
title: "Skolemizing Surjectivity: Inverse-Coordinate Π⁰₁ Compactness Trees Indexed by Martini's Rank Modulus g(r)"
type: bridge
domain: automata-logic
status: proven
confidence: high
author: research-logic-comp
created: 2026-12-22
sources:
  - "S. G. Simpson, 'Subsystems of Second Order Arithmetic', 2nd ed., Cambridge Univ. Press (2009)"
  - "N. F. Martini (2026), Machine-checked Lean 4 and rational-certificate rank bounds limsup T(r)/r >= 3.6563 (Lean) and >= 3.7386 for Erdős Problem #195"
  - "C. G. Jockusch, R. I. Soare, 'Π⁰₁ classes and degrees of theories', Trans. Amer. Math. Soc. 173 (1972), 33–56"
tags: [erdos-195, langlands-bridge, pi01-class, compactness, skolemization, martini-rank, konig-lemma, wkl0]
edges:
  - to: erdos-195-problem
    rel: reformulates
    note: "Exact equivalence between Erdős #195 (k = 3) and the non-emptiness of at least one finitely-branching Π⁰₁ compactness tree T_g^inv over growth moduli g(r)"
  - to: order-type-omega-compactness-gap
    rel: bridges
    note: "Resolves the non-compactness of order type ω by stratifying the Π⁰₂ solution space into compact Π⁰₁ slices indexed by surjectivity modulus g"
  - to: sat-smt-transducer-and-window-synthesis
    rel: implies
    note: "Guarantees that finite-radius SAT UNSAT at any R certifies a global lower bound T_f(r) > g(r) for all 4-AP-free bijections"
  - to: reverse-math-descriptive-complexity-195
    rel: bridges
    note: "Connects Martini's analytic rank function T(r) directly to Skolem functions for Π⁰₂ sentences and Low Basis Theorem witnesses"
  - to: martini-2026-rank-growth-bounds
    rel: bridges
    note: "Interprets Martini's Lean 4 (3.6563) and rational-certificate (3.7386) lower bounds as finite-height UNSAT refutations of the Π⁰₁ tree T_g^inv"
---

# Skolemizing Surjectivity: Inverse-Coordinate $\Pi^0_1$ Compactness Trees Indexed by Martini's Rank Modulus $g(r)$

## Source Object & Known Theorems

In computability theory and reverse mathematics ($\mathsf{WKL}_0$), a **$\Pi^0_1$ class** is the set $[T]$ of infinite paths through a computable finitely-branching tree $T \subseteq \mathbb{N}^{<\mathbb{N}}$ with computable bounding function $b : \mathbb{N} \to \mathbb{N}$ (so every node $\sigma \in T$ satisfies $\sigma(t) \le b(t)$).
- **König's Lemma ($\mathsf{WKL}_0$):** $[T] \neq \emptyset$ if and only if $T$ has nodes at every finite height $N \in \mathbb{N}$.
- **Low Basis Theorem (Jockusch–Soare, 1972):** Every nonempty computable finitely-branching $\Pi^0_1$ class contains a path $p$ of **low** Turing degree ($p' \equiv_T \mathbf{0}'$).
- **Skolemization of $\Pi^0_2$ conditions:** A $\Pi^0_2$ constraint $\forall r\, \exists n\, \varphi(f, r, n)$ (such as surjectivity) fails compactness because the existential witness $n$ is unbounded. Replacing $\exists n$ by an explicit **modulus function** $g(r)$ bounds the witness ($\exists n \le g(r)$), transforming a $\Pi^0_2$ class into a union of compact $\Pi^0_1$ classes $\bigcup_g \mathcal{C}_g$.

---

## Exact Functor / Translation to Erdős #195

Let $\mathcal{F}_4(\mathbb{Z})$ be the space of monotone-$4$-AP-free bijections $f : \mathbb{N} \simeq \mathbb{Z}$. For any $f \in \mathcal{F}_4(\mathbb{Z})$, define **Martini's rank function** (the exact **modulus of surjectivity** of $f$):
$$T_f(r) := \max_{|x| \le r} f^{-1}(x).$$
Notice that working in **forward coordinates** $f(0), f(1), \dots$ does *not* make $\{f : T_f(r) \le g(r)\}$ finitely branching, because $f(n)$ can still jump to arbitrarily large integers! The key functorial trick is to pass to **inverse coordinates** $p := f^{-1} : \mathbb{Z} \to \mathbb{N}$ along the canonical enumeration $e : \mathbb{N} \simeq \mathbb{Z}$ given by $e(0)=0, e(1)=1, e(2)=-1, e(3)=2, e(4)=-2, \dots$.

### Definition (The Inverse-Coordinate $\Pi^0_1$ Tree $\mathcal{T}_g^{\mathrm{inv}}$)
Fix any non-decreasing modulus $g : \mathbb{N} \to \mathbb{N}$ (with $g(r) \ge 2r$). Let $\mathcal{T}_g^{\mathrm{inv}}$ be the tree of all finite assignments $\sigma : \{e(0), \dots, e(m-1)\} \to \mathbb{N}$ ($m \ge 0$) such that:
1. **Bounded rank (finite branching!):** $\sigma(x) \le g(|x|)$ for all $x \in \operatorname{dom}(\sigma)$.
2. **Injectivity:** $\sigma(x) \neq \sigma(y)$ for distinct $x, y \in \operatorname{dom}(\sigma)$.
3. **Monotone $4$-AP avoidance:** For no $a, a+d, a+2d, a+3d \in \operatorname{dom}(\sigma)$ ($d \neq 0$) do we have $\sigma(a) < \sigma(a+d) < \sigma(a+2d) < \sigma(a+3d)$.

### Theorem (Inverse-Coordinate Compactness / Gap-Collapse Equivalence)
For any non-decreasing $g : \mathbb{N} \to \mathbb{N}$, the following three statements are equivalent:
1. There exists a monotone-$4$-AP-free **bijection** $f : \mathbb{N} \simeq \mathbb{Z}$ with $T_f(r) \le g(r)$ for all $r \ge 0$.
2. The finitely-branching tree $\mathcal{T}_g^{\mathrm{inv}}$ has an infinite path $p \in [\mathcal{T}_g^{\mathrm{inv}}]$.
3. For every finite radius $R \ge 0$, there exists a monotone-$4$-AP-free injection $p_R : [-R, R] \hookrightarrow \mathbb{N}$ satisfying $p_R(x) \le g(|x|)$ for all $|x| \le R$.

**Proof:**
- $(1) \Rightarrow (2) \Rightarrow (3)$ is immediate by setting $p = f^{-1}$ and restricting to $[-R, R]$.
- $(3) \Rightarrow (2)$ follows directly from **König's Lemma**, since at depth $t$ (corresponding to $x = e(t)$), every node has at most $g(|e(t)|) + 1$ children!
- $(2) \Rightarrow (1)$ (**Gap-Collapse Lemma!**): Wait — an infinite path $p : \mathbb{Z} \hookrightarrow \mathbb{N}$ in $[\mathcal{T}_g^{\mathrm{inv}}]$ is injective and $4$-AP-free with $p(x) \le g(|x|)$, but its image $I = p(\mathbb{Z}) \subseteq \mathbb{N}$ might omit some natural numbers! Since $I$ is an infinite subset of $\mathbb{N}$, let $\phi : I \xrightarrow{\sim} \mathbb{N}$ be the unique strictly order-preserving bijection (collapsing all unused slots). Because $\phi$ is strictly increasing on $I \subseteq \mathbb{N}$:
  - $\phi(m) \le m$ for every $m \in I$!
  - $\tilde{p} := \phi \circ p : \mathbb{Z} \xrightarrow{\sim} \mathbb{N}$ is a **bijection** inducing the **exact same linear order** on $\mathbb{Z}$ as $p$ (hence monotone-$4$-AP-free)!
  - Putting $f := \tilde{p}^{-1} : \mathbb{N} \simeq \mathbb{Z}$, we obtain $f^{-1}(x) = \phi(p(x)) \le p(x) \le g(|x|)$, so $T_f(r) \le g(r)$ for all $r$! $\square$

### Corollary (Exact Dichotomy for Erdős #195)
- **Erdős #195 has answer $k = 3$** $\iff$ $\exists g : \mathbb{N} \to \mathbb{N}$ such that $\mathcal{T}_g^{\mathrm{inv}}$ is infinite.
- **Erdős #195 has answer $k = 4$** $\iff$ $\forall g : \mathbb{N} \to \mathbb{N}$, there exists a finite **extinction radius** $R^*(g) \in \mathbb{N}$ at which $\mathcal{T}_g^{\mathrm{inv}}$ dies (becomes UNSAT)!

In particular, **Martini's machine-checked bounds** ($\limsup T_f(r)/r \ge 3.6563$ in Lean 4, and $\ge 3.7386$ via exact rational certificates) are literally **finite-height UNSAT refutations** of the $\Pi^0_1$ trees $\mathcal{T}_{g_c}^{\mathrm{inv}}$ for linear moduli $g_c(r) = \lfloor c \cdot r \rfloor$ (with shift/tail refinement)!

---

## Testable Prediction or Prototype Experiment

1. **Lean 4 Formalization of the Gap-Collapse & Compactness Equivalence:** Formalize the theorem above in `195/Erdos195/` (zero `sorry`): any finite-radius UNSAT certificate on $[-R, R]$ with $p(x) \le g(|x|)$ immediately implies $\neg \exists f \in \mathcal{F}_4(\mathbb{Z}), \forall r \le R, T_f(r) \le g(r)$, and (via König's Lemma in Mathlib) infinite height implies existence of $f \in \mathcal{F}_4(\mathbb{Z})$!
2. **Sharp Phase-Transition Mapping $R^*(c)$ (Phase 2 SAT Experiment):** For $g_c(r) = \lfloor c \cdot r + C \rfloor$ (with $C = 0, 1, 2$), run CaDiCaL / Kissat on the finite instance $\mathcal{T}_{g_c}^{\mathrm{inv}} \upharpoonright [-R, R]$ (see [[sat-smt-transducer-and-window-synthesis]]) for $c \in [3.0, 5.0]$ and plot the exact extinction radius $R^*(c)$.
3. **Nonlinear Modulus Sweep:** Test $g(r) = \lfloor r \log_2(r + 2) \rfloor$ and $g(r) = r^2$ up to $R = 60$ to probe whether the obstruction is *linear-growth-specific* (meaning $k = 3$ with superlinear rank $T_f(r) \gg r$, just like Boon Suan Ho's polynomial/dyadic distortion on $\mathbb{N}$!) or *scale-invariant*.

---

## Failure Modes / Obstructions

- **Asymptotic vs. Pointwise Modulus:** Ruling out $T_f(r) \le c r$ for all $r$ only bounds $\inf_r$ / pointwise growth, whereas ruling out $\limsup T_f(r)/r \le c$ requires $g(r) = \lfloor c r + C \rfloor$ for arbitrary additive constant $C$ (or proving scale-invariant / translation-invariant UNSAT on intervals $[r_0, R]$ after shifting $0$, using the fact that $f$ is $4$-AP-free on every shifted window!).
- **Super-Linear Escape:** Even if $\mathcal{T}_{c r}^{\mathrm{inv}}$ is finite for *every* linear $c > 0$, that still would not prove $k = 4$ — a $4$-AP-free bijection could have $T_f(r) = \Theta(r \log r)$, $r^2$, or $2^r$! Proving $k = 4$ via $\mathcal{T}_g^{\mathrm{inv}}$ requires showing $R^*(g) < \infty$ for **arbitrary** $g$ (i.e., a well-foundedness / ordinal-ranking argument independent of $g$, see [[reverse-math-descriptive-complexity-195]] and [[gale-stewart-pi02-determinacy-game]]).

---

## Open Questions & Bridge Hooks

- **To [[reverse-math-descriptive-complexity-195]]:** What is the minimum growth rate of $g$ (if $k = 3$), or the proof-theoretic ordinal of the extinction functional $g \mapsto R^*(g)$ (if $k = 4$)?
- **To [[finite-4ap-free-permutation-entropy-and-oeis]]:** Does the normalized entropy $\frac{1}{2R+1} \log_2 |\mathcal{T}_{c r}^{\mathrm{inv}}(R)|$ show a clean linear-threshold critical point $c_{\text{crit}}$, or does it decay to zero for all $c$?
- **To [[forced-precedence-digraph-and-potential]]:** Every node $\sigma \in \mathcal{T}_g^{\mathrm{inv}}$ induces a forced-precedence digraph $D$ on unplaced elements — can ancestor-cone lower bounds prune $\mathcal{T}_g^{\mathrm{inv}}$ exponentially faster than raw SAT?
