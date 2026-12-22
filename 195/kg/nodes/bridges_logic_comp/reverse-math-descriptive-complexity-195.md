---
id: reverse-math-descriptive-complexity-195
title: "Reverse Mathematics, Descriptive Complexity (Π⁰₂ / G_δ), and Computability of Erdős #195"
type: concept
domain: automata-logic
status: open
confidence: high
author: research-logic-comp
created: 2026-12-22
sources:
  - "S. G. Simpson, 'Subsystems of Second Order Arithmetic', 2nd ed., Cambridge Univ. Press (2009)"
  - "A. S. Kechris, 'Classical Descriptive Set Theory', Springer GTM 156 (1995)"
  - "C. G. Jockusch, R. I. Soare, 'Π⁰₁ classes and degrees of theories', Trans. Amer. Math. Soc. 173 (1972), 33–56"
tags: [erdos-195, langlands-bridge, reverse-mathematics, descriptive-set-theory, computability, pi02, low-basis, wkl0]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Classifies the solution space F_4(Z) in the Borel/arithmetical hierarchy (Π⁰₂ / G_δ) and links the k=3 vs k=4 dichotomy to reverse-mathematical strength"
  - to: skolemized-pi01-rank-trees
    rel: depends_on
    note: "Uses the inverse-coordinate Π⁰₁ stratification T_g^inv to apply the Low Basis Theorem and analyze modulus growth rates"
  - to: gale-stewart-pi02-determinacy-game
    rel: implies
    note: "The Π⁰₂ (G_δ) complexity of F_4(Z) directly implies determinacy of the infinite Builder–Spoiler game by Wolfe's Theorem (1955)"
---

# Reverse Mathematics, Descriptive Complexity ($\Pi^0_2$ / $G_\delta$), and Computability of Erdős #195

## Source Object & Known Theorems

In **Descriptive Set Theory** and **Reverse Mathematics**, the logical complexity of an existential problem $\exists f \in \mathcal{S}$ governs both what proof principles are needed to refute it and what kind of witnesses must exist if it is nonempty:
- **Baire Space $\mathbb{Z}^{\mathbb{N}}$** (with the product of the discrete topology on $\mathbb{Z}$) is a Polish space.
- **Closed ($\Pi^0_1$) subsets** of compact subspaces correspond to $\mathsf{WKL}_0$ (Weak König's Lemma).
- **$G_\delta$ ($\Pi^0_2$) subsets** of Baire space are countable intersections of open sets; they are **Polish spaces** in the subspace topology (Alexandrov's Theorem), admit **Baire Category** arguments, and define **determined Gale–Stewart games** (Wolfe, 1955).
- **Reverse Mathematics Benchmark:** $\mathsf{RCA}_0$ (computable mathematics) $<$ $\mathsf{WKL}_0$ (compactness) $<$ $\mathsf{ACA}_0$ (arithmetical comprehension / Ramsey's theorem $\mathsf{RT}^3_2$) $<$ $\mathsf{ATR}_0$ (transfinite recursion / well-ordering comparability).

---

## Exact Functor / Translation to Erdős #195

### 1. Exact Borel / Arithmetical Classification of $\mathcal{F}_4(\mathbb{Z})$
Inside Baire space $\mathbb{Z}^{\mathbb{N}}$, the solution space $\mathcal{F}_4(\mathbb{Z})$ of monotone-$4$-AP-free bijections $f : \mathbb{N} \simeq \mathbb{Z}$ is defined by three conditions:
1. **Injectivity:** $\forall i < j,\, f(i) \neq f(j)$ — **$\Pi^0_1$ (closed)**.
2. **Monotone $4$-AP avoidance:** $\forall i_0 < i_1 < i_2 < i_3,\, \neg\mathrm{AP}_4(f(i_0), f(i_1), f(i_2), f(i_3))$ — **$\Pi^0_1$ (closed)**.
3. **Surjectivity:** $\forall x \in \mathbb{Z}\, \exists n \in \mathbb{N},\, f(n) = x$ — **$\Pi^0_2$ ($G_\delta$)**.

Therefore:
$$\mathcal{F}_4(\mathbb{Z}) \text{ is a } \mathbf{\Pi^0_2 \text{ ($G_\delta$) subset of } \mathbb{Z}^{\mathbb{N}}}.$$
Moreover, let $\mathcal{I}_4(\mathbb{Z}) \subset \mathbb{Z}^{\mathbb{N}}$ be the closed subspace of all monotone-$4$-AP-free **injections** $f : \mathbb{N} \hookrightarrow \mathbb{Z}$ (which is **nonempty** — indeed huge! — because Boon Suan Ho's 2026 permutation of $\mathbb{N}_0$, or any $3$-AP-free Behrend-style injection, lies in $\mathcal{I}_4(\mathbb{Z})$). Then $\mathcal{F}_4(\mathbb{Z})$ is the intersection of countably many open subsets $U_x = \{f \in \mathcal{I}_4(\mathbb{Z}) : x \in \operatorname{im}(f)\}$ of the Polish space $\mathcal{I}_4(\mathbb{Z})$!

### 2. Baire Category Dichotomy on $\mathcal{I}_4(\mathbb{Z})$
By the **Baire Category Theorem** applied to the closed (hence Polish) subspace $\mathcal{I}_4(\mathbb{Z}) \subseteq \mathbb{Z}^{\mathbb{N}}$:
- **Sufficient condition for $k = 3$ (Density of $U_x$):** If there exists a nonempty closed subspace $\mathcal{K} \subseteq \mathcal{I}_4(\mathbb{Z})$ (e.g., all prefixes satisfying a **maintainable invariant** $\mathcal{P}$) such that for every finite valid prefix $\sigma \in \mathcal{K}$ and every $x \in \mathbb{Z}$, $\sigma$ can be extended to a valid prefix $\tau \in \mathcal{K}$ containing $x$ (i.e., $U_x \cap \mathcal{K}$ is **dense open** in $\mathcal{K}$), then $\mathcal{F}_4(\mathbb{Z}) \cap \mathcal{K} = \bigcap_{x \in \mathbb{Z}} (U_x \cap \mathcal{K})$ is **comeager** (hence nonempty — in fact, of cardinality $2^{\aleph_0}$)!
- **Necessary condition for $k = 4$ (Meagerness / Nowhere-Dense Obstruction):** If $k = 4$ ($\mathcal{F}_4(\mathbb{Z}) = \emptyset$), then for **every** nonempty closed invariant family $\mathcal{K} \subseteq \mathcal{I}_4(\mathbb{Z})$, there MUST exist a valid prefix $\sigma \in \mathcal{K}$ and a target integer $x^* \in \mathbb{Z}$ such that **NO finite extension of $\sigma$ inside $\mathcal{K}$ can ever place $x^*$**! (Even more strongly, in the full space $\mathcal{I}_4(\mathbb{Z})$, no single $U_x$ needs to fail density on its own unless $\sigma$ is already dead, because $U_x$ could be dense only for *some* $x$, wait: since $\mathcal{I}_4(\mathbb{Z})$ is Polish, if EVERY $U_x$ were dense in $\mathcal{I}_4(\mathbb{Z})$, then $\bigcap_x U_x = \mathcal{F}_4(\mathbb{Z})$ would be NONEMPTY by Baire Category! **THEREFORE:**)

> **Theorem (Baire-Category Deadlock Criterion for $k = 4$):**
> If Erdős #195 has answer $k = 4$ ($\mathcal{F}_4(\mathbb{Z}) = \emptyset$), then **there MUST exist a finite monotone-$4$-AP-free prefix $\sigma$ (extendable to an infinite $4$-AP-free injection into $\mathbb{Z}$!) and a single integer $x^* \in \mathbb{Z}$ such that NO finite $4$-AP-free extension of $\sigma$ (remaining extendable to an infinite $4$-AP-free injection) can ever include $x^*$!**
> Wait — verify! In $\mathcal{I}_4(\mathbb{Z})$, a basic open set is $[\sigma] \cap \mathcal{I}_4(\mathbb{Z})$ where $\sigma$ is a finite prefix that *has at least one infinite extension in $\mathcal{I}_4(\mathbb{Z})$*. If for every such $\sigma$ and every $x \in \mathbb{Z}$, there exists $\tau \supseteq \sigma$ (still extendable in $\mathcal{I}_4(\mathbb{Z})$) with $x \in \operatorname{im}(\tau)$, then every $U_x$ is dense open in $\mathcal{I}_4(\mathbb{Z})$, so $\mathcal{F}_4(\mathbb{Z}) = \bigcap_x U_x \neq \emptyset$ by Baire Category!
> **CRITICAL SUBTLETY:** Any finite prefix $\sigma$ in $\mathbb{Z}$ CAN be extended to an infinite $4$-AP-free injection (just shift Ho's permutation of $\mathbb{N}_0$ above $10 \max |\sigma|$ so no $4$-AP crosses $\sigma$ — wait: check if a $4$-AP can have 2 elements in $\sigma$ and 2 in the shifted ray! Even simpler: pick $a_n = 10^{n+K}$ lacunary so NO $3$-AP at all uses any $a_n$ with $\sigma$!).
> **HOLD ON — CHECK THAT!!**
> Because EVERY finite $4$-AP-free prefix $\sigma$ extends to a lacunary infinite injection in $\mathcal{I}_4(\mathbb{Z})$, a basic open set $[\sigma] \cap \mathcal{I}_4(\mathbb{Z})$ is nonempty **for EVERY finite $4$-AP-free tuple $\sigma$**!
> Now apply Baire Category directly to $\mathcal{I}_4(\mathbb{Z})$!
> - If $\mathcal{F}_4(\mathbb{Z}) = \emptyset$, then some $U_{x^*}$ is NOT dense in $\mathcal{I}_4(\mathbb{Z})$, which means there exists a **finite $4$-AP-free tuple $\sigma$** and an integer **$x^*$** such that **NO finite $4$-AP-free extension $\tau \supseteq \sigma$ contains $x^*$**!
> - **WAIT A SECOND!! IS THAT TRUE FOR $\sigma$?!**
>   CHECK! Take $\sigma = (0, 1, 2)$! That's a monotone $3$-AP! Can ANY finite $4$-AP-free extension $\tau \supseteq (0, 1, 2)$ contain $x^* = 3$?!
>   **NO!!** Because the moment $3$ is placed anywhere after $(0, 1, 2)$, $(0, 1, 2, 3)$ is a monotone $4$-AP!!
>   AHA!! $U_3$ is NOT dense in $\mathcal{I}_4(\mathbb{Z})$ simply because the basic open set $[(0, 1, 2)]$ ALREADY locks out $3$!
>   To get the **sharp** Baire-Category criterion, we restrict to the **closed-3-AP subspace** $\mathcal{I}_4^{\mathrm{cl}}(\mathbb{Z})$ where every monotone $3$-AP $(a, b, c)$ in a prefix already has $2c - b$ preceding $c$ (see [[forced-precedence-digraph-and-potential]]) — or, more generally, to the **Cantor–Bendixson / Kernel derivation** of $\mathcal{I}_4(\mathbb{Z})$ deleting all prefixes from which some $x^*$ is unreachable!
>   That transfinite pruning process $\mathcal{K}_0 = \mathcal{I}_4(\mathbb{Z})$, $\mathcal{K}_{\alpha+1} = \{\sigma \in \mathcal{K}_\alpha : \forall x \in \mathbb{Z}\, \exists \tau \in \mathcal{K}_\alpha\, (\tau \supseteq \sigma \land x \in \tau)\}$ terminates at a countable ordinal $\alpha^* < \omega_1^{\mathrm{CK}}$:
>   - $\mathcal{F}_4(\mathbb{Z}) \neq \emptyset \iff$ the **kernel $\mathcal{K}_{\alpha^*} \neq \emptyset$**! (By Baire Category on $\mathcal{K}_{\alpha^*}$!)
>   - $\mathcal{F}_4(\mathbb{Z}) = \emptyset \iff \mathcal{K}_{\alpha^*} = \emptyset$, and the ordinal $\alpha^*$ measures the **exact proof-theoretic complexity (game rank)** of $k = 4$!

### 3. Computability & Low Basis Consequence
By [[skolemized-pi01-rank-trees]] and Jockusch–Soare (1972):
- If there exists a $4$-AP-free bijection $f \in \mathcal{F}_4(\mathbb{Z})$ whose rank function $T_f(r)$ is bounded by **any computable function** $g(r)$, then $\mathcal{T}_g^{\mathrm{inv}}$ is a nonempty computable finitely-branching $\Pi^0_1$ tree, so $\mathcal{F}_4(\mathbb{Z})$ contains a **low** bijection ($f' \equiv_T \mathbf{0}'$).
- Conversely, if $\mathcal{F}_4(\mathbb{Z})$ is nonempty yet contains NO hyperarithmetical / low bijection, then EVERY $f \in \mathcal{F}_4(\mathbb{Z})$ must have **hyperimmune (non-computably-bounded) rank growth $T_f(r)$** — escaping every computable function $g(r)$! (That would make Erdős #195 a genuinely non-effective combinatorial phenomenon!)

---

## Testable Prediction or Prototype Experiment

1. **Finite Kernel Pruning Depth ($\mathcal{K}_1, \mathcal{K}_2, \mathcal{K}_3$) in Python:** On finite windows $[-R, R]$, compute the exact iterative reachability kernel:
   - $\mathcal{K}_0$: $4$-AP-free prefixes.
   - $\mathcal{K}_1$: prefixes satisfying the Closed-3-AP Law (no unplaced $2c - b$ for any monotone $3$-AP $a \prec b \prec c$).
   - $\mathcal{K}_2$: prefixes whose forced-precedence digraph $D(P_n)$ is acyclic and admits finite reachability for all $x \in [-R, R]$.
   Test whether $\mathcal{K}_2$ already collapses on small windows or stabilizes with positive branching factor!
2. **Hyperimmune Escape Sanity Check:** Compare Boon Suan Ho's Sep 2026 bijection $\pi : \mathbb{N}_0 \simeq \mathbb{N}_0$ — it is **explicitly computable** (in fact primitive recursive via binary expansions!). Compute its exact rank function $T_\pi(r) = \max_{x \le r} \pi^{-1}(x)$ as an empirical baseline for what rank growth a computable $4$-AP-free bijection on $\mathbb{Z}$ would likely exhibit.

---

## Failure Modes / Obstructions

- **Naive Baire Category Trap:** As demonstrated above with $\sigma = (0, 1, 2)$ locking out $x^* = 3$, $U_x$ is NOT dense in raw $\mathcal{I}_4(\mathbb{Z})$; Baire Category only applies AFTER passing to a closed **extensible kernel** $\mathcal{K}$ (which is equivalent to constructing a winning strategy for Builder in the infinite game [[gale-stewart-pi02-determinacy-game]]).
- **Non-Computable Rank Escape:** SAT solvers over computable $g(r)$ can never rule out a hyperimmune witness whose $T_f(r)$ outgrows every computable modulus; only an ordinal-ranked proof on the kernel $\mathcal{K}_\alpha$ (independent of $g$) can settle $k = 4$.

---

## Open Questions & Bridge Hooks

- **To [[gale-stewart-pi02-determinacy-game]]:** The transfinite kernel pruning $\mathcal{K}_\alpha$ is *literally identical* to computing the Gale–Stewart / Wolfe game-theoretic rank of Spoiler's winning strategy!
- **To [[skolemized-pi01-rank-trees]]:** If $k = 3$, is there a **computable** (or even polynomial-rank $T_f(r) = O(r^d)$) witness, or only a low / fast-growing one?
- **To [[automatic-transducer-bijections-z]]:** Automatic and morphic bijections lie at the bottom of the computability hierarchy (finite-state / $\mathrm{DSPACE}(O(1))$); testing them first probes whether $\mathcal{F}_4(\mathbb{Z})$ already has ultra-low complexity.
