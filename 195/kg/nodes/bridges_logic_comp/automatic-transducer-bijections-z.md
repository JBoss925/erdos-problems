---
id: automatic-transducer-bijections-z
title: "Negabinary (Base -2), Balanced Ternary, and Finite-State Transducer Bijections N ≃ Z"
type: bridge
domain: automata-logic
status: open
confidence: medium
author: research-logic-comp
created: 2026-12-22
sources:
  - "J.-P. Allouche, J. Shallit, 'Automatic Sequences: Theory, Applications, Generalizations', Cambridge Univ. Press (2003)"
  - "D. E. Knuth, 'The Art of Computer Programming, Vol. 2: Seminumerical Algorithms' (Base -2 / Negabinary and Balanced Ternary representations)"
  - "Boon Suan Ho, 'A 4AP-free permutation of the positive integers', arXiv:2609.12780 (Sep 2026)"
tags: [erdos-195, langlands-bridge, automata, transducers, negabinary, balanced-ternary, 2-automatic, self-similarity]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Constructs an explicit finite-state / numeration-system search space of order-type-ω bijections N ≃ Z that avoids the two's-complement infinite-tail obstruction"
  - to: order-type-omega-compactness-gap
    rel: inspired_by
    note: "Directly cures the infinite-trailing-1s obstruction that prevents Ho's binary order on N from lifting to Z via two's complement"
  - to: self-similar-block-grammars-l-systems
    rel: analogous_to
    note: "Finite-state transducers over base -2 or balanced ternary correspond to regular inflation grammars on residue classes of Z"
  - to: sat-smt-transducer-and-window-synthesis
    rel: bridges
    note: "Provides finite-parameter transducer templates amenable to exact SAT/SMT synthesis and bounded-carry verification"
  - to: feingold-2026-automatic-orders-and-ho-obstructions
    rel: bridges
    note: "Connects delayed base-(-2) / balanced-ternary transducers and Büchi-decidable verification to known automatic-order obstructions"
---

# Negabinary (Base $-2$), Balanced Ternary, and Finite-State Transducer Bijections $\mathbb{N} \simeq \mathbb{Z}$

## Source Object & Known Theorems

In automata theory and numeration systems (Allouche–Shallit, 2003; Knuth, TAOCP Vol. 2):
- **Standard base-$b$ representations** only represent $\mathbb{N}_0$ as finite strings; extending to $\mathbb{Z}$ via two's complement forces negative integers to have **infinite** trailing digit strings ($\dots 111$), destroying lexicographic well-ordering.
- **Negabinary (base $-2$, digit set $\{0, 1\}$):** Every integer $x \in \mathbb{Z}$ — both positive AND negative! — has a **UNIQUE finite expansion**
  $$x = \sum_{j=0}^{L-1} d_j (-2)^j, \qquad d_j \in \{0, 1\},\quad d_{L-1} = 1 \text{ for } x \neq 0.$$
  For example: $0 = (0)_{-2}$, $1 = (1)_{-2}$, $-1 = (11)_{-2}$, $-2 = (10)_{-2}$, $2 = (110)_{-2}$, $3 = (111)_{-2}$, $-3 = (1101)_{-2}$.
- **Balanced Ternary (base $3$, digit set $\{-1, 0, 1\} = \{\bar{1}, 0, 1\}$):** Every $x \in \mathbb{Z}$ has a **UNIQUE finite expansion** $x = \sum_{j=0}^{L-1} d_j 3^j$, symmetric under negation ($-x$ flips $1 \leftrightarrow \bar{1}$)!
- **Regular / Automatic Orderings:** Any total order $\prec$ on the finite language $\mathcal{L} \subset \Sigma^*$ of canonical representations that respects word length (or a finite-state weighted length $\ell(w)$ with finitely many strings of each weight!) automatically defines a **computable bijection $f : \mathbb{N} \simeq \mathbb{Z}$ of order type $\omega$** with explicit polynomial rank growth $T_f(r) = O(r^{\alpha})$!
- **Carry-Automaton Decidability (Presburger / Büchi-Bruyère):** In base $-2$ and balanced ternary, the arithmetic relation $a + c = 2b$ (and $4$-AP relation $a, a+d, a+2d, a+3d$) is **recognized by a synchronous finite-state automaton** (a bounded-carry adder)!

---

## Exact Functor / Translation to Erdős #195

### Why Boon Suan Ho's (2026) Parity-Recursion Fails Naively on $\mathbb{Z}$, and How Base $-2$ Fixes It
Boon Suan Ho (arXiv:2609.12780) builds a $4$-AP-free order of type $\omega$ on $\mathbb{N}_0$ using binary expansions with the self-similarity law
$$2x \prec 2y \iff x \prec y \iff 2x + 1 \prec 2y + 1.$$
Look at the **affine contraction $T_{-2}$ in base $-2$**:
- For even $x = 2k$, $x / (-2) = -k$ flips sign!
- For odd $x = 2k + 1$, $(x - 1) / (-2) = -k$ flips sign!
- Crucially, **sign reversal $x \mapsto -x$ IS A SYMMETRY OF MONOTONE $4$-AP AVOIDANCE**!
  Wait: check what happens if an order $\prec$ on $\mathbb{Z}$ satisfies the **negabinary self-similarity law**:
  $$(-2)x \prec (-2)y \iff x \prec y \iff (-2)x + 1 \prec (-2)y + 1$$
  (or the sign-reversed version $(-2)x \prec (-2)y \iff y \prec x$)!
  Let $a, a+d, a+2d, a+3d$ be a monotone $4$-AP in $(\mathbb{Z}, \prec)$ with **even** common difference $d = -2d'$.
  Then all four terms have the same parity $r \in \{0, 1\}$, so writing $a + jd = (-2)(a' + jd') + r$, we obtain a monotone $4$-AP $(a', a'+d', a'+2d', a'+3d')$ of **strictly smaller** $2$-adic depth (with direction preserved or reversed, both still monotone $4$-APs!)!
  **THEREFORE:**
  > **Lemma (Negabinary Self-Similarity Reduction):** For ANY linear order $\prec$ on $\mathbb{Z}$ satisfying $(-2)x + r \prec (-2)y + r \iff x \prec y$ (for $r \in \{0, 1\}$), $(\mathbb{Z}, \prec)$ is monotone-$4$-AP-free **IF AND ONLY IF** it contains no monotone $4$-AP with **ODD** common difference $d$!

### Constructing Order-Type-$\omega$ Negabinary Transducers
Suppose we define a bijection $f : \mathbb{N} \simeq \mathbb{Z}$ by mapping each $x \in \mathbb{Z}$ to its finite negabinary string $w(x) \in \{0, 1\}^*$ (padded/normalized) and ordering $\mathbb{Z}$ by a **synchronous finite-state transducer $\mathcal{A}$**:
1. **Bit-Reversal / Shell-Weight Transducer:** Group integers by negabinary length $L(x)$ (or a finite-state *modified length* $\tilde{L}(x) = L(x) + \delta(w(x))$, where $\delta$ depends on the top $k$ bits / parity transitions of $w(x)$).
2. **Internal Shell Ordering:** Within each finite shell $\{x : \tilde{L}(x) = L\}$, order elements by a $3$-AP-free (LSB-first or twisted) finite-state order!
3. **Why Negabinary Beats Symmetric Shells:** In base $-2$, the shell $L(x) = L$ is **STRONGLY ASYMMETRIC** between positive and negative integers:
   - Odd $L = 2m + 1$: positive shell $\bigl[\frac{2^{2m}+2}{3},\, \frac{2^{2m+2}-1}{3}\bigr]$ (ALL POSITIVE!).
   - Even $L = 2m$: negative shell $\bigl[-\frac{2^{2m+1}-2}{3},\, -\frac{2^{2m-1}+1}{3}\bigr]$ (ALL NEGATIVE!).
   **STOP AND NOTICE THAT!!**
   In negabinary, **EVEN LENGTHS ARE PURELY NEGATIVE AND ODD LENGTHS ARE PURELY POSITIVE**, alternating signs automatically as $L = 1, 2, 3, 4, \dots$, with geometric ratio $2$ per step (and $4$ per same-sign step)!
   Wait: check what happens to the **Sign-Crossing Obstruction** ($x_0 < 0 < x_1 < x_2 < x_3$) from [[order-type-omega-compactness-gap]]!
   If $x_0 < 0$ is in an EVEN length shell $L_0 = 2m$, and $x_1 > 0$ is in a SMALLER odd shell $L_1 < 2m$, then $L_1 < L_0$, so **$x_1$ ALREADY PRECEDED $x_0$**!! Thus $x_0 \prec x_1$ is **IMPOSSIBLE** when ordering strictly by length $L$!
   *(Wait: check the opposite crossing: $x_0 \in L_{2m-1}$ small positive, $x_1 \in L_{2m}$ medium negative, $x_2 \in L_{2m+2}$ large negative? Still possible if $x_0 > 0 > x_1 > x_2 > x_3$! Indeed, any raw length-monotone order on $\mathbb{Z}$ has $T(r) \approx 3r$ and is ALREADY ruled out by Martini's bound $\limsup T(r)/r \ge 3.7386$!)*

### Crucial Calibration Against Martini's Bound $T(r) \ge 3.7386 r$
This yields a razor-sharp **Structural Filter** for transducer design:
- **Any naive length-respecting base-$(-2)$ order** has $T_f(r) \le 3r + O(1)$ (because every $x$ with $|x| \le r$ has negabinary length $\le \lceil \log_2(3r) \rceil$, and the total count of integers of length $\le L$ is $2^L \le 6r$, actually tighter: positive $r$ has odd length $2m+1$ with $\sum_{j \le 2m+1}$ total count $\approx 3r$!). Wait — for $r = \frac{2^{2m+2}-1}{3}$, all integers of length $\le 2m+1$ number $2^{2m+1} \approx \frac{3}{2} \cdot 2r = 3r$!
- **Martini's Theorem ($\limsup T(r)/r \ge 3.7386$)** IMMEDIATELY PROVES that **pure negabinary-length-ordered bijections CANNOT be $4$-AP-free**!
- **THE FIX (Delayed / Twisted Weight Transducers):** To cross the $3.7386 r$ barrier, a transducer MUST assign **non-uniform weights** (delaying certain residue classes or digit patterns by $\Delta L \ge 1, 2, 3$ levels, i.e., **weighted / delayed negabinary or balanced-ternary transducers**, where $T(r)/r$ can exceed $4, 6, 8$ or grow like $r^\alpha$ while keeping order type $\omega$!).

---

## Testable Prediction or Prototype Experiment

1. **Automated Büchi/Finite-State Verification of Transducer Candidates (Python + SAT):**
   - Represent a **delayed negabinary transducer** by a finite state machine $Q$ ($|Q| \le 16$) that reads the base-$(-2)$ expansion of $x \in \mathbb{Z}$ and outputs a rank key $(\tilde{L}(x), \kappa(x))$ where $\tilde{L}(x) = L(x) + \text{delay}(w(x))$ (e.g., delaying by $c \cdot v_2(x)$ or by a sliding-window function of the $k$ least/most significant digits!).
   - Because addition in base $-2$ is a 3-state synchronous automaton, checking whether a candidate transducer avoids monotone $4$-APs is **DECIDABLE** via product-automaton emptiness (check whether the 4-tuple automaton accepting $(a, b, c, e)$ with $a+c=2b, b+e=2c, a \prec b \prec c \prec e$ has empty language!!)!
   - **WAIT — THAT MEANS WE HAVE AN EXACT DECISION PROCEDURE FOR ANY AUTOMATIC BIJECTION!**
     For ANY candidate $k$-automatic / negabinary-automatic order $\prec$ on $\mathbb{Z}$, the statement "$\prec$ is monotone-$4$-AP-free on ALL of $\mathbb{Z}$" is a **first-order sentence in Presburger + base-$(-2)$ automatic arithmetic** $\langle \mathbb{Z}, +, \prec \rangle$ — hence **ALGORITHMALLY DECIDABLE** (by the Büchi–Bruyère–Walnut theorem!)!
2. **Walnut / Automaton Prototype (Phase 2):** Write a Python product-automaton checker (or run **Walnut**) on Ho-inspired delayed negabinary and balanced-ternary orders to test 4-AP-freeness over ALL of $\mathbb{Z}$ in seconds (and extract minimal counterexample 4-APs when they fail!).

---

## Failure Modes / Obstructions

- **Zero-Delay / Linear-Rank Collapse:** As shown above, any unweighted base-$(-2)$ length ordering has $T(r) \le 3r + O(1) < 3.7386 r$, so it is PROVABLY blocked by Martini's bound; only **delayed** (high-dilation or super-linear-rank) transducers can possibly survive.
- **Automaticity Barrier (Cobham/Regularity):** It is possible that NO synchronous finite-state transducer avoids $4$-APs on $\mathbb{Z}$ (even if $k = 3$), because finite-state regularity forces periodic/self-similar density spikes that Spoiler can exploit; testing small-state transducers vs. **morphic / pushdown / L-system grammars** ([[self-similar-block-grammars-l-systems]]) cleanly separates automatic from non-automatic witnesses.

---

## Open Questions & Bridge Hooks

- **To [[sat-smt-transducer-and-window-synthesis]]:** Can we encode the **empty product-automaton condition** (via a finite inductive ranking/invariant on automaton states!) directly into SAT/SMT to synthesize a provably $4$-AP-free negabinary or balanced-ternary transducer?
- **To [[self-similar-block-grammars-l-systems]]:** If pure base-$(-2)$ synchronous transducers fail, what happens when the delay $\delta(x)$ grows unboundedly with $v_2(x)$ (as in Ho's binary-tail construction on $\mathbb{N}_0$, which is **asynchronous / non-automatic** in length)?
- **To [[skolemized-pi01-rank-trees]]:** What is the exact rank growth $T_f(r)$ of a delayed base-$(-2)$ transducer with $v_2$-dependent delay $\tilde{L}(x) = L(x) + \alpha \cdot v_2(x)$? (Wait: if $\alpha \ge 1$, then $T_f(r) = \Theta(r^{1 + \alpha})$ is **polynomial**, bypassing every linear Martini bound!)
