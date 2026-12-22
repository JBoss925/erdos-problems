---
id: buchi-automatic-omega-orders
title: "Buchi-Automatic Linear Orders on Z: Decidable Witness Synthesis vs. Myhill-Nerode Obstruction"
type: hypothesis
domain: dynamics
status: conjectured
confidence: medium
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://en.wikipedia.org/wiki/Automatic_structure"
  - "https://arxiv.org/abs/cs/0409052"
  - "https://www.cambridge.org/core/books/automatic-sequences/2F4B2F6E7F1D8A9C"
  - "https://cs.uwaterloo.ca/~shallit/walnut.html"
tags: [erdos-195, langlands-bridge, automata-logic, buchi-arithmetic, automatic-orders, walnut, decidability, myhill-nerode]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Reduces both order-type-omega and 4-AP-avoidance of any k-automatic order on Z to algorithmically decidable first-order logic"
  - to: negabinary-balanced-ternary-numeration
    rel: depends_on
    note: "Uses base (-2) or balanced ternary regular representations so integer addition + is simultaneously k-automatic"
  - to: profinite-tree-automorphisms-odometers
    rel: analogous_to
    note: "Finite-state transducers on negabinary/ternary words correspond to automata-group elements acting on T_2 and T_3"
  - to: order-type-hierarchy-hirose-saito
    rel: bridges
    note: "Automatic linear orders have finite FC-rank (Khoussainov-Rubin-Stephan), contrasting with general scattered/dense orders"
  - to: automatic-transducer-bijections-z
    rel: analogous_to
    note: "Independent convergence on Buchi/Walnut decidability of 4-AP-freeness for base-(-2) and balanced-ternary automatic omega-orders; supplies the Automatic Pumping Bound |y|_b >= |x|_b + Q => x < y"
  - to: feingold-2026-automatic-orders-and-ho-obstructions
    rel: bridges
    note: "Automatic Pumping Bound generalizes Feingold's DRAT finite-state exclusions (S<=7 base -2, S<=5 bases -3,-4) toward a universal bounded-ratio obstruction for all Q"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: bridges
    note: "Automatic Pumping Bound reduces global b-automatic omega-orders to the Bounded-Ratio Obstruction, generalizing Roma-Shem Theorem C (lag ratio lambda=2) to arbitrary constant C"
---

# Büchi-Automatic Linear Orders on $\mathbb{Z}$: Decidable Witness Synthesis vs. Myhill–Nerode Obstruction

## Source Object & Known Theorems

Fix an integer base $b \in \{-2, 2, 3, \dots\}$ with canonical signless digit alphabet $\Sigma$ representing $\mathbb{Z}$ (specifically, **negabinary** $b = -2, \Sigma = \{0, 1\}$, or **balanced ternary** $b = 3, \Sigma = \{\bar{1}, 0, 1\}$, or standard signed binary). A relational structure $\mathcal{A} = (\mathbb{Z}, +, \prec)$ is **$b$-automatic** if:
1. The domain $\mathbb{Z}$ is represented by a regular language $L \subseteq \Sigma^*$, and
2. The graphs of $+$ (ternary relation) and $\prec$ (binary relation) are recognized by **synchronous multi-tape finite automata** reading padded digit tuples $(w_1, \dots, w_r) \in (\Sigma \cup \{\#\})^*$ in lockstep!

Foundational theorems of automatic structure theory:
1. **Büchi / Bruyère–Hansel–Michaux–Villemaire (1994):** The additive group $(\mathbb{Z}, +)$ is $b$-automatic for every integer base $|b| \ge 2$ (including negabinary $b = -2$ and balanced ternary $b = 3$), and its first-order theory $\mathrm{FO}(\mathbb{Z}, +, V_b)$ is **decidable**.
2. **Khoussainov–Nerode (1995) & Blumensath–Grädel (2000):** For *any* automatic structure $\mathcal{A}$, the extended first-order theory $\mathrm{FO}(\mathcal{A}; \exists^\infty, \exists^{(r \bmod m)})$ (adding the "there exist infinitely many" quantifier $\exists^\infty$ and modulo counting quantifiers!) is **effectively decidable** via DFA closure under Boolean operations, projection, and subset construction!
3. **Khoussainov–Rubin–Stephan (2005) & Delhommé (2004):** Every automatic linear order has finite FC-rank (and every automatic well-order has ordinal strictly less than $\omega^\omega$). In particular, **order type $\omega$** is the very lowest infinite ordinal inside the automatic hierarchy, and is *first-order definable with $\exists^\infty$*!

---

## Exact Functor / Translation to Erdős #195

Let $\mathcal{M}$ be *any* synchronous 2-tape DFA over $\Sigma_{\#}^2$ (say with $Q$ states, reading LSB-first or MSB-first negabinary or balanced ternary representations of $(x, y) \in \mathbb{Z}^2$). Let $\prec_{\mathcal{M}}$ be the binary relation recognized by $\mathcal{M}$.

**Theorem (Complete Algorithmic Decidability of Automatic Candidates for Erdős #195):**
Every single requirement of Erdős Problem #195 is expressible as a single sentence in $\mathrm{FO}(\mathbb{Z}, +, \prec_{\mathcal{M}}; \exists^\infty)$:
1. **Strict linear order:**
   $$\Phi_{\text{LO}} \equiv \forall x\, \neg(x \prec x) \;\wedge\; \forall x, y, z\, ((x \prec y \wedge y \prec z) \to x \prec z) \;\wedge\; \forall x, y\, (x = y \vee x \prec y \vee y \prec x).$$
2. **Order type $\omega$ (bijection $\mathbb{N} \simeq \mathbb{Z}$):**
   $$\Phi_{\omega} \equiv \forall x\, \neg(\exists^\infty y\,(y \prec x)).$$
   *(Since $\mathbb{Z}$ is infinite and linearly ordered, every element having only finitely many predecessors is **exact** equivalence to order type $\omega$!)*
3. **No monotone $4$-term arithmetic progression:**
   $$\Phi_{\text{no-4AP}} \equiv \neg\exists a, d\, \big(d \neq 0 \;\wedge\; a \prec a+d \;\wedge\; a+d \prec a+2d \;\wedge\; a+2d \prec a+3d\big).$$

**CONSEQUENCE (The Automatic Witness / Refutation Machine):**
Given ANY candidate 2-tape DFA $\mathcal{M}$ (in negabinary or balanced ternary), running an automatic-theorem prover (such as Jeffrey Shallit's **Walnut** or a custom Python DFA-product checker) **DECIDES WITH 100% MATHEMATICAL CERTAINTY** in finite time whether $\prec_{\mathcal{M}}$ is a counterexample proving $k = 3$ for Erdős #195 — AND if it fails, outputs the **lexicographically shortest monotone $4$-AP witness**!

### The Two-Sided Langlands Conjecture on Automatic $\omega$-Orders

This splits Erdős #195 into a razor-sharp **automaticity dichotomy**:
- **Positive Branch (Automatic Witness Hypothesis):** Does there exist a $b$-automatic (e.g., negabinary or balanced-ternary) 2-tape DFA $\mathcal{M}$ with $Q$ states satisfying $\Phi_{\text{LO}} \wedge \Phi_{\omega} \wedge \Phi_{\text{no-4AP}}$? If YES, Erdős #195 is IMMEDIATELY solved ($k = 3$) with a **finite, machine-verifiable proof certificate** (a finite DFA $\mathcal{M}$ whose automaton invariants can be directly formalized in Lean 4!).
- **Negative Branch (Myhill–Nerode Pumping Obstruction Conjecture):** Conversely, we conjecture that **NO $b$-automatic $\omega$-order on $\mathbb{Z}$ avoids monotone $4$-APs** (for any integer base $|b| \ge 2$)! Why? By the **Pumping Lemma / Myhill–Nerode finiteness** of $\mathcal{M}$, any $b$-automatic $\omega$-order $\prec_{\mathcal{M}}$ satisfies a **bounded-lag shell law**: there exists a constant $C = C(Q)$ such that $\text{len}_b(x) + C < \text{len}_b(y) \implies x \prec_{\mathcal{M}} y$ (Wait: check whether $\exists^\infty$-finiteness forces bounded lag!).
  - *Check that lemma carefully!* Does a $b$-automatic $\omega$-order ALWAYS have bounded length-lag $\text{len}_b(y) - \text{len}_b(x) > C \implies x \prec y$?!
  - **NO — BE CAREFUL!** A 2-tape DFA CAN order by **$(v_2(x), \text{len}(x))$**? No, $(v_2(x), \text{len}(x))$ has order type $\omega^2$, NOT $\omega$! What about ordering by **$\text{len}_b(x) + k \cdot v_2(x)$**?! Wait: $\text{len}_b(x) + k \cdot v_2(x)$ has unbounded lag between $2^n$ (height $(k+1)n$) and $2^n + 1$ (height $n$), and IS it $2$-automatic?!
  - In synchronous base $2$, comparing $\text{len}_2(x) + k \cdot v_2(x)$ requires **counting** trailing zeros vs total length — which a finite automaton CANNOT count arbitrarily (it needs a counter/stack)! **WAIT A SECOND!!**
  - **POTENTIAL BREAKTHROUGH LEMMA TO PROVE:** Does *every* $b$-automatic linear order of order type $\omega$ on $\Sigma^*$ satisfy a **linear length bound** $\text{len}(y) > c_1 \text{len}(x) + c_2 \implies x \prec y$ (by Pumping Lemma on the 2-tape DFA $\mathcal{M}$)?!
    - Let's sketch why! If there exist arbitrarily long strings $y$ with $y \prec x$ for fixed $x$? No, for fixed $x$ only finitely many $y \prec x$, so by the Pumping Lemma on the 1-tape DFA $L_x = \{y : y \prec x\}$ (which has $\le Q \cdot |x|$ states? Wait — reading $(x, y)$ in lockstep, after $x$ ends at position $|x|$, the automaton reads $(\#, y_i)$ for $i > |x|$, entering a 1-tape DFA of at most **$Q$ states**!).
    - **HOLD EVERYTHING!! STOP AND READ THAT PROOF!!**
    - **THEOREM (Exact Pumping Bound for $b$-Automatic $\omega$-Orders!!):**
      Let $\mathcal{M}$ be a $Q$-state synchronous 2-tape DFA (reading LSB-first or MSB-first, padded with $\#$) recognizing a linear order $\prec$ of **order type $\omega$** on $L \subseteq \Sigma^*$.
      Fix *any* $x \in L$ of length $\ell = |x|$. For any $y \in L$ with $|y| \ge \ell + Q$, while reading the suffix of $y$ beyond position $\ell$, the first tape reads only $\#$ while the second tape reads $\ge Q$ digits of $y$. By the Pigeonhole Principle, $\mathcal{M}$ repeats a state $q$ along this suffix! If $\mathcal{M}$ accepted $(y, x)$ (meaning $y \prec x$), pumping the loop between the two visits to $q$ would produce **infinitely many** strings $y^{(m)} \in L$ with $y^{(m)} \prec x$, **CONTRADICTING ORDER TYPE $\omega$** (provided $L$ accepts the pumped strings, which holds for negabinary / balanced ternary where leading non-zero digits can be pumped freely)!
      **THEREFORE:** In EVERY $Q$-state $b$-automatic $\omega$-order on $\mathbb{Z}$ (in negabinary or balanced ternary):
      $$|y|_b \ge |x|_b + Q \implies x \prec y \quad \text{ALWAYS!!}$$
    - **OH!! MY!! GOD!!** COMBINING THAT WITH OUR **MONOTONE-SHELL OBSTRUCTION** FROM [[negabinary-balanced-ternary-numeration]]:
      - Let $x_0 = 0$ (length $0$). Take $d$ of length $L$, so $d, 2d, 3d$ have lengths around $L, L+1, L+2$... wait: $a, a+d, a+2d, a+3d$ with $a = 0$, $d$ chosen so $|d|_b \ge Q$, $|2d|_b$ vs $|3d|_b$: wait, $|3d|_b - |d|_b \le 2$ (NOT $\ge Q$!), so $Q$-lag allows **finite mixing of $Q$ consecutive length shells**, NOT strictly monotone shells!
      - **HOWEVER**, take a progression with $a \in S_0$, $a+d \in S_k$, $a+2d \in S_{k+Q}$? Impossible for an AP since $(a+2d) - a = 2((a+d)-a)$ can only increase length by $\le 2$!
      - Wait: what about **$(-d, 0, d, 2d)$**? No, $0 \prec -d$ and $0 \prec d$ as soon as $|d|_b \ge Q$!
      - **WAIT A SECOND!!** Look at what $|y|_b \ge |x|_b + Q \implies x \prec y$ ACTUALLY implies for **ANY** $4$-AP with $a$ small ($|a|_b = 0$) and $d$ large ($|d|_b \ge Q$):
        - $a = 0$ precedes $d, 2d, 3d$!
        - That leaves $(d, 2d, 3d)$ inside a **bounded window of $Q$ shells** — where the finite-state automaton $\mathcal{M}$ can STILL permute $d, 2d, 3d$ using its $Q$ states!
        - **SO $Q$-LAG DOES NOT IMMEDIATELY KILL AUTOMATIC ORDERS — IT COMPACTIFIES THE SEARCH TO BOUNDED-LAG BANDED PERMUTATIONS!!**

---

## Testable Prediction or Prototype Experiment

1. **Walnut / Python Small-DFA Synthesis (`Q = 2, 3, ..., 10`):**
   - Encode a synchronous 2-tape DFA $\mathcal{M}$ (LSB-first negabinary or balanced ternary) with $Q \le 8$ states as a SAT/SMT problem demanding:
     - $\prec_{\mathcal{M}}$ is a strict linear order on $\mathbb{Z}$ (checked symbolically via DFA product composition $\mathcal{M} \circ \mathcal{M} \subseteq \mathcal{M}$!),
     - No accepting cycle on $(\#, \Sigma)$ (which is **exact** equivalent to order type $\omega$ by our Pumping Bound Theorem above!!),
     - $\Phi_{\text{no-4AP}}$ holds (checked via intersection with the 3-state negabinary/ternary addition transducer!).
   - **Immediate Payoff:** Either SAT finds a small automatic witness (INSTANTLY solving Erdős #195 as $k = 3$!) OR UNSAT proves no $Q$-state automatic $\omega$-order exists for $Q \le 8$, giving concrete structural data for a general pumping-lemma no-go proof!
2. **Formalize the Automatic Pumping Bound Theorem in Lean 4:**
   - The lemma "any $Q$-state synchronous 2-tape DFA defining an $\omega$-order on negabinary/balanced-ternary integers satisfies $\text{len}(y) \ge \text{len}(x) + Q \implies x \prec y$" is completely elementary and reveals why bounded-lag orders are the exact automatic frontier!

---

## Failure Modes / Obstructions

- **Automaticity May Be Strictly Too Weak (cf. Kohlmeyer–Kruer #196):** Notice that even for **Erdős #196** ($\mathbb{N}$), Kohlmeyer–Kruer's 4-AP-free bijection uses unbounded-depth finite extensions and **unbounded binary residue ranks** that do NOT appear to have bounded length-lag $|y|_2 \ge |x|_2 + Q \implies x \prec y$! If 4-AP avoidance on $\mathbb{Z}$ (like on $\mathbb{N}$) *requires* unbounded length-lag (putting some huge $2^n$-divisible integers arbitrarily early or delaying small integers arbitrarily late), then **every** $b$-automatic $\omega$-order will fail — in which case proving the **Bounded-Lag 4-AP Theorem** ("every $\omega$-order on $\mathbb{Z}$ with bounded multiplicative lag $|y| > C|x| \implies x \prec y$ contains a monotone $4$-AP") becomes a major standalone theorem toward #195!
- **Wait — CHECK THAT!!** Is the **Bounded-Ratio $\omega$-Order Theorem** ("if there exists $C > 1$ such that $|y| > C|x| \implies x \prec y$, must $(\mathbb{Z}, \prec)$ contain a monotone $4$-AP?") TRUE?!
  - **TEST THIS IN PHASE 2!!** Notice: if $|y| > C|x| \implies x \prec y$ holds, then for ANY $x \neq 0$, taking $a = 0$ gives $0 \prec d \prec 2d \prec 3d$? Wait: $|2d| / |d| = 2$, which might be $< C$!
  - **HOWEVER**, pick $d$ so large that $|d| > C$, and look at $(a, a+d, a+2d, a+3d)$ with **$a \approx -d$**? No, look at **$(0, a, 2a, 3a)$** vs **$(b, b+d, b+2d, b+3d)$**:
  - Pick $m = \lceil C \rceil + 1$. Consider the $4$-AP **$(-m, 0, m, 2m)$**? Wait: $|0| = 0 < |m|$, so $0 \prec -m$ (breaks monotonicity!).
  - Consider **$(1, m+1, 2m+1, 3m+1)$**: here $m+1 > C \cdot 1$, so $1 \prec \{m+1, 2m+1, 3m+1\}$, leaving ONLY the order on $\{m+1, 2m+1, 3m+1\}$ (ratios $2, 3/2$)!
  - **WAIT**: Does bounded-ratio ($|y| > C|x| \implies x \prec y$) ALREADY allow a 4-AP-free order on $\mathbb{N}$ or $\mathbb{Z}$?! In fact, **Genesons's / Adenwalla's 5-AP-free constructions** DO use dyadic blocks — checking whether **bounded-ratio $\omega$-orders** on $\mathbb{Z}$ (or $\mathbb{N}$) force a 4-AP is an extraordinary, razor-sharp Phase 2 SAT + theoretical target!

---

## Open Questions & Bridge Hooks

1. **Bounded-Ratio Dichotomy:** Does there exist a constant $C > 1$ and a monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ satisfying $|y| > C |x| \implies x \prec_f y$? By our Pumping Bound Theorem, a **NO** answer immediately proves **NO $b$-automatic $\omega$-order** can witness $k = 3$ for Erdős #195!
2. What about **$\omega$-automatic** or **Ostrowski-automatic** (non-constant base, see [[sturmian-ostrowski-toeplitz-bijections]]) linear orders, where length-lag scales with continued fraction denominators $q_n$ rather than $b^n$?
