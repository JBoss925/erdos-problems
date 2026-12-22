---
id: order-type-omega-compactness-gap
title: "Compactness vs. Order-Type ω Separation and the Sign-Crossing Obstruction on Z"
type: obstruction
domain: order-theory
status: proven
confidence: high
author: research-logic-comp
created: 2026-12-22
sources:
  - "J. A. Davis, R. C. Entringer, R. L. Graham, G. J. Simmons, 'On permutations containing no long arithmetic progressions', Acta Arithmetica 34 (1977), 81–90"
  - "H. Ardal, T. Brown, V. Jungić, 'Chaotic Orderings of the Rationals and Reals', Amer. Math. Monthly 118 (2011), 921–925"
  - "G. Károlyi, P. Komjáth, 'Well Ordering Groups with no Monotone Arithmetic Progressions', Order 34 (2017), 353–362"
  - "Boon Suan Ho, 'A 4AP-free permutation of the positive integers', arXiv:2609.12780 (Sep 2026)"
tags: [erdos-195, langlands-bridge, order-theory, compactness, order-type-omega, 2-adic-lex, well-ordering, obstruction]
edges:
  - to: erdos-195-problem
    rel: obstructs
    note: "Explains why first-order compactness and König's Lemma fail to produce an order-type-ω bijection f : N ≃ Z, and isolates the sign-crossing obstruction separating Z from N"
  - to: skolemized-pi01-rank-trees
    rel: bridges
    note: "Shows that compactness is restored precisely when the non-first-order ω-condition is Skolemized by an explicit rank modulus g(r)"
  - to: reverse-math-descriptive-complexity-195
    rel: depends_on
    note: "Grounds the failure of compactness in the Π⁰₂ vs Π⁰₁ logical complexity gap"
  - to: chaotic-orders-abj-hirose-saito-karolyi-komjath
    rel: bridges
    note: "Synthesizes the ABJ, Hirose–Saito, and Károlyi–Komjáth order-type landscape into a sharp compactness vs order-type-ω separation table"
  - to: ho-2026-four-ap-free-nat
    rel: obstructs
    note: "Identifies the exact sign-crossing and two's-complement barriers blocking naive lifting of Ho's 4-AP-free N-ordering to Z"
---

# Compactness vs. Order-Type $\omega$ Separation and the Sign-Crossing Obstruction on $\mathbb{Z}$

## Source Object & Known Theorems

In model theory and order theory, **First-Order Compactness** (equivalently **König's Infinity Lemma** for finitely branching trees, or $\mathsf{WKL}_0$ in reverse mathematics) upgrades finite avoidance configurations on every interval $[-N, N]$ to an infinite configuration on $\mathbb{Z}$. For monotone arithmetic progressions in linear orderings $(\mathbb{Z}, \prec)$, this yields a stark **order-type hierarchy** that completely separates arbitrary linear orders, doubly-infinite listings, one-sided listings of $\mathbb{N}$, and order-type-$\omega$ listings of $\mathbb{Z}$:

| Domain & Order Type | Monotone 3-APs | Monotone 4-APs | Monotone 5-APs | Key Reference |
|---|---|---|---|---|
| **Arbitrary linear order on $\mathbb{Z}$** (e.g., $\prec_{2\text{-lex}}$ or dense) | **Avoidable** | **Avoidable** | **Avoidable** | $2$-adic lex; Ardal–Brown–Jungić (2011); Károlyi–Kós |
| **Any well-ordering of $\mathbb{Z}$ (any ordinal $\alpha \ge \omega$)** | **Unavoidable** | Open for $\alpha = \omega$; subtle for $\alpha > \omega$ | **Avoidable** | Elementary ($a \prec b \prec 2b-a$); Adenwalla (2022); Károlyi–Komjáth (2017) |
| **Order type $\omega^* + \omega$ on $\mathbb{N}$** (doubly-infinite) | **Unavoidable** | **Avoidable** | **Avoidable** | Davis–Entringer–Graham–Simmons (1977) |
| **Order type $\omega$ on $\mathbb{N}$** (Erdős #196) | **Unavoidable** | **Avoidable** | **Avoidable** | Boon Suan Ho (Sep 2026, arXiv:2609.12780) |
| **Order type $\omega$ on $\mathbb{Z}$** (Erdős #195) | **Unavoidable** | **OPEN** | **Avoidable** | DEGS (1977), Geneson (2019), Adenwalla (2022) |

### Theorem 1 (Explicit Monotone-3-AP-Free Linear Order on $\mathbb{Z}$)
Define the **$2$-adic lexicographic order** $\prec_{2\text{-lex}}$ on $\mathbb{Z}$ via the two's-complement embedding $\mathbb{Z} \hookrightarrow \mathbb{Z}_2 = \{0,1\}^{\mathbb{N}}$: for $x \neq y$, let $v = v_2(x - y) \ge 0$ be the least bit position where $x$ and $y$ differ, and set $x \prec_{2\text{-lex}} y$ iff bit $v$ of $x$ is $0$ and bit $v$ of $y$ is $1$.
- **Proof of 3-AP-freeness:** Let $a, b, c \in \mathbb{Z}$ satisfy $a + c = 2b$ with $d = b - a \neq 0$, and let $v = v_2(d)$. Then $c - a = 2d$ has $v_2(c - a) = v + 1 > v$. Hence $a$ and $c$ agree on bits $0, \dots, v$, while $b$ agrees with them on bits $0, \dots, v-1$ and disagrees with *both* at bit $v$. If bit $v$ of $a, c$ is $0$ (and of $b$ is $1$), then $a \prec_{2\text{-lex}} b$ and $c \prec_{2\text{-lex}} b$; if bit $v$ of $a, c$ is $1$ (and of $b$ is $0$), then $b \prec_{2\text{-lex}} a$ and $b \prec_{2\text{-lex}} c$. In neither case does $b$ lie strictly between $a$ and $c$.
- **Order type:** $(\mathbb{Z}, \prec_{2\text{-lex}})$ has minimum $0 = 000\dots$, maximum $-1 = 111\dots$, and contains infinite descending chains (e.g., $1 \succ 2 \succ 4 \succ 8 \succ \dots$ and $-2 \succ -4 \succ -8 \succ \dots$); its order type is a Cantor-like countable order with dyadic jumps (isomorphic to $1 + \eta \cdot 2 + 1$), **not** $\omega$ and **not** well-ordered.

### Theorem 2 (Universal 3-AP Unavoidability in ALL Well-Orderings of $\mathbb{Z}$)
Let $(\mathbb{Z}, \prec)$ be **any well-ordering** of $\mathbb{Z}$ (of any ordinal type $\alpha \ge \omega$, not merely $\omega$). Then $(\mathbb{Z}, \prec)$ contains a monotone $3$-AP.
- **Proof:** Let $a$ be the $\prec$-minimum element of $\mathbb{Z}$, and let $b$ be the $\prec$-minimum element of $\mathbb{Z} \setminus \{a\}$. Since $a \neq b$, the integer $c = 2b - a$ is distinct from both $a$ and $b$. Because $a$ and $b$ are the first two elements of the well-ordering, $b \prec c$, so $a \prec b \prec c$ is a monotone $3$-AP. $\square$

*(Remark: Károlyi and Komjáth (2017) proved that every solvable group, including $\mathbb{Q}$, admits a well-ordering avoiding monotone $6$-APs, whereas compactness/Ardal–Brown–Jungić yields non-well-ordered linear orders of $\mathbb{R}$ avoiding monotone $3$-APs.)*

---

## Exact Functor / Translation to Erdős #195

Encode a linear order $\prec$ on $\mathbb{Z}$ as a truth assignment $R \in \{0, 1\}^{\mathbb{Z}^2}$ with $R(x, y) = 1 \iff x \prec y$.
- The axioms of a **strict linear order** (irreflexivity, asymmetry, transitivity, totality) are **universal first-order ($\Pi^0_1$)** sentences.
- **Monotone $k$-AP avoidance** is a **universal first-order ($\Pi^0_1$)** sentence:
  $$\forall a \in \mathbb{Z}\, \forall d \neq 0,\quad \neg\bigl(R(a, a+d) \land R(a+d, a+2d) \land \dots \land R(a+(k-2)d, a+(k-1)d)\bigr).$$
- By compactness, because every finite interval $[-N, N]$ admits a $3$-AP-free (hence $4$-AP-free) ordering, the $\Pi^0_1$ theory $T_{\text{lin}, 4}$ is consistent and has models on $\mathbb{Z}$ (such as $\prec_{2\text{-lex}}$).
- **The Order-Type-$\omega$ Failure:** Requiring $(\mathbb{Z}, \prec)$ to have order type $\omega$ adds the infinitary condition
  $$\forall x \in \mathbb{Z},\quad \{y \in \mathbb{Z} : R(y, x)\} \text{ is finite},$$
  which is **not first-order expressible** (in fact, omitting the non-standard type $\{y_0 \succ y_1 \succ y_2 \succ \dots\}$ is an **omitting-types** / $\Pi^1_1$ well-foundedness condition on arbitrary orders, or a $\Pi^0_2$ surjectivity condition when presented as $f : \mathbb{N} \to \mathbb{Z}$).

### The Sign-Crossing (Scale-Teleportation) Obstruction: Why $\mathbb{Z}$ Is Harder Than $\mathbb{N}$
Even after Boon Suan Ho's Sep 2026 resolution of Erdős #196 ($\mathbb{N}$ admits a $4$-AP-free $\omega$-ordering), two naive attempts to lift $\mathbb{N}$ to $\mathbb{Z}$ break immediately:

1. **Concatenation failure ($\omega + \omega$):** Ordering $\mathbb{N}_0$ first via Ho's $4$-AP-free bijection $\pi$ and $-\mathbb{N}$ second gives order type $\omega + \omega$ (not even $\omega$), AND still creates monotone $4$-APs whenever $\pi$ contains a decreasing $3$-AP $(a, a-d, a-2d)$ in $\mathbb{N}_0$ with $a - 3d < 0$ (since every negative integer follows all of $\mathbb{N}_0$).
2. **Geometric-shell / V-shaped magnitude failure:** On $\mathbb{N}$, $x \mapsto |x|$ is monotone, so any monotone $4$-AP $(x_0, x_1, x_2, x_3)$ has monotone magnitudes and cannot jump non-monotonically across geometric shells $I_k = [M^k, M^{k+1})$. On $\mathbb{Z}$, $x \mapsto |x|$ is **convex (V-shaped)**! For example, with $I_k = \{x \in \mathbb{Z} : 10^k \le |x| < 10^{k+1}\}$ ordered $\dots \prec I_4 \prec I_2 \prec I_0 \prec I_1 \prec I_3 \prec \dots$ (each shell $3$-AP-free), the progression
   $$x_0 = -8 \cdot 10^{K-1} - 2 \in I_{K-1},\quad x_1 = 10^{K-1} - 1 \in I_{K-2},\quad x_2 = 10^K \in I_K,\quad x_3 = 1.9 \cdot 10^K + 1 \in I_K$$
   is a valid monotone $4$-AP (for odd $K$) that **teleports across the origin $0$** from the negative branch of shell $K-1$, through the inner shell $K-2$, into the positive branch of shell $K$!
3. **Binary-expansion failure:** Ho's construction on $\mathbb{N}_0$ uses finite binary expansions with parity self-similarity $2x \prec 2y \iff x \prec y \iff 2x+1 \prec 2y+1$. On $\mathbb{Z}$, negative numbers have infinite trailing $1$s in two's complement, destroying finiteness of principal down-sets.

---

## Testable Prediction or Prototype Experiment

1. **Lean 4 Baseline Formalization (`Erdos195`):** Formalize both Theorem 1 ($(\mathbb{Z}, \prec_{2\text{-lex}})$ is a strict linear order on $\mathbb{Z}$ with zero monotone $3$-APs) and Theorem 2 (every well-ordering of $\mathbb{Z}$ contains a monotone $3$-AP) in Lean 4 as the canonical formal witness of the compactness-vs-$\omega$ gap.
2. **Ordinal-Type $\omega + \omega$ and $\omega^* + \omega$ Probe (Python/SAT):** Test whether Ho's $4$-AP-free permutation of $\mathbb{N}_0$ (arXiv:2609.12780) can be modified to avoid **origin-crossing decreasing $3$-APs** $(a, a-d, a-2d)$ with $a < 3d$. If YES, that yields a $4$-AP-free well-ordering of $\mathbb{Z}$ of order type $\omega + \omega$; if NO, it isolates an even sharper obstruction on one-sided half-lines!
3. **Interleaving Obstruction Test:** Directly test via Python whether interleaving two copies of Ho's permutation on $\mathbb{N}_0$ and $-\mathbb{N}$ along fixed ratios $p : q$ creates crossing $4$-APs at small radius $R \le 200$.

---

## Failure Modes / Obstructions

- Any proof attempt for $k = 3$ that relies purely on first-order compactness, ultraproducts, or König's Lemma on unconstrained finite $4$-AP-free permutations of $[-N, N]$ is **guaranteed to fail** unless it explicitly controls the size of principal down-sets (see [[skolemized-pi01-rank-trees]]).
- Conversely, any proof attempt for $k = 4$ that only checks finite local obstructions without using the **global finiteness of down-sets** (surjectivity in finite time) cannot succeed, because $\prec_{2\text{-lex}}$ satisfies every local $3$-AP-free and $4$-AP-free axiom!

---

## Open Questions & Bridge Hooks

- **To [[skolemized-pi01-rank-trees]]:** How do we restore compactness without losing order type $\omega$? By Skolemizing surjectivity in inverse coordinates $p = f^{-1} : \mathbb{Z} \hookrightarrow \mathbb{N}$ via a growth bound $p(x) \le g(|x|)$.
- **To [[automatic-transducer-bijections-z]]:** Replacing two's complement with **negabinary (base $-2$)** or **balanced ternary** gives every $x \in \mathbb{Z}$ a finite digit string — does that eliminate the infinite-trailing-$1$s failure while preserving enough $2$-adic structure to avoid $4$-APs?
- **To [[forced-precedence-digraph-and-potential]]:** Can the sign-crossing teleportation $x_0 < 0 < x_1 < x_2 < x_3$ be exploited by Spoiler to close directed cycles in the forced-precedence digraph $D(P_n)$?
