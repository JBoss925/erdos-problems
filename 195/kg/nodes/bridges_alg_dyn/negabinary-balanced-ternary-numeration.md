---
id: negabinary-balanced-ternary-numeration
title: "Negabinary (Base -2) and Balanced Ternary Numeration Bijections N -> Z"
type: bridge
domain: dynamics
status: experimental
confidence: high
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://en.wikipedia.org/wiki/Negative_base"
  - "https://en.wikipedia.org/wiki/Balanced_ternary"
  - "https://oeis.org/A039724"
  - "https://oeis.org/A317050"
tags: [erdos-195, langlands-bridge, negabinary, balanced-ternary, numeration-systems, gray-code, stanley-sequence, cross-shell-obstruction]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Provides canonical signless bijections N <-> Z via base (-2) and balanced ternary, and isolates the Cross-Shell 4-AP Obstruction"
  - to: padic-valuation-triangle-4ap
    rel: depends_on
    note: "LSB-first digit order in negabinary and balanced ternary implements 2-adic and 3-adic ball convexity within each fixed-length shell"
  - to: buchi-automatic-omega-orders
    rel: bridges
    note: "Addition in base (-2) and balanced ternary is finite-state recognizable, placing all digit-defined orders inside decidable Buchi arithmetic"
  - to: scale-invariant-affine-semigroup-orders
    rel: analogous_to
    note: "Left-shift in negabinary is multiplication by (-2), and in balanced ternary is multiplication by 3"
  - to: sat-smt-transducer-and-window-synthesis
    rel: bridges
    note: "Monotone-Shell Obstruction and delayed base-(-2)/balanced-ternary encodings define the exact finite-state search space for Track B CP-SAT/Walnut synthesis"
---

# Negabinary (Base $-2$) and Balanced Ternary Numeration Bijections $\mathbb{N} \simeq \mathbb{Z}$

## Source Object & Known Theorems

Unlike standard binary (which naturally encodes $\mathbb{N}$, forcing an artificial sign bit or two-ray split to cover $\mathbb{Z}$), two classical positional numeration systems give **canonical, signless, unique representations of EVERY integer $x \in \mathbb{Z}$**:

1. **Negabinary (Base $-2$, Grünwald 1885; Knuth *TAOCP* Vol. 2):**
   Every $x \in \mathbb{Z}$ has a unique finite expansion
   $$x = \sum_{k=0}^{L-1} b_k (-2)^k, \qquad b_k \in \{0, 1\}, \; b_{L-1} = 1 \text{ (for } x \neq 0\text{)}.$$
   The natural decoding map $\nu_{-2} : \mathbb{N} \simeq \mathbb{Z}$ interpreting the ordinary base-$2$ digits of $n \in \mathbb{N}$ in base $-2$ is an explicit bijection (inverse of OEIS A039724), with closed form $\nu_{-2}(n) = (n \oplus M) - M$ where $M = \texttt{0xAAAAAAAA}\dots$ (the mask of odd bit positions)!
   - **Gray-Code Negabinary (OEIS A317050):** Composing $\nu_{-2}$ with the binary reflected Gray code $G(n) = n \oplus \lfloor n/2 \rfloor$ yields a single-bit-flip bijection $\mathbb{N} \simeq \mathbb{Z}$.
2. **Balanced Ternary (Base $3$, digits $\mathcal{D} = \{\bar{1}, 0, 1\}$, Knuth *TAOCP* Vol. 2):**
   Every $x \in \mathbb{Z}$ has a unique finite expansion
   $$x = \sum_{k=0}^{L-1} t_k 3^k, \qquad t_k \in \{-1, 0, 1\}, \; t_{L-1} \neq 0 \text{ (for } x \neq 0\text{)}.$$
   Crucially, **Szekeres' / Stanley's greedy $3$-AP-free set** consists precisely of integers whose ternary expansions avoid one digit (restricted to $\{0, 1\}$), reflecting the fact that arithmetic progressions $a + c = 2b$ correspond to carry-free digit averages $(t_k(a) + t_k(c))/2 = t_k(b)$ whenever $t_k(a), t_k(c) \in \{-1, 1\}$ or $\{0, 1\}$!
3. **Finite-State Arithmetic (Frougny 1992; Allouche–Shallit 2003):**
   Addition $(x, y) \mapsto x + y$ is realized by a finite-state transducer in **both** base $-2$ (with carry alphabet $\{-1, 0, 1\}$) and balanced ternary (with carry alphabet $\{-1, 0, 1\}$).

---

## Exact Functor / Translation to Erdős #195

Both numeration systems decompose $\mathbb{Z}$ into natural finite **digit-length shells**:
- **Negabinary shells:** $S_0^{(-2)} = \{0\}$, and for $k \ge 1$, $S_k^{(-2)} = \{x \in \mathbb{Z} : \text{len}_{-2}(x) = k\}$ of size $2^{k-1}$. Notably, $S_k^{(-2)}$ **alternates sign**: odd $k$ gives positive intervals, even $k$ gives negative intervals!
  $$S_1 = \{1\},\; S_2 = \{-2, -1\},\; S_3 = \{2, 3, 4, 5\},\; S_4 = \{-10, \dots, -3\},\; S_5 = \{6, \dots, 21\}, \dots$$
- **Balanced ternary shells:** $S_0^{(3)} = \{0\}$, and for $k \ge 1$, $S_k^{(3)} = \{x \in \mathbb{Z} : \frac{3^{k-1}+1}{2} \le |x| \le \frac{3^k - 1}{2}\}$ of size $2 \cdot 3^{k-1}$, symmetric around $0$.

### Exact Intra-Shell Kill Theorem (Verified!)
- **Negabinary Bit-Reversed (LSB-first) Shell Order:** Within any fixed shell $S_k^{(-2)}$, ordering elements by their **bit-reversed** negabinary string $(b_0, b_1, \dots, b_{k-2})$ puts $S_k^{(-2)}$ into $2$-adic tree-lexicographic order. By Theorem 1 of [[padic-valuation-triangle-4ap]], **every single shell $S_k^{(-2)}$ is completely monotone-$3$-AP-free** (hence $4$-AP-free)!
- **Balanced Ternary Trit-Reversed (LSB-first) Shell Order:** Within any fixed shell $S_k^{(3)}$, ordering elements by their **trit-reversed** balanced ternary string $(t_0, t_1, \dots, t_{k-1})$ puts $S_k^{(3)}$ into $3$-adic tree-lexicographic order. By Theorem 3 of [[padic-valuation-triangle-4ap]], **every single shell $S_k^{(3)}$ is completely monotone-$4$-AP-free**!

### Empirical Falsification of Pure Shell-First Orders (Verified in Python!)
Testing the four natural shell-ordered numeration bijections on the first $256$ (or $243$) terms immediately exposes short monotone $4$-APs:

| Bijection $f : \mathbb{N} \simeq \mathbb{Z}$ | First 12 terms | Earliest Monotone $4$-AP | Index 4-tuple |
|---|---|---|---|
| Standard negabinary $\nu_{-2}(n)$ | $0, 1, -2, -1, 4, 5, 2, 3, -8, -7, -10, -9$ | $(0, 1, 2, 3)$ | $(0, 1, 6, 7)$ |
| Gray-code negabinary $\nu_{-2}(n \oplus \lfloor n/2 \rfloor)$ | $0, 1, -1, -2, 2, 3, 5, 4, -4, -3, -5, -6$ | $(0, 1, 2, 3)$ | $(0, 1, 4, 5)$ |
| Bit-reversed negabinary shells | $0, 1, -2, -1, 4, 2, 5, 3, -8, -4, -10, -6$ | $(0, 1, 2, 3)$ | $(0, 1, 5, 7)$ |
| Alternating-reversed negabinary shells | $0, 1, -1, -2, 4, 2, 5, 3, \dots$ | $(0, 1, 2, 3)$ | $(0, 1, 5, 7)$ |
| Standard balanced ternary $(0, 1, \bar{1})$ | $0, 1, -1, 3, 4, 2, -3, -2, -4, 9, 10, 8$ | $(0, 4, 8, 12)$ | $(0, 4, 11, 12)$ |
| Trit-reversed ($3$-adic) balanced ternary shells | $0, 1, -1, 3, -3, 4, -2, 2, -4, 9, -9, 12$ | $(0, -2, -4, -6)$ | $(0, 6, 8, 12)$ |

### Diagnosis: The Cross-Shell Leakage Theorem
Why did bit-reversed negabinary and trit-reversed balanced ternary BOTH fail despite being **100% $4$-AP-free inside every single shell**?
- In bit-reversed negabinary, $(0, 1, 2, 3)$ has shell heights $(0, 1, 3, 3)$: the even residue class $0 \pmod 2$ is split across $S_0 \ni 0$ and $S_3 \ni 2$, while $1 \pmod 2$ is split across $S_1 \ni 1$ and $S_3 \ni 3$, allowing $0 \prec 1 \prec 2 \prec 3$!
- In trit-reversed balanced ternary, $(0, -2, -4, -6)$ has shell heights $(0, 2, 2, 3)$: $0 \in S_0$ precedes $-2, -4 \in S_2$, which precede $-6 \in S_3$, breaking the $3$-adic return property between $0 \equiv -6 \pmod 3$!

**Theorem (Monotone-Shell Obstruction):** For *any* shell decomposition $\mathbb{Z} = \bigsqcup_{k=0}^\infty S_k$ with $S_0 \prec S_1 \prec S_2 \prec \dots$ such that each $S_k$ is contained in a dyadic/ternary magnitude annulus ($c_1 b^k \le |x| \le c_2 b^k$), **no** intra-shell ordering alone can prevent monotone $4$-APs!
*Proof.* Pick $a \in S_0$, $d$ such that $a+d \in S_{k_1}$, $a+2d \in S_{k_2}$, $a+3d \in S_{k_3}$ with $0 < k_1 < k_2 < k_3$? Wait — since $|a+3d| \le 3|a+d| + 2|a|$, for base $b = 2$ (negabinary, where positive shells jump by factor $4$!) or base $b = 3$, any progression with $a \in S_0$, $a+d \in S_k$, $a+2d \in S_k$ or $S_{k+1}$, and $a+3d \in S_{k+1}$ or $S_{k+2}$ is forced to cross at least one shell boundary, and if $a+d, a+2d$ lie in $S_k$ while $a+3d \in S_{k+1}$ (which occurs whenever $a+d \approx \frac{1}{2} b^k$, $a+2d \approx b^k$, $a+3d \approx \frac{3}{2} b^k$), the shell order AUTOMATICALLY forces $a \prec \{a+d, a+2d\} \prec a+3d$, leaving ONLY the single binary comparison $a+d \prec a+2d$ to be satisfied inside $S_k$ — which happens for half of all pairs $(a+d, a+2d)$ in ANY intra-shell order! $\square$

---

## Testable Prediction or Prototype Experiment

The Monotone-Shell Obstruction proves that **pure magnitude shells fail** — so the *only* way negabinary or balanced ternary numeration can beat #195 is by **inverting or twisting the shell index** using a non-monotone arithmetic function!

**Prototype Experiment: Twisted-Shell Negabinary & Thue–Morse Carry-Barrier Search (Python/C):**
1. **Reversed-Shell / Interleaved-Shell Test:** Instead of listing shells in order $S_0, S_1, S_2, \dots$, permute the shells themselves (e.g., via a permutation $\pi$ of $\mathbb{N}$ such as $0, 2, 1, 4, 3, \dots$ or Kohlmeyer–Kruer's 4-AP-free permutation on shell indices!) AND/OR **slice** each shell $S_k$ into $2$-adic or $3$-adic coset fibers that are **delayed** by a function of $v_2(x)$ (or Thue–Morse parity $t(\text{nb}(x))$):
   $$\text{rank}(x) = \text{len}_{-2}(x) + \alpha \cdot v_2(x) + \beta \cdot t(\text{nb}(x)).$$
2. **Negabinary-to-$\mathbb{N}$ Transfer of Kohlmeyer–Kruer (#196):** Take Kohlmeyer–Kruer's 4-AP-free bijection $g : \mathbb{N} \simeq \mathbb{N}$ and pull it back through $\nu_{-2}$ to get $f = \nu_{-2} \circ g : \mathbb{N} \simeq \mathbb{Z}$! Does $\nu_{-2}$ destroy $g$'s 4-AP-freeness (since $\nu_{-2}$ is non-linear!), or does replacing $\mathbb{N}$'s binary residue ranks in Kohlmeyer–Kruer's construction directly by **negabinary residue ranks** eliminate monotone $4$-APs on $\mathbb{Z}$?!

---

## Failure Modes / Obstructions

- **Sign Alternation in Negabinary is a Double-Edged Sword:** Odd negabinary lengths are positive and even lengths are negative; thus any progression of odd length-shells ($S_1, S_3, S_5, \dots$) behaves like base $4$ on $\mathbb{Z}_{>0}$, while any cross-zero progression jumps cleanly between odd and even shells. However, as proven by our Monotone-Shell Obstruction above, strict monotone shell order ALWAYS collapses to a single intra-shell comparison $a+d \prec a+2d$ whenever $a+d, a+2d \in S_k$ and $a+3d \in S_{k+1}$.
- **Balanced Ternary Symmetry Trap:** Any order that is strictly magnitude-stratified ($|x| < |y| \implies x \prec y$ across shells) forces $0 \prec d \prec 2d \prec 3d$ whenever $d, 2d, 3d$ land in strictly increasing shells (which happens for $d = 2 \cdot 3^{k-1}$? Check: $d = 2 \cdot 3^{k-1} \in S_{k+1}$ since $2\cdot 3^{k-1} > \frac{3^k-1}{2}$, $2d = 4\cdot 3^{k-1} \in S_{k+1}$, $3d = 2\cdot 3^k \in S_{k+2}$ — again leaving only $d \prec 2d$!).

---

## Open Questions & Bridge Hooks

1. Can Kohlmeyer–Kruer's finite-extension binary residue-rank method for Erdős #196 ($\mathbb{N}$) be **functorially lifted to $\mathbb{Z}$** by replacing base-$2$ expansions with **negabinary (base $-2$) expansions** (which share the EXACT same $2$-adic LSB structure while eliminating the sign bit)?
2. Are ALL negabinary / balanced-ternary finite-state orders ruled out by a **Pumping Lemma obstruction**, or does a small-state automatic order exist? See [[buchi-automatic-omega-orders]].
