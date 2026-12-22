---
id: sturmian-ostrowski-toeplitz-bijections
title: "Sturmian / Beatty Interleavings, Ostrowski Numeration, and Toeplitz Bijections"
type: bridge
domain: dynamics
status: open
confidence: medium
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://en.wikipedia.org/wiki/Beatty_sequence"
  - "https://en.wikipedia.org/wiki/Sturmian_word"
  - "https://www.numdam.org/item/JTNB_2001__13_1_39_0/"
  - "https://arxiv.org/abs/math/0501146"
tags: [erdos-195, langlands-bridge, sturmian, beatty-sequence, ostrowski-numeration, toeplitz-words, symbolic-dynamics, two-ray-interleaving]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Constructs quasi-periodic Sturmian/Beatty two-ray interleavings and Toeplitz hole-filling bijections N <-> Z"
  - to: profinite-tree-automorphisms-odometers
    rel: analogous_to
    note: "Toeplitz subshifts are almost 1-to-1 extensions of odometers, blending periodic congruence constraints with aperiodic hole-filling"
  - to: negabinary-balanced-ternary-numeration
    rel: analogous_to
    note: "Replaces constant integer bases (-2, 3) with irrational Ostrowski continued-fraction numeration to disrupt linear carry alignment"
  - to: buchi-automatic-omega-orders
    rel: inspired_by
    note: "Ostrowski-automatic orders generalize k-automatic orders to non-integer irrational scales where classical Cobham/Buchi pumping shifts to continued fractions"
---

# Sturmian / Beatty Interleavings, Ostrowski Numeration, and Toeplitz Bijections

## Source Object & Known Theorems

Three foundational constructions in symbolic dynamics and Diophantine numeration govern minimal-complexity aperiodic sequences on $\mathbb{N}$ and $\mathbb{Z}$:

1. **Rayleigh–Beatty Theorem & Sturmian Words (Morse–Hedlund 1940; Lothaire *Algebraic Combinatorics on Words*, Ch. 2):**
   For any irrational $\alpha > 1$ and $\beta = \frac{\alpha}{\alpha - 1}$ (so $\frac{1}{\alpha} + \frac{1}{\beta} = 1$), the complementary Beatty sequences
   $$\mathcal{B}_\alpha = \{\lfloor n\alpha \rfloor : n \ge 1\}, \qquad \mathcal{B}_\beta = \{\lfloor n\beta \rfloor : n \ge 1\}$$
   partition $\mathbb{Z}_{>0}$ disjointly. The characteristic Sturmian word $s_\alpha \in \{0, 1\}^{\mathbb{N}}$ has factor complexity $p(n) = n + 1$ (minimal among all aperiodic infinite words!) and encodes the cutting sequence of a line of irrational slope $\alpha - 1$ (equivalently, irrational rotation $x \mapsto x + \theta \pmod 1$ on $\mathbb{T}$).
2. **Ostrowski Numeration System (Ostrowski 1922; Berthé 2001):**
   Let $\alpha = [0; a_1, a_2, \dots]$ have convergent denominators $q_0 = 1, q_1 = a_1, q_{n+1} = a_{n+1} q_n + q_{n-1}$. Every $N \in \mathbb{N}$ has a unique greedy expansion $N = \sum_{k \ge 0} d_k q_k$ with $0 \le d_k \le a_{k+1}$ and $d_k = a_{k+1} \implies d_{k-1} = 0$. Remarkably, **addition in Ostrowski numeration for quadratic irrationals $\alpha$ (like $\phi = \frac{1+\sqrt{5}}{2}$, Zeckendorf/Fibonacci base) is STILL finite-state recognizable** (Frougny–Sakarovitch; Schaeffer–Shallit–Zorcic 2024)!
3. **Toeplitz Sequences & Odometer Factors (Jacobs–Keane 1969; Williams 1984; Downarowicz 2005):**
   A word $w \in A^{\mathbb{N}}$ is **Toeplitz** if every symbol $w_n$ repeats along some infinite arithmetic progression $n + p_n\mathbb{N}$. Every Toeplitz subshift $(X_w, \sigma)$ is an **almost 1-to-1 extension of a mixed-radix odometer** $\varprojlim \mathbb{Z}/p_k\mathbb{Z}$, built iteratively by filling periodic residue classes and leaving an infinite hierarchy of "holes" filled at deeper scales!

---

## Exact Functor / Translation to Erdős #195

We identify **three concrete functors** turning symbolic-dynamical objects into candidate bijections $f : \mathbb{N} \simeq \mathbb{Z}$ (with sharp focus on decoupling the positive ray $\mathbb{Z}_{\ge 0}$ and negative ray $\mathbb{Z}_{< 0}$!):

### Functor 1: Sturmian / Beatty Two-Ray Interleaving of Erdős #196 Witnesses
We now KNOW (Kohlmeyer–Kruer 2026) that there exists a bijection $g_+ : \mathbb{N} \simeq \mathbb{Z}_{\ge 0}$ avoiding all monotone $4$-APs! Set $g_-(n) = -1 - g_+(n)$ (or an independent 4-AP-free bijection $\mathbb{N} \simeq \mathbb{Z}_{<0}$).
To merge $g_+$ and $g_-$ into a single bijection $f : \mathbb{N} \simeq \mathbb{Z}$, we must choose an **interleaving word** $w \in \{+, -\}^{\mathbb{N}}$ containing infinitely many $+$ and $-$: at step $n$, output the next unused term of $g_+$ if $w_n = +$, else the next unused term of $g_-$.
- **Why periodic $w = +-+-+-\dots$ is dangerous:** Periodic alternation locks the arrival times of $+x$ and $-x$ into linear resonance, making cross-zero $4$-APs $(a, a+d, a+2d, a+3d)$ with $a < 0 < a+3d$ easy to align!
- **The Sturmian / Beatty Interleaving Functor:** Take $w = s_\alpha$ (a Sturmian word with irrational slope $\alpha$, e.g., golden ratio $\phi$, or a **Liouville** irrational whose continued fraction coefficients $a_k$ grow super-exponentially!). Then:
  - The arrival times of $\mathbb{Z}_{\ge 0}$ are $\mathcal{B}_\alpha$ and of $\mathbb{Z}_{< 0}$ are $\mathcal{B}_\beta$.
  - For a **super-exponential / Liouville** slope (or non-uniformly balanced Sturmian word), the relative phase between the positive ray $g_+$ and negative ray $g_-$ drifts across **unbounded discrepancy blocks** of length $a_k$, allowing one ray to surge arbitrarily far ahead of the other, then reverse!
  - **Exact Cross-Zero 4-AP Criterion:** Since $g_+$ and $g_-$ are individually $4$-AP-free, ANY monotone $4$-AP in $f$ MUST cross zero — having either $(1, 3)$, $(2, 2)$, or $(3, 1)$ terms in $(\mathbb{Z}_{<0}, \mathbb{Z}_{\ge 0})$! In particular, a cross-zero $4$-AP requires **simultaneous synchronization** between $g_+^{-1}$, $g_-^{-1}$, and the Sturmian counting function $N_+(n) = \lfloor n/\alpha \rfloor$:
    $$g_-^{-1}(a) < \frac{\alpha}{\beta}\, g_+^{-1}(a+d) \quad \text{vs.} \quad g_+^{-1}(a+2d) < g_+^{-1}(a+3d).$$

### Functor 2: Signed Ostrowski / Balanced-Fibonacci Numeration Bijection
Just as negabinary ($-2$) and balanced ternary ($3$) represent $\mathbb{Z}$ without a sign bit, **negafibonacci** (base using alternating signs $(-1)^k F_{k+2}$: $1, -2, 3, -5, 8, -13, \dots$, Knuth 2008!) gives a **unique, signless Zeckendorf representation of EVERY integer $x \in \mathbb{Z}$** with no two adjacent $1$'s!
- **Key Difference from Negabinary:** Multiplication by $2$ or $3$ is **NOT** a shift in negafibonacci! An arithmetic progression $(a, a+d, a+2d, a+3d)$ has **irrational scaling** in negafibonacci length (governed by $\log_\phi |x|$ instead of $\log_2 |x|$), completely scrambling dyadic/ternary carry alignment while remaining **Ostrowski-automatic** (so $\Phi_{\text{no-4AP}}$ is STILL decidable in `Walnut` with Zeckendorf arithmetic!).

### Functor 3: Toeplitz Hole-Filling Bijections $\mathbb{N} \simeq \mathbb{Z}$
A Toeplitz word fills $\mathbb{N}$ in stages $k = 1, 2, \dots$: at stage $k$, select a periodic subset of remaining unfilled indices in $\mathbb{N}$ and assign them values from a fresh coset or shell of $\mathbb{Z}$, leaving an infinite periodic lattice of **unfilled holes** to be populated at later stages!
- **Direct Structural Link to Erdős #195:** Notice that in **Adenwalla's (2022) 5-AP-free bijection** and **DEGS's (1977) constructions**, interleaving residue classes $2^k\mathbb{Z} + r_k$ into periodic slots of $\mathbb{N}$ IS literally a **Toeplitz construction**!
- Generalizing to **non-constant period sequences** $(p_k)$ (e.g., $p_k = 3^k$ or primorials $p_k = 2 \cdot 3 \cdots q_k$) defines a rich family of Toeplitz bijections whose **maximal equicontinuous factor** is a profinite odometer $\varprojlim \mathbb{Z}/p_k\mathbb{Z}$ — unifying symbolic dynamics directly with [[profinite-tree-automorphisms-odometers]]!

---

## Testable Prediction or Prototype Experiment

1. **Sturmian-Interleaved #196 Prototype (Python):**
   - Implement Kohlmeyer–Kruer's 4-AP-free bijection $g_+ : \mathbb{N} \simeq \mathbb{N}$ (or finite prefixes up to $N = 10{,}000$ from their finite-extension algorithm) and set $g_-(n) = -1 - g_+(n)$ (or test shifted/twisted variants $g_-(n) = -c - g_+(n)$).
   - Interleave $g_+$ and $g_-$ using:
     (a) periodic $w = (+-)^{\infty}$,
     (b) Sturmian $s_\phi$ (golden ratio),
     (c) Liouville / growing-block word $w = +^{2^0} -^{2^1} +^{2^2} -^{2^3} \dots$,
     (d) Thue–Morse word $w = +--+-++-\dots$.
   - Count **cross-zero monotone $4$-APs**! Specifically test whether the **growing-block / Liouville interleaving** eliminates cross-zero $(2, 2)$ $4$-APs or immediately triggers $(1, 3)$ / $(3, 1)$ cross-zero $4$-APs!
2. **Negafibonacci Bit-Reversed & Walnut Test:**
   - Test negafibonacci length-lex, LSB-reversed, and Zeckendorf-automatic orders on $[-500, 500]$ for earliest monotone $4$-AP, and compare 4-AP density against negabinary and balanced ternary!

---

## Failure Modes / Obstructions

- **The $(1, 3)$ Cross-Zero Trap for Independent Two-Ray Interleavings!**
  **CRITICAL WARNING:** Suppose $f$ interleaves *any* two bijections $g_+ : \mathbb{N} \simeq \mathbb{Z}_{\ge 0}$ and $g_- : \mathbb{N} \simeq \mathbb{Z}_{< 0}$ (even if BOTH $g_+$ and $g_-$ are individually 4-AP-free!). Look at ANY monotone **3-AP** $(b, b+d, b+2d)$ inside $g_+$ (which MUST exist infinitely often by DEGS 1977!) such that $a = b - d < 0$ (i.e., $d > b \ge 0$)!
  - If $a = b - d \in \mathbb{Z}_{<0}$ happens to arrive **BEFORE** $b$ in the interleaving (i.e., $f^{-1}(a) < f^{-1}(b)$), then $(a, b, b+d, b+2d)$ IMMEDIATELY becomes a **monotone $4$-AP** in $f$!!
  - **IMMEDIATE COROLLARY (Coupling Requirement):** You CANNOT blindly interleave an arbitrary 4-AP-free $g_+$ with an independent $g_-$! For *every* increasing 3-AP $(b, b+d, b+2d)$ in $g_+$ with $d > b$, the negative mirror point $a = b - d$ MUST arrive **AFTER** $b$ (and symmetrically, for every decreasing 3-AP in $g_+$ with $a = b - d$ negative, or in $g_-$ extending to $b+2d > 0$)! This is a **strict dynamical coupling** between the two rays — explaining *precisely* why Erdős #195 ($\mathbb{Z}$) remained open even after Erdős #196 ($\mathbb{N}$) was solved!

---

## Open Questions & Bridge Hooks

1. **Can a Sturmian/Liouville interleaving be co-designed WITH $g_+$ and $g_-$** so that whenever $(b, b+d, b+2d)$ forms an increasing $3$-AP in $\mathbb{Z}_{\ge 0}$ with $b - d < 0$, the element $b - d$ is guaranteed to appear *after* $b$? (Wait: if $g_+$ only produces increasing $3$-APs $(b, b+d, b+2d)$ with $d \le b$ — i.e., **no increasing $3$-AP with $d > b$** — then $b - d \ge 0$ ALWAYS, so **NO $(1, 3)$ cross-zero $4$-AP can EVER form!!** Check whether a bijection $g_+ : \mathbb{N} \simeq \mathbb{Z}_{\ge 0}$ can avoid BOTH monotone $4$-APs AND increasing $3$-APs with $d > b$!!)
2. How does the **Toeplitz hole-filling spectrum** interact with **Fourier/discrepancy obstructions** on $\mathbb{Z}/p_k\mathbb{Z}$?
