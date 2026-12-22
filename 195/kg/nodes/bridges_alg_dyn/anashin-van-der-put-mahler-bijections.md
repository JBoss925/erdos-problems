---
id: anashin-van-der-put-mahler-bijections
title: "Anashin's p-adic Ergodic Theory, 1-Lipschitz Bijections, and van der Put / Mahler Bases"
type: bridge
domain: p-adic
status: open
confidence: medium
author: research-alg-dyn
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/0909.2590"
  - "https://arxiv.org/abs/1202.2994"
  - "https://arxiv.org/abs/1305.5122"
tags: [erdos-195, langlands-bridge, p-adic, anashin, van-der-put, mahler-basis, 1-lipschitz, measure-preserving, ergodic]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Parameterizes all compatible mod-p^k permutation schedules via van der Put and Mahler coefficients of 1-Lipschitz Z_p-bijections"
  - to: profinite-tree-automorphisms-odometers
    rel: analogous_to
    note: "Measure-preserving 1-Lipschitz functions on Z_p correspond bijectively to elements of Aut(T_p)"
  - to: padic-valuation-triangle-4ap
    rel: depends_on
    note: "Relies on mod-2^k and mod-3^k residue alignment of 4-APs to control van der Put jump coefficients"
  - to: additive-energy-self-similar-density-increment
    rel: bridges
    note: "Coset-Bias Contraction forces finite-linear-rank witnesses to be mod-q equidistributed, constraining valid van der Put / 1-Lipschitz Z_p-bijection schedules"
---

# Anashin's $p$-adic Ergodic Theory, 1-Lipschitz Bijections, and van der Put / Mahler Bases

## Source Object & Known Theorems

Every continuous function $f : \mathbb{Z}_p \to \mathbb{Z}_p$ admits two canonical orthonormal expansions over $\mathbb{Q}_p$:
1. **Mahler Expansion (1958):**
   $$f(x) = \sum_{n=0}^{\infty} a_n \binom{x}{n}, \qquad a_n = \sum_{j=0}^{n} (-1)^{n-j} \binom{n}{j} f(j) \to 0 \text{ in } \mathbb{Q}_p.$$
2. **van der Put Expansion (1967):**
   $$f(x) = \sum_{m=0}^{\infty} B_m \chi(m, x),$$
   where $\chi(m, x) = 1$ if $|x - m|_p \le p^{-\lfloor \log_p m \rfloor - 1}$ (i.e., $x$ shares the base-$p$ prefix of $m$ up to its top digit) and $0$ otherwise, with $B_m = f(m) - f(m_-)$ for $m \ge p$ (where $m_-$ drops the leading base-$p$ digit of $m$).

**Anashin–Khrennikov–Yurova Theorems** (Anashin 1994, 2006; Anashin–Khrennikov–Yurova 2012, `arXiv:1202.2994`; Jeong 2013, `arXiv:1305.5122`):
- **1-Lipschitz Criterion (van der Put):** $f : \mathbb{Z}_p \to \mathbb{Z}_p$ is $1$-Lipschitz ($|f(x) - f(y)|_p \le |x - y|_p$) if and only if
  $$|B_m|_p \le p^{-\lfloor \log_p m \rfloor} \quad \text{for all } m \ge 0.$$
- **Measure-Preservation Criterion:** A $1$-Lipschitz map $f : \mathbb{Z}_p \to \mathbb{Z}_p$ preserves Haar measure (equivalently, induces a **bijection on $\mathbb{Z}/p^k\mathbb{Z}$ for every $k \ge 1$**) if and only if for $p = 2$:
  1. $B_0 + B_1 \equiv 1 \pmod{2}$, and
  2. $|B_m|_2 = 2^{-\lfloor \log_2 m \rfloor}$ for all $m \ge 2$ (i.e., $B_m = 2^{\lfloor \log_2 m \rfloor} b_m$ with $b_m \in \mathbb{Z}_2^\times$ odd!).
- **Ergodicity Criterion (Single-Cycle mod $2^k$):** For $p = 2$, $f$ is ergodic (transitively cycling all $2^k$ residues mod $2^k$ for every $k \ge 1$) iff it is measure-preserving and satisfies explicit linear mod-$2$ sum conditions on $b_m \pmod 2$ at every level $k$.

---

## Exact Functor / Translation to Erdős #195

Notice a striking structural parallel between **Anashin's van der Put coefficients** and the **finite-extension / residue-rank constructions** that solved Erdős #196 (Kohlmeyer–Kruer 2026) and bounded Erdős #195 (Adenwalla 2022):

### The van der Put Residue-Rank Functor
Let $f : \mathbb{N} \simeq \mathbb{Z}$ be a candidate bijection, and let $\rho = f^{-1} : \mathbb{Z} \simeq \mathbb{N}$ be its **rank (arrival-time) function**, so $x \prec_f y \iff \rho(x) < \rho(y)$.

**Key Observation:** A $4$-AP $(a, a+d, a+2d, a+3d)$ is monotone under $\prec_f$ if and only if the **three first differences** of $\rho$ along step $d$:
$$\Delta_d \rho(a) = \rho(a+d) - \rho(a), \quad \Delta_d \rho(a+d) = \rho(a+2d) - \rho(a+d), \quad \Delta_d \rho(a+2d) = \rho(a+3d) - \rho(a+2d)$$
all have the **SAME SIGN**!

Now decompose $\rho : \mathbb{Z} \to \mathbb{N}$ into a **two-component $p$-adic + Archimedean coordinate map**:
1. Suppose we construct a $1$-Lipschitz **measure-preserving** (or ergodic) map $\phi : \mathbb{Z}_p \to \mathbb{Z}_p$ via its van der Put coefficients $B_m = p^{\lfloor \log_p m \rfloor} b_m$.
2. For each integer $x \in \mathbb{Z} \subset \mathbb{Z}_p$, $\phi(x) \bmod p^k \in \{0, 1, \dots, p^k - 1\}$ assigns a **coherent residue-priority slot** at every scale $k$!
3. Specifically, in **base $2$** (using Anashin's T-functions — triangular bit-wise functions $x \mapsto x + 2x^2 + c \pmod{2^k}$, or non-polynomial van der Put maps):
   - Every $4$-AP $(a, a+d, a+2d, a+3d)$ with $v_2(d) = v$ has $a \equiv a+2d \pmod{2^{v+1}}$ and $a+d \equiv a+3d \pmod{2^{v+1}}$.
   - Because $\phi$ is $1$-Lipschitz and measure-preserving, $\phi(a) \equiv \phi(a+2d) \pmod{2^{v+1}}$ and $\phi(a+d) \equiv \phi(a+3d) \pmod{2^{v+1}}$ STILL HOLD, **but** at bit $v+1$ (mod $2^{v+2}$), the **Mahler / van der Put non-linearity** twists the relative order of $\{\phi(a), \phi(a+2d)\}$ independently of $\{\phi(a+d), \phi(a+3d)\}$!
4. **The van der Put Block-Schedule Functor $\Psi_\phi$:**
   Given a growing block schedule $N_0 < N_1 < N_2 < \dots$ partitioning $\mathbb{Z}$ into finite concentric shells $S_k$ of size $p^k$ (so $S_k$ is a complete residue system mod $p^k$ — for instance, $S_k = [- \frac{3^k-1}{2}, \frac{3^k-1}{2}] \setminus S_{k-1}$ in balanced ternary, or a coset-complete ring!), order the elements of $S_k$ by their **$\phi$-priority** $\phi(x) \bmod p^k$ (or by the **inverse ergodic orbit index** $t \in \{0, \dots, p^k - 1\}$ such that $\phi^t(0) \equiv x \pmod{p^k}$!).

**Why van der Put beats Mahler for #195:**
Mahler polynomials $\binom{x}{n}$ have high degree and couple all $2$-adic scales globally; by contrast, the **van der Put basis** $\chi(m, x)$ is *locally supported on individual $p$-adic balls* $m + p^{\lfloor \log_p m \rfloor + 1}\mathbb{Z}_p$. Modifying a single coefficient $B_m$ alters the permutation **strictly inside one $p$-adic ball** without disturbing any disjoint ball — making Anashin's van der Put parameterization an **exact local surgical calculus** for killing monotone $4$-APs scale-by-scale!

---

## Testable Prediction or Prototype Experiment

1. **T-Function / Ergodic $\mathbb{Z}_2$-Map Benchmark (Python):**
   - Take classical Anashin ergodic $1$-Lipschitz maps on $\mathbb{Z}_2$, e.g. $T_1(x) = x + 1 + 2x^2$, $T_2(x) = x + (x^2 \lor 5)$ (Klimov–Shamir T-function), and $T_3(x) = 1 + 3x + 4x^2$.
   - For each map $T$, compute the **orbit-index order** on the complete residue system $I_k = [-2^{k-1}, 2^{k-1}-1]$ (ordering $x \in I_k$ by the unique $t \in [0, 2^k - 1]$ with $T^t(0) \equiv x \pmod{2^k}$) and count monotone $4$-APs (and longest monotone APs) for $k = 4, 5, \dots, 12$.
   - Compare against random permutations of $I_k$ and against $2$-adic bit-reversal!
2. **Sparse van der Put Synthesis:**
   - Parameterize $\phi$ by its binary van der Put bits $b_m \in \{0, 1\}$ for $m < 2^8$. Use a SAT solver to test whether there exists a **single** $1$-Lipschitz measure-preserving map $\phi$ on $\mathbb{Z}_2$ whose **orbit-index order** on $[-2^{k-1}, 2^{k-1}-1]$ avoids monotone $4$-APs simultaneously for $k = 3, 4, 5, 6, 7$ — and inspect whether the resulting van der Put coefficients $\{b_m\}$ follow an automatic/periodic pattern!

---

## Failure Modes / Obstructions

- **Global 1-Lipschitz Continuity vs. $\mathbb{N} \simeq \mathbb{Z}$:** A $1$-Lipschitz bijection $\phi : \mathbb{Z}_p \to \mathbb{Z}_p$ cannot *directly* map $\mathbb{Z}$ onto $\mathbb{N}$ as a global order-type-$\omega$ ranking $\rho : \mathbb{Z} \to \mathbb{N}$ because $\mathbb{Z}$ is dense in $\mathbb{Z}_p$ and any $1$-Lipschitz map is continuous for the $p$-adic topology (so $\rho(\mathbb{Z})$ would have to be $p$-adically close for $p$-adically close integers, forcing $\rho(a + p^k) \equiv \rho(a) \pmod{p^k}$, which allows $\rho(a + p^k)$ to be huge only by adding multiples of $p^k$). Wait — **CHECK THAT SUBTLETY!**
  - Actually, $\rho(x) \in \mathbb{N}$ **CAN** be $1$-Lipschitz on $\mathbb{Z}$! For example, the $2$-adic bijection $\mathbb{Z} \to \mathbb{N}$ sending $n \ge 0 \mapsto 2n$ and $n < 0 \mapsto -2n-1$ is NOT $1$-Lipschitz, **HOWEVER** what about $\rho(x) = \text{negabinary-to-binary}(x)$?! Wait: in negabinary, $x \equiv y \pmod{2^k} \iff$ their lowest $k$ negabinary bits agree $\iff \rho(x) \equiv \rho(y) \pmod{2^k}$! **SO THE NEGABINARY BIJECTION $\rho_{\text{nb}} : \mathbb{Z} \simeq \mathbb{N}$ IS ACTUALLY A $1$-LIPSCHITZ ISOMETRY OF $\mathbb{Z}_2$!!**
  - **HUGE COROLLARY:** Composing $\rho_{\text{nb}} : \mathbb{Z} \simeq \mathbb{N}$ on the right with ANY $1$-Lipschitz measure-preserving map $\phi : \mathbb{Z}_2 \to \mathbb{Z}_2$ that preserves $\mathbb{N}$ (the finite binary integers!) produces a **genuinely $1$-Lipschitz bijection $\rho = \phi \circ \rho_{\text{nb}} : \mathbb{Z} \simeq \mathbb{N}$**!!
  - Watch for the obstruction: any $1$-Lipschitz bijection $\rho : \mathbb{Z} \simeq \mathbb{N}$ preserves the $2$-adic congruence $\rho(a + 2^k) \equiv \rho(a) \pmod{2^k}$, which is a strong constraint on large-difference $4$-APs!

---

## Open Questions & Bridge Hooks

1. Characterize the full group of **$1$-Lipschitz bijections $\phi : \mathbb{N} \simeq \mathbb{N}$** (i.e., elements of $\mathrm{Aut}(T_2)$ preserving finite binary strings, parameterized by finitary van der Put coefficients $B_m$): does ANY composition $\phi \circ \rho_{\text{nb}} : \mathbb{Z} \simeq \mathbb{N}$ avoid monotone $4$-APs?
2. Does Anashin's **ergodicity criterion** in the van der Put basis connect to **quasirandomness / discrepancy** of the induced permutation on $\mathbb{Z}/2^k\mathbb{Z}$, and can Fourier analysis on $\mathbb{Z}/2^k\mathbb{Z}$ obstruct $4$-AP avoidance for all $1$-Lipschitz bijections $\mathbb{Z} \simeq \mathbb{N}$?
