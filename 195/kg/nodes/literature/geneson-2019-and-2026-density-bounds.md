---
id: geneson-2019-and-2026-density-bounds
title: "Geneson (2019, 2026): 6-AP-Free Permutation of Z and Proof that beta_Z(4) = 1"
type: paper
domain: additive-combinatorics
status: proven
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/1803.06334"
  - "https://doi.org/10.1016/j.disc.2019.02.004"
  - "https://arxiv.org/abs/2608.12604"
tags: [erdos-195, geneson, 6-ap-free, density-bounds, binary-order, beta-z-4]
edges:
  - to: erdos-195-problem
    rel: implies
    note: "Geneson (2019) proved k <= 5 on Z; Geneson (2026) proved beta_Z(4) = 1, pushing 4-permutable subsets of Z to arbitrary lower density < 1"
  - to: adenwalla-2022-five-ap-free-z
    rel: inspired_by
    note: "Adenwalla sharpened Geneson's 6-AP-free Z construction to 5-AP-free (k <= 4), and Geneson (2026) combined Adenwalla's modular blocks with ABJ binary order to prove beta_Z(4) = 1"
  - to: ho-2026-four-ap-free-nat
    rel: depends_on
    note: "Ho (2026) directly cites Geneson (2026) Lemma 2.2 (binary comparison identity) and Lemma 5.6 (reverse-order safety)"
  - to: alex-lopez-2026-density-one-and-seams
    rel: inspired_by
    note: "Alex Lopez removed truncation from Geneson (2026) Sec 5 to get Theorem G (avoiding 2^t not dividing d) and grew t_s = s+1 to get a density-1 4-AP-free subset of Z"
---

# Geneson (2019 & August 2026): 6-AP Avoidance on $\mathbb{Z}$ and $\beta_{\mathbb{Z}}(4) = 1$

## 1. Geneson (2019): *Forbidden Arithmetic Progressions in Permutations of Subsets of the Integers*

*Discrete Mathematics* 342(5), 1489–1491 (`arXiv:1803.06334`).

### Proposition 1 ($k \le 5$ on $\mathbb{Z}$ — First 6-AP-Free Permutation of $\mathbb{Z}$)
Partition $\mathbb{Z} \setminus \{0\}$ into symmetric powers-of-10 annuli:
$$A_i = [10^i, 10^{i+1}), \qquad B_i = -A_i = (-10^{i+1}, -10^i] \qquad (i \ge 0).$$
Let $X_i^*$ be any 3-AP-free permutation of the finite set $A_i \cup B_i$, and set
$$P = 0,\, X_0^*,\, X_1^*,\, X_2^*,\, \dots$$

**Proof of 6-AP-freeness:** Suppose $a_1, \dots, a_6$ is a monotone 6-AP in $P$, and let $a_2 \in X_i^*$. Then $|a_1|, |a_2| < 10^{i+1}$, so $|d| = |a_2 - a_1| < 2 \cdot 10^{i+1}$.
- If $a_3 \in X_i^*$, then $a_4 \notin X_i^*$ (since $X_i^*$ is 3-AP-free). Now $|a_4| < 3 \cdot 10^{i+1}$, $|a_5| < 5 \cdot 10^{i+1}$, $|a_6| < 7 \cdot 10^{i+1} < 10^{i+2}$, forcing $a_4, a_5, a_6$ ALL into $X_{i+1}^*$, contradicting 3-AP-freeness of $X_{i+1}^*$.
- If $a_3 \notin X_i^*$, then similarly $|a_3| < 3 \cdot 10^{i+1}$, $|a_4| < 5 \cdot 10^{i+1}$, $|a_5| < 7 \cdot 10^{i+1}$, forcing $a_3, a_4, a_5 \in X_{i+1}^*$, contradiction.

This established `erdos_195.variants.leq_5_bound` ($k \le 5$), improving the DEGS77 bound $k \le 6$ (7-AP-free). Geneson (2019) also introduced the two-sided symmetric density parameters $\alpha_{\mathbb{Z}}(\ell), \beta_{\mathbb{Z}}(\ell)$ and proved $\beta_{\mathbb{N}}(4) \ge 1/2$, $\alpha_{\mathbb{Z}}(3) \ge 1/2$, $\beta_{\mathbb{Z}}(3) \ge 1/6$, plus analogues for generalized $(r, s)$ progressions.

---

## 2. Geneson (August 2026): *Density Bounds for Permutations Avoiding Monotone Arithmetic Progressions*

`arXiv:2608.12604` (August 2026). This paper closed the last remaining length-4 density parameter on $\mathbb{Z}$ and refuted LeSaulnier–Vijay's 2011 conjecture on $\alpha_{\mathbb{N}}(3)$.

### Main Results
1. **Theorem 1.1 (Disproving LeSaulnier–Vijay's $1/2$ Conjecture):**
   $$\alpha_{\mathbb{N}}(3) \ge \frac{2}{3}, \qquad \alpha_{\mathbb{Z}}(3) \ge \frac{2}{3}.$$
   Constructed by concatenating multi-interval geometric combs $B_k = \bigcup_{j=0}^k [L_k 4^j + M_{k-1}, 2 L_k 4^j]$ (and symmetrically $\pm [L_k 4^j + R_{k-1}, 2 L_k 4^j - R_{k-1}]$ on $\mathbb{Z}$), each ordered 3-AP-freely via the Ardal–Brown–Jungić binary order. On $\mathbb{Z}$, cross-block 3-APs CAN occur, **but** only with their midpoint in the earlier block $T_{k-1}$ and both endpoints in $B_k$ — hence never monotone!
2. **Theorem 1.2 & Corollary 1.3 ($\beta_{\mathbb{Z}}(4) = 1$):**
   For every power of two $m \ge 2$, integer $a \ge 4$, and real $2 + \frac{1}{a} < c < a$, there exists a 4-permutable subset $S_{m,a,c} \subseteq \mathbb{Z}$ with
   $$\underline{d}_{\mathbb{Z}}(S_{m,a,c}) = 1 - \frac{a(c-1)}{2mc(a-1)}.$$
   Letting $m \to \infty$ (with $a, c$ fixed) gives
   $$\alpha_{\mathbb{N}}(\ell) = \beta_{\mathbb{N}}(\ell) = \alpha_{\mathbb{Z}}(\ell) = \beta_{\mathbb{Z}}(\ell) = 1 \qquad (\forall \ell \ge 4).$$

### Exact Construction Achieving $\beta_{\mathbb{Z}}(4) = 1$
Let $\rho_m : \mathbb{Z}/m\mathbb{Z} \to \{0, \dots, m-1\}$ be the least-significant-bit-first binary rank ($0$ before $1$, e.g. $0, 2, 1, 3$ mod $4$), and let $r_i \in \{0, \dots, m-1\}$ satisfy $\rho_m(r_i) = i$. For each stage $s \ge 0$ and $0 \le i < m$, define the **truncated residue blocks**:
$$N_{s,i} = \left\{x < 0 : x \equiv r_i \pmod m,\; a^{2ms + m - i} \le |x| < \frac{a^{2ms + 3m - i}}{c}\right\},$$
$$P_{s,i} = \left\{x > 0 : x \equiv r_i \pmod m,\; a^{2ms + m + 1 + i} \le x < \frac{a^{2ms + 3m + 1 + i}}{c}\right\}.$$
Stage $s$ lists the blocks in **palindromic residue order**:
$$N_{s,0}, N_{s,1}, \dots, N_{s,m-1},\; P_{s,m-1}, P_{s,m-2}, \dots, P_{s,0},$$
ordering each negative block by the ABJ 2-adic order $\prec$ on $(x - r_i)/m$ and each positive block by the **reversed** 2-adic order $\succ$ on $(x - r_i)/m$.

**Why the truncation factor $c > 2 + 1/a$ kills ALL 4-APs:**
- Opposite-order pairing between $N_{s,i}$ (ordered by $\prec$) and $P_{s,i}$ (ordered by $\succ$) plus the 4-AP comparison identity $u \prec u+h \iff u+2h \prec u+3h$ eliminates progressions whose difference $d \not\equiv 0 \pmod m$ and also eliminates progressions crossing between negative and positive blocks!
- The ONLY surviving danger is a progression with $m \mid d$ crossing a **seam** from stage $s$ to stage $s+1$ within the same residue class $r_i \pmod m$. The truncation gap $[a^{f+2m}/c,\, a^{f+2m})$ is wide enough ($c > 2 + 1/a$) that any progression starting in stage $s$ with $a_2$ in stage $s$ cannot jump across the gap to put $a_3$ in stage $s+1$!

### Key Technical Bridge to Ho (2026) and Alex Lopez (2026)
- Geneson's **Lemma 2.2** records the exact 2-adic comparison identity $u \prec u+h \iff u+2h \prec u+3h$, and his **Lemma 5.6** reverses the binary order on one side vs. the other — both directly cited by [[ho-2026-four-ap-free-nat]].
- Removing the truncation ($c = 1$) yields [[alex-lopez-2026-density-one-and-seams]]'s Theorem G (full bijection of $\mathbb{Z}$ avoiding all 4-APs with $2^t \nmid d$); making $m_s = 2^{s+1}$ grow with stage $s$ yields Alex Lopez's Corollary Z1 (a **density-1** 4-AP-free subset of $\mathbb{Z}$!).

## Open Questions & Bridge Hooks

- **The Truncation Seam Barrier:** Geneson's construction achieves $\underline{d}_{\mathbb{Z}}(S) = 1 - \varepsilon$ for every $\varepsilon > 0$ (and Alex Lopez pushes this to density $1$), with the missing set consisting SOLELY of thin "bottom-of-band" seam zones $[a^{f+2m}/c, a^{f+2m})$ inside single mod-$m$ residue classes. Every attempt to re-insert these missing seam elements breaks either the internal 3-AP-freeness or creates seam-crossing 4-APs with $m \mid d$.
- **Bridge to Harmonic/Measure-Theoretic Obstructions:** Because density-1 subsets of $\mathbb{Z}$ ARE 4-AP-free, **no pure Szemerédi / density-increment argument** (which only sees positive-density subsets!) can EVER prove $k = 4$ on $\mathbb{Z}$! Any proof of $k = 4$ MUST crucially use **100% exhaustiveness** (bijectivity on all of $\mathbb{Z}$), i.e., that no density-0 hole can be left behind!
