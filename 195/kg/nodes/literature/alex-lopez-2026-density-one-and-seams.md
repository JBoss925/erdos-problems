---
id: alex-lopez-2026-density-one-and-seams
title: "Alex Lopez (Nov 2026, Lean 4): 2-Adic Valuation Ladder on Z, Density-1 4-AP-Free Subset (Corollary Z1), and Lag-Ratio Bounds"
type: construction
domain: additive-combinatorics
status: formalized
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://github.com/Alex-lop/erdos-195-197-paper"
  - "https://github.com/Alex-lop/erdos-195-valuation-bands"
  - "https://github.com/Alex-lop/erdos-195-odd-difference"
  - "https://github.com/Alex-lop/erdos-195-difference-not-div-4"
tags: [erdos-195, lean4, density-one, 2-adic-bands, seams, lag-ratio, restricted-difference]
edges:
  - to: erdos-195-problem
    rel: analogous_to
    note: "Achieves a Lean-verified density-1 subset of Z with a 4-AP-free omega-listing (Corollary Z1) and a full Z-listing with only finitely many 4-APs per 2-adic valuation"
  - to: geneson-2019-and-2026-density-bounds
    rel: depends_on
    note: "Upgrades Geneson (Aug 2026) beta_Z(4) = 1 from density 1 - eps to exact density 1 by growing the modulus m_s = 2^{s+1} with stage s"
  - to: lesaulnier-vijay-2011-and-hegarty-2004
    rel: inspired_by
    note: "Lifts LeSaulnier-Vijay's odd-difference 4-AP avoidance from N to Z (Theorem 1)"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: analogous_to
    note: "Roma-Shem Theorem C upgrades Lopez's Lean lag-ratio obstruction lambda < 2 to lambda = 2 (while Lopez gives SAT-certified lambda <= 9/2 on [-140, 140])"
---

# Alex Lopez (Nov 2026, Lean 4): Valuation Ladder, Density-1 4-AP-Free Subset of $\mathbb{Z}$, and Seam Obstructions

**Citation:** Alex Lopez, *Monotone arithmetic progressions in lists of the integers: Partial results on Erdős problems #195 and #197*, `github.com/Alex-lop/erdos-195-197-paper` (Nov 12, 2026; Lean 4 verified across eight public repositories, including `erdos-195-odd-difference`, `erdos-195-difference-not-div-4`, and `erdos-195-valuation-bands`).

## 1. The 2-Adic Valuation Ladder on $\mathbb{Z}$ (All Lean 4 Verified)

Lopez builds an ascending ladder of explicit one-sided bijections $\mathbb{N} \simeq \mathbb{Z}$ eliminating progressively larger classes of monotone 4-APs:

| Theorem | Construction | Monotone 4-APs Eliminated on $\mathbb{Z}$ | Verification |
|---|---|---|---|
| **Theorem 1** | Key order: key $|x|/4$ if ($x>0$ even or $x<0$ odd), else $|x|$ | **All odd common differences $d$** (lifts LeSaulnier–Vijay 2011 to $\mathbb{Z}$) | Lean 4 |
| **Theorem 2** | Reflection merge: list odds via Thm 1; before each odd $y$, insert evens symmetrically about $y$ | **All $d$ with $4 \nmid d$** | Lean 4 |
| **Theorem G** | Geneson (2026) bands with fixed modulus $m = 2^t$, base $3$, NO truncation ($c = 1$) | **All $d$ with $2^t \nmid d$** (for any fixed $t \ge 1$) | Lean 4 |
| **Theorem H** | Growing-modulus bands: base $3$, stage-$s$ modulus **$m_s = 2^{s+1}$** | **For EVERY $v \ge 0$, only FINITELY MANY monotone 4-APs have $\nu_2(d) = v$!** | Lean 4 |
| **Corollary Z1** | Delete the density-0 "bottom zone" (within factor $7/3$ of band bottom) from Thm H | **ALL monotone 4-APs on a subset $S \subset \mathbb{Z}$ of EXACT DENSITY 1!** | **Lean 4** |

### Exact Mechanism of Theorem H and Corollary Z1 (Breaking the $1 - \varepsilon$ Barrier!)
Recall that [[geneson-2019-and-2026-density-bounds]] (`arXiv:2608.12604`) constructed 4-AP-free subsets $S_{m,a,c} \subset \mathbb{Z}$ with lower density $1 - O(1/m)$ for every fixed power of two $m$, explicitly remarking that his fixed-$m$ construction does not produce a single set of lower density $1$.

Alex Lopez achieved **exact natural density $1$** ($\lim_{n \to \infty} |S \cap [-n, n]| / (2n + 1) = 1$) in Lean 4:
1. Fix base $a = 3$ (exceeding $1 + \sqrt{2}$ so separation lemmas hold between stages) and let the 2-adic modulus **grow with the stage**: $m_s = 2^{t_s}$ with $t_s = s + 1$.
2. At stage $s$, list negative integers in the stage's magnitude band in 2-adic order, followed by positive integers in reversed 2-adic order, with residue-dependent power-of-3 band endpoints.
3. Because binary digit $j = \nu_2(d)$ alternates along any AP, two consecutive steps cannot both match the band's 2-adic direction; separation forces every monotone 4-AP to include a **seam step** jumping from stage $s$ to stage $s+1$ inside a *single* residue class modulo $m_{s+1} = 2^{s+2}$.
4. Therefore every monotone 4-AP in the Theorem H bijection satisfies $2^{s+2} \mid d$ (so each fixed $\nu_2(d) = v$ can only occur at stages $s \le v - 2$ — finitely many times!), AND its seam landing point lies inside the thin **bottom zone** (within factor $7/3$ of the lower band edge of a single mod-$m_{s+1}$ residue class).
5. Deleting the union of all bottom zones removes a set of **asymptotic density $0$** (since $m_s = 2^{s+1} \to \infty$!) and leaves a **density-1 subset $S \subset \mathbb{Z}$** whose induced $\omega$-listing is **100% monotone 4-AP-free**!

## 2. Pairwise Lag-Ratio Obstructions

Define the **pointwise pairwise lag ratio** of a bijection $f : \mathbb{N} \simeq \mathbb{Z}$: say $f$ has lag ratio $\lambda$ if there exists $C \ge 0$ such that
$$f^{-1}(y) < f^{-1}(x) \implies |y| \le \lambda |x| + C.$$
- **Lean 4 Theorem:** No monotone 4-AP-free listing of $\mathbb{Z}$ (or $\mathbb{N}$) can have lag ratio $\lambda < 2$. *(Upgraded to $\lambda = 2$ in Lean 4 by [[roma-shem-2026-balanced-sign-shape-reduction]] Theorem C!)*
- **SAT-Certified Obstruction on $[-140, 140]$:** No 4-AP-free listing of $\mathbb{Z}$ can satisfy $\lambda \le 9/2$ (even restricted to same-sign pairs).
- **Important Distinction from Martini's $T(r)/r$:** Pointwise lag ratio $\lambda$ is strictly stronger than macroscopic cover-time ratio $T(r)/r$ ([[martini-2026-rank-growth-bounds]]); a listing can emit sparse huge outliers (giving $\lambda = \infty$) while still keeping $T(r)/r$ bounded!

## Open Questions & Bridge Hooks

- **The Seam-Closing Chasm:** Corollary Z1 is arguably the sharpest constructive benchmark on the $k = 3$ side of Erdős #195: we can ALREADY list **100% density** of $\mathbb{Z}$ without a single monotone 4-AP, AND we can list **all** of $\mathbb{Z}$ with only finitely many 4-APs at each 2-adic valuation $\nu_2(d)$! Yet Lopez shows that reinserting the density-0 bottom zones into the same band layout fails by certified SAT obstructions.
- **Bridge to Analytic / Ergodic Ramsey Theory:** Because a **density-1** subset of $\mathbb{Z}$ admits a 4-AP-free $\omega$-listing, any Szemerédi-style, Furstenberg-ergodic, or Fourier-analytic proof of $k = 4$ that only relies on positive upper density (or even density $1 - o(1)$!) is **provably doomed to fail**! Any valid proof of $k = 4$ MUST exploit the **exact completeness** of $\mathbb{Z}$ (no missing density-0 seam set allowed). Conversely, if $k = 3$ is true, the missing piece is an inductive "seam-splicing" repair mechanism (analogous to Ho's odd-defuser barrier, but operating across both signs!).
