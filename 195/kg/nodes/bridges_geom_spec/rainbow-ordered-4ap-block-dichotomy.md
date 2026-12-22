---
id: rainbow-ordered-4ap-block-dichotomy
title: "Block-Partition Dichotomy: Kelley–Meka / Green–Tao Internal Bounds vs. Ordered Rainbow 4-APs"
type: hypothesis
domain: additive-combinatorics
status: open
confidence: high
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/2302.05537"
  - "https://arxiv.org/abs/1705.01703"
  - "https://doi.org/10.1017/S096354830300580X"
  - "https://doi.org/10.37236/1836"
tags: [erdos-195, langlands-bridge, rainbow-ap, kelley-meka, behrend, rankin, block-closure]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Reduces monotone 4-AP avoidance across finite prefixes to a 3-block closure inequality and ordered rainbow 4-AP avoidance"
  - to: discrete-radon-xray-switching-bridge
    rel: analogous_to
    note: "Avoiding strictly ordered rainbow 4-APs across 4 time slices is identical to vanishing of the 4-slice Radon transform R_4"
  - to: flag-algebra-sdp-rank-certificates
    rel: bridges
    note: "The 3-block finite-prefix closure constraint generates exact linear and SDP inequalities bounding Martini's rank ratio T(r)/r"
---

# Block-Partition Dichotomy: Kelley–Meka / Green–Tao Internal Bounds vs. Ordered Rainbow 4-APs

## Source Object & Known Theorems

1. **Behrend (1946) & Rankin (1961):** Dense 3-AP-free and 4-AP-free sets satisfy $r_3(N), r_4(N) \ge N \exp(-C\sqrt{\log N})$ (notably, the 4-AP lower bound has the same $\sqrt{\log N}$ exponent as 3-APs; faster growth only begins at $k = 5$).
2. **Kelley–Meka (2023) & Bloom–Sisask (2023):** Every 3-AP-free subset of $[N]$ satisfies $r_3(N) \le N \exp(-c(\log N)^\beta)$ ($\beta = 1/12 \to 1/9 \to 1/6$).
3. **Green–Tao (2017):** Every 4-AP-free subset of $[N]$ satisfies $r_4(N) \le N / (\log N)^c$.
4. **Rainbow Arithmetic Progressions (Jungić–Licht(Fox)–Mahdian–Nešetřil–Radoičić, 2003; Axenovich–Fon-Der-Flaass, 2004/2005; Conlon–Fox–Sudakov):** Let $T_k$ be the minimum number of equinumerous colors on $[tn]$ forcing a rainbow $k$-AP. Then $T_3 = 3$ (sharp density $(n+4)/6$ proved by Axenovich–Fon-Der-Flaass), $T_k = \Theta(k^2 \log k)$ asymptotically, rainbow-free equinumerous $k$-colorings exist for $k \ge 5$, and **$k = 4$ is the notoriously sharp borderline case**!

---

## Exact Functor / Translation to Erdős #195

### 1. The Finite-Block vs. Co-Finite-Tail Decomposition (Order-Type-$\omega$ Amplification!)

Split $\mathbb{N}$ into $m$ blocks $I_1 < I_2 < \dots < I_m$ and pull back to $\mathbb{Z}$ via $B_j = f(I_j)$. A monotone 4-AP in $f$ corresponds to a 4-AP $(a, a+d, a+2d, a+3d)$ whose block signature $(i_0, i_1, i_2, i_3)$ satisfies $i_0 \le i_1 \le i_2 \le i_3$ (or reverse) with internal monotonicity whenever adjacent indices coincide.

Crucially, in **Erdős #195**, we have an **order-type-$\omega$ asymmetry** that classical rainbow-AP theory lacks: take **THREE finite time blocks plus ONE co-finite tail of density $1$**:
$$B_1 = f([0, T_1)), \quad B_2 = f([T_1, T_2)), \quad B_3 = f([T_2, T_3)), \quad B_4 = \mathbb{Z} \setminus (B_1 \cup B_2 \cup B_3).$$
Define the **Ordered 3-AP Extension Operator**:
$$\Phi(B_1, B_2, B_3) := \bigl\{3b - 2a \in \mathbb{Z} : a \in B_1,\; b \in B_2,\; 2b - a \in B_3\bigr\}.$$
Because every element of $B_4$ appears **after** $T_3$, ANY $y_4 \in \Phi(B_1, B_2, B_3) \cap B_4$ IMMEDIATELY creates a monotone 4-AP $(a, b, 2b-a, 3b-2a)$!

**Exact 3-Block Closure Law (Necessary Condition for #195):** *For EVERY monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ and EVERY triple of time cuts $0 < T_1 < T_2 < T_3$,*
$$\Phi(B_1, B_2, B_3) \;\subseteq\; B_1 \cup B_2 \cup B_3 = P_{T_3}.$$
*Symmetrically, applying the same reasoning to $(a, a+d, a+2d)$ with $a+2d \in B_1, a+d \in B_2, a \in B_3$ (decreasing direction) yields $\Phi(B_1, B_2, B_3)$ over BOTH signs $d > 0$ and $d < 0$ simultaneously!*

### 2. The Block-Size Dichotomy (Internal vs. Cross-Block Squeeze)

Now choose $T_3 = T_f(r)$ (so $P_{T_3} = B_1 \cup B_2 \cup B_3 \supseteq [-r, r]$) and partition $P_{T_3}$ into $m$ blocks $B_1, \dots, B_m$:
- **Small-$m$ Regime ($m$ bounded):** Each block $B_j$ captures density $\ge \frac{1}{m} \frac{2r+1}{T_3}$ inside $[-r, r]$. By **Green–Tao ($r_4$)** and **Kelley–Meka ($r_3$)**, each $B_j$ contains $\gg_m r^2$ internal 3-APs and 4-APs (forcing $f|_{B_j}$ to aggressively scramble every internal 4-AP), while the 3-block closure law $\Phi(B_i, B_j, B_k) \subseteq P_{T_3}$ traps ALL cross-block 3-AP continuations inside $P_{T_3}$!
- **Large-$m$ Regime ($m \sim r^\alpha$):** Blocks become tiny (potentially 3-AP-free individually, dodging Kelley–Meka internally), **BUT** now almost EVERY 4-AP $(a, a+d, a+2d, a+3d)$ in $[-r, r]$ is **rainbow** (4 distinct blocks!), and $\frac{2}{4!} = \frac{1}{12}$ of random rainbow signatures are monotone! Avoiding all $\binom{m}{4}$ ordered rainbow 4-APs forces massive correlation between block indices and arithmetic residues!

### 3. Why $k = 4$ Sits on the Exact Rainbow/Closure Razor's Edge

Notice how a single 3-block partition can vacuously dodge $\Phi(B_1, B_2, B_3)$ via **parity**: if $B_1 \subset 2\mathbb{Z}$ and $B_2, B_3 \subset 2\mathbb{Z}+1$, then $a \in B_1, b \in B_2 \implies 2b - a \in 2\mathbb{Z}$, which is **disjoint from $B_3$**, making $\Phi(B_1, B_2, B_3) = \emptyset$!
- For $k = 5$ (Adenwalla 2022), parity splitting PLUS binary recursion separates the $4$-block extension operator $\Phi_4(B_1, B_2, B_3, B_4)$ cleanly across all scales.
- For $k = 4$, **every** parity choice forces at least one coset ($2\mathbb{Z}$ or $2\mathbb{Z}+1$) to contain $\ge 2$ of the blocks $(B_1, B_2, B_3)$, and once we take $m = 5$ blocks, pigeonhole forces $3$ blocks to share the same parity — **re-activating $\Phi$ inside a single coset**!

---

## Testable Prediction or Prototype Experiment

1. **Optimal 3-Block Closure Extremizer (ILP / SAT):** Fix $r \in \{10, 15, 20, 25, 30\}$. Find three disjoint finite subsets $B_1, B_2, B_3 \subset \mathbb{Z}$ minimizing $|B_1 \cup B_2 \cup B_3|$ subject to:
   - $[-r, r] \subseteq B_1 \cup B_2 \cup B_3$,
   - $\Phi(B_1, B_2, B_3) \subseteq B_1 \cup B_2 \cup B_3$,
   - $|B_1|, |B_2|, |B_3|$ balanced (say $\ge \frac{1}{4}|P|$ each, or enforcing the closure simultaneously for $m = 4, 5$ blocks $B_1, \dots, B_m$!).
2. **Prediction:** Compare the minimum ratio $|P|/r$ of the pure $m$-block closure relaxation against Martini's $3.6563$! Test whether $m = 5$ or $m = 6$ nested blocks (which defeat the single-parity vacuum escape!) already force $|P|/r > 4.0$!

---

## Failure Modes & Obstructions

- **Single-Split Parity Vacuum:** As shown above, for $m = 3$ blocks alone, placing $B_1 \subset 2\mathbb{Z}$ and $B_2, B_3 \subset 2\mathbb{Z}+1$ makes $\Phi(B_1, B_2, B_3) = \emptyset$ with $|P| = 2r+1$! Thus any non-trivial bound MUST use either $m \ge 5$ blocks (or pair closure with **internal** 3-AP/4-AP constraints inside $B_1, B_2, B_3$).
- **Non-Monotone Rainbow Allowance:** Avoiding ordered rainbow 4-APs $(i_0 < i_1 < i_2 < i_3)$ is strictly weaker than avoiding *all* rainbow 4-APs (allowing $(1, 3, 2, 4)$), so classical rainbow-AP thresholds $T_4$ do not apply verbatim without an ordered strengthening.

---

## Open Questions & Bridge Hooks

- **Ordered Rainbow 4-AP Threshold:** What is the minimum $m$ such that EVERY equinumerous $m$-coloring of $[mn]$ (with no single-color 4-APs, or with 4-AP-free internal order) contains a strictly monotone rainbow 4-AP $i_0 < i_1 < i_2 < i_3$?
- **Automated Dual Certificates:** Converting the $m$-block closure law into a scale-invariant LP/SDP is developed in [[flag-algebra-sdp-rank-certificates]].
