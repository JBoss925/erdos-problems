---
id: lopez-sanz-2026-finite-cut-packing
title: "López Sanz (Dec 22, 2026): Packing Progressions Across a Finite Cut (t + rho >= r/2000)"
type: theorem
domain: additive-combinatorics
status: proven
confidence: medium
author: research-lit
created: 2026-12-22
sources:
  - "https://erdosproblemaday.com/submission/6vttne"
  - "https://github.com/llopez-s/erdos-195-finite-cuts/blob/117e86e34bdf0d7450e4880d80aade58e8456172/note.md"
tags: [erdos-195, finite-cut, packing-bound, parity-rigidity, binary-tree-amplification, polynomial-cover-time]
edges:
  - to: erdos-195-problem
    rel: implies
    note: "Proves a uniform finite-window tradeoff: any hypothetical 4-AP-free listing with polynomial T(r) must contain Omega(r) disjoint tail 3-APs in a polynomial window after every large cut"
  - to: marquez-2026-two-ray-no-cross
    rel: depends_on
    note: "Quantifies Marquez's RigidTail and LocalTail obstructions into a uniform finite polynomial-window inequality controlled solely by prefix length m"
  - to: martini-2026-rank-growth-bounds
    rel: analogous_to
    note: "Connects cover-time T(r) to tail 3-AP packing density in [-T(r)^{100}, T(r)^{100}]"
  - to: degs-1977-classical-foundations
    rel: depends_on
    note: "Uses Sharma (2009) intact-interval parity rigidity and Goh-Zhao cyclic rigidity to force 2-adic tree ordering on holes-deleted windows"
---

# Lidia López Sanz (Dec 22, 2026): Packing Progressions Across a Finite Cut

**Citation:** Lidia López Sanz, *Packing progressions across a finite cut in Erdős problem 195*, `erdosproblemaday.com/submission/6vttne` (Dec 22, 2026; `github.com/llopez-s/erdos-195-finite-cuts`). *(Verification status on epad: `UNVERIFIED` — script checks match `CHECKS.txt` across 437,752 interior tests and 300 exact rational tree tests, but the written proof itself has not yet been independently refereed or Lean-formalized; hence confidence is recorded as `medium`.)*

## Exact Statement of the Finite Cut Theorem

Let $P$ be **any** word of $m$ distinct integers covering $[-r, r]$ ($r \ge 1$; values in $P$ may be arbitrarily large and need not be 4-AP-free or extendable). Append **any** linear order (the *tail*) of the unused integers in the polynomial window $[-m^{100}, m^{100}] \setminus P$.

Let $k$ be the least power of two $\ge 100 \ln(4m/r)$. Take **any** interval $I$ of $6k$ consecutive integers inside $[-r, r]$, and let $t$ be the first position in $P$ by which all of $I$ has appeared. Form a 3-uniform hypergraph $\mathcal{H}$ of triples:
1. All ordered **tail 3-APs** $\{u, v, w\}$ inside the tail;
2. For every **crossing 4-AP** $(a, b, c, d)$ with $a \in I$, $b \in P$ after position $t$, and $c, d$ in the tail in that order, include the triple $\{b, c, d\}$.

Let $\rho$ be the minimum hitting set (transversal) size of $\mathcal{H}$, $\mu$ its maximum matching (pairwise disjoint triples) size, and $\tau, \nu_I$ the separate matching numbers of type-(1) tail 3-APs and type-(2) crossings.

**Theorem (López Sanz, Dec 2026).**
$$\frac{r}{2000} \;\le\; t + \rho \;\le\; t + 3\mu \;\le\; t + 3\tau + 3\nu_I.$$

## Sharp Consequences for Erdős Problem #195

1. **Linearly Many Disjoint Tail 3-APs Under Polynomial Cover Time:**
   For any hypothetical 4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$, set $m = T(r) = \max_{|z| \le r} f^{-1}(z) + 1$ and $I = [-3k, 3k-1]$. Since no crossing 4-AP exists ($\nu_I = 0$), every 4-AP-free continuation in $[-m^{100}, m^{100}] \setminus P$ satisfies
   $$\tau \;\ge\; \frac{r/2000 - T(3k)}{3}.$$
   In particular, if $T(r) = O(r^A)$ for any fixed $A \ge 1$, then $k = O(\log r)$, $T(3k) = O((\log r)^A) = o(r)$, and the listing after cut $T(r)$ MUST contain **$\Omega(r)$ pairwise disjoint ordered 3-APs** whose entries ALL lie inside $[-T(r)^{100}, T(r)^{100}]$!
2. **Quadratic Crossing Alternative (Sharpness):**
   If $P$ lists $[-r, r]$ with the central core $[-u, u]$ ($u = \lfloor r/10000 \rfloor$) first ($m = 2r+1, k = 256$), then every continuation has EITHER $\ge r/24000$ disjoint tail 3-APs (attained by listing $r < |x| \le 5r$ in decreasing $|x|$ order before a 2-adic tail: $\nu_I = 0, \tau = \Theta(r)$) OR $\Theta(r^2)$ distinct crossing 4-APs (attained by a pure 2-adic tail: $\tau = 0, \Theta(r^2)$ crossings)!

## Proof Architecture (Three High-Leverage Ingredients)

1. **Holes-Tolerant 2-Adic Rigidity via Prime-Progression CRT Bridge (§1):**
   Delete at most $2m$ points ($P \cup X$, where $X$ is the tail part of a minimum hitting set) from $[-m^{100}, m^{100}]$, leaving a 3-AP-free linear order on the survivors. An intact interval of length $100 H m^3$ fixes the parity orientation at every dyadic split up to modulus $H \in (2B, 4B]$ ($B = 10 m^{81}$). For each surviving central point $x \in [-B, B]$, pick a fresh odd prime $q_x \in (m^2, m^3)$ (by elementary central binomial bounds on $\pi(m^3)$) whose progression $x + q_x\mathbb{Z}$ misses ALL $2m$ deletions! Using CRT on $(q_x, q_y, H)$ transfers intact-interval Sharma rigidity to $[-B, B]$, showing that at every dyadic split $< k$, all "early-child" survivors precede all "late-child" survivors with **at most ONE exceptional pair**!
2. **Weighted Multiplicity Counting with Congruence Anchors (§2):**
   Weight each integer $b$ by $w(b) = (1 + |b|/m)^{-1/40}$, and let $W_i = N_i + X_i$ be the total weight of prefix + deleted tail points in leaf $i \pmod k$. At any dyadic split with late child $E$ ($s = k/(2p)$ leaves) and early leaf $i$, each unmarked $b \in E$ has **six** anchors $a \in I$ with $a \equiv 2b - i \pmod k$ pushing $c = 2b - a$ into leaf $i$ and $d = 3b - 2a$ into $E$. Counting collisions (at most $3s$ anchors per $c$, at most $2$ per $d$, plus $1$ exceptional pair) yields the amplification inequality with $\beta = 6/5$:
   $$W_i \;\ge\; \beta\,\overline{W}_E - D_E, \qquad D_E = \frac{2(A_E + X_E + 2)}{s}.$$
3. **Doubly-Exponential Binary-Tree Amplification (§3):**
   Iterating down the binary tree via $F_0 = 1$, $F_{j+1} = F_j(1 + \beta F_j)/2$ gives $\log F_j \ge 2^j / 50$ for $j \ge 4$ (quadratic growth $0.6 F_{j+1} \ge (0.6 F_j)^2$!). Across $\log_2 k$ levels, the root weight is forced to exceed
   $$W_{\mathrm{root}} \ge \frac{r}{2} \exp\!\left(\frac{3k}{200}\right) \ge \frac{r}{2}\left(\frac{4m}{r}\right)^{3/2} > 2m,$$
   contradicting $W_{\mathrm{root}} \le m + |X| \le 2m$!

## Open Questions & Bridge Hooks

- **Why the Proof Only Rules Out 3-AP-Free Tails (Not $k = 3$):** The binary-tree blowup is triggered because deleting $\rho < r/2000$ points leaves a 3-AP-free tail. In an actual 4-AP-free bijection (if $k=3$), the tail simply has $\tau = \Omega(r)$ disjoint 3-APs (each pre-defused earlier in the tail!), just as Ho's $\mathbb{N}_0$-permutation has plenty of pre-defused 3-APs in its tail!
- **Bridge Hook (Recursive / Iterated Cuts):** López Sanz's theorem shows that ANY polynomial-cover-time 4-AP-free bijection must pack $\Omega(r)$ disjoint 3-APs into the tail immediately after cut $T(r)$, AND EVERY ONE of those $\Omega(r)$ tail 3-APs $(u, v, w)$ MUST have its 4th term $2w - v$ **pre-defused BEFORE $w$**! Can that pre-defusal demand on $\Omega(r)$ disjoint tail 3-APs be fed *back* into Martini's credit telescoping ([[martini-2026-rank-growth-bounds]]) to force super-polynomial $T(r)$ — or iterated across cuts to force a crossing contradiction?
