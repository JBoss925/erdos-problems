---
id: self-similar-block-grammars-l-systems
title: "Self-Similar Block Grammars, Asymmetric Ray Interleaving, and Modular Inflation Systems"
type: bridge
domain: automata-logic
status: open
confidence: medium
author: research-logic-comp
created: 2026-12-22
sources:
  - "J. Geneson, 'Forbidden arithmetic progressions in permutations of subsets of the integers', Discrete Math. 342 (2019), 1489–1491"
  - "S. Adenwalla, 'Avoiding Monotone Arithmetic Progressions in Permutations of Integers', arXiv:2204.07259 (2022)"
  - "T. D. LeSaulnier, S. Vijay, 'On permutations avoiding arithmetic progressions', Discrete Math. 311 (2011), 205–207"
  - "Boon Suan Ho, 'A 4AP-free permutation of the positive integers', arXiv:2609.12780 (Sep 2026)"
tags: [erdos-195, langlands-bridge, l-systems, block-grammars, residue-classes, self-similarity, morphic, interleaving]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Unifies all known k=5 (Adenwalla/Geneson) and N-side k=4 (Ho) constructions under a single formal-grammar / affine-inflation calculus"
  - to: automatic-transducer-bijections-z
    rel: analogous_to
    note: "Extends synchronous finite-state transducers to non-uniform / context-free / L-system block-interleaving grammars with unbounded delay"
  - to: sat-smt-transducer-and-window-synthesis
    rel: bridges
    note: "Defines finite-parameter modular inflation templates (m, schedule, block sizes) for automated SAT/CP-SAT synthesis"
  - to: multiscale-nibbling-hierarchical-random-splitting
    rel: bridges
    note: "Deterministic block grammars serve as the algebraic backbone for randomized multi-scale splitting"
  - to: adenwalla-2022-five-ap-free-z
    rel: inspired_by
    note: "Abstracts Adenwalla's 5-AP-free bijection on Z into a general m-coset affine inflation grammar"
  - to: ho-2026-four-ap-free-nat
    rel: inspired_by
    note: "Uses Ho's 4-AP-free permutation on N to build the 4-stream (E+, E-, O+, O-) interleaving grammar on Z"
  - to: schreier-graph-automata-group-traversals
    rel: bridges
    note: "Connects m-coset affine inflation grammars and 4-stream Ho interleaving to Grigorchuk 1-ended Schreier rays and asynchronous Higman-Thompson V_3 prefix rewriting"
---

# Self-Similar Block Grammars, Asymmetric Ray Interleaving, and Modular Inflation Systems

## Source Object & Known Theorems

All existing positive constructions for monotone-$k$-AP-free permutations of $\mathbb{N}$ and $\mathbb{Z}$ share a single formal-language skeleton — **affine substitution / L-system block grammars**:
1. **DEGS (1977) & Sharma (2009) finite $3$-AP-free grammar:** $\Pi_{2n} = (2 \cdot \Pi_n) \;\Vert\; (2 \cdot \Pi_n - 1)$, a pure length-doubling parity morphism.
2. **LeSaulnier–Vijay (2011):** Constructed an $\omega$-permutation of $\mathbb{N}$ avoiding all monotone $4$-APs with **odd common difference**, by separating parity blocks along a controlled growth schedule.
3. **Geneson (2019) & Adenwalla (2022):** Constructed bijections $f : \mathbb{N} \simeq \mathbb{Z}$ avoiding monotone $6$-APs (Geneson) and monotone **$5$-APs** (Adenwalla) via recursive block-interleaving of residue classes and asymmetric ray scheduling!
4. **Boon Suan Ho (Sep 2026, arXiv:2609.12780):** Resolved Erdős #196 ($\mathbb{N}_0$, $4$-AP-free) using a binary parity-recursive self-similar order where $2x \prec 2y \iff x \prec y \iff 2x+1 \prec 2y+1$ — structurally an **infinite fixed point of a two-branch affine inflation operator**!

In formal language theory, these are **context-free / L-system (D0L / HD0L) tree-unfolding grammars** whose terminal leaves enumerate $\mathbb{Z}$ in order type $\omega$.

---

## Exact Functor / Translation to Erdős #195

### The Affine-Inflation Grammar Functor
Let $m \ge 2$ be a base modulus, and suppose we want to define a bijection $f : \mathbb{N} \simeq \mathbb{Z}$ as the fixed point of an **$m$-adic coset interleaving operator** $\mathcal{I}_{m, \mathcal{S}}$.
- Partition $\mathbb{Z}$ into $m$ residue classes $C_r = m\mathbb{Z} + r$ ($r \in \{0, 1, \dots, m-1\}$).
- Let each coset $C_r$ be internally ordered by the **affine image** of $f$ itself (or its reversal $-f$!):
  $$f_r(n) := m \cdot \varepsilon_r f(n) + r \qquad (\varepsilon_r \in \{+1, -1\}).$$
- Now **interleave** the $m$ infinite streams $f_0, f_1, \dots, f_{m-1}$ according to a **schedule word** $W = w_0 w_1 w_2 \dots \in \{0, 1, \dots, m-1\}^\omega$ in which every letter $r \in \{0, \dots, m-1\}$ occurs **infinitely often** (this single condition guarantees order-type-$\omega$ surjectivity onto $\mathbb{Z}$!).
  More concretely, at step $t = 0, 1, 2, \dots$, emit the next unused element of stream $f_{w_t}$!

### Theorem (Modular Projection & Self-Similarity Reduction)
Let $f$ be the fixed point of an $m$-adic coset interleaving operator with schedule $W$ (provided $f$ is well-defined, i.e., $f(n)$ only depends on earlier values $f(n')$ with $n' < n$, which holds automatically as soon as the first $m$ symbols emit distinct initial anchors and the cumulative count of each $r$ in $W[0..n]$ satisfies $c_r(n) \le n$ with strict inequality after bootstrap!).
Let $(a, a+d, a+2d, a+3d)$ be any monotone $4$-AP in $f$:
1. **Divisible Case ($m \mid d$):** All four terms lie in the SAME coset $C_r$. By self-similarity ($f_r$ is an affine copy of $\pm f$), $(a, a+d, a+2d, a+3d)$ pulls back to a monotone $4$-AP of strictly smaller $|d|$ in $f$! By infinite descent on $|d|$, **no minimal monotone $4$-AP can have $m \mid d$**!
2. **Non-Divisible Case ($m \nmid d$):** The sequence of cosets $(a \bmod m,\, (a+d) \bmod m,\, (a+2d) \bmod m,\, (a+3d) \bmod m)$ is a **non-constant $4$-AP in $\mathbb{Z}/m\mathbb{Z}$**!
   - For $m = 2$: the coset pattern is strictly alternating $(0, 1, 0, 1)$ or $(1, 0, 1, 0)$!
   - For $m = 3$: the coset pattern is $(r, r+1, r+2, r)$ or $(r, r-1, r-2, r)$ — repeating the 1st and 4th residue!
   - For $m = 4$ with $d \equiv 2 \pmod 4$: constant coset (already reduced by $m=2$); with $d$ odd: all 4 distinct cosets $(r, r\pm 1, r\pm 2, r\pm 3)$!

### Why Fixed Periodic Schedules Fail, and Why Growing-Block / Morphic Schedules Are Needed
Suppose $W$ is **strictly periodic** with period $P$ (e.g., $W = (01)^\omega$ for $m = 2$).
- Then $f_0(n) = 2f(n)$ appears at index $2n$ and $f_1(n) = 2f(n)+1$ appears at index $2n+1$, so $T_f(r)$ grows linearly with small slope $c \le 2$ (and in fact $(0, 1, 2, 3)$ or a small odd-$d$ $4$-AP appears immediately!).
- To forbid **alternating $(0, 1, 0, 1)$** monotone $4$-APs when $m = 2$, the schedule $W$ MUST have **growing run-lengths** (a **non-periodic / morphic / L-system schedule**, e.g., runs of $0$s of lengths $L_0, L_2, L_4, \dots$ alternating with runs of $1$s of lengths $L_1, L_3, L_5, \dots$)!
- **Crucial Asymmetric Ray Innovation for $\mathbb{Z}$:** In $\mathbb{Z}$, each coset $C_r$ has TWO rays ($+\infty$ and $-\infty$). Instead of a single self-similar stream per coset, an **asymmetric $2m$-stream grammar** splits each coset into **positive** and **negative** halves (or uses **twisted sign flips** $\varepsilon_r = -1$ on selected cosets!), allowing the positive ray of $C_0$ to race ahead of the negative ray of $C_1$!
  Specifically, consider a **4-stream grammar** partitioning $\mathbb{Z} = E_+ \sqcup E_- \sqcup O_+ \sqcup O_-$ (even positive, even negative, odd positive, odd negative) where each stream is internally $4$-AP-free (using Boon Suan Ho's 2026 permutation of $\mathbb{N}_0$!) and only **inter-stream crossing $4$-APs** need to be killed by the schedule $W \in \{E_+, E_-, O_+, O_-\}^\omega$!!

**STOP AND EXAMINE THAT 4-STREAM GRAMMAR!**
Let $\pi_{\mathrm{Ho}} : \mathbb{N}_0 \simeq \mathbb{N}_0$ be Boon Suan Ho's Sep 2026 monotone-$4$-AP-free permutation!
Define the 4 streams:
- $E_+(n) = 2\pi_{\mathrm{Ho}}(n)$,
- $O_+(n) = 2\pi_{\mathrm{Ho}}(n) + 1$,
- $E_-(n) = -2\pi_{\mathrm{Ho}}(n) - 2$,
- $O_-(n) = -2\pi_{\mathrm{Ho}}(n) - 1$.
Every individual stream is **ALREADY PROVABLY MONOTONE-$4$-AP-FREE**!
Any monotone $4$-AP in ANY interleaving $W \in \{E_+, E_-, O_+, O_-\}^\omega$ MUST cross between at least two streams:
- Either an **odd-$d$ crossing** (alternating $E \leftrightarrow O$),
- Or a **sign-crossing even-$d$ $4$-AP** ($E_- \leftrightarrow E_+$ or $O_- \leftrightarrow O_+$)!
This reduces Erdős #195 (for this entire ansatz!) to a pure **combinatorics-on-words / scheduling problem** on $W \in \{E_+, E_-, O_+, O_-\}^\omega$!

---

## Testable Prediction or Prototype Experiment

1. **4-Stream Ho-Interleaving Experiment (Python + SAT, Phase 2):**
   - Implement Boon Suan Ho's exact $\pi_{\mathrm{Ho}}$ (from arXiv:2609.12780) up to $N = 10{,}000$.
   - Search (via SAT / beam search / morphic schedules $W$) for an interleaving schedule $W \in \{E_+, E_-, O_+, O_-\}^L$ of length $L = 200, 500, 2000$ that avoids ALL crossing monotone $4$-APs while advancing all 4 streams!
   - Also test **3-coset / 6-stream** ($m = 3$, $\pm$) and **twisted-sign** ($\varepsilon_1 = -1$) self-similar fixed points!
2. **Self-Similar Fixed-Point Finder:** Search over $m \in \{2, 3, 4, 5\}$ and block-size growth laws $L_k = \lfloor \alpha \cdot \beta^k \rfloor$ ($\beta \in (1, 10]$) for the longest prefix before the first monotone $4$-AP appears; record whether the first $4$-AP is always odd-$d$ or sign-crossing!

---

## Failure Modes / Obstructions

- **Ho-Stream Internal 3-AP Leakage:** Even though $E_+, E_-, O_+, O_-$ are each $4$-AP-free, EACH stream MUST contain infinitely many monotone $3$-APs (by DEGS 1977). By the **Closed-3-AP Prefix Law** ([[forced-precedence-digraph-and-potential]]), whenever a decreasing $3$-AP $(a, a-d, a-2d)$ inside $E_+$ has $a - 3d \in E_-$, the schedule $W$ MUST have ALREADY emitted $a - 3d$ from $E_-$ BEFORE $E_+$ emits $a - 2d$! That creates a tight **synchronization inequality** coupling the clock of $E_-$ to the clock of $E_+$ — which could either guide the exact schedule $W$ OR prove that no schedule $W$ for raw $\pi_{\mathrm{Ho}}$ exists!
- **Synchronization Deadlock:** If $E_+$ demands $E_-$ be ahead at scale $r$ AND $E_-$ simultaneously demands $E_+$ be ahead at scale $r$, the 4-stream ansatz deadlocks — which would itself be a major structural theorem (proving you CANNOT build a $4$-AP-free $\mathbb{Z}$ bijection by simply interleaving independent $\mathbb{N}$-bijections!).

---

## Open Questions & Bridge Hooks

- **To [[forced-precedence-digraph-and-potential]]:** Compute the exact cross-stream synchronization graph between $E_+$ and $E_-$ induced by decreasing $3$-APs in $\pi_{\mathrm{Ho}}$ whose 4th term crosses $0$!
- **To [[sat-smt-transducer-and-window-synthesis]]:** Express the $m$-coset schedule $W$ directly as Boolean decision variables in CP-SAT / CaDiCaL (far fewer variables than arbitrary permutations on $[-R, R]$!).
- **To [[multiscale-nibbling-hierarchical-random-splitting]]:** Can we randomize the internal permutations inside each coset block (instead of fixing $\pi_{\mathrm{Ho}}$) to break the synchronization deadlock between $E_+$ and $E_-$?
