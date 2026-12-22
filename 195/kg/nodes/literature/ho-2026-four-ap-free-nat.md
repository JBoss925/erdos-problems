---
id: ho-2026-four-ap-free-nat
title: "Ho (Sep 2026, arXiv:2609.12780): A 4AP-Free Permutation of the Positive Integers (Solving Erdős #196)"
type: construction
domain: additive-combinatorics
status: formalized
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/2609.12780"
  - "https://github.com/boonsuan/4ap"
  - "https://github.com/lkruer/conjectures/blob/main/problems/erdos-196/lean/Erdos196.lean"
tags: [erdos-195, erdos-196, breakthrough-2026, safe-completion, 2-adic-order, lean4, boon-suan-ho]
edges:
  - to: erdos-195-problem
    rel: analogous_to
    note: "Resolves the N-twin (Erdos #196) by constructing a 4-AP-free bijection N -> N (k(N) = 3), leaving Z (#195) as the sole open frontier"
  - to: chaotic-orders-abj-hirose-saito-karolyi-komjath
    rel: depends_on
    note: "Uses dual of ABJ binary chaotic order and the 4-AP comparison identity a < b <=> c < d"
  - to: rosales-2026-safe-completion-obstructions
    rel: obstructs
    note: "Rosales proves exact obstructions (Theorems 1 and 3) showing Ho's safe-completion framework stalls on Z"
  - to: feingold-2026-automatic-orders-and-ho-obstructions
    rel: obstructs
    note: "Feingold proves no 4-AP-free bijection N -> Z can restrict on any half-line c + eps*N_0 to Ho's permutation"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: inspired_by
    note: "Roma-Shem adapts the Kohlmeyer-Kruer / Ho saturation method to Z to eliminate every 4-AP except balanced (-,-,+,+) progressions"
---

# Ho (Sep 2026, `arXiv:2609.12780`): Solving Erdős Problem #196 on $\mathbb{N}$

**Citation:** Boon Suan Ho, *A 4AP-free permutation of the positive integers*, `arXiv:2609.12780` (September 11, 2026). Lean 4 formalization: `github.com/boonsuan/4ap`. Independent constructions and Lean 4 formalizations were given shortly afterwards by **Kohlmeyer–Kruer** (`lkruer/conjectures`, verified against DeepMind's official `FormalConjectures/ErdosProblems/196.lean` by Roma-Shem) and pseudonymously in `coleski/erdos196`.

## Exact Direction of the Breakthrough

**Theorem (Ho 2026).** *There exists an explicit, computable bijection $\pi : \mathbb{N}_0 \to \mathbb{N}_0$ (and hence $\mathbb{N} \to \mathbb{N}$ by shifting $+1$) containing **NO** monotone 4-term arithmetic progression $a, a+r, a+2r, a+3r$ ($r \in \mathbb{Z} \setminus \{0\}$) as a subsequence.*

Thus **Erdős Problem #196 is resolved in the NEGATIVE**: not every permutation of $\mathbb{N}$ contains a monotone 4-AP, i.e., **$k(\mathbb{N}) = 3$**. This makes [[erdos-195-problem]] ($k(\mathbb{Z}) \in \{3, 4\}$) starkly sharper: any proof of $k(\mathbb{Z}) = 4$ MUST exploit the two-endedness of $\mathbb{Z}$ (having no lower boundary at $0$)!

## Exact Construction & Proof

### 1. The Reverse-Colex 2-Adic Order $\triangleleft_2$ on $\mathbb{N}_0$
For distinct $m, n \in \mathbb{N}_0$ in binary, let $k = \nu_2(m - n)$ be the smallest bit index where $m_k \neq n_k$, and set:
$$m \triangleleft_2 n \iff m_k > n_k \qquad (\text{i.e., } m_k = 1,\, n_k = 0).$$
On $\{0, \dots, 7\}$, $\triangleleft_2$ is $7 \triangleleft_2 3 \triangleleft_2 5 \triangleleft_2 1 \triangleleft_2 6 \triangleleft_2 2 \triangleleft_2 4 \triangleleft_2 0$. Key properties:
- All **odd** numbers precede all **even** numbers.
- **Self-similarity:** $2x \triangleleft_2 2y \iff x \triangleleft_2 y \iff 2x+1 \triangleleft_2 2y+1$.
- **$0$ is the greatest element** of $(\mathbb{N}_0, \triangleleft_2)$.
- **3-AP-free** and satisfies the **4-AP comparison identity**: for any 4-AP $(a, b, c, d)$, $a \triangleleft_2 b \iff c \triangleleft_2 d$.

### 2. Safe Completions
For a finite duplicate-free word $P$ over $\mathbb{N}_0$, define its **completion** $\mathcal{C}(P)$ as the total order on $\mathbb{N}_0$ placing $P$ first, followed by $\mathbb{N}_0 \setminus P$ in $\triangleleft_2$-order. Call $P$ **safe** if $\mathcal{C}(P)$ is 4-AP-free.

- **Lemma 1 (Base Case):** *Every finite subset $S \subset \mathbb{N}_0$, listed in reverse $\triangleleft_2$-order, is safe.*
  *Proof:* In $\mathcal{C}(P)$, any 4-AP $(a, b, c, d)$ cannot have $\le 1$ term in $P$ (else $b, c, d$ is a 3-AP in $\triangleleft_2$) and cannot have $\ge 3$ terms in $P$ (else $a, b, c$ is a 3-AP in reverse $\triangleleft_2$). Thus $a, b \in P$ ($b \triangleleft_2 a$) and $c, d \notin P$ ($c \triangleleft_2 d$), contradicting $a \triangleleft_2 b \iff c \triangleleft_2 d$.

### 3. The Recursive Extension Lemma (`Extend(P, T)`)
**Lemma 2 (Extension).** *Every safe finite word $P$ is an initial segment of a safe finite word $Q$ containing any prescribed finite target set $T \subset \mathbb{N}_0$.*

**Algorithm `Extend(P, T)`** (by strong induction on $m = \max P$, taking $m = 0$ if $P = \emptyset$):
1. **Base case ($m = 0$):** $P \in \{\emptyset, (0)\}$. Return $P \cup T$ in reverse $\triangleleft_2$-order. Since $0 = \max(\triangleleft_2)$, reverse $\triangleleft_2$-order puts $0$ first, so it begins with $P$ and is safe by Lemma 1.
2. **Parity split ($m > 0$):** Let $P_0 = (x/2 : x \in P \text{ even})$ and $P_1 = ((x-1)/2 : x \in P \text{ odd})$. By self-similarity of $\triangleleft_2$, both $P_0$ and $P_1$ are safe, with $\max P_i \le \lfloor m/2 \rfloor < m$.
3. **Extend evens first:** Set $T_0 = \{x : 2x \in T\}$, compute $R_0 = \text{Extend}(P_0, T_0) = P_0 E_0$, rescale $E = 2 E_0$, and set $h = \max E$ (or $0$ if $E = \emptyset$).
4. **Extend odds with a "defuser barrier" $< h$:** Set
   $$T_1 = \{x : 2x+1 \in T\} \;\cup\; \{x \in \mathbb{N}_0 : x < h\},$$
   compute $R_1 = \text{Extend}(P_1, T_1) = P_1 O_1$, and rescale $O = 2 O_1 + 1$.
5. **Splice odds before evens:** Return $Q = P\, O\, E$.

**Why $Q = P\, O\, E$ is safe on $\mathbb{N}_0$:**
- Both parity restrictions of $\mathcal{C}(Q)$ are 4-AP-free by induction, so any 4-AP $(a, b, c, d)$ in $\mathcal{C}(Q)$ must have **odd** difference (alternating parities).
- By construction, $\mathcal{C}(Q)$ after $P$ has the block order $O, E, \text{unused odds}, \text{unused evens}$, and every odd $y \le 2h$ not in $P$ lies in $O$. Hence:
  $$(\star)\quad \text{If } x, y \notin P,\; x \text{ even},\; y \text{ odd},\; y \le 2x,\text{ then } y \text{ precedes } x \text{ in } \mathcal{C}(Q).$$
- Clearly $c, d \notin P$ (else $a, b, c \in P$ would already violate safety of $P$).
- **If $c$ is even ($d$ odd):** Since $b \ge 0$, $d = 2c - b \le 2c$, so $(\star)$ puts $d$ before $c$, contradiction!
- **If $c$ is odd ($b$ even):** We must have $b \notin P$ (else $a, b \in P$, $c, d \notin P$ with $c$ odd $\triangleleft_2 d$ even violates safety of $P$). Then since $a \ge 0$, $c = 2b - a \le 2b$, so $(\star)$ puts $c$ before $b$, contradiction!

Applying `Extend` iteratively to $T = \{0\}, \{1\}, \{2\}, \dots$ yields the explicit 4-AP-free permutation of $\mathbb{N}_0$:
$$0, 1, 3, 2, 11, 7, 15, 9, 5, 6, 4, 2063, 1039, 527, 2575, \dots$$
(Notice the **hyper-exponential / doubly-exponential jump** in magnitude right at stage 4: covering $4$ jumps to $2575$!)

## Exact Diagnosis: Why Ho's Proof Breaks Catastrophically on $\mathbb{Z}$

Four independent structural pillars of Ho's proof collapse simultaneously when moving from $\mathbb{N}_0$ to $\mathbb{Z}$:
1. **Loss of the Nonnegativity Floor ($a, b \ge 0$):** Both key inequalities $d = 2c - b \le 2c$ and $c = 2b - a \le 2b$ **strictly require $b \ge 0$ and $a \ge 0$**! On $\mathbb{Z}$, a negative $b$ makes $2c - b > 2c$ arbitrarily large. Indeed, Ho's own sequence ceases to be $\lhd_2$-safe on $\mathbb{Z}$ already at stage $n = 4$ (length 11) via the cross-zero progression $(11, 5, -1, -7)$!
2. **Infinitude of the Barrier Set $\{y \text{ odd} : y \le 2h\}$:** On $\mathbb{N}_0$, $[0, h)$ is finite; on $\mathbb{Z}$, $\{x \in \mathbb{Z} : x < h\}$ is infinite!
3. **Extremum Trap at $-1$:** In two's complement on $\mathbb{Z}$, $-1 = (\dots 111)_2$ becomes the **minimum** of $\triangleleft_2$, trapping every safe extension inside a bounded interval ([[rosales-2026-safe-completion-obstructions]] Theorem 1).
4. **Even Replacing $\triangleleft_2$ Fails:** Even for trap-free alternating orders $\lhd_0$, parity-block splicing $Q = P\,O\,E$ hits Rosales's Reflection Obstruction (Theorem 3), and **no** 4-AP-free permutation of $\mathbb{Z}$ can restrict to Ho's permutation on $\mathbb{N}_0$ ([[feingold-2026-automatic-orders-and-ho-obstructions]] Theorem 1)!

## Open Questions & Bridge Hooks

- **Asymmetric / Doubly-Exponential Rank Growth:** Notice that Ho's permutation on $\mathbb{N}_0$ has super-exponential cover time $T_{\mathbb{N}}(r)$, yet IS 4-AP-free! This explains why rank-growth lower bounds like [[martini-2026-rank-growth-bounds]] cannot alone distinguish $k=3$ from $k=4$ on $\mathbb{Z}$.
- **What Replaces "Safe Completion" on $\mathbb{Z}$?** Márquez's `RigidTail` theorem ([[marquez-2026-two-ray-no-cross]]) proves that NO sufficiently late prefix of a 4-AP-free bijection on $\mathbb{Z}$ can even admit *any* 3-AP-free linear completion! Thus any 4-AP-free construction on $\mathbb{Z}$ (if $k=3$) MUST abandon 3-AP-free tails altogether and instead maintain a **non-3-AP-free tail invariant** (or a two-ray `NoCross` coupling of two Ho-like modified rays!).
