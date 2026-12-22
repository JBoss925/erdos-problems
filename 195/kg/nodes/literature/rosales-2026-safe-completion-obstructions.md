---
id: rosales-2026-safe-completion-obstructions
title: "Rosales (Dec 2026): Extremum Trap, Alternating 2-Adic Orders, and Parity-Block Reflection Obstruction on Z"
type: obstruction
domain: additive-combinatorics
status: proven
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://erdosproblemaday.com/submission/pvdzm4"
  - "https://github.com/Iro007/erdos-problem-195/blob/master/PROOF.md"
tags: [erdos-195, obstruction, safe-completion, extremum-trap, alternating-2-adic, parity-block-reflection]
edges:
  - to: erdos-195-problem
    rel: obstructs
    note: "Proves exact structural theorems explaining why Ho-style 2-adic safe-completion and Q = P O E parity-block extensions fail on Z"
  - to: ho-2026-four-ap-free-nat
    rel: obstructs
    note: "Shows Ho's order lhd_2 hits the Extremum Trap at -1 on Z, and Q = P O E fails even for trap-free alternating orders"
  - to: marquez-2026-two-ray-no-cross
    rel: analogous_to
    note: "Complements Marquez's RigidTail theorem (which rules out ALL 3-AP-free linear tail completions at late cuts)"
  - to: chaotic-orders-abj-hirose-saito-karolyi-komjath
    rel: depends_on
    note: "Uses Hirose-Saito's 4-AP comparison identity and characterizes Z_2 extrema -1/3, -2/3 of alternating 2-adic orders"
---

# Rosales (Dec 2026): Obstructions to Lifting 2-Adic Safe Completions to $\mathbb{Z}$

**Citation:** Ignacio Rosales, *Obstructions to Lifting 2-Adic Completion Extensions from Erdős #196 to Erdős #195*, `erdosproblemaday.com/submission/pvdzm4` (Dec 20, 2026; reviewed `PARTIAL` Dec 21, 2026; proofs + Z3 verification at `github.com/Iro007/erdos-problem-195`).

## Framework: $\prec$-Safe Completions on $\mathbb{Z}$

For any 3-AP-free strict linear order $\prec$ on $\mathbb{Z}$ and any finite duplicate-free word $P$ over $\mathbb{Z}$, let $\mathcal{C}_\prec(P)$ list $P$ first followed by $\mathbb{Z} \setminus P$ in $\prec$-order. Call $P$ **$\prec$-safe** if $\mathcal{C}_\prec(P)$ is 4-AP-free.

**Lemma 0 (Exact Finite Characterization of $\prec$-Safety).** *When $\prec$ is 3-AP-free on $\mathbb{Z}$, $P$ is $\prec$-safe iff no pair $a \prec_P b$ in $P$ (with $c = 2b - a$, $d = 3b - 2a$) satisfies:*
- **(2-in-$P$):** $c, d \notin P$ and $c \prec d$ (equivalent to $a \prec b$ when $\prec$ obeys the 4-AP comparison identity $a \prec b \iff c \prec d$);
- **(3-in-$P$):** $c \in P$ strictly after $b$ in $P$, and $d \notin P$;
- **(4-in-$P$):** $c, d \in P$ with $a \prec_P b \prec_P c \prec_P d$.

---

## Theorem 1: Extremum Trap Theorem

**Theorem 1 (Rosales 2026).** *Let $\prec$ be any 3-AP-free strict linear order on $\mathbb{Z}$ satisfying the 4-AP comparison identity ($a \prec b \iff c \prec d$) and possessing a **minimum element** $a_* \in \mathbb{Z}$ ($a_* \prec x$ for all $x \neq a_*$). For any finite $\prec$-safe word $P$ containing $a_*$, let $B \subset P$ be the entries strictly preceding $a_*$ in $P$, and set*
$$M^- = \min(B \cup \{a_*\}), \qquad M^+ = \max(B \cup \{a_*\}).$$
*Then every finite $\prec$-safe extension $Q = P\,W$ satisfies*
$$Q \subseteq [M^-, M^+].$$
*In particular, no nested sequence of $\prec$-safe prefixes can enumerate $\mathbb{Z}$.*

**Proof (7 lines!):** Let $S$ be the entries of $Q$ occurring strictly after $a_*$.
- If $\max S > M^+$, set $x^* = \max S > M^+ \ge a_*$. Then $a_* < x^* < 2x^* - a_* < 3x^* - 2a_*$, so both $c = 2x^* - a_*$ and $d = 3x^* - 2a_*$ exceed $\max Q$ (hence $c, d \notin Q$). Since $a_*$ precedes $x^*$ in $Q$ and $a_* \prec x^*$ (by minimality of $a_*$), the 4-AP comparison identity yields $c \prec d$, contradicting Lemma 0 (2-in-$P$)!
- Symmetrically, if $\min S < M^-$, set $x_* = \min S < M^- \le a_*$; then $d < c < x_* < a_*$ puts $c, d \notin Q$ while $a_* \prec x_*$, contradicting Lemma 0 again! $\square$

**Corollary 1a (Direct Destruction of Ho's $\lhd_2$ and Its Dual $\rhd_2$ on $\mathbb{Z}$):**
1. Ho's two's-complement order $\lhd_2$ on $\mathbb{Z}$ has minimum $a_* = -1 = (\dots 111)_2$. Thus $(0, -1)$ is $\lhd_2$-safe yet has $[M^-, M^+] = [-1, 0]$, admitting **zero** proper finite $\lhd_2$-safe extensions! *(By contrast, on $\mathbb{N}_0$, $0$ is the **maximum** of $\lhd_2$, and a maximum never triggers Theorem 1!)*
2. The dual order $\rhd_2$ (ABJ's original order) has minimum $a_* = 0 = (\dots 000)_2$; $(-1, 0)$ admits zero proper $\rhd_2$-safe extensions.
3. More generally, any base-$2^m$ least-significant-digit order with minimum digit $0$ or $2^m - 1$ triggers Theorem 1 (and no base with an odd prime factor satisfies the hypotheses at all!).

---

## Theorem 2: Alternating 2-Adic Orders $\lhd_0, \lhd_1$ Remove the Trap

Define $\lhd_\sigma$ for any $\sigma \in \{0, 1\}^{\mathbb{N}_0}$ by comparing two's-complement bit $k = \nu_2(m - n)$ via $m \lhd_\sigma n \iff b_k(m) = \sigma_k$. Specialize to the periodic alternating sequences $\sigma^{(0)} = (1, 0, 1, 0, \dots)$ ($\lhd_0$) and $\sigma^{(1)} = (0, 1, 0, 1, \dots)$ ($\lhd_1$).

**Theorem 2 (Rosales 2026).** Both $\lhd_0$ and $\lhd_1$:
1. Are 3-AP-free strict linear orders on $\mathbb{Z}$ obeying the 4-AP comparison identity and Lemma 1 (reverse-ordered finite sets are safe);
2. Satisfy **parity anti-self-similarity**: $2x \lhd_0 2y \iff x \lhd_1 y \iff 2x+1 \lhd_0 2y+1$ (and dually $\lhd_0 \leftrightarrow \lhd_1$);
3. Possess **NO minimum and NO maximum in $\mathbb{Z}$**: their $\mathbb{Z}_2$-extrema are $\sum_{t \ge 0} 2^{2t} = -1/3 \notin \mathbb{Z}$ and $\sum_{t \ge 0} 2^{2t+1} = -2/3 \notin \mathbb{Z}$! Thus Theorem 1 does not apply to $\lhd_0$ or $\lhd_1$.

---

## Theorem 3: Parity-Block Reflection Obstruction

Even after completely eliminating the Extremum Trap via $\lhd_0$, Ho's parity-block splicing $Q = P\,O\,E$ STILL fails on $\mathbb{Z}$!

**Theorem 3 (Rosales 2026).** *Let $\prec$ be **any** 3-AP-free strict linear order on $\mathbb{Z}$ placing all odd integers before all even integers (including $\lhd_2, \lhd_0$, and every $\lhd_\sigma$ with $\sigma_0 = 1$; dually $0 \prec 1$ with $P\,E\,O$). Let $P$ be any finite $\prec$-safe word containing at least one odd integer, with $L = \min P$ and $U = \max P$. Suppose $Q = P\,O\,E$ appends new odd entries $O$ followed by new even entries $E$ with $|E| \ge 2$, $e_1 = \min E < e_2 = \max E$, and define*
$$B_1 = \max(e_1,\; 2e_1 - L), \qquad B_2 = \min(e_2,\; 2e_2 - U).$$
*If $B_1 < B_2$, then:*
- **(a)** $O = \emptyset$, and
- **(b)** *no such $\prec$-safe extension $Q = P\,O\,E$ exists.*

**Proof Mechanism (The Reflection Squeeze):**
Every $x \in O$ and $e \in E$ must satisfy
$$(\star)\qquad (2e - x \in P \cup O) \;\lor\; (3e - 2x \in P \cup E),$$
else $(x, e, 2e-x, 3e-2x)$ is a 4-AP in $\mathcal{C}_\prec(Q)$ since $2e - x$ (odd) $\prec 3e - 2x$ (even).
- If $x_{\max} = \max O > B_1$, applying $(\star)$ to $(x_{\max}, e_1)$ pushes both $2e_1 - x_{\max}$ and $3e_1 - 2x_{\max}$ below $\min(P \cup E)$, forcing $2e_1 - x_{\max} \in O$, hence $x_{\min} + x_{\max} \le 2e_1$.
- Symmetrically, if $x_{\min} = \min O < B_2$, applying $(\star)$ to $(x_{\min}, e_2)$ forces $2e_2 - x_{\min} \in O$, hence $x_{\min} + x_{\max} \ge 2e_2$.
- When $B_1 < B_2$, all three cases ($x_{\max} > B_1 \land x_{\min} < B_2$, $x_{\max} \le B_1$, $x_{\min} \ge B_2$) yield immediate contradiction ($2e_2 \le 2e_1$, $e_2 \le B_1$, or $B_2 \le e_1$), forcing $O = \emptyset$! Then any odd $b \in P$ triggers a (2-in-$P$) violation with either $e_1$ (if $b > B_1$) or $e_2$ (if $b \le B_1$). $\square$

**Corollary 3a:** No $\prec$-safe $Q = P\,O\,E$ with $|E| \ge 2$ can simultaneously add even targets on both sides of $P$ ($t^- < L$ and $t^+ > U$), nor have $e_2 > \max(U, 2e_1 - L)$ or $e_1 < \min(L, 2e_2 - U)$.

## Open Questions & Bridge Hooks

- **Why Reflection Pinches $O$ Only on $\mathbb{Z}$:** On $\mathbb{N}_0$, the reflection $x \mapsto 2e_1 - x$ exits $\mathbb{N}_0$ below $0$ instead of forcing $x_{\min} \le 2e_1 - x_{\max}$! On $\mathbb{Z}$, two even points $e_1 < e_2$ act as two opposing mirrors reflecting $O$ back and forth until $O$ cannot stay finite!
- **Global Generalization:** Notice that Rosales fixes a single 3-AP-free tail order $\prec$ with odd-before-even, whereas [[marquez-2026-two-ray-no-cross]] (`eventually_no_triple_free_tail`) subsequently proved the far stronger unconditional obstruction that **NO** sufficiently late prefix of an injective ranking $p : \mathbb{Z} \to \mathbb{N}$ admits **ANY** 3-AP-free linear completion $R$ on $\mathbb{Z} \setminus P$ at all!
