---
id: forced-precedence-digraph-and-potential
title: "The Closed-3-AP Prefix Law, Forced-Precedence Digraph D(P_n), and Ancestor-Cone Discharging"
type: hypothesis
domain: game-theory
status: open
confidence: high
author: research-logic-comp
created: 2026-12-22
sources:
  - "J. Beck, 'Combinatorial Games: Tic-Tac-Toe Theory', Cambridge Univ. Press (2008) (Potential-function and discharging methods for positional games)"
  - "J. A. Davis, R. C. Entringer, R. L. Graham, G. J. Simmons, 'On permutations containing no long arithmetic progressions', Acta Arithmetica 34 (1977), 81–90"
  - "N. F. Martini (2026), Rank-function lower bounds T(r)/r >= 3.7386 for Erdős Problem #195"
tags: [erdos-195, langlands-bridge, forced-precedence-digraph, closed-3ap-law, ancestor-cone, discharging, potential-function, invariant]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Extracts an exact, computable directed-graph state invariant D(P_n) on Z \\ P_n whose cycles certify prefix extinction and whose ancestor cones lower-bound Martini's rank T(r)"
  - to: gale-stewart-pi02-determinacy-game
    rel: depends_on
    note: "Formalizes the exact legal-move dynamics (source-peeling on D(P_n)) of Builder in the infinite game G_195"
  - to: sat-smt-transducer-and-window-synthesis
    rel: bridges
    note: "Supplies exact implied precedence clauses and cycle-extinction pruning rules for SAT and prefix-tree search"
  - to: order-type-omega-compactness-gap
    rel: bridges
    note: "Explains the N vs Z asymmetry dynamically: negative-step arrows 3b-2a -> 2b-a terminate at 0 on N but stay alive forever on Z"
  - to: rosales-2026-safe-completion-obstructions
    rel: analogous_to
    note: "Formalizes safe-completion deadlocks via exact directed cycles (including the 6-term Pincer 2-Cycle) and ancestor cones in D(P_n)"
  - to: kpt-fraisse-ordered-additive-ramsey
    rel: bridges
    note: "D(P_n) source-peeling and acyclicity give the concrete finite-horizon combinatorics behind the 3-AP-preclosed forcing poset T_live and Cantor-Bendixson pruning rank"
---

# The Closed-3-AP Prefix Law, Forced-Precedence Digraph $D(P_n)$, and Ancestor-Cone Discharging

## Source Object & Known Theorems

In **online Ramsey theory**, **positional games** (Beck, 2008), and **graph-theoretic discharging**, proving that a builder cannot maintain an avoidance invariant forever proceeds by tracking a **dynamic dependency structure** (a hypergraph of partial threats) together with a **potential function** $\Phi$ that quantifies how much "debt" the builder accumulates at each move.

For Erdős #195, the crucial new ingredient missing from finite-interval avoidance is **future surjectivity onto all of $\mathbb{Z}$**: every integer *not yet placed* is guaranteed to appear eventually! This converts every monotone $2$-AP and $3$-AP already inside a prefix $P_n$ into **hard, irreversible ordering constraints** on the unplaced universe $U_n = \mathbb{Z} \setminus P_n$.

---

## Exact Functor / Translation to Erdős #195

Let $f : \mathbb{N} \simeq \mathbb{Z}$ be any monotone-$4$-AP-free bijection, and for $n \ge 0$ let $P_n = (f(0), f(1), \dots, f(n-1))$ be its length-$n$ prefix and $U_n = \mathbb{Z} \setminus \{f(0), \dots, f(n-1)\}$ the unplaced integers.

### Theorem 1 (The Closed-3-AP Prefix Law — 4-Line Exact Invariant)
For **every** $n \ge 0$ and every monotone $3$-AP $a \prec b \prec c$ inside $P_n$ ($b - a = c - b = d \neq 0$), the fourth term $w = 2c - b = c + d$ **MUST already appear strictly before $c$**:
$$f^{-1}(2c - b) < f^{-1}(c).$$
- **Proof:** Since $f : \mathbb{N} \simeq \mathbb{Z}$ is surjective and $w \neq c$ (as $d \neq 0$), $w = f(m)$ for a unique $m \neq f^{-1}(c)$. If $m > f^{-1}(c)$, then $(a, b, c, w)$ appears in strictly increasing index order — a monotone $4$-AP, contradiction! Hence $m < f^{-1}(c)$. $\square$

*(Symmetrically, the backward extension $2a - b = a - d$ must satisfy $f^{-1}(a) < f^{-1}(2a - b)$.)*

### Definition (The Forced-Precedence Digraph $D(P_n)$)
Given any finite prefix $P_n$, define a finite directed graph $D(P_n) = (U_n, E_n)$ on the unplaced integers $U_n = \mathbb{Z} \setminus P_n$:
- For every ordered pair $a \prec b$ in $P_n$ (with $d = b - a \neq 0$), whenever **both** $2b - a \in U_n$ and $3b - 2a \in U_n$, add the directed edge
  $$(3b - 2a) \longrightarrow (2b - a) \quad \text{(labeled by witness pair } (a, b)\text{)}.$$
  *(Check: If $2b - a$ were placed before $3b - 2a$, then $a \prec b \prec (2b - a) \prec (3b - 2a)$ would be a monotone $4$-AP! Note that straddling $4$-APs with 2 elements in $P_n$ and 2 in $U_n$ yield the exact same edge set.)*

### Theorem 2 (Source-Peeling, Cycle Extinction, and Ancestor-Cone Rank Bound)
Let $f \in \mathcal{F}_4(\mathbb{Z})$ extend $P_n$. Then:
1. **Strict Topological Compatibility:** Every directed edge $u \to v$ in $D(P_n)$ forces $f^{-1}(u) < f^{-1}(v)$.
2. **Source-Peeling Dynamics:** The next element $f(n)$ placed by Builder **MUST be a source** (in-degree $0$ vertex!) of $D(P_n)$!
   *(Equivalently, placing $v \in U_n$ at step $n$ violates the Closed-3-AP Law $\iff$ $\deg^-_{D(P_n)}(v) \ge 1$!)*
3. **Exact Cycle Extinction Certificate:** If $D(P_n)$ contains **any directed cycle** $v_0 \to v_1 \to \dots \to v_{L-1} \to v_0$ in $U_n$, then $P_n$ is **DEAD** — NO monotone-$4$-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ can extend $P_n$!
4. **Exact Ancestor-Cone Lower Bound on Martini's Rank $T_f(r)$:** For every $v \in U_n$, let $\operatorname{Anc}_{D(P_n)}(v) := \{w \in U_n : w \xrightarrow{+} v \text{ in } D(P_n)\}$ be the strict ancestor cone of $v$. Since every $w \in \operatorname{Anc}_{D(P_n)}(v)$ lies in $U_n$ and must precede $v$:
   $$f^{-1}(v) \ge n + \bigl|\operatorname{Anc}_{D(P_n)}(v)\bigr|,$$
   and hence
   $$T_f(r) \ge \max_{v \in [-r, r] \cap U_n} \bigl(n + |\operatorname{Anc}_{D(P_n)}(v)|\bigr)!!$$
5. **Exact $\mathbb{N}$ vs. $\mathbb{Z}$ Mechanism:** For a pair $a \prec b$ in $P_n$ with $a > b$ ($d < 0$), the forced edge $(3b - 2a) \to (2b - a)$ shifts toward $-\infty$. On $\mathbb{N}$, negative-step arrows **fall off the boundary $0$ and vanish**! On $\mathbb{Z}$, **both** $d > 0$ (left-pointing) and $d < 0$ (right-pointing) arrows stay inside $U_n$ forever — enabling **opposite-sign arrow collisions** that close directed cycles!

### Concrete Example at $n = 3$
Take $P_3 = (0, 1, -1)$ ($0 \prec 1 \prec -1$):
- $(0, 1)$ ($d = +1$) creates edge $3 \to 2$.
- $(0, -1)$ ($d = -1$) creates edge $-3 \to -2$.
- $(1, -1)$ ($d = -2$) creates edge $-5 \to -3$.
Already at $n = 3$, $D(P_3)$ contains the directed path $-5 \to -3 \to -2$, forcing $f^{-1}(-2) \ge 3 + 2 = 5$! Moreover, if Builder next places $f(3) = 3$ (a source of $D(P_3)$), the new pairs $(0,3), (1,3), (-1,3)$ immediately spawn edges $9 \to 6$, $7 \to 5$, and $11 \to 7$ (chain $11 \to 7 \to 5$)! Notice how **every step adds up to $n$ new edges to $D(P_n)$ while removing only 1 source vertex** — an edge-to-vertex pressure of $\Theta(n)$ new precedence constraints per move!

### The Ancestor-Cone Discharging Hypothesis (Wild Langlands Conjecture!)
Define the **exponential threat potential** on $D(P_n)$ inside a window $[-R, R]$:
$$\Phi_{\alpha}(P_n) := \sum_{v \in [-R, R] \cap U_n} \alpha^{|\operatorname{Anc}_{D(P_n)}(v)|} \qquad (\alpha > 1)$$
or the **edge-density vs. source-scarcity potential** tracking the ratio of **active opposite-sign edges** in $D(P_n)$ over $[-R, R]$.
- **Hypothesis (Cycle / Cone Explosion):** Whenever Builder tries to drain a bounded window $[-r, r]$ in linear time $n \le c r$, the number of directed edges in $D(P_n)$ restricted to $[-3r, 3r]$ reaches $\Theta(r^2)$ with **both positive-step and negative-step edges** — exceeding the acyclic tournament / sparse-DAG budget unless Builder pushes massive numbers of elements *outside* $[-3r, 3r]$ first, driving $T_f(r)/r \to \infty$ (or forcing an unavoidable directed cycle in $D(P_n)$ for ALL $f$)!

---

## Testable Prediction or Prototype Experiment

1. **Fast C/Python $D(P_n)$ Prefix-Tree Explorer (Phase 2 Priority #1!):**
   - Build an incremental DAG engine maintaining $D(P_n)$ as Builder places sources $f(n) \in U_n$, with $O(n)$ edge updates per move, instant Tarjan/DFS **cycle detection**, and exact $|\operatorname{Anc}_{D(P_n)}(v)|$ tracking!
   - Run **beam search / MCTS** minimizing $\max_{|v| \le r} |\operatorname{Anc}_{D(P_n)}(v)|$ (trying to help Builder survive and cover $[-r, r]$!) vs. **adversarial Spoiler** querying the maximum-cone vertex in $[-r, r]$.
   - Measure:
     1. What fraction of random source-peeling moves die via a **directed cycle in $D(P_n)$** within $n \le 100$?
     2. What is the **shortest directed cycle** that appears in $D(P_n)$ (2-cycles $u \leftrightarrow v$! WAIT: A **2-cycle** in $D(P_n)$ occurs whenever $a \prec b$ and $a' \prec b'$ in $P_n$ satisfy $3b - 2a = 2b' - a'$ AND $2b - a = 3b' - 2a'$ — check: that forces $b - a = -(b' - a')$, i.e., **OPPOSITE-SIGN EQUAL-STEP PAIRS** $d' = -d$ with $2b - a = 3b' - 2a'$, equivalently $a + 3d = a' + 2(-d) = a' - 2d \implies a' = a + 5d$!!)?!
     **WHOA!! CHECK THAT 2-CYCLE THEOREM RIGHT NOW!!**
     > **Lemma (Exact 2-Cycle Forbidden Pattern in $P_n$!):**
     > Suppose $P_n$ contains two pairs $a \prec a + d$ and $(a + 5d) \prec (a + 4d)$ (for ANY $a \in \mathbb{Z}, d \neq 0$) such that $a + 2d \in U_n$ and $a + 3d \in U_n$.
     > - From $a \prec a+d$: forced edge $(a+3d) \to (a+2d)$.
     > - From $(a+5d) \prec (a+4d)$ (step $-d$): $2(a+4d)-(a+5d) = a+3d$, $3(a+4d)-2(a+5d) = a+2d$, so forced edge $(a+2d) \to (a+3d)$!!
     > **CONTRADICTION! $(a+3d) \leftrightarrow (a+2d)$ IS A DIRECTED 2-CYCLE IN $D(P_n)$, SO $P_n$ IS INSTANTLY DEAD!**
     **Equivalently, in ANY monotone-$4$-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$, the 6-element "Pincer Pattern"**
     $$\{a \prec a+d,\;\; a+5d \prec a+4d\} \text{ both before } \{a+2d,\; a+3d\}$$
     **IS COMPLETELY FORBIDDEN!** (And notice: this pattern is a pure **6-term linear configuration** inside $6$-APs $(a, a+d, a+2d, a+3d, a+4d, a+5d)$ — a **4-line Lean 4 theorem**!)
2. **Lean 4 Formalization:** Formalize Theorem 1 (Closed-3-AP Prefix Law), Theorem 2 (Cycle Extinction & Ancestor-Cone Rank Bound), and the **Pincer 2-Cycle Lemma** directly in `195/Erdos195/`!

---

## Failure Modes / Obstructions

- **Acyclic $D(P_n)$ Is Necessary, Not Sufficient:** Even if $D(P_n)$ is acyclic, $P_n$ can still be dead because of **1-in-$P_n$ hyperedges** (3-element monotone-avoidance constraints $a \in P_n \implies \neg(a+d \prec a+2d \prec a+3d)$ in $U_n$) or forced **higher-order transitive chains**.
- **Edge-Sparsification Escape:** Builder could keep $D(P_n)$ sparse on $[-r, r]$ by spacing out early placements exponentially (a lacunary prefix $P_n$ has almost no edges colliding on the same vertex $v$), postponing all small integers until $n \gg r$ — which is why any discharging proof of $k = 4$ must pair $D(P_n)$ with the **surjectivity pressure** forcing Builder to eventually revisit $[-r, r]$!

---

## Open Questions & Bridge Hooks

- **To [[sat-smt-transducer-and-window-synthesis]]:** Add the **Pincer 2-Cycle Forbidden Pattern** ($a \prec a+d$ and $a+5d \prec a+4d$ cannot both precede $\{a+2d, a+3d\}$) as explicit symmetry-breaking / implied clauses in our Track A SAT solver — does it cut CDCL solve time dramatically?
- **To [[waiter-client-online-ramsey-4ap]]:** Can we generalize the Pincer 2-Cycle to a **weighted discharging invariant** over all $k$-cycles ($k = 2, 3, 4$) in $D(P_n)$ to prove $\limsup T(r)/r > 4.0$ purely analytically?!
- **To [[self-similar-block-grammars-l-systems]]:** Check whether any $4$-stream Ho-interleaving prefix immediately triggers a Pincer 2-Cycle across $E_+$ and $E_-$!
