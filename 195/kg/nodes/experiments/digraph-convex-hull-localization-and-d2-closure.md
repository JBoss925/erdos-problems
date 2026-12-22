---
id: digraph-convex-hull-localization-and-d2-closure
title: "Convex-Hull Cycle Localization, 2-Adic Reverse-Monotonicity, and the Level-2 Forced Digraph D^(2)(P_n)"
type: theorem
domain: game-theory
status: proven
confidence: high
author: track-digraph-percol
created: 2026-12-22
sources: []
tags: [erdos-195, forced-precedence-digraph, convex-hull-localization, d2-closure, 2-adic, spectral-nilpotency, lean-ready]
edges:
  - to: forced-precedence-digraph-and-potential
    rel: implies
    note: "Proves exact Edge-Witness Bijection, Convex-Hull Cycle Localization, 2-Adic Reverse-Monotonicity, and strictly stronger Level-2 hyperedge closure D^(2)(P_n)"
  - to: spectral-hypergraph-3ap-transition-bridge
    rel: implies
    note: "Localizes spectral radius rho(A_n) strictly to the open convex hull (min P_n, max P_n) and lifts to D^(2)(P_n)"
  - to: lean-195-forced-digraph
    rel: inspired_by
    note: "Supplies four elementary Lean-ready theorems directly extending Erdos195/ForcedDigraph.lean"
  - to: padic-valuation-triangle-4ap
    rel: bridges
    note: "Proves every 2-adic tree order reverses all D(P_n) arrows (2b-a <_2 3b-2a), yielding 100% acyclicity to full density"
  - to: sat-multiscale-cut-pi01-phase-transition-and-coset-limsup
    rel: bridges
    note: "Level-2 hyperedge closure D^(2)(P_n) and Convex-Hull Cycle Localization supply exact finite-halo cutting planes and ambient-halo death tests for multi-scale cut SAT survivors"
---
# Convex-Hull Cycle Localization, 2-Adic Reverse-Monotonicity, and the Level-2 Forced Digraph $D^{(2)}(P_n)$

## Summary

Four exact structural theorems on the Forced-Precedence Digraph $D(P_n)$ ([[forced-precedence-digraph-and-potential]], [[spectral-hypergraph-3ap-transition-bridge]], formalized at Level 1 in [[lean-195-forced-digraph]]), proven analytically and verified computationally in `195/lab/digraph_percol/digraph_engine.c` and `deep_probe.py`. All four are clean, elementary, and directly ready for Lean 4 formalization in `195/Erdos195/ForcedDigraph.lean`.

---

## Theorem 1 — Edge-Witness Bijection (Zero Multi-Edges)

The map $\Phi(a, b) = (3b - 2a,\; 2b - a)$ is a bijection $\mathbb{Z}^2 \to \mathbb{Z}^2$ with explicit linear inverse
$$\Phi^{-1}(u, v) = (3v - 2u,\; 2v - u).$$
- **Proof:** $2(2b - a) - (3b - 2a) = b$ and $3(2b - a) - 2(3b - 2a) = a$. $\square$
- **Consequence:** Every directed edge $u \to v$ in $D(P_n)$ has a **unique** witness pair $(a, b) \in P_n^2$ with $a \prec b$. Thus $D(P_n)$ is a simple directed graph (no duplicate edges), and testing reverse-edge (Pincer 2-cycle) existence $(v \to u) \in D(P_n)$ reduces to an $O(1)$ lookup of $(3u - 2v, 2u - v) \in P_n^2$.

---

## Theorem 2 — Convex-Hull Cycle Localization Theorem

Let $P_n \subset \mathbb{Z}$ be any nonempty finite prefix with $L := \min P_n$ and $R := \max P_n$, and let $U_n = \mathbb{Z} \setminus P_n$.

1. Every directed edge $(u \to v) \in D(P_n)$ with $v \ge R$ satisfies **$u > v \ge R$** (strictly left-pointing; no edge ever enters $[R, \infty)$ from $(-\infty, R)$).
2. Every directed edge $(u \to v) \in D(P_n)$ with $v \le L$ satisfies **$u < v \le L$** (strictly right-pointing; no edge ever enters $(-\infty, L]$ from $(L, \infty)$).
3. **Localization:** Every directed cycle $v_0 \to v_1 \to \dots \to v_{k-1} \to v_0$ in $D(P_n)$ lies **strictly inside the open convex hull $(L, R) \cap U_n$**. Equivalently, the halo spectral radius equals the interior spectral radius:
   $$\rho\bigl(A_{D(P_n)}\bigr) = \rho\bigl(A_{D(P_n)|_{(L, R) \cap U_n}}\bigr).$$

- **Proof:** Let $(u \to v) \in D(P_n)$ with witness $a \prec b$ in $P_n$ ($a \neq b$), so $v = 2b - a$ and $u = 3b - 2a = v + (b - a)$.
  - If $v \ge R$: since $b \in P_n$, $b \le R \le v = 2b - a$, hence $b - a = v - b \ge 0$; since $a \neq b$, $b - a > 0$, so $u = v + (b - a) > v \ge R$.
  - If $v \le L$: symmetrically $b \ge L \ge v = 2b - a \implies b - a < 0 \implies u = v + (b - a) < v \le L$.
  - For any directed cycle $C$ in $D(P_n)$, let $v_{\max} = \max_{v \in C} v$. If $v_{\max} \ge R$, its predecessor $u \in C$ satisfies $u > v_{\max}$, contradicting maximality. Symmetrically $\min_{v \in C} v > L$. $\square$
- **Corollary (Filled-Interval Acyclicity):** Whenever $P_n$ covers the entire interval $[L, R]$ (i.e., $U_n \cap [L, R] = \emptyset$), $D(P_n)$ is **automatically acyclic** ($\rho(A_n) = 0$) — even though its halo ancestor cones inside $[-5M, 5M]$ can still be huge!

---

## Theorem 3 — Exact $2$-Adic Reverse-Monotonicity Theorem

Let $\triangleleft_2$ be **any** $2$-adic binary tree total order on $\mathbb{Z}$ (choosing child preference at every dyadic coset $r \pmod{2^t}$). For every distinct $a, b \in \mathbb{Z}$ with $a \triangleleft_2 b$:
$$(2b - a) \;\triangleleft_2\; (3b - 2a).$$
- **Proof:** Let $t = \nu_2(b - a) \ge 0$, so $a \equiv b \pmod{2^t}$ and $a \not\equiv b \pmod{2^{t+1}}$. Then $(2b - a) - a = 2(b - a) \equiv 0 \pmod{2^{t+1}}$ and $(3b - 2a) - b = 2(b - a) \equiv 0 \pmod{2^{t+1}}$. Thus $2b - a \equiv a$ and $3b - 2a \equiv b \pmod{2^{t+1}}$, so $2b - a$ and $3b - 2a$ first diverge at the exact same bit depth $t$ with $2b - a$ on $a$'s side and $3b - 2a$ on $b$'s side, giving $(2b - a) \triangleleft_2 (3b - 2a)$. $\square$
- **Corollary:** For **every** prefix $P_n$ ordered compatibly with $\triangleleft_2$, every edge $u \to v$ of $D(P_n)$ strictly decreases in $\triangleleft_2$ ($v \triangleleft_2 u$). Hence $D(P_n)$ is **100% acyclic** all the way to full density $\theta = 1$ on $[-R, R]$ (completely shattering the $\sqrt{R}$ cycle-percolation wall!). Moreover, since $P_n$ followed by $(U_n, \triangleright_2)$ is a global $4$-AP-free total order, $D^{(k)}(P_n)$ is acyclic at every closure level $k$.

---

## Theorem 4 — Level-2 Hyperedge-Propagation Digraph $D^{(2)}(P_n)$ & Explicit $n = 22$ Separation Witness

Let $D^{(1)}(P_n) = D(P_n)$ be the base forced-precedence digraph on $U_n$. Define the **Level-2 Forced-Precedence Digraph** $D^{(2)}(P_n)$ as the least directed graph on $U_n$ containing $D^{(1)}(P_n)$ and closed under the two $1$-in-$P_n$ transitive propagation rules (writing $u \xrightarrow{+} v$ for directed reachability in $D^{(2)}(P_n)$):
- **Rule R1 (Forward 1-in-$P_n$):** If $u \xrightarrow{+} v$, $a = 2u - v \in P_n$, and $w = 2v - u \in U_n$, add directed edge **$w \longrightarrow v$** (forbidding monotone 4-AP $a \prec u \prec v \prec w$).
- **Rule R2 (Backward 1-in-$P_n$):** If $u \xrightarrow{+} v$, $a = 3u - 2v \in P_n$, and $w = 2u - v \in U_n$, add directed edge **$u \longrightarrow w$** (forbidding monotone 4-AP $a \prec w \prec u \prec v$).

**Soundness:** By induction on closure steps, every directed edge $x \to y$ of $D^{(2)}(P_n)$ holds as $f^{-1}(x) < f^{-1}(y)$ in **every** monotone-$4$-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$ extending $P_n$. Therefore:
$$\exists f \in \mathcal{F}_4(\mathbb{Z}) \text{ extending } P_n \implies D^{(2)}(P_n) \text{ is acyclic}.$$

**Strict Separation Witness ($n = 22$, `seq_direct_beck.txt`):**
The 22-element Closed-3-AP-legal prefix
$$P_{22} = (0, 1, -21, 21, -10, -30, 31, 26, 36, -48, 39, -39, 40, 38, 43, -45, -46, -47, -52, 53, 48, 44)$$
is **100% monotone-4-AP-free**, **Closed-3-AP-preclosed**, and **$D^{(1)}(P_{22})$-acyclic**, YET $D^{(2)}(P_{22})$ certifies that $P_{22}$ is **DEAD** via a 3-cycle after just 3 derived edges:
1. $45 \to 42$ in $D^{(1)}$ (witness $36 \prec 39$, AP $(36, 39, 42, 45)$),
2. $42 \to 41$ in $D^{(1)}$ (witness $39 \prec 40$, AP $(39, 40, 41, 42)$),
3. $41 \to 45$ in $D^{(2)}$ via Rule R1 (using $a = 53 \in P_{22}$ and the $D^{(1)}$ path $49 \xrightarrow{+} 45$ on AP $(53, 49, 45, 41)$)!
Thus $41 \to 45 \to 42 \to 41$ is a forced directed 3-cycle, proving $P_{22}$ has NO monotone-4-AP-free bijection extension.
