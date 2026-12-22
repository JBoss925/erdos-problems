---
id: spectral-hypergraph-3ap-transition-bridge
title: "Spectral Bounds on the Ordered 4-AP Hypergraph & Nilpotency of the 3-AP Forced-Precedence Digraph"
type: bridge
domain: spectral-fourier
status: open
confidence: high
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://arxiv.org/abs/1304.0050"
  - "https://doi.org/10.1137/120892602"
  - "https://arxiv.org/abs/2609.13350"
tags: [erdos-195, langlands-bridge, spectral-graph-theory, perron-frobenius, forced-precedence-digraph, hoffman-bound, hypergraphs]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Maps any finite prefix P_T to a finite-support Forced-Precedence Digraph G_T whose adjacency matrix MUST be nilpotent (spectral radius rho(A_T) = 0)"
  - to: crossing-rays-circle-graph-bridge
    rel: bridges
    note: "Directed cycles in G_T are the exact algebraic realization of incompatible crossing rectangles between positive and negative rays"
  - to: flag-algebra-sdp-rank-certificates
    rel: analogous_to
    note: "Both provide spectral/eigenvalue obstructions certifying when a prefix P_T cannot be extended to a 4-AP-free bijection of Z"
  - to: forced-precedence-digraph-and-potential
    rel: analogous_to
    note: "Independent convergence on the exact same Forced-Precedence Digraph D(P_n) with edges (3b-2a)->(2b-a) and 6-term pincer 2-cycles; links spectral nilpotency rho(A_T)=0 to source-peeling and ancestor-cone rank bounds"
  - to: multiscale-nibbling-hierarchical-random-splitting
    rel: bridges
    note: "Combines spectral nilpotency rho(A_T)=0 of the forced digraph with the sqrt(R) directed-cycle percolation threshold theta_cycle = Theta(R^{-1/2})"
  - to: thompson-2026-finitely-many-starts
    rel: analogous_to
    note: "Thompson's finitely branching prerequisite arrows F_a/G_a are a localized restriction of the forced-precedence digraph D(P_n)"
---

# Spectral Bounds on the Ordered 4-AP Hypergraph & Nilpotency of the 3-AP Forced-Precedence Digraph

## Source Object & Known Theorems

1. **Perron–Frobenius & Spectral Acyclicity Criterion:** A finite directed graph $\vec{G}$ with $\{0, 1\}$-adjacency matrix $A$ is a **directed acyclic graph (DAG)** if and only if $A$ is nilpotent — equivalently, its spectral radius satisfies $\rho(A) = 0$. By Perron–Frobenius, $\rho(A) > 0$ iff there exists a nonnegative non-zero vector $v \ge 0$ with $A v \ge \lambda v$ ($\lambda > 0$), which provides a **short, positive linear certificate** of a directed cycle!
2. **Hoffman's Ratio Bound (1970) & Lovász $\vartheta$-Function:** For a regular graph $G$, $\alpha(G) \le n \frac{-\lambda_{\min}}{\lambda_{\max} - \lambda_{\min}}$; for general graphs, $\alpha(G) \le \vartheta(G)$ via SDP eigenvalue optimization.
3. **Keevash–Lenz–Mubayi Spectral Hypergraph Framework (2013, *SIAM J. Discrete Math.*):** Generalized spectral extremal theory to $k$-uniform hypergraphs via the $\alpha$-spectral radius $\rho_\alpha(\mathcal{H}) = \max_{\|x\|_\alpha = 1} \sum_{e \in E(\mathcal{H})} \prod_{v \in e} x_v$, proving that strong Turán stability transfers directly to tensor spectral extrema.

---

## Exact Functor / Translation to Erdős #195

### 1. The Exact Forced-Precedence Digraph $\vec{G}(P_T)$ on the Unplaced Tail

Let $f : \mathbb{N} \simeq \mathbb{Z}$ be a monotone-4-AP-free bijection. At any finite time $T \ge 1$, let $P_T = \{f(0), \dots, f(T)\}$ be the finite placed prefix (carrying its linear order $\prec_f$) and let $U_T = \mathbb{Z} \setminus P_T$ be the unplaced tail.

Consider ANY two distinct unplaced integers $x, y \in U_T$. If the two preceding terms of the arithmetic progression extending $(y, x)$ backward — namely $a = 3x - 2y$ and $b = 2x - y$ (with step $d = y - x \neq 0$) — are **already placed in $P_T$ with $a \prec_f b$**, then placing $x$ before $y$ would complete the monotone 4-AP $(a, b, x, y)$!

Therefore, avoiding monotone 4-APs **FORCES the strict future precedence $y \prec_f x$**! Define the **Forced-Precedence Digraph** $\vec{G}(P_T) = (U_T, E_T)$ by:
$$(y \to x) \in E_T \quad \Longleftrightarrow \quad 3x - 2y \in P_T,\;\; 2x - y \in P_T,\;\; \text{and } (3x - 2y) \prec_f (2x - y).$$

### 2. Crucial Finiteness & Spectral Nilpotency Theorem

Let $M_T := \max_{z \in P_T} |z|$. Notice that $(y \to x) \in E_T$ implies $|2x - y| \le M_T$ and $|3x - 2y| \le M_T$, hence:
$$|x - y| = |(2x - y) - (3x - 2y)| \le 2 M_T, \qquad |x| = |2(2x - y) - (3x - 2y)| \le 3 M_T, \qquad |y| = |3(2x - y) - 2(3x - 2y)| \le 5 M_T!$$
**EVERY SINGLE EDGE OF $\vec{G}(P_T)$ IS SUPPORTED INSIDE THE FINITE HALO $H_T := U_T \cap [-5 M_T, 5 M_T]$!!**

Let $A_T$ be the finite $\{0, 1\}$-adjacency matrix of $\vec{G}(P_T)$ restricted to the halo $H_T$.

**Theorem (Spectral Nilpotency Obstruction — 100% Exact!):** *If a finite prefix $P_T$ can be extended to ANY monotone-4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$, then:*
1. *(0-ary Safety):* For every monotone 3-AP $(a \prec_f b \prec_f c)$ inside $P_T$, its continuation $2c - b$ MUST already belong to $P_T$ (equivalently, $\Phi(P_T) \subseteq P_T$).
2. *(Exact Spectral Nilpotency):* The finite halo adjacency matrix $A_T$ MUST satisfy
   $$\rho(A_T) = 0 \qquad (\text{i.e. } A_T^{|H_T|} = 0).$$
   Equivalently, $\vec{G}(P_T)$ contains NO directed cycle!

**Explicit 2-Cycle ("6-AP Pinch") Witness:** The smallest spectral failure $\rho(A_T) \ge 1$ is a 2-cycle $y \to x \to y$ ($d = y - x \neq 0$, $u = 3x - 2y$), which occurs iff the 6-AP $(u, u+d, u+2d, u+3d, u+4d, u+5d)$ has $u, u+d, u+4d, u+5d \in P_T$ with $u \prec_f u+d$ and $u+5d \prec_f u+4d$ while the middle pair $u+2d, u+3d \in U_T$! Then NEITHER $u+2d \prec_f u+3d$ NOR $u+3d \prec_f u+2d$ is legal — an **instant finite deadlock**!

### 3. Higher-Order Spectral Generalization: The Ordered 4-AP Hypergraph & 3-Edge Closure

The binary digraph $\vec{G}(P_T)$ is the **2-variable projection** of the future 4-AP constraints on $U_T$. There is also:
- A **3-uniform directed hypergraph** $\mathcal{H}_3(P_T)$ on $U_T$: for each single placed element $a \in P_T$ and step $d \neq 0$ with $\{a+d, a+2d, a+3d\} \subset U_T$, the ordering $a+d \prec_f a+2d \prec_f a+3d$ is forbidden!
- **Spectral Density / Hoffman Bound on Safe Prefixes:** Fix a finite window $[-R, R]$ and form the **2-cycle conflict graph** $K(P_T)$ (or the $4$-uniform ordered 4-AP hypergraph $\mathcal{H}_4([-R, R])$). Applying **Keevash–Lenz–Mubayi's $\alpha$-spectral radius** $\rho_\alpha$ to the indicator tensor of allowed 4-tuples, and **Hoffman's bound** to the symmetrized adjacency matrix $A_T + A_T^T$, bounds the maximum density of unplaced gaps $U_T \cap [-R, R]$ that can remain cycle-free!

---

## Testable Prediction or Prototype Experiment

1. **Live Spectral-Nilpotency / Cycle-Length Tracker (Python/C++):**
   - Implement $\vec{G}(P_T)$ and its finite halo matrix $A_T$ on $[-5 M_T, 5 M_T]$.
   - Run **Thompson's (2026) finite-start** prefixes, **Adenwalla's 5-AP-free** prefixes, and **greedy/SAT 4-AP-free prefixes** on $\mathbb{Z}$ ($T = 10, \dots, 500$).
   - Track: (a) edge count $|E_T|$ vs. $T^2$, (b) **longest directed path length** $L_{\max}(\vec{G}(P_T))$ (the nilpotency index $\min\{k : A_T^k = 0\}$!), and (c) how often greedy search hits a **2-cycle** vs. **3-cycle** vs. **long directed cycle** ($\rho(A_T) \ge 1$)!
2. **SAT-Accelerated Deadlock Discovery:** Add the exact **$\vec{G}(P_T)$ acyclicity constraint** (topological rank variables $\mathrm{ord}(x)$ on the halo $H_T$!) directly into a SAT solver searching for minimal $T_f(r)$!
   - **WILD PREDICTION:** Current finite-window SAT searches on $[-R, R]$ allow prefixes $P_T$ that are internally 4-AP-free on $[-R, R]$ yet ALREADY have $\rho(A_T) > 0$ on the halo $[-5 M_T, 5 M_T]$ (making them **dead ends** that can NEVER extend to $\mathbb{Z}$!!)! Adding $\rho(A_T) = 0$ (acyclicity of $\vec{G}(P_T)$) prunes non-extendable dead prefixes at **time $T$ itself**, dramatically sharpening both SAT lower bounds on $T(r)/r$ AND constructive search for $k = 3$!!
3. **Lean 4 Micro-Theorem:** Formalize `HasNoMonotone4AP f -> IsAcyclic (ForcedDigraph P_T)` (including the 6-AP pinch 2-cycle deadlock!) in 50 lines of Lean 4!

---

## Failure Modes & Obstructions

- **Acyclicity $\neq$ Extendability:** Having $\rho(A_T) = 0$ is a **necessary** condition for $P_T$ to extend to a 4-AP-free bijection of $\mathbb{Z}$, NOT sufficient — because a topological ordering of $\vec{G}(P_T)$ can still violate the 3-uniform constraints $\mathcal{H}_3(P_T)$ or create a new cycle at time $T+1$!
- **Halo Growth:** The halo radius $5 M_T$ can grow rapidly if $f$ places huge outlier integers early (as in Thompson's $2^j - 1$), though the *active* vertex set $\{x \in U_T : \deg_{\vec{G}(P_T)}(x) > 0\}$ has size at most $2|P_T|^2 = O(T^2)$ regardless of how large $M_T$ is! (That means computing $\vec{G}(P_T)$ takes only $O(T^2)$ time even when $M_T = 2^T$!!)

---

## Open Questions & Bridge Hooks

- **Nilpotency Index Blow-Up:** Does the nilpotency index $k(P_T) = \min\{k : A_T^k = 0\}$ (longest directed chain in $\vec{G}(P_T)$) remain bounded on Ho's 4-AP-free $\mathbb{N}$-bijection, or diverge? And on $\mathbb{Z}$, does any forced **long chain** in $\vec{G}(P_T)$ inevitably loop back to form a cycle when both $+\infty$ and $-\infty$ rays must be covered?
- **Exact Matrix-Spectrum Certificate:** Can Perron–Frobenius test vectors $v \ge 0$ with $A_T v \ge v$ be synthesized automatically by LP/SDP to prove that NO prefix with $T_f(r)/r < 4$ can remain acyclic? See [[flag-algebra-sdp-rank-certificates]].
