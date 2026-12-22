---
id: crossing-rays-circle-graph-bridge
title: "Two-Ray Crossing Rectangles, 2D Dominance & Circle/Permutation Intersection Graphs"
type: bridge
domain: geometry
status: open
confidence: high
author: research-geom-spec
created: 2026-12-22
sources:
  - "https://erdosproblemaday.com/problem/195"
  - "https://arxiv.org/abs/1906.04062"
  - "https://arxiv.org/abs/0909.4090"
tags: [erdos-195, langlands-bridge, geometry, crossing-rectangles, circle-graphs, davenport-schinzel, zarankiewicz]
edges:
  - to: erdos-195-problem
    rel: bridges
    note: "Encodes two-sided Z = N_- U {0} U N_+ cross-sign 4-APs as bipartite Zarankiewicz incidence and chord/rectangle crossing graphs"
  - to: geom-grid-class-obstruction
    rel: analogous_to
    note: "Extends single-curve monotone geometry on Gamma_f to pairwise ray crossings between upper and lower half-planes"
  - to: spectral-hypergraph-3ap-transition-bridge
    rel: bridges
    note: "Crossing rectangles between placed rays induce directed cycles in the forced-precedence transition digraph G_T"
  - to: poset-dimension-erdos-szekeres-4ap
    rel: bridges
    note: "Maps Marquez's two-ray crossing rectangles and circle overlap graphs onto the 2-dimensional permutation poset P_f and its 4-AP-free Mirsky rank layers"
  - to: sturmian-ostrowski-toeplitz-bijections
    rel: bridges
    note: "Tests Sturmian/Beatty two-ray interleavings and negafibonacci Ostrowski bijections directly against Zarankiewicz cross-sign (1,3)/(2,2) crossing obstructions"
---

# Two-Ray Crossing Rectangles, 2D Dominance & Circle/Permutation Intersection Graphs

## Source Object & Known Theorems

1. **Permutation & Circle Graphs:** A permutation graph $G_\pi$ connects $i, j$ iff $(i-j)(\pi^{-1}(i)-\pi^{-1}(j)) < 0$ (intersection graph of segments between two parallel lines). Permutation graphs are **perfect** ($\chi(G) = \omega(G)$) and characterized by both $G$ and $\overline{G}$ being comparability graphs (Pnueli–Lempel–Even, 1971). Circle graphs (chord intersection graphs) generalize permutation graphs and are **quadratically $\chi$-bounded**: $\chi(G) \le O(\omega(G)^2)$ (Davies–McCarty, 2021).
2. **Davenport–Schinzel Sequences (Sharir–Agarwal; Hart–Sharir; Nivasch):** An order-$s$ sequence avoiding alternating $a \dots b \dots a \dots b \dots$ of length $s+2$ has maximal length $\lambda_s(n)$ governed by the inverse Ackermann function $\alpha(n)$ ($\lambda_2(n) = 2n-1$, $\lambda_3(n) = \Theta(n\alpha(n))$), controlling the combinatorial complexity of lower envelopes of curves intersecting at most $s$ times.
3. **Zarankiewicz / Kővári–Sós–Turán Incidence Bounds:** A bipartite graph on $m \times n$ vertices avoiding $K_{s,t}$ has at most $O(m n^{1-1/s} + n)$ edges; geometric $K_{s,t}$-free incidence graphs (Fox–Pach) obey even sharper linear/nearly-linear bounds.
4. **Márquez's Two-Ray Reformulation (`three_iff_no_cross`, Dec 2026):** In Lean 4, Erdős #195 has answer $k = 3$ if and only if there exist two injective 4-AP-free ("clean") rays $A, B : \mathbb{N} \to \mathbb{N}$ whose mutual interleaving contains **no crossing rectangle**.

---

## Exact Functor / Translation to Erdős #195

Because Ho (`arXiv:2609.12780`, Sep 2026) constructed a monotone-4-AP-free bijection of $\mathbb{N}$, ANY proof of $k = 4$ on $\mathbb{Z}$ (or any obstruction to lifting Ho's construction to $\mathbb{Z}$) **must live on the interface between the two rays**:
$$H_c^+ := \{(n, y) \in \Gamma_f : y > c\}, \qquad H_c^- := \{(n, y) \in \Gamma_f : y < c\}$$
for arbitrary horizontal cuts $c \in \mathbb{Z}$ (taking $c = 0$ splits $\mathbb{Z} \setminus \{0\}$ into positive and negative rays $P$ and $N$).

### 1. The Cross-Sign Affine Incidence Matrix $M_T$

Fix a time cutoff $T \in \mathbb{N}$ with placed prefix $P_T = \{f(0), \dots, f(T)\}$ and unplaced tail $U_T = \mathbb{Z} \setminus P_T$. Write $N_T = P_T \cap \mathbb{Z}_{<0}$ and $P_T^+ = P_T \cap \mathbb{Z}_{>0}$, and denote $t_x := f^{-1}(x)$.

Consider every **cross-sign seed pair** $(u, v) \in N_T \times P_T^+$ with $t_u < t_v$. Its 3-AP and 4-AP continuations are:
$$w(u, v) = 2v - u > 0, \qquad z(u, v) = 3v - 2u > w(u, v) > 0.$$
Define the binary **Cross-Ray Continuation Matrix** $M_T$ on $N_T \times P_T^+$ by:
$$M_T(u, v) = 1 \iff t_u < t_v \quad \text{and} \quad w(u, v) \in U_T.$$
**Exact 4-AP-Free Geometric Law:** Whenever $M_T(u, v) = 1$, avoiding monotone 4-APs forces $t_{z(u, v)} < t_{w(u, v)}$!
- If $z(u, v) \in P_T^+$, then $z(u, v)$ is **already trapped inside $P_T^+$** (which acts as a **linear-programming upper bound** on how many pairs $(u, v)$ can keep $w \in U_T$ without inflating $|P_T^+|$ — the geometric driver behind Martini's $T(r)/r$ growth!).
- If $z(u, v) \in U_T$, then the open segment $(u, v) \mapsto (w, z)$ inserts a **backward chord** $[t_z, t_w]$ on the future time line $(T, \infty)$ (an edge $z \to w$ in the transition digraph of [[spectral-hypergraph-3ap-transition-bridge]]).

### 2. Interval-Overlap / Circle-Graph Representation of 3-AP Brackets

For every monotone 3-AP $(a, a+d, a+2d)$ appearing in $f$ at times $t_0 < t_1 < t_2$, its 4th term $a + 3d$ MUST appear at some time $t_3 < t_2$. Associate to each monotone 3-AP its **defusal interval** on the time axis:
$$I(a, d) := [t_3, t_2] \subset \mathbb{N}, \qquad \text{with sign } \operatorname{sgn}(d) \in \{+, -\}.$$
Now consider the **chord/interval overlap graph** $\mathcal{O}_f$ whose vertices are monotone 3-APs $(a, d)$ and where two intervals are linked when their $(y, t)$-bounding rectangles
$$R(a, d) := [\min(t_0, t_3),\, t_2] \times [\min(a, a+3d),\, \max(a, a+3d)]$$
cross in a **crossing-rectangle configuration** (one ascending from $N$ to $P$, one descending from $P$ to $N$, forcing $t_{x_1} < t_{x_2}$ and $t_{x_2} < t_{x_1}$ simultaneously).

### 3. Davenport–Schinzel Envelope of the Covering Frontier

Define the positive and negative **frontier envelopes** at time $T$:
$$M^+(T) := \max\{f(n) : n \le T\},\qquad M^-(T) := \min\{f(n) : n \le T\},$$
and the **uncovered inner-gap envelopes**
$$g^+(T) := \min\{y > 0 : y \notin P_T\},\qquad g^-(T) := \max\{y < 0 : y \notin P_T\}.$$
Whenever $g^+(T)$ jumps upward (because a gap in $[1, r]$ is finally filled), all cross-sign pairs $(u, v)$ with $2v - u = g^+(T)$ and $t_u < t_v$ MUST have already placed $3v - 2u$ earlier. Conversely, whenever a new negative record $u$ is placed, it activates a comb of constraints on $P_T^+$. Tracking the **alternation pattern** of which ray ($P$ vs. $N$) advances its gap envelope $g^\pm(T)$ maps the two-ray synchronization problem onto a **Davenport–Schinzel alternation bound**!

---

## Testable Prediction or Prototype Experiment

1. **Cross-Ray Zarankiewicz Density Probe (Python):** Given a SAT-constructed monotone-4-AP-free prefix $P_T$ covering $[-R, R]$ ($R = 10, \dots, 40$), construct the bipartite matrix $M_T$ on $N_T \times P_T^+$ and compute:
   - The edge density $|M_T| / (|N_T| |P_T^+|)$ and the largest $K_{s,t}$ biclique in $M_T$;
   - The exact fraction of $M_T$-ones resolved by **past trapping** ($z \in P_T^+$) vs. **future inversion** ($z \in U_T, t_z < t_w$);
   - The clique number $\omega(\mathcal{O}_f)$ and chromatic number $\chi(\mathcal{O}_f)$ of the defusal-interval overlap graph $\mathcal{O}_f$.
2. **Symmetric-Cut Test:** Repeat for shifted cuts $H_c^\pm$ ($c \in [-R/2, R/2]$) to test whether cross-ray crossing density is **translation-invariant** or concentrates near $c = 0$ (explaining Rosales's zero-centered symmetry obstruction).

---

## Failure Modes & Obstructions

- **One-Sided Escape (Ho's $\mathbb{N}$-Barrier):** Because a 4-AP-free bijection of $\mathbb{N}$ exists, any crossing-graph argument that treats $H_c^+$ alone (without forcing BOTH $g^+(T) \to +\infty$ and $g^-(T) \to -\infty$ simultaneously) CANNOT prove $k = 4$.
- **High-Clique Circle Graphs:** Davies–McCarty $\chi$-boundedness only bounds $\chi$ in terms of $\omega$; if the defusal-interval overlap graph $\mathcal{O}_f$ can have unboundedly large cliques without creating a directed time cycle, pure graph-coloring obstructions will miss the cycle structure (which is captured directly by [[spectral-hypergraph-3ap-transition-bridge]]).

---

## Open Questions & Bridge Hooks

- **Exact Zarankiewicz Exponent of $M_T$:** Does avoiding crossing rectangles between $N_T$ and $P_T^+$ force $M_T$ to be $K_{s,t}$-free for some fixed $(s, t)$, or force a sub-quadratic edge bound $|M_T| = o(|N_T| |P_T^+|)$?
- **Exact Algebraic Cycle Criterion:** For the precise directed cycle / spectral radius formulation of crossing rectangles in the future tail $U_T$, see [[spectral-hypergraph-3ap-transition-bridge]].
