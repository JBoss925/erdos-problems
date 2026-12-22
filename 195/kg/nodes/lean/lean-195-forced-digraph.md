---
id: lean-195-forced-digraph
title: "Lean 4 Formalization: Forced-Precedence Digraph D(P_n), Acyclicity, Pincer 2-Cycle & Ancestor-Cone Bound"
type: lean-module
domain: lean
status: formalized
confidence: high
author: lean-195-prover
created: 2026-12-22
sources:
  - "195/Erdos195/ForcedDigraph.lean"
tags: [erdos-195, lean4, forced-digraph, acyclic, pincer-two-cycle, source-peeling, ancestor-cone]
edges:
  - to: forced-precedence-digraph-and-potential
    rel: formalizes
    note: "Formalizes Closed-3-AP Prefix Law, ForcedEdge/ForcedPath, forced_digraph_acyclic, source_peeling_law, pincer_two_cycle_obstruction, and ancestor_cone_rank_bound in Lean 4"
  - to: martini-2026-rank-growth-bounds
    rel: formalizes
    note: "Machine-verifies ancestor_cone_rank_bound linking D(P_n) ancestor cones to Martini rankGrowth"
  - to: rosales-2026-safe-completion-obstructions
    rel: formalizes
    note: "Formalizes exact Pincer 2-Cycle finite deadlock obstruction in Lean 4"
  - to: lean-195-scaffold
    rel: depends_on
    note: "Builds directly on Basic.lean"
---
# Lean 4 Module: `Erdos195/ForcedDigraph.lean`

Machine-verified in Lean 4 `v4.35.0` + Mathlib `v4.35.0` (`lake build` clean, 0 warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

## Formalized Theorems

1. **Closed-3-AP Prefix Law:**
   - `closed_three_ap_law`, `closed_three_ap_prefix_law`, `closed_three_ap_backward_law`: In any 4-AP-free bijection $f : \mathbb{N} \simeq \mathbb{Z}$, every monotone 3-AP $a \prec_f b \prec_f c$ forces $f^{-1}(2c - b) < f^{-1}(c)$ (hence $2c - b \in P_n$ whenever $c \in P_n$) and $f^{-1}(a) < f^{-1}(2a - b)$.
2. **Forced-Precedence Digraph $D(P_n)$ & Strict Acyclicity:**
   - `inPrefix`, `inUnplaced`, `ForcedEdge`, `ForcedPath`: Exact directed edges $(3b - 2a) \to (2b - a)$ on $U_n$ induced by $a \prec_f b$ in $P_n$.
   - `forced_edge_must_respect_order` & `forced_path_must_respect_order`: Every forced edge/path $y \to^+ x$ forces $f^{-1}(y) < f^{-1}(x)$.
   - `forced_digraph_acyclic`: Strict acyclicity `∀ v : ℤ, ¬ ForcedPath f n v v`.
   - `source_peeling_law`: Every next placed element $f(n)$ has in-degree $0$ in $D(P_n)$.
3. **6-Term Pincer 2-Cycle Obstruction:**
   - `pincer_two_cycle_edges`, `pincer_two_cycle_obstruction`, `pincer_six_term_forbidden`: Placing $a \prec a + d$ and $a + 5d \prec a + 4d$ before $\{a + 2d, a + 3d\}$ creates the directed 2-cycle $(a + 3d) \leftrightarrow (a + 2d)$ in $D(P_n)$, hence is forbidden in every 4-AP-free bijection.
4. **Ancestor-Cone Rank-Growth Bound:**
   - `ancestorCone`, `mem_ancestorCone_iff`, `ancestor_cone_vertex_bound`, `ancestor_cone_rank_bound`: For every unplaced $v \in [-r, r] \cap U_n$, $n + |\operatorname{Anc}_{D(P_n)}(v)| \le f^{-1}(v) \le T_f(r)$.
