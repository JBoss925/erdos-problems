---
id: marquez-2026-two-ray-no-cross
title: "Ledesma Márquez (Dec 2026, Lean 4): Exact Two-Ray No-Crossing Equivalence (three_iff_no_cross), RigidTail, and Waves 1–3"
type: theorem
domain: additive-combinatorics
status: formalized
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://erdosproblemaday.com/submission/vgyc36"
  - "https://github.com/AbrahamCete/erdos-195-lean"
  - "https://doi.org/10.5281/zenodo.25447486"
tags: [erdos-195, lean4, two-ray-reduction, three-iff-no-cross, no-cross, rigid-tail, switch-sharp]
edges:
  - to: erdos-195-problem
    rel: reformulates
    note: "Proves in Lean 4 the exact equivalence three_iff_no_cross: k = 3 iff two injective Clean rays A, B : N -> N satisfy NoCross A B"
  - to: erdos-195-status-and-formalization
    rel: formalizes
    note: "Kernel-verifies three_or_four, unavoidable_three, leq_4_bound, fourFree_iff against verbatim DeepMind FC predicates"
  - to: rosales-2026-safe-completion-obstructions
    rel: implies
    note: "RigidTail.eventually_no_triple_free_tail generalizes safe-completion obstructions to ALL 3-AP-free tail orders at sufficiently late cuts"
  - to: lopez-sanz-2026-finite-cut-packing
    rel: inspired_by
    note: "Lopez Sanz quantifies Marquez's qualitative RigidTail and LocalTail obstructions into a uniform finite polynomial-window packing bound"
  - to: roma-shem-2026-balanced-sign-shape-reduction
    rel: analogous_to
    note: "Marquez's Ahead predicate encodes all three mixed-sign shapes (1+3, 2+2, 3+1), while Roma-Shem Theorem A' shows 1+3 and 3+1 can be eliminated leaving only 2+2"
---

# Abraham Ledesma Márquez (Dec 2026): Lean 4 Two-Ray Reduction (`three_iff_no_cross`) & `RigidTail`

**Citation:** Abraham Ledesma Márquez, `github.com/AbrahamCete/erdos-195-lean` (Zenodo `10.5281/zenodo.25447486`, `erdosproblemaday.com/submission/vgyc36`, Dec 20, 2026). Lean 4.34.1 / Mathlib v4.34.1 library growing across Waves 1–3 to **1,284 modules** and **145,724 declarations**, `leanchecker --fresh` clean, axioms strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`native_decide`.

## 1. Exact Core Reductions (`FC.lean`, `Bounds.lean`)

Using verbatim copies of DeepMind's `HasMonotoneAP`, `List.IsAPOfLength`, `List.IsAPOfLengthWith`:
- **`Erdos195.fourFree_iff`:** `FourFree f.symm ↔ ¬ HasMonotoneAP f 4`, where for `p : ℤ → ℕ`:
  $$\operatorname{FourFree}(p) \iff \forall a, b \in \mathbb{Z},\; \neg\big(p(a) < p(b) < p(2b - a) < p(3b - 2a)\big).$$
- **`Erdos195.three_or_four`:** `(3 = sSup {k | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}) ∨ (4 = sSup {k | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k})`.
- **`Erdos195.three_iff`:** Answer is $3 \iff \exists p : \mathbb{Z} \to \mathbb{N}$ injective with $\operatorname{FourFree}(p)$. *(Note: any injective `p : ℤ → ℕ` automatically compresses order-isomorphically to a bijection `ℕ ≃ ℤ`, so surjectivity is automatic!)*

---

## 2. The Exact Two-Ray No-Crossing-Rectangle Equivalence (`three_iff_no_cross`)

Split $\mathbb{Z}$ at the cut between $-1$ and $0$ into two coordinate rays `Ray := ℕ → ℕ`:
- **Right ray** $A(x) = p(x)$ representing $x \in \mathbb{Z}_{\ge 0}$,
- **Left ray** $B(y) = p(-1 - y)$ representing $-1 - y \in \mathbb{Z}_{< 0}$.

Observe that a mixed-sign 4-AP crosses the cut between $-1$ and $0$ **exactly once**, between $-1 - y < 0$ and $x \ge 0$, with step size
$$h = x - (-1 - y) = x + y + 1 \ge 1.$$
Its remaining two order comparisons lie *strictly inside* the individual rays! Thus define:

1. **Internal 4-AP avoidance (`Clean`):**
   $$\operatorname{Clean}(A) \iff \forall a, b, c, d \in \mathbb{N},\; a+c = 2b \land b+d = 2c \implies \neg\big(A(a) < A(b) < A(c) < A(d)\big).$$
2. **Mixed-sign crossing demand (`Ahead A B x y`):** With $h = x + y + 1$, the internal ray orders force $x$ on ray $A$ to precede $y$ on ray $B$ (else one of the three mixed-sign 4-APs — $1+3$, $2+2$, or $3+1$ — forms!):
   $$\operatorname{Ahead}(A, B, x, y) \iff \begin{cases}
   \text{(1+3):} & A(x) < A(x+h) < A(x+2h) \quad \text{(blocks } (-1-y, x, x+h, x+2h)\text{)}, \;\lor \\
   \text{(2+2):} & A(x) < A(x+h) \land B(y+h) < B(y) \quad \text{(blocks } (-1-y-h, -1-y, x, x+h)\text{)}, \;\lor \\
   \text{(3+1):} & B(y+2h) < B(y+h) < B(y) \quad \text{(blocks } (-1-y-2h, -1-y-h, -1-y, x)\text{)}.
   \end{cases}$$
3. **No Crossing Rectangle (`NoCross A B`):** Forbids any directed zigzag between the two rays:
   $$\operatorname{NoCross}(A, B) \iff \forall x, x', y, y' \in \mathbb{N},\; \neg\Big(A(x) \le A(x') \;\land\; B(y) \le B(y') \;\land\; \operatorname{Ahead}(A, B, x', y) \;\land\; \operatorname{Ahead}(B, A, y', x)\Big).$$

**Theorem (`Erdos195.three_iff_no_cross`, `RayMerge.lean:166`).**
$$3 = \sup\{k : \forall f : \mathbb{N} \simeq \mathbb{Z},\; \operatorname{HasMonotoneAP}(f, k)\} \;\Longleftrightarrow\; \exists A, B : \mathbb{N} \to \mathbb{N},\; \operatorname{Injective}(A) \land \operatorname{Injective}(B) \land \operatorname{Clean}(A) \land \operatorname{Clean}(B) \land \operatorname{NoCross}(A, B).$$

### Why No Extra Compactness or Scheduling Hypothesis Is Needed!
This is the deepest trick in `RayDemands.lean` and `RayMerge.lean`:
- **Lemma `outgoing`:** For *any* injective ray $A : \mathbb{N} \to \mathbb{N}$, any $x \in \mathbb{N}$, and any $N$, picking the rank-minimum $z \ge M + 2x + N + 1$ (above all preimages of $\le A(x)$) sets $y = z - (2x+1)$ and satisfies $A(x) < A(x+h) < A(x+2h)$, giving **$\operatorname{Ahead}(A, B, x, y)$ unconditionally for EVERY $B$**!
- Because every point $x$ on $A$ has at least one outgoing demand to $B$, the least rank threshold $\operatorname{threshold}(x) = \min\{B(y) : \operatorname{Demand}(A, B, x, y)\}$ is **automatically finite**!
- Adding each point's own rank to its opposite threshold defines two canonical interleaving clocks:
  $$\operatorname{clock}_A(x) = A(x) + \operatorname{threshold}_{A \to B}(x), \qquad \operatorname{clock}_B(y) = B(y) + \operatorname{threshold}_{B \to A}(y).$$
  On any cross comparison $(x, y)$, **strictly one** of the two thresholds is crossed, so $\operatorname{clock}_A(x) \neq \operatorname{clock}_B(y)$ — yielding a canonical, injective, 4-AP-free merge `p = sum clock_A clock_B`!
- **Equal-Ray Diagonal Specialization (`diagonal` & `twin_iff`):** When $A = B$, $\operatorname{NoCross}(A, A) \iff \forall x, y,\; \operatorname{Ahead}(A, A, x, y) \implies A(x) < A(y)$!

---

## 3. `RigidTail`: Total Impossibility of 3-AP-Free Tail Completions

**Theorem (`Erdos195.eventually_no_triple_free_tail`, `RigidTail.lean:125`).**
*For **every** injective ranking $p : \mathbb{Z} \to \mathbb{N}$, there exists $N \in \mathbb{N}$ such that for every cut $n \ge N$, **NO** 4-AP-free linear completion $R$ extending the prefix $\{z : p(z) < n\}$ can be 3-AP-free on the remainder $\{z : p(z) \ge n\}$ (even if $R$ is an arbitrary non-well-ordered total order)!*

**Corollary (`outlying_triples`):** For every $m \ge 1$ and every sufficiently late cut $n \ge N(p, m)$, EVERY 4-AP-free linear completion $R$ MUST contain an ordered 3-AP of new points inside **every** residue class $r \pmod m$!

*Proof idea:* Any 3-AP-free tail order $R$ has parity rigidity with at most **one** exceptional reversal pair (`rigidity_of_ray`), which forces `Soft p n 1` across every 2-adic zoom $r + 2^k \mathbb{Z}$, contradicting `eventually_no_soft`!

---

## 4. Sharp Frontiers & Waves 2–3 Necessary Conditions

- **Switched Binary Priority Frontiers (`Switch.sharp`, `Switch.Ledge.sharp`):** Exact central coverage thresholds for local priority rules: symmetric coverage $[-a, a)$ is realizable iff $a \le 10$ (impossible at $11$) for `Switch`, and iff $a \le 19$ (impossible at $20$) for order-free same-ray `Switch.Ledge`.
- **Wave 2 (Unconditional on general `NoCross` rays):**
  - `Wharf`: Every prefix of size $N$ forces $\ge 10\lfloor N/80\rfloor^2$ distinct inversions between unvisited sites (each anchored by two visited sites) and $\lfloor N/116\rfloor$ disjoint 6-site witnesses with distinct steps.
  - `Foam`, `Yard`, `Kite`, `Gale`, `Crest`: Synchronized mixed demands with divergent reciprocal sum of common landing sites; reversals just above tripling on each ray; many disjoint monotone triples straddling every sufficiently late time cut.
- **Wave 3 (Opposite pushes & missing rank inequalities):**
  - `Winch.mass`: Independent cuts covering the first $100N$ sites per ray ($N \ge 21$) yield $\ge 24N^2$ pairs of opposite direct pushes $B(j) \to A(x)$ and $A(i) \to B(y)$.
  - `Torque`, `Ripple`, `Spiral`, `Rivet`, `Loom`: Exact sealed-cut 2-adic valuation coupling; finite-box crossing criteria; an equivalent live-shuffle formulation (`Loom.no_cross_iff`).

## Open Questions & Bridge Hooks

- **The Exact Missing Link (Wave 3 Bottleneck):** For opposite pushes $B(j) \to A(x)$ and $A(i) \to B(y)$, a crossing rectangle requires **BOTH** rank inequalities $A(x) \le A(i)$ AND $B(y) \le B(j)$ simultaneously! Wave 3 produces $\Omega(N^2)$ opposite pushes (`Winch.mass`), yet coupling them into a simultaneous crossing rectangle remains open.
- **Bridge to Twin Rays & Poset Dimension / Dilworth:** On the diagonal $A = B$, `three_iff_no_cross` simplifies to a single-ray self-consistency condition (`Ahead A A x y → A x < A y`). Is there ANY `Clean` injective ray $A : \mathbb{N} \to \mathbb{N}$ satisfying `Leads A A` (equivalently a reflection-symmetric 4-AP-free bijection of $\mathbb{Z}$), OR can `Leads A A` be refuted first as a sharp testbed?!
- **Bridge to `Roma-Shem` Theorem A′:** Combining Márquez's `three_iff_no_cross` with [[roma-shem-2026-balanced-sign-shape-reduction]] shows that $1+3$ and $3+1$ clauses of `Ahead` can already be neutralized simultaneously — the entire crossing obstruction lives in the **middle $2+2$ clause** $A(x) < A(x+h) \land B(y+h) < B(y)$!
