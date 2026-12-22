---
id: roma-shem-2026-balanced-sign-shape-reduction
title: "Roma-Shem (Late 2026, Lean 4): Elimination of All Non-Balanced 4-AP Shapes (Theorems A', A'') and Lag Ratio 2 Impossibility (Theorem C)"
type: theorem
domain: additive-combinatorics
status: formalized
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://github.com/Roma-Shem/erdos-195-partial-results"
tags: [erdos-195, lean4, balanced-sign-shape, mutual-rescue, lag-ratio, sign-pattern, erdos-196]
edges:
  - to: erdos-195-problem
    rel: reformulates
    note: "Proves in Lean 4 that every 4-AP sign shape except balanced (-,-,+,+) can be simultaneously avoided on Z, and pushed outside any [-K, K]"
  - to: ho-2026-four-ap-free-nat
    rel: depends_on
    note: "Adapts the Kohlmeyer-Kruer / Ho saturation construction for #196 to alternating nonnegative/negative mirror blocks on Z"
  - to: thompson-2026-finitely-many-starts
    rel: implies
    note: "Theorem A'' pushes all four terms of every surviving 4-AP outside [-K, K], independently implying Thompson's finite-start avoidance"
  - to: marquez-2026-two-ray-no-cross
    rel: analogous_to
    note: "Pinpoints the middle (2+2) clause of Marquez's Ahead predicate as the sole surviving crossing obstruction"
  - to: alex-lopez-2026-density-one-and-seams
    rel: implies
    note: "Theorem C strengthens Lopez's Lean lag-ratio bound lambda < 2 to lambda = 2 with arbitrary additive constant K"
---

# Roma-Shem (Late 2026, Lean 4): Isolating the Sole Remaining 4-AP Shape `(-, -, +, +)`

**Citation:** `github.com/Roma-Shem/erdos-195-partial-results` (Late 2026; Lean v4.33.1 / Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`native_decide`; also independently re-verified Kohlmeyer–Kruer's Lean proof of DeepMind's official `erdos_196`!).

## 1. Theorem A′: Only Balanced `2 + 2` Cross-Zero 4-APs Remain!

```lean
theorem thmA_sym :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l →
      f i + f k = 2 * f j → f j + f l = 2 * f k →
      ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length = 2
```

**Mathematical Statement:** *There exists an explicit bijection $f : \mathbb{N} \simeq \mathbb{Z}$ in which **EVERY** monotone 4-AP has **EXACTLY TWO** negative terms and **EXACTLY TWO** nonnegative terms!*

Up to order reversal, every surviving monotone 4-AP in $f$ has the exact balanced shape
$$\big(-(2s + t),\; -s,\; t,\; 2t + s\big) \qquad (s \ge 1,\; t \ge 0).$$
All four other sign patterns — `(+,+,+,+)`, `(-,-,-,-)`, `(-,+,+,+)`, `(-,-,-,+)`, and their reversals — are **simultaneously eliminated**!

**Proof Idea (Mirror-Alternating Saturation):**
The involution $x \mapsto -1 - x$ swaps $\mathbb{Z}_{\ge 0} \leftrightarrow \mathbb{Z}_{< 0}$, preserves arithmetic progressions, and preserves the binary order structure (flipping every two's-complement bit!). Starting from the Kohlmeyer–Kruer saturation construction for $\mathbb{N}$ (adapted binary residue preferences + saturated finite extensions), inserting negative integers as "virtual old elements" and relaxing the saturation bound to $x \le 2y + U$ never breaks the invariants protecting the opposite sign! Alternating extension steps on $\mathbb{Z}_{\ge 0}$ and on its mirror image $\mathbb{Z}_{< 0}$ eliminates all `4+0`, `0+4`, `1+3`, and `3+1` monotone 4-APs simultaneously! *(In the first 303 terms of the Theorem A′ listing, literally **ONE** monotone 4-AP survives: `(-7, -2, 3, 8)`!)*

## 2. Theorem A″: Pushing All Surviving 4-APs Outside Any $[-K, K]$

```lean
theorem thmA_symK (K : ℕ) :
    ∃ f : ℕ ≃ ℤ, ∀ i j k l : ℕ, i < j → j < k → k < l →
      f i + f k = 2 * f j → f j + f l = 2 * f k →
      ([f i, f j, f k, f l].filter (fun x => decide (x < 0))).length = 2 ∧
        (K : ℤ) < |f i| ∧ (K : ℤ) < |f j| ∧ (K : ℤ) < |f k| ∧ (K : ℤ) < |f l|
```

*Proof Idea:* Seed the Theorem A′ construction with the finite block $[-(K+1), K]$ ordered by a binary (3-AP-free) order; since $x \mapsto -1 - x$ maps $[-(K+1), K]$ to itself and sends binary orders to binary orders, any monotone 4-AP touching $[-(K+1), K]$ is blocked.

**Corollary:** Theorem A″ immediately implies the main finite-start avoidance assertion of [[thompson-2026-finitely-many-starts]] (`arXiv:2609.13350`) — and in fact strengthens it from "first term outside $A$" to "**all four terms** outside $[-K, K]$" (though without Thompson's prescribed initial prefix $0, 1, 3, \dots, 2^{n-1}-1$)!

## 3. Theorem C: Exact Impossibility of Lag Ratio $\lambda = 2$

```lean
theorem thmC_nat (K : ℕ) : ¬ ∃ f : ℕ ≃ ℕ, (4-AP-free f) ∧ ∀ i < j, f i ≤ 2 * f j + K
theorem thmC_int (K : ℕ) : ¬ ∃ f : ℕ ≃ ℤ, (4-AP-free f) ∧ ∀ i < j, |f i| ≤ 2 * |f j| + K
```

*Proof Idea:* For $K = 0$, a finite backtracking search tree dies completely within **11 steps** (verified in Lean 4 by plain kernel `decide`!). General $K \ge 0$ reduces to $K = 0$ in one line by restricting to multiples of $K + 1$ and dividing by $K + 1$!

**Consequence:** Every 4-AP-free bijection (even on $\mathbb{N}$!) MUST contain arbitrarily severe **reversals** — placing integers of magnitude $> 2|x| + K$ strictly *before* $x$!

## 4. The Exact "Mutual Rescue" Reduction for Balanced `2 + 2` Progressions

Write $L_+$ and $L_-$ for the induced $\omega$-orders on $\mathbb{Z}_{\ge 0}$ and $\mathbb{Z}_{< 0}$. For any $s \ge 1, t \ge 0$, define the two internal-ray reversal booleans:
$$X(s, t) := \big[-(2s + t) \prec_{L_-} -s\big], \qquad Y(s, t) := \big[t \prec_{L_+} 2t + s\big].$$
Notice that $X$ is a **large reversal** in $L_-$ (magnitude $2s+t > 2s$ placed before $-s$), and $\neg Y$ is a **large reversal** in $L_+$ (magnitude $2t+s > 2t$ placed before $t$). The balanced 4-AP $(-(2s+t), -s, t, 2t+s)$ is avoided in both orientations **if and only if**:
$$\big(X \land Y \implies t \prec -s\big) \qquad \text{and} \qquad \big(\neg X \land \neg Y \implies -s \prec t\big).$$

Look at the stunning conceptual clarity of this criterion:
- By **Theorem C**, BOTH $L_+$ and $L_-$ MUST have unboundedly large reversals ($X$ true infinitely often, $\neg Y$ true infinitely often)!
- Whenever $L_-$ has a reversal $X(s, t) = \text{true}$, it forces $t \prec -s$ **UNLESS** $L_+$ simultaneously exhibits the matching reversal $\neg Y(s, t)$ — a **"mutual rescue"**!
- **One-Sided Test Case (Linear Negatives):** If $L_-$ is simply ordered by increasing magnitude ($-1, -2, -3, \dots$), then $X \equiv \text{false}$ and avoiding all 4-APs with $\le 2$ negative terms reduces to a single step-by-step property on $L_+$ ($\mathbb{N}_0$): *find a 4-AP-free listing of $\mathbb{N}_0$ such that for every $a$ and every $1 \le u \le R(a)$, $(a, 2a+u, 3a+2u)$ does NOT occur in order*, where $R(a) = \max\{y - 2t : t \preceq a,\, y \prec t\}$ is the **reversal excess**! (Ho's listing fails on `(15, 4, -7, -18)`!)

## Open Questions & Bridge Hooks

- **THE Sharpest Focal Point of Erdős #195:** Theorem A′ proves that **any proof of $k = 4$ MUST use balanced `(-, -, +, +)` progressions** — and conversely, any `k = 3` construction can aim to **coordinate mutual rescues** between the forced reversals of $L_+$ and $L_-$!
- **Bridge to Márquez's `three_iff_no_cross`:** In Márquez's coordinates ($x = t \ge 0$, $y = s - 1 \ge 0$, $h = x + y + 1 = s + t$), $-(2s+t) = -1 - (y + h)$ and $2t+s = x + h$, so Roma-Shem's `X ∧ Y` is **literally** Márquez's middle `(2+2)` clause $A(x) < A(x+h) \land B(y+h) < B(y)$! Can one construct a synchronized pair of Ho/Kohlmeyer–Kruer rays $(L_+, L_-)$ whose reversals $(X, \neg Y)$ fire in lockstep ("mutual rescue") so that NO crossing rectangle forms?!
