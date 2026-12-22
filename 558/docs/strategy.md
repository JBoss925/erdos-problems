# Mathematical & Formalization Strategy for Erdős Problem #558 ($R_k(K_{s,t})$)

> **Status:** Finalized (incorporating `docs/literature_dossier.md` and the 2026 frontier audit).  
> **Owner:** `@math-strategist`

---

## 0. Problem Statement, Predicate Bridge, and Integrity Policy

### Exact Target Predicate (Google DeepMind `FormalConjectures/ErdosProblems/558.lean`)
For $k, s, t \ge 1$, the multicolor bipartite Ramsey number $R_k(K_{s,t})$ is characterized by:
```lean
def RamseyProp (k s t m : ℕ) : Prop :=
  ∀ C : TopEdgeLabeling (Fin m) (Fin k),
    ∃ i : Fin k, completeBipartiteGraph (Fin s) (Fin t) ⊑ C.labelGraph i

def IsBipartiteRamsey (k s t m : ℕ) : Prop :=
  IsLeast {m : ℕ | RamseyProp k s t m} m
```

### Strict Integrity Policy
1. **No tautological `Nat.find` "solutions":** Determining a closed form for $R_k(K_{s,t})$ for *all* $k, s, t \ge 1$ is genuinely open (tied to the Zarankiewicz problem $\operatorname{ex}(n, K_{s,t})$ for $s, t \ge 4$ and conference-graph existence already at $R_2(K_{2,17})$). We **never** fill `erdos_558.answer` via `Nat.find` / `Classical.choose` to claim a solution to the full open problem.
2. **Zero `sorry`, zero custom axioms, zero `native_decide`:** Every theorem in `Erdos558/*.lean` must be kernel-checked under standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only. Any finite coloring or certificate verification uses kernel `decide` (never `native_decide`, which introduces `Lean.ofReduceBool`).
3. **Genuine mathematical value on two complementary tracks:**
   - **Track A:** A landmark, self-contained Lean 4 library proving well-definedness, all known exact infinite families ($k=1$, Burr–Roberts $s=1$), general Chung–Graham / Kővári–Sós–Turán upper bounds, the unified spectral trace obstruction at $n = (t-1)k^2 + k + 1$, and sharp infinite-family algebraic lower bounds for $K_{2,2}$ (all prime powers), $K_{2,t}$ (both Lazebnik–Mubayi and Füredi-type for all $t \ge 2$), and $K_{3,3}$ (Alon–Rónyai–Szabó projective norm graphs).
   - **Track B:** Machine-checked Lean 4 certification of classic small values, the July 2026 Wave 6b theorem ($20 \le R_3(K_{2,3}) \le 22$), and targeted computational + formal attacks on genuinely open 2026 frontier gaps — led by **$R_3(K_{2,4}) \in [28, 31]$**, **$R_4(K_{2,3}) \in [33, 37]$**, and **$R_3(K_{2,5}) \in [32, 40]$**.

### Core Mathlib Bridge Lemma (`Erdos558/Basic.lean`)
A subgraph copy `completeBipartiteGraph (Fin s) (Fin t) ⊑ G` is an injective graph homomorphism `Fin s ⊕ Fin t →g G`. Because `G` is loopless (`G.loopless`), any common neighbor $w$ of a set $A \subseteq V$ automatically satisfies $w \notin A$, making `Disjoint A B` automatic! Hence for **all** $s, t$ and any `G : SimpleGraph (Fin m)`:
```lean
theorem copy_completeBipartiteGraph_iff (G : SimpleGraph (Fin m)) (s t : ℕ) :
    completeBipartiteGraph (Fin s) (Fin t) ⊑ G ↔
      ∃ A : Finset (Fin m), A.card = s ∧
        t ≤ (Finset.univ.filter (fun w => ∀ u ∈ A, G.Adj u w)).card
```
Immediate corollaries:
- **$s = 1$:** `completeBipartiteGraph (Fin 1) (Fin t) ⊑ G ↔ ∃ u : Fin m, t ≤ G.degree u`.
- **$s = 2$:** `completeBipartiteGraph (Fin 2) (Fin t) ⊑ G ↔ ∃ u v : Fin m, u ≠ v ∧ t ≤ (G.neighborFinset u ∩ G.neighborFinset v).card`.

---

## 1. Track A — General & Infinite-Family Theorems in Lean 4

### A1. Structural Foundations (`Erdos558/Basic.lean`)
1. **Coloring transport along equivalences (`V ≃ Fin m`, `K ≃ Fin k`):** Allows every algebraic lower-bound construction to live natively on `Option (F × F)`, `E × F`, `(F × F \ {0}) ⧸ H`, or `QuadExt (ZMod p) d × (ZMod p)ˣ`, then transfer to `¬ RamseyProp k s t m` in 1 line.
2. **Monotonicity:**
   - In $m$: `m ≤ m' → RamseyProp k s t m → RamseyProp k s t m'`.
   - In $k$: `k ≤ k' → RamseyProp k' s t m → RamseyProp k s t m` (for $s, t \ge 1$).
   - In $s, t$: `s ≤ s' → t ≤ t' → RamseyProp k s' t' m → RamseyProp k s t m`.
3. **Symmetry:** `RamseyProp k s t m ↔ RamseyProp k t s m` and `IsBipartiteRamsey k s t m ↔ IsBipartiteRamsey k t s m` via `Equiv.sumComm (Fin s) (Fin t)`.
4. **Reduction for `IsBipartiteRamsey`:** Since `RamseyProp` is upward-closed in $m$, for $m \ge 1$:
   ```lean
   theorem isBipartiteRamsey_iff (k s t m : ℕ) (hm : 1 ≤ m) :
       IsBipartiteRamsey k s t m ↔ RamseyProp k s t m ∧ ¬ RamseyProp k s t (m - 1)
   ```
5. **Existence / Well-Definedness (exported from `UpperBounds.lean`):**
   `exists_isBipartiteRamsey : ∀ k ≥ 1, ∀ s ≥ 1, ∀ t ≥ 1, ∃ m, IsBipartiteRamsey k s t m`, proved directly from the general Chung–Graham upper bound + well-ordering of `ℕ` (no general clique Ramsey theorem needed!).

---

### A2. Exact Infinite Families

#### A2.1. Trivial Exact Families (`Erdos558/ExactFamilies.lean`, ~35 lines)
- **$k = 1$:** `∀ s ≥ 1, ∀ t ≥ 1, IsBipartiteRamsey 1 s t (s + t)`.
  - Upper: unique color `0` has `labelGraph 0 = ⊤`; split `Fin (s+t)` into `< s` and `≥ s`.
  - Lower: any copy gives an injection `Fin s ⊕ Fin t → Fin m`, forcing `s + t ≤ m`.
- **$s = t = 1$:** `∀ k ≥ 1, IsBipartiteRamsey k 1 1 2` (any coloring of $K_2$ colors the single edge `{0,1}`; $K_1$ has no edges).

#### A2.2. Burr–Roberts Multicolor Star Theorem (`Erdos558/BurrRoberts.lean`, ~150 lines)
- **Theorem (Burr–Roberts 1973):** For all $k \ge 1, t \ge 1$,
  $$R_k(K_{1,t}) = \begin{cases} k(t - 1) + 1 & \text{if } 2 \mid k \text{ and } 2 \mid t, \\ k(t - 1) + 2 & \text{otherwise.} \end{cases}$$
  (And by A1.3 symmetry, the identical formula holds for $R_k(K_{t,1})$.)
- **Proof Architecture (100% elementary & constructive):**
  - **Upper bound:** Via `copy_completeBipartiteGraph_iff` ($s = 1$), a coloring is $K_{1,t}$-free iff $\deg_i(v) \le t - 1$ for all $v, i$. Since $\sum_i \deg_i(v) = m - 1$:
    - At $m = k(t-1) + 2$, pigeonhole at vertex `0` forces $\exists i, \deg_i(0) \ge t$.
    - When $2 \mid k$ and $2 \mid t$, at $m = k(t-1) + 1$ every vertex must satisfy $\deg_i(v) = t - 1$ in every color. By the handshaking lemma (`SimpleGraph.sum_degrees_eq_twice_card_edges`) on color `0`, $2 \mid m(t-1)$; yet both $m = k(t-1)+1$ and $t - 1$ are odd — contradiction!
  - **Lower bound (two clean explicit constructions covering all 4 parity cases):**
    - **Case 1 ($t$ odd, any $k \ge 1$):** Set $r = (t-1)/2$, $m = 2kr + 1 = k(t-1) + 1$. For $r = 0$ ($m = 1$), $K_1$ is edgeless. For $r \ge 1$, on `ZMod m`, define cyclic distance $\delta(x, y) = \min((x - y).\text{val}, (y - x).\text{val}) \in \{1, \dots, kr\}$ and assign color $(\delta(x, y) - 1)/r \in \text{Fin } k$. Since $2\delta < m$, each distance contributes degree exactly $2$ at every vertex; each color gets $r$ distances, hence is $2r = (t-1)$-regular.
    - **Case 2 ($t$ even, any $k \ge 1$):** Set $m = k(t-1)$ if $2 \mid k$, else $m = k(t-1) + 1$. In **both** parities of $k$, $m$ is **even** and $m \ge 2$! Write $m = 2N$ ($N \ge 1$), $p = 2N - 1$ (odd).
      - *Canonical 1-factorization of $K_{2N}$ (~20 lines):* On `Option (ZMod p)` with colors `ZMod p`, set `M (some x) (some y) = x + y` and `M none (some x) = M (some x) none = 2 * x`. Since $p$ is odd, `2` is invertible in `ZMod p`, so every color $r \in \text{ZMod } p$ has degree exactly $1$ at every vertex (`none` matches `some (2⁻¹ * r)`; `some x` matches `none` if `2 * x = r`, else `some (r - x)`).
      - *Grouping:* Map matching index $r \in \text{Fin } (m-1)$ to color $r.\text{val}/(t-1) \in \text{Fin } k$ (valid since $m - 1 \le k(t-1)$). Each color combines $\le t - 1$ matchings, hence has max degree $\le t - 1$.

---

### A3. General Upper Bounds & Unified Spectral Obstruction

#### A3.1. Turán Decoupling & Multicolor Kővári–Sós–Turán (`Erdos558/UpperBounds.lean`, ~180 lines)
1. **Turán Decoupling Lemma:**
   If every $K_{s,t}$-free graph $G$ on `Fin n` satisfies $|E(G)| \le E$, and $k \cdot E < \binom{n}{2}$, then `RamseyProp k s t n` holds (hence $R_k(K_{s,t}) \le n$). *(Directly powers both Track A and Track B's Turán-decoupling proofs!)*
2. **Single-Color Double Counting:** For any $K_{s,t}$-free graph $G$ on `Fin m` ($s, t \ge 1$),
   $$\sum_{w \in \text{Fin } m} \binom{\deg_G(w)}{s} = \sum_{\substack{A \subseteq \text{Fin } m \\ |A| = s}} |N_{\text{common}}(A)| \le (t - 1)\binom{m}{s}.$$
3. **Discrete Convexity of $d \mapsto \binom{d}{s}$ on $\mathbb{N}$ (zero real analysis!):**
   Since $\binom{d+1}{s} - \binom{d}{s} = \binom{d}{s-1}$ is monotone non-decreasing, $a + 2 \le b \implies \binom{a+1}{s} + \binom{b-1}{s} \le \binom{a}{s} + \binom{b}{s}$. Hence for any $d : \text{Fin } k \to \mathbb{N}$ with $\sum d_i = S$, setting $q = S / k$ and $r = S \bmod k$:
   $$r\binom{q+1}{s} + (k - r)\binom{q}{s} \le \sum_{i \in \text{Fin } k} \binom{d_i}{s},$$
   with **strict inequality** at $s = 2, r = 0$ unless $d_i = q$ for all $i$!
4. **Master Double-Counting Criterion:** Letting $q = (m-1)/k$, $r = (m-1) \bmod k$, if
   $$m \left(r\binom{q+1}{s} + (k - r)\binom{q}{s}\right) > k(t - 1)\binom{m}{s},$$
   then `RamseyProp k s t m` holds.
5. **General Non-Asymptotic Chung–Graham Bound (ALL $k, s, t \ge 1$):**
   Using the 5-line pure-$\mathbb{N}$ induction $q \prod_{j=0}^{n-1}(q - (j+1)) \ge q^n(q - \frac{n(n+1)}{2})$ at $q = (t-1)k^{s-1} + \frac{s(s-1)}{2} + 1$, $m = kq + 1$:
   $$R_k(K_{s,t}) \le (t - 1)k^s + \left(\frac{s(s-1)}{2} + 1\right)k + 1$$
   (and symmetrically with $s \leftrightarrow t$, achieving the exact Chung–Graham leading constant $(t-1)k^s$ and $O_{s,t}(k^{\min(s,t)})$ in pure integer arithmetic, and proving `exists_isBipartiteRamsey` immediately!).
6. **Sharp $s = 2$ Bound + Elementary Even-$k$ Parity Refinement:**
   - For all $k \ge 1, t \ge 2$: $R_k(K_{2,t}) \le (t - 1)k^2 + k + 2$ (plug $m = (t-1)k^2 + k + 2$, $q = k(t-1)+1, r = 1$ into Master Criterion).
   - For all **even** $k \ge 2, t \ge 2$: $R_k(K_{2,t}) \le (t - 1)k^2 + k + 1$ (at $m = (t-1)k^2 + k + 1$, equality forces every color to be $q$-regular on $m$ vertices, impossible since both $q$ and $m$ are odd!).
   - **Equality characterization lemma** (exported to `SpectralUpperBounds.lean`): Any $K_{2,t}$-free $k$-coloring of $K_n$ at $n = (t-1)k^2 + k + 1$ forces every color class $G$ to be $d$-regular ($d = (t-1)k + 1$) with **exact uniform codegree** $\lambda = t - 1$ for every pair of distinct vertices.

#### A3.2. Unified Spectral Trace Obstruction (`Erdos558/SpectralUpperBounds.lean`, ~90 lines)
- **Theorem (Spectral Obstruction for $K_{2,t}$ at $n = (t-1)k^2 + k + 1$):**
  Let $k \ge 2, t \ge 2$, $d = (t-1)k + 1$, $\lambda = t - 1$, $m = d - \lambda = (t-1)(k-1) + 1$, and $n = (t-1)k^2 + k + 1$.
  If there does **not** exist $u, r \in \mathbb{N}$ such that $u^2 = m$, $u \cdot r = d$, and $2 \mid (n - 1 + r)$, then:
  $$R_k(K_{2,t}) \le (t - 1)k^2 + k + 1.$$
- **Clean Mathlib Proof Architecture (~70 lines):**
  1. From `UpperBounds.lean`'s equality lemma, the real symmetric adjacency matrix $A : \text{Matrix (Fin } n\text{) (Fin } n\text{) } \mathbb{R}$ of color `0` satisfies $A J = d J$ and $A^2 = m I + \lambda J$ (where $J$ is the all-ones matrix).
  2. Define the shifted symmetric matrix $B := A - \frac{d}{n} J$. Since $\lambda n - d^2 = -m$:
     $$B^2 = m\left(I - \frac{1}{n} J\right), \qquad B^3 = m B, \qquad \operatorname{tr}(B) = -d, \qquad \operatorname{tr}(B^2) = m(n - 1).$$
  3. Apply Mathlib's spectral theorem (`Matrix.IsHermitian.spectral_theorem` / `trace_eq_sum_eigenvalues`) to $B$:
     - $B^3 = m B \implies$ every eigenvalue $\mu_i$ satisfies $\mu_i^3 = m \mu_i \implies \mu_i \in \{0, +\sqrt{m}, -\sqrt{m}\}$.
     - Let $a = |\{i \mid \mu_i = +\sqrt{m}\}|$ and $b = |\{i \mid \mu_i = -\sqrt{m}\}|$.
     - $\operatorname{tr}(B^2) = (a + b) m = m(n - 1) \implies a + b = n - 1$ (since $m \ge 1$).
     - $\operatorname{tr}(B) = (a - b)\sqrt{m} = -d \implies (b - a)\sqrt{m} = d \implies (b - a)^2 m = d^2$ (with $r := b - a \in \mathbb{N}$).
     - From $r^2 m = d^2$ in $\mathbb{N}$ ($r, m, d \ge 1$), unique prime factorization (or `Nat.sqrt` / `Int.sq_eq`) yields $u \in \mathbb{N}$ with $u^2 = m$ and $u \cdot r = d$. Finally $a + b = n - 1$ and $b - a = r \implies 2b = n - 1 + r \implies 2 \mid (n - 1 + r)$!
- **High-Impact Immediate Corollaries (1–3 lines each!):**
  1. **Universal $C_4$ Upper Bound (Irving 1974 / Chung 1974):** For **all $k \ge 2$**, $R_k(K_{2,2}) \le k^2 + k + 1$ (here $m = k, d = k+1$; $u^2 = k$ and $u \mid k+1 \implies u \mid 1 \implies k = 1$, contradiction!).
  2. **Instant Frontier Upper Bounds:**
     - $R_3(K_{2,3}) \le 22$ ($m = 5$, non-square),
     - $R_3(K_{2,4}) \le 31$ ($m = 7$, non-square),
     - $R_4(K_{2,3}) \le 37$ ($m = 7$, non-square),
     - $R_3(K_{2,5}) \le 40$ ($m = 9 = 3^2$, $d = 13$, $3 \nmid 13$),
     - $R_4(K_{2,4}) \le 53$ ($m = 10$, non-square),
     - $R_5(K_{2,3}) \le 56$ ($m = 9 = 3^2$, $d = 11$, $3 \nmid 11$),
     - $R_4(K_{2,5}) \le 69$ ($m = 13$, non-square).

---

### A4. Infinite-Family Algebraic Lower Bounds

#### A4.1. Lazebnik–Woldar / Ling Universal $C_4$ Construction (`Erdos558/LowerBoundsC4.lean`, ~75 lines)
- **Theorem:** For **every** finite field $F$ of order $q = |F|$ (so for **every** prime power $q = p^r$, **even AND odd** — via `ZMod p` or `GaloisField p r`!):
  $$R_q(K_{2,2}) \ge q^2 + 2.$$
- **Construction:** Vertices `V = Option (F × F)` ($|V| = q^2 + 1$), colors `F`, symmetric coloring:
  $$c(\text{some }(x_1, y_1),\, \text{some }(x_2, y_2)) = x_1 x_2 + y_1 + y_2, \qquad c(\text{none},\, \text{some }(x, y)) = x.$$
- **Proof (~15 lines of ring algebra):** No characteristic restriction whatsoever! For two points in `F × F`, subtracting $(x_1 - x_2) w_1 = y_2 - y_1$ forces $x_1 \ne x_2$, uniquely determining $w_1$ and then $w_2$. For `none` and `(x, y)`, edges to `none` force $w_1 = c$, uniquely determining $w_2 = c - y - xc$.
- **Immediate Corollaries:**
  - $R_2(C_4) \ge 6$, $R_3(C_4) \ge 11$, $R_4(C_4) \ge 18$, $R_5(C_4) \ge 27$, $R_7(C_4) \ge 51$, $R_8(C_4) \ge 66$.
  - $q^2 + 2 \le R_q(K_{2,2}) \le q^2 + q + 1$ for every prime power $q \ge 2$ ($\implies R_q(K_{2,2}) / q^2 \to 1$).
  - Combined with Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`, in Mathlib): $R_k(K_{2,2}) = \Theta(k^2)$ for **all** $k \ge 1$ ($R_k(C_4) > k^2 / 4$ for $k \ge 2$).

#### A4.2. Infinite-Family Quadratic Lower Bounds for $K_{2,t}$ (`Erdos558/LowerBoundsK2t.lean`, ~220 lines total)
Two complementary, super-clean constructions in one modular file:
1. **Part 1 — Lazebnik–Mubayi (2002) (~70 lines, sharp finite constants for same-prime powers):**
   - **Theorem:** Whenever $p$ is prime and $a, b \ge 1$, letting $k = p^a$ and $t = p^b$,
     $$R_k(K_{2, t+1}) \ge t k^2 + 1.$$
   - **Lean Construction:** Let $E = \text{GaloisField } p\ (a + b)$. Using `Module.finrank (ZMod p) E = a + b` and a basis `Module.Basis (Fin (a + b)) (ZMod p) E`, let $\pi : E \to (\text{Fin } a \to \text{ZMod } p)$ project onto the first $a$ coordinates (`Fintype.card (LinearMap.ker π) = p^b = t`). On $V = E \times (\text{Fin } a \to \text{ZMod } p)$ ($|V| = p^{2a+b} = tk^2$), color `((x, y), (x', y')) ↦ π (x * x') + y + y'`. For $x = x', y \ne y'$ there are $0$ common neighbors; for $x \ne x'$, any common neighbor $(u, v)$ satisfies $\pi((x - x')u) = y' - y$ (at most $|\ker \pi| = t$ solutions $u$, each fixing $v$ uniquely).
   - **Instant Frontier Corollaries:**
     - $R_3(K_{2,4}) \ge 28$ ($p=3, a=1, b=1$),
     - $R_4(K_{2,3}) \ge 33$ ($p=2, a=2, b=1$),
     - $R_4(K_{2,5}) \ge 65$ ($p=2, a=2, b=2$).
2. **Part 2 — Füredi-Type Quotient Construction (~150 lines, works for ALL $t \ge 2$, including non-prime-power $t - 1$!):**
   - **Theorem:** For **every** $t \ge 2$, every prime power $q$ with $(t - 1) \mid (q - 1)$ (letting $k_0 = (q - 1)/(t - 1)$), and every prime power $q'$ with $q'^2 + 1 \ge 2 k_0$:
     $$R_{k_0 + q'}(K_{2,t}) \ge (t - 1)k_0^2 + 2 k_0 + 1.$$
   - **Lean Construction:** Let $F = \text{GaloisField } p\ e$ ($|F| = q$), $H = \{h \in F^\times \mid h^{t-1} = 1\}$ (cyclic subgroup of order $t - 1$ via `IsCyclic Fˣ`), $V = (F \times F \setminus \{0\}) / H$, and non-degenerate form $B((u_1, u_2), (v_1, v_2)) = u_1 v_2 + u_2 v_1$ (valid in all characteristics!).
     - Nonzero cosets $F^\times / H$ ($k_0$ colors) are $K_{2,t}$-free via the $2 \times 2$ determinant $\det \ne 0$ for linearly independent $u, v$.
     - Zero-form edges ($B(u, v) = 0$) stay inside orbits $\{L, L^\perp\}$ of size $\le 2 k_0$ under the involution $L(x, y) \mapsto L(x, -y)$ on $\mathbb{P}^1(F)$. Tagging each orbit via $\varphi : V \to \text{Bool} \times (F^\times / H)$ (injective on every orbit!) and pulling back the $C_4$-free $q'$-coloring from `LowerBoundsC4.lean` recolors all zero-form edges with $q'$ extra colors ($q' = O(\sqrt{k_0})$) with **zero BFS / graph-component machinery**.
   - **Infinite Family without Dirichlet's Theorem:** For any $t \ge 2$, choose any prime $p > t - 1$ (`Nat.exists_infinite_primes`) and set $q_n = p^{n \cdot \varphi(t - 1)}$. By Euler's totient theorem (`Nat.ModEq.pow_totient`), $(t - 1) \mid (q_n - 1)$ for all $n \ge 1$! Combined with A3.1, this proves **for every $t \ge 2$** that $\lim_{n \to \infty} R_{k_n}(K_{2,t}) / k_n^2 = t - 1$ (exact leading constant!) and $R_k(K_{2,t}) = \Theta_t(k^2)$ for all $k \ge 1$.

#### A4.3. Alon–Rónyai–Szabó Projective Norm Coloring for $K_{3,3}$ (`Erdos558/LowerBoundsK33.lean`, ~170 lines)
- **Theorem (Alon–Rónyai–Szabó 1999):** For every odd prime $p$ and every prime power $q'$ with $q'^2 + 1 \ge 2(p - 1)$:
  $$R_{p - 1 + q'}(K_{3,3}) \ge p^3 - p^2 + 1.$$
  (At $p = 3$, zero-norm components have size $\le 4 < 6$, so $r = 1$ extra color suffices directly, yielding $R_3(K_{3,3}) \ge 19$!)
- **Lean-Friendly Self-Contained Architecture (zero `GaloisField` / `Algebra.norm` / `Polynomial` overhead!):**
  1. Over $F = \text{ZMod } p$ ($p$ odd prime), $x \mapsto x^2$ fails injectivity at $\pm 1$, hence fails surjectivity (`Finite.injective_iff_surjective`), yielding a non-square $d \in F$ in 3 lines.
  2. Define $E = \text{QuadExt } F\ d$ explicitly as pairs `(re im : F)` with `(a, b) * (c, e) = (ac + dbe, ae + bc)`, ring involution `conj (a, b) = (a, -b)`, and `norm (a, b) = a^2 - d b^2 ∈ F`. Non-squareness of $d$ gives `Field E` with `norm z = 0 ↔ z = 0`.
  3. On $V = E \times F^\times$ ($|V| = p^2(p - 1) = p^3 - p^2$), color edges with $X + Y \ne 0$ by $N(X + Y)/(ab) \in F^\times$ ($p - 1$ colors). Any 3 distinct vertices $(X_i, a_i)$ sharing a common neighbor $(Y, b)$ in color $c$ force $X_1, X_2, X_3$ pairwise distinct; setting $Z = (X_1 + Y)^{-1}$ reduces to two equations in $Z, \bar Z, Z\bar Z$; eliminating $Z\bar Z$ solves $\bar Z = AZ + B$ with $A \ne 0$, leaving a non-degenerate quadratic over the field $E$ ($\le 2$ roots, proved in 3 lines without `Polynomial`!).
  4. Recolor $X + Y = 0$ edges (orbits $\{X, -X\} \times F^\times$ of size $\le 2(p - 1)$) using orbit-tagging + `LowerBoundsC4.lean` ($C_4 \sqsubseteq K_{3,3}$).
  5. Combined with `UpperBounds.lean` ($R_k(K_{3,3}) \le 2k^3 + 4k + 1$) and Bertrand's postulate, proves **$R_k(K_{3,3}) = \Theta(k^3)$ for all $k \ge 1$** (and $(1 - o(1))k^3 \le R_k(K_{3,3}) \le 2k^3 + O(k)$ along $k = p - 1 + q'$).

---

## 2. Track B — Research-Frontier Exact Values & Improved Bounds

Based on `docs/literature_dossier.md` (audited through Radziszowski DS1.18 April 2026 and Reid Ryo Kawane's verified Dec 2026 settlement of $R_3(K_{2,3}) = 20$), we select **three concrete, high-impact Track B targets**, ordered by research novelty and tractability:

### Target B1 (Primary New Frontier): **$R_3(K_{2,4}) \in [28, 31]$** — Gap of ONLY 3 (Open & Uncataloged in DS1.18!)

- **Current best bounds (BOTH proved in Lean 4 by Track A!):**
  - Lower bound $28$: Lazebnik–Mubayi ($\mathbb{F}_9 \times \mathbb{F}_3$, `LowerBoundsK2t.lean`).
  - Upper bound $31$: Unified Spectral Obstruction at $n = 31$ ($A^2 = 7I + 3J$, $m = 7$ non-square, `SpectralUpperBounds.lean`).
  - **Only $n \in \{28, 29, 30\}$ are open!**
- **Lower-Bound Search Plan ($n = 28, 29, 30$):**
  1. *Algebraic / Cayley / Circulant sweep:* Exhaustively search symmetric 3-colorings of $\mathbb{Z}_{28}, \mathbb{Z}_{29}, \mathbb{Z}_{30}$ (e.g., distance partitions on $\mathbb{Z}_{28}, \mathbb{Z}_{29}$ — $3^{14} \approx 4.8 \times 10^6$ is fast in C/Numba/Rust, and symmetry-reduced by $3! = 6$ gives $< 8 \times 10^5$!) and abelian Cayley groups ($\mathbb{Z}_4 \times \mathbb{Z}_7$, $\mathbb{Z}_2 \times \mathbb{Z}_{14}$).
  2. *Seeded local search & SAT on $K_{28}$:* Notice that extending Lazebnik–Mubayi's $K_{27}$ coloring on $\mathbb{F}_9 \times \mathbb{F}_3$ by $\infty$ via $c(\infty, (x, y)) = \pi(x)$ is *almost* $K_{2,4}$-free (it hits codegree $4$ ONLY on pairs with $x_1 - x_2 \in \ker \pi$!). Running simulated annealing / tabu search + SAT (CaDiCaL/Kissat) seeded from $K_{27}$ (and free-form on $K_{28}, K_{29}$) is a prime path to discovering a genuinely new $K_{28}$ (or $K_{29}$) coloring!
  3. *Lean 4 Verification:* Any witness coloring of $K_n$ is stored as an explicit symmetric `Fin n → Fin n → Fin 3` table (or compact `ByteArray`/`Vector` lookup) in `Erdos558/Frontier.lean` and kernel-verified $K_{2,4}$-free via `decide` (checking `∀ c, ∀ u < v, commonNeighbors c u v ≤ 3`: only $3 \times \binom{28}{2} = 1134$ pairs, fast under kernel `decide`!).
- **Upper-Bound Plan ($n = 30$, potentially $n = 29$):**
  1. *Why $n = 30$ is razor-thin for Turán decoupling:* At $n = 30$, $\binom{30}{2} = 435 = 3 \times 145$, whereas KST gives $\operatorname{ex}(30, K_{2,4}) \le 147$ (**only 2 edges of slack!**). For $e = 145$ edges ($\sum d_v = 290$), $\sum \binom{d_v}{2} \ge 20\binom{10}{2} + 10\binom{9}{2} = 1260$ vs. upper limit $3\binom{30}{2} = 1305$ (wedge slack $\le 45$ across $435$ pairs!). Proving $\operatorname{ex}(30, K_{2,4}) \le 144$ immediately yields a **genuinely new published-grade bound $R_3(K_{2,4}) \le 30$**!
  2. *Kawane-style Turán-decoupling pipeline:*
     - Enumerate all degree sequences of $30$-vertex graphs with $e = 145$ edges and $\sum \binom{d_v}{2} \le 1305$.
     - Prune with exact neighborhood-degree sum + low-neighbor threshold inequalities and exact **integer Farkas LP certificates** (verified directly in Lean 4 via dot-product / `decide`!).
     - Attack any surviving degree sequences via SAT (with pinned lex-leader symmetry breaking) producing **LRAT** proof certificates, replayable either via a lightweight kernel-verified RUP/LRAT checker in Lean 4 or audited independently with `cake_lpr` if too large for kernel replay.

### Target B2 (Secondary New Frontiers): **$R_4(K_{2,3}) \in [33, 37]$** (Gap of 4) & **$R_3(K_{2,5}) \in [32, 40]$**

- **$R_4(K_{2,3}) \in [33, 37]$** (Open & uncataloged in DS1.18!):
  - *Track A baseline (Lean-verified):* Lower bound $33$ (`LowerBoundsK2t.lean`, $\mathbb{F}_8 \times \mathbb{F}_4$) and upper bound $37$ (`SpectralUpperBounds.lean`, $A^2 = 7I + 2J$).
  - *Lower-bound attack:* Search cyclic/Cayley/SA/SAT 4-colorings on $K_{33}\dots K_{36}$ (seeded from $\mathbb{F}_8 \times \mathbb{F}_4$).
  - *Upper-bound attack at $n = 36$:* $\binom{36}{2} = 630$, so $\lceil 630/4 \rceil = 158$ edges; KST allows $\le 159$ edges (**only 2 edges of slack!**). Proving $\operatorname{ex}(36, K_{2,3}) \le 157$ via the exact same Turán-decoupling pipeline improves the frontier to $R_4(K_{2,3}) \le 36$!
- **$R_3(K_{2,5}) \in [32, 40]$** (No published lower bound in DS1.18!):
  - *Instant Lean-verified lower bound $32$:* Cubic-residue 3-coloring on $\mathbb{Z}_{31}$ (already checked: $\deg = 10$, max codegree $= 4 \implies R_3(K_{2,5}) \ge 32$!) + upper bound $40$ from `SpectralUpperBounds.lean` ($m = 9 = 3^2, 3 \nmid 13$).
  - *Frontier push:* Circulant / SA / SAT search on $K_{32}\dots K_{39}$ can establish strong new lower bounds (targeting $35$–$38$), each directly kernel-verified in Lean 4.

### Target B3 (Guaranteed High-Impact Lean 4 Certifications): **Wave 6b ($20 \le R_3(K_{2,3}) \le 22$) + Exact Classic Values ($R_2(C_4)=6$, $R_3(C_4)=11$, $R_2(K_{2,3})=10$)**

Zero-risk, high-prestige formalization deliverables in `Erdos558/SmallValues.lean`:
1. **First Lean 4 Formalization of `erdosproblemaday.com/report/558` (Wave 6b): $20 \le R_3(K_{2,3}) \le 22$:**
   - *Lower bound ($R_3(K_{2,3}) \ge 20$):* Kernel-verify the $\mathbb{Z}_{19}$ cubic-residue 3-coloring ($S_0 = \{1,7,8,11,12,18\}$, $S_1 = \{2,3,5,14,16,17\}$, $S_2 = \{4,6,9,10,13,15\}$) in ~30 lines of Lean 4 (`decide` on `Fin 19` pairs: $3 \times \binom{19}{2} = 513$ checks, instant!).
   - *Upper bound ($R_3(K_{2,3}) \le 22$):* **1-line corollary** of `SpectralUpperBounds.lean` ($m = 5$ not a square)!
2. **Exact Small Values:**
   - **$R_2(C_4) = 6$:** Lower bound from `LowerBoundsC4.lean` ($q=2$); upper bound via a 25-line elementary proof (by Burr–Roberts $R_2(K_{1,3}) = 6$, pick a vertex $v$ with $\ge 3$ neighbors in one color and finish by pigeonhole on the remaining 2 vertices).
   - **$R_3(C_4) = 11$:** Lower bound from `LowerBoundsC4.lean` ($q=3$); upper bound via Turán decoupling $\operatorname{ex}(11, C_4) \le 18$ ($3 \times 18 = 54 < 55 = \binom{11}{2}$), proved via a clean degree-sequence + neighborhood case split (only $\Delta \le 6$ with $\sum \binom{d_v}{2} \le 55$ for $\sum d_v = 38$, ~100 lines in Lean 4!).
   - **$R_2(K_{2,3}) = 10$:** Lower bound via the self-complementary $K_3 \square K_3$ (Rook's graph / Paley(9)) 2-coloring of $K_9$ (max codegree $= 2$, ~25 lines); upper bound via short elementary case split on vertex degrees in $K_{10}$ (or compact verified certificate).
   - *(Optional Stretch — Exact $R_3(K_{2,3}) = 20$ in Lean 4):* Only if we build a lean kernel RUP/LRAT + Farkas checker for Target B1; Kawane's 495 DRAT proofs total 15.5M lines, so prioritize Target B1 ($R_3(K_{2,4})$ — genuinely open!) over replaying an already-verified 15.5M-line proof.

---

## 3. Modular Lean 4 File Decomposition (`Erdos558/*.lean`)

Designed as a clean DAG so **5–6 Lean provers + computational searchers can run in parallel with zero file collisions**:

```mermaid
flowchart TD
    S["Erdos558/Statement.lean<br/>(Exact DeepMind 558 predicate)"]
    B["Erdos558/Basic.lean<br/>(Finset K_{s,t} bridge, symmetry, monotonicity, transport)"]
    EF["Erdos558/ExactFamilies.lean<br/>(k=1 exact, K_{1,1}=2)"]
    BR["Erdos558/BurrRoberts.lean<br/>(s=1, t=1 Burr-Roberts exact theorem)"]
    UB["Erdos558/UpperBounds.lean<br/>(Turán decoupling, discrete Jensen, Chung-Graham, sharp K_{2,t}, existence)"]
    SP["Erdos558/SpectralUpperBounds.lean<br/>(Unified B=A-(d/n)J trace obstruction => C_4 & frontier upper bounds)"]
    LC4["Erdos558/LowerBoundsC4.lean<br/>(Lazebnik-Woldar/Ling R_q(C_4) ≥ q^2+2, Θ(k^2))"]
    LK2t["Erdos558/LowerBoundsK2t.lean<br/>(Lazebnik-Mubayi + Füredi quotient for all t≥2)"]
    LK33["Erdos558/LowerBoundsK33.lean<br/>(Alon-Rónyai-Szabó norm coloring R_k(K_{3,3}) = Θ(k^3))"]
    SM["Erdos558/SmallValues.lean<br/>(Wave 6b 20≤R_3(K_{2,3})≤22; R_2(C_4)=6, R_3(C_4)=11, R_2(K_{2,3})=10)"]
    FR["Erdos558/Frontier.lean<br/>(Track B: R_3(K_{2,4}), R_4(K_{2,3}), R_3(K_{2,5}) certified bounds/improvements)"]
    ROOT["Erdos558.lean<br/>(Root barrel + master summary theorems)"]

    S --> B
    B --> EF
    B --> BR
    B --> UB
    UB --> SP
    B --> LC4
    LC4 --> LK2t
    LC4 --> LK33
    BR --> SM
    SP --> SM
    LC4 --> SM
    SP --> FR
    LK2t --> FR
    UB --> FR
    EF --> ROOT
    BR --> ROOT
    SP --> ROOT
    LK2t --> ROOT
    LK33 --> ROOT
    SM --> ROOT
    FR --> ROOT
```

### Parallel Execution Schedule (Zero File Collisions)
- **Phase 0 (Foundation):** `Statement.lean` + `Basic.lean` (`@lean-setup` → verified by `@verifier`).
- **Phase 1 (Maximum Parallelism — 5 Independent Tracks):**
  1. **Prover 1 (`ExactFamilies.lean` + `BurrRoberts.lean`):** Depends only on `Basic.lean`.
  2. **Prover 2 (`UpperBounds.lean` → `SpectralUpperBounds.lean`):** Depends only on `Basic.lean`.
  3. **Prover 3 (`LowerBoundsC4.lean` → `LowerBoundsK2t.lean`):** Depends only on `Basic.lean`.
  4. **Prover 4 (`LowerBoundsK33.lean`):** Starts the quadratic extension `QuadExt` + nonzero norm-coloring `K_{3,3}`-freeness immediately on `Basic.lean`, then links `LowerBoundsC4.lean` for color-0 recoloring.
  5. **Computational Frontier Researcher (Python/C/SAT in `scripts/` — no Lean edits yet!):** Attacks Target B1 ($R_3(K_{2,4}) \in [28, 31]$) and Target B2 ($R_4(K_{2,3}) \in [33, 37]$, $R_3(K_{2,5}) \in [32, 40]$) for new witness colorings and Turán-decoupling proofs!
- **Phase 2 (Synthesis & Certification):**
  - `SmallValues.lean`: Certifies Wave 6b ($20 \le R_3(K_{2,3}) \le 22$), $R_2(C_4) = 6$, $R_3(C_4) = 11$, $R_2(K_{2,3}) = 10$.
  - `Frontier.lean`: Formalizes all certified Track B improvements/witnesses (kernel `decide` / Farkas / LRAT — zero `native_decide`).
  - `Erdos558.lean`: Barrel import + unified summary file, followed by full `@verifier` audit (`lake build`, `#print axioms`, zero `sorry`, zero custom axioms).
