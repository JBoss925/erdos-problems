---
id: feingold-2026-automatic-orders-and-ho-obstructions
title: "Feingold (Dec 2026): All-Stages Ho Non-Extendability, Two-Level Parity-Trie Dichotomy, DRAT Automatic Order Exclusions, and P_109"
type: obstruction
domain: additive-combinatorics
status: proven
confidence: high
author: research-lit
created: 2026-12-22
sources:
  - "https://erdosproblemaday.com/submission/2a55xr"
  - "https://erdosproblemaday.com/submission/8qc3x6"
  - "https://erdosproblemaday.com/submission/paqnjz"
  - "https://erdosproblemaday.com/submission/npbfr7"
tags: [erdos-195, obstruction, ho-non-extendability, parity-trie, automatic-orders, drat, negabinary, external-dag]
edges:
  - to: erdos-195-problem
    rel: obstructs
    note: "Rules out extending Ho's N-permutation to Z, two-level parity-trie 3-AP-free omega-orders, contiguous shell ratios, and small-state automatic omega-orders"
  - to: ho-2026-four-ap-free-nat
    rel: obstructs
    note: "Proves no 4-AP-free bijection N_0 -> Z can restrict on any half-line c + eps*N_0 to Ho's permutation"
  - to: thompson-2026-finitely-many-starts
    rel: analogous_to
    note: "Independently formulates stepwise pre-defusal and acyclic external obligation DAG criteria closely matching Thompson's binary-tail certificate"
  - to: rosales-2026-safe-completion-obstructions
    rel: analogous_to
    note: "Complements Rosales's parity-block obstructions by proving the Two-Level Parity-Trie Dichotomy directly for omega-orders"
---

# Josh Feingold (Dec 9–15, 2026): Infinite-Domain Obstructions & DRAT Automatic $\omega$-Order Exclusions

**Citation:** Josh Feingold, four sequential `PARTIAL` submissions on `erdosproblemaday.com`: `2a55xr` (Dec 9), `8qc3x6` (Dec 10), `paqnjz` (Dec 14), and `npbfr7` (Dec 15, 2026; DRAT/LRAT proofs independently checked with `drat-trim` and `cake_lpr` on Dec 16, 2026).

## 1. Theorem 1: All-Stages Ho Non-Extendability (`npbfr7`)

**Theorem 1 (Feingold, Dec 2026).** *Let $\pi : \mathbb{N}_0 \to \mathbb{N}_0$ ($0, 1, 3, 2, 11, 7, 15, \dots$) be Boon Suan Ho's 4-AP-free bijection (`arXiv:2609.12780`). For **every** $c \in \mathbb{Z}$ and $\varepsilon \in \{\pm 1\}$, **NO** 4-AP-free bijection $\Pi : \mathbb{N}_0 \to \mathbb{Z}$ restricts on $c + \varepsilon \mathbb{N}_0$ to $c + \varepsilon \pi$.*

**Proof Mechanism:**
By affine invariance, fix $c = 0, \varepsilon = 1$. Inducting across Ho's recursive stages $P_s = E(P_{s-1}, \{t_s\})$ ($t_s = 2^{s-1}$, $M_s = \max P_s$, $\phi_r(y) = 2^r(y+1) - 1$):
- At every stage $s \ge 3$, Ho's depth-$r_s$ odd recursion has target width $L_s \ge 4$ ($L_3 = 4$, $L_s \ge 5$ for $s \ge 4$).
- Setting $y_s = \lfloor (L_s - 2)/2 \rfloor \ge 1$ and $b_s = \phi_{r_s}(y_s) > M_{s-1}$ forces $b_s \prec 2b_s + 1$ in stage $s$, while $3b_s + 2 = \phi_{r_s}(3y_s + 2) > M_s$ enters strictly later!
- In any $\omega$-extension $\Pi : \mathbb{N}_0 \to \mathbb{Z}$ of $\pi$, only finitely many elements of $\mathbb{N}_0$ precede $-1$; let $M^* = \max(\{x \in \mathbb{N}_0 : x \prec -1\} \cup \{0\}) < \infty$. Choosing any $s \ge 3$ with $M_{s-1} \ge M^*$ forces the cross-zero monotone 4-AP
  $$-1 \;\prec\; b_s \;\prec\; 2b_s + 1 \;\prec\; 3b_s + 2!$$
*(Verified explicitly through stage 4: $P_4$ of length 354 already contains 34 witnesses $b \ge 1$ with $b \prec 2b+1 \prec 3b+2$, including $b_3 = 7$ and $b_4 = 1311$! Notice the structural root cause: Ho's $\pi(\mathbb{N}_0)$ has **0 decreasing 3-APs vs. 186 increasing 3-APs** in its first 354 terms, relying on the absorbing floor at $0$!)*

---

## 2. Theorem 2: Two-Level Parity-Trie Obstruction (`npbfr7`)

**Theorem 2 (Feingold, Dec 2026; hand-verified by referee).** *Let $\prec$ be **any** $\omega$-order on $\mathbb{Z}$, $k \ge 0$, $C_c, C_s \pmod{2^{k+1}}$ the two subcosets of one mod-$2^k$ coset, and $C_{s,0}, C_{s,1} \pmod{2^{k+2}}$ the two subcosets of $C_s$. Then $\prec$ **CANNOT** simultaneously avoid monotone $(C_s, C_c, C_s)$ 3-APs and monotone $(C_{s,1}, C_{s,0}, C_{s,1})$ 3-APs.*

**Proof (Census-Swap vs. $\omega$-Growth — completely elementary!):**
1. **Symmetry Criterion:** For disjoint $A, B \subset \mathbb{Z}$ with $2B - A \subseteq A$, an $\omega$-order avoids $(u, x, 2x-u) \in A \times B \times A$ iff for every $x \in B$, the finite predecessor set $P_A(x) = \{u \in A : u \prec x\}$ is **$x$-symmetric** ($u \in P_A(x) \iff 2x - u \in P_A(x)$).
2. **Swap Identity:** Avoiding $(C_s, C_c, C_s)$ makes $S_b = P_{C_s}(b)$ symmetric about $b \in C_c$. Since $\nu_2((2b-u) - u) = k + 1$, reflection $u \mapsto 2b - u$ **bijectively swaps $C_{s,0} \leftrightarrow C_{s,1}$** inside $S_b$, forcing exact census balance:
   $$|S_b \cap C_{s,0}| = |S_b \cap C_{s,1}| \qquad (\forall b \in C_c).$$
3. **$\omega$-Growth Contradiction:** Avoiding $(C_{s,1}, C_{s,0}, C_{s,1})$ makes $T_i = P_{C_{s,1}}(x_i)$ (where $C_{s,0} = \{x_1 \prec x_2 \prec \dots\}$) finite, $x_i$-symmetric, and of **even** cardinality (no fixed point in $C_{s,1}$). Once $i \ge i_0$ ($T_{i_0} \neq \emptyset$), $T_i \subseteq T_{i+1}$ have **different arithmetic means** ($x_i \neq x_{i+1}$), forcing $T_i \subsetneq T_{i+1}$ and $|T_{i+1}| \ge |T_i| + 2$, hence $|T_{i_0 + t}| \ge 2(t+1)$! Choosing $b \in C_c$ after $x_{2i_0 - 1}$ gives $r = |S_b \cap C_{s,0}| \ge 2i_0 - 1$ and $T_r \subseteq S_b \cap C_{s,1}$, forcing $|S_b \cap C_{s,1}| \ge 2(r - i_0 + 1) > r$, contradicting balance! $\square$

**Corollary (Parity-Trie Dichotomy):** Any $\omega$-order on $\mathbb{Z}$ avoiding monotone `(odd, even, odd)` 3-APs MUST admit **both** monotone `(3 mod 4, 1 mod 4, 3 mod 4)` and `(1 mod 4, 3 mod 4, 1 mod 4)` 3-APs!

---

## 3. DRAT-Certified Automatic $\omega$-Order Exclusions (`npbfr7`)

Feingold encoded least-significant-digit-first (LSD-first) **automatic $\omega$-orders** on $\mathbb{Z}$ (where $x \prec y$ is decided by an $S$-state deterministic finite automaton reading digit pairs $(d_i(x), d_i(y))$ in negative base $-B$ or signed base $+2$, with explicit cycle-freeness enforcing order type $\omega$) into static CNFs with DRAT/LRAT proofs (verified by `drat-trim` and `cake_lpr`):

| Numeration Base | Forbidden Length $k$ | State Count $S$ | Result on $\mathbb{Z}$ |
|---|---|---|---|
| Base $-2$ (negabinary) | $k = 5$ | $S = 2$ | **SAT** ($S^*(-2, 5) = 2$! Minimal 2-state 5-AP-free $\omega$-order!) |
| Base $-3$ | $k = 5$ | $S = 2 / 3$ | UNSAT ($S=2$) / **SAT** ($S=3$: $S^*(-3, 5) = 3$) |
| Base $-4$ | $k = 5$ | $S \le 4$ | UNSAT ($S^*(-4, 5) \ge 5$) |
| Signed base $+2$ (`sb+2`) | $k = 5$ | $S \le 4$ / $26$ | UNSAT ($S \le 4$); explicit 26-state witness `SB2` |
| **Base $-2$** | **$k = 4$** | **$S \le 7$** | **UNSAT (DRAT-certified)** — no 4-AP-free DFA ($\le 7$ states) |
| **Base $-3$** | **$k = 4$** | **$S \le 5$** | **UNSAT (DRAT-certified)** |
| **Base $-4$** | **$k = 4$** | **$S \le 5$** | **UNSAT (DRAT-certified)** |
| **Signed base $+2$** | **$k = 4$** | **$S \le 5$** | **UNSAT (DRAT-certified)** |

*(Remarkably, base $-2$ admits a **2-state** automatic 5-AP-free $\omega$-order on $\mathbb{Z}$ — far simpler than Adenwalla's powers-of-8 shells — yet **no** 4-AP-free DFA exists in base $-2$ through $S = 7$ states!)*

---

## 4. Contiguous Prefixes, External Obligation DAG & Shell Squeeze (`2a55xr`)

- **Lemma 1 (Stepwise Pre-Defusal & Acyclic External DAG):** In any 4-AP-free bijection $\mathbb{N}_0 \to \mathbb{Z}$, every finite prefix $P_m$ must (1) pre-defuse every internal 3-AP $(a, b, c)$ ($2c-b$ appears before $c$), and (2) induce an **acyclic** directed external obligation graph $G(P_m)$ on $\mathbb{Z} \setminus P_m$ with edge $2b-a \to 3b-2a$ for every pair $a \prec_{P_m} b$ with $2b-a, 3b-2a \notin P_m$.
- **Explicit Witness $P_{109}$:** Verified 109-term contiguous prefix covering $[-27, +81]$ across 5 alternating-sign shells `[1, 3, 9, 27, 81]` with 575 pre-defused 3-APs and a 2,385-edge acyclic $G(P_{109})$.
- **Double-Sided Contiguous Shell Squeeze:** Contiguous alternating-sign shells $\{0\} \sqcup [1, R_1] \sqcup [-R_2, -1] \sqcup \dots$ get pinched at $K = 5\text{–}6$ shells between a **lower growth wall** ($R_k \ge 3 R_{k-2} + 2 R_{k-3}$, ratio $\ge 1 + \sqrt{3} \approx 2.732$, preventing 3-shell cross-zero 4-APs) and an **upper forced-edge wall** (ratio $> 3.0$ or $K = 6$ at ratio $3.0$ is UNSAT in CaDiCaL).
- **Proposition 3 ($5R$ Interval Jump):** If $[-R, R]$ and $[-R', R']$ ($R' \ge 3R$) are both prefixes of a 4-AP-free bijection, then necessarily $R' \ge 5R$ (else $(-\varepsilon R, \varepsilon R, 3\varepsilon R)$ violates pre-defusal!).

## Open Questions & Bridge Hooks

- **Bridge to Automatic Sequences & Büchi Automata:** The existence of a **2-state** base-$(-2)$ automatic 5-AP-free $\omega$-order vs. UNSAT for 4-AP-free through $S = 7$ raises a concrete theoretical question: **Is there ANY $k$-automatic (or negabinary-automatic) 4-AP-free $\omega$-order on $\mathbb{Z}$ for ANY finite $S$?** Since automatic $\omega$-orders have **linear / polynomial cover time $T(r)$**, combining automata structure with [[lopez-sanz-2026-finite-cut-packing]] or [[martini-2026-rank-growth-bounds]] could potentially prove **no automatic $\omega$-order of $\mathbb{Z}$ is 4-AP-free**!
- **Bridge to Census-Swap / Symmetry Invariants:** Feingold's Theorem 2 (the arithmetic-mean monotonicity of finite $x_i$-symmetric predecessor sets!) is a remarkably clean invariant — can an analogue of the **mean-shift argument** be applied to 4-AP pre-defusal sets on $\mathbb{Z}$?
