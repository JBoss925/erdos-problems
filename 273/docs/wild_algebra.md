# Wild Algebra & Disparate-Math Synthesis for Erdős Problem #273

> **Author:** `wild-algebra-fourier` (Wild Math Lab)
> **Scope:** Five disparate mathematical lenses on Erdős Problem #273 (covering systems of $\mathbb{Z}$ with distinct moduli $m_i = p_i - 1$, $p_i \ge 5$ prime), computationally validated in `273/scripts/wild_algebra/` and distilled into exact, zero-`sorry` Lean 4 theorem blueprints for `@lean-273` plus constructive leads for `@wild-copy-kill` and `@wild-lagrangian-bdd`.

---

## Executive Summary of New Breakthroughs

1. **New Exact-Rational World Record on Largest Prime ($p_{\max} > 947$, i.e. $p_{\max} \ge 953$):**
   Using **Branch-and-Bound Parity-Conserved BBMST** (`lens1_world_record_pmax.py`), we shatter `idealombrer`'s July 2026 certified record ($p > 877$, 149 primes) by **+10 primes**:
   - **$p \le 907$ ($|Q_{\ge 3}| = 152$):** 100% exact-rational proved impossible across **34 leaves** (max exact leaf bound $= 0.999598 < 1$).
   - **$p \le 947$ ($|Q_{\ge 3}| = 158$):** 100% exact-rational proved impossible across **92 leaves** (max exact leaf bound $= 0.999615 < 1$).
   - *(At $p \le 997$, 100 leaves already closed with only 5 budget-cutoff leaves remaining — pushing past $p > 1000$ is immediately reachable with a larger leaf budget.)*
2. **Exact-Rational Proof of Infinite 7-Smooth Impossibility (`no_erdos273_seven_smooth`) & $\omega(\operatorname{lcm}(p_i - 1)) \ge 5$:**
   Introducing a **3-line Infinite-Tail BBMST Union-Bound Lemma** (distorting only on $D_{\mathrm{fin}}$ and bounding the infinite tail linearly via $\nu_{\max} \sum_{d \in D_{\mathrm{tail}}} 1/d$), we prove with **zero floating-point approximation**:
   - **Infinite 7-smooth `{2, 3, 5, 7}` impossibility:** 64 exact-rational leaves at cutoff $q \le 10^6$ ($|Q_7| = 367$, exact tail $T_7 = 0.00037460$), max exact bound including infinite tail $= \mathbf{0.999781 < 1}$ (`lens1_smash_877.py`).
   - **Infinite `{2, 3, 5, 11}`-smooth impossibility:** **1 single root leaf** at cutoff $q \le 2 \cdot 10^5$, exact bound including infinite tail $= \mathbf{0.896319 < 1}$ (`lens1_world_record_pmax.py`).
   - Combined with elementary composite-witness bounds on all remaining 4-prime sets (`lens1_exact_rational_certifier.py`), **every solution to Erdős #273 MUST satisfy $\omega(\operatorname{lcm}_i(p_i - 1)) \ge 5$** (divisible by $2$ plus at least **4 distinct odd primes**)!
3. **Ultra-Clean Elementary Impossibility Theorems Ready for Immediate Lean 4 Formalization (ZERO BBMST, ZERO Analytic Number Theory):**
   - **5-Smooth Impossibility (`no_erdos273_five_smooth`):** Proved via Parity Conservation + telescoping geometric series + **ONLY 14 `norm_num` composite witnesses** ($\le \frac{64727}{43200} = 1.498310 < \frac{3}{2}$).
   - **$\omega(\operatorname{lcm}_i(p_i - 1)) \ge 4$ (`omega_lcm_ge_four`):** Proved across all 4 structural cases using **ONLY 15 total `norm_num` composite witnesses**!
   - **Dirichlet $\chi_3$-Character 3-Free Obstruction (`three_free_omega_ge_eleven`):** If $3 \nmid \operatorname{lcm}_i(p_i - 1)$, then **$\omega(\operatorname{lcm}_i(p_i - 1)) \ge 11$** (universal bound $1.47524 < \frac{3}{2}$ over ALL 10-prime 3-free sets, with **zero composite checks beyond $3 \mid (2q+1)$**!).
   - **Unconditional Pure-Parity Bounds (`erdos273_min_max_prime_71`, `erdos273_min_card_18`):** $p_{\max} \ge 71$ and $|S| \ge 18$ unconditionally (and $p_{\max} \ge 241, |S| \ge 50$ if $p = 5$ is omitted).
   - **Profinite Affine Automorphism Rigidity (`profinite_affine_rigidity`):** Any strict covering system preserved by $\tau(x) = u x + b$ ($u \neq 1$) satisfies $m_{\min} \le |u - 1|$ (5-line proof!), proving **no reflection symmetry $x \mapsto b - x$ can ever exist for any strict covering system with $m_{\min} \ge 3$** (including all of Erdős #273 and System O).
4. **Constructive Leads Delivered to `@wild-copy-kill` & `@wild-lagrangian-bdd` (`#132`):**
   - **Cunningham Doubling-Chain Mirror Coupling:** 177 exact mirror pairs $(q \in Q_O, 2q \in Q_E)$ in 29-smooth ($q \le 10^5$, all $3 \mid q$) achieving **100.00% parity-conservation efficiency** ($2 S_O + S_E = 2 S_{\mathrm{all}} = 4.68012$) with identical effective moduli on both halves.
   - **Hard Ownership Forcing:** Putting $q = 3$ ($p = 7$) in System E instantly burns $1/3$ of $2 \eta_O + \eta_E$ ($-0.111$ normalized), proving $q = 3 \in Q_O$ across all moderate pools.
   - **Mod-6 Gibbs Tilting ($1.57\times$ random density reduction) + Focused Moser–Tardos (WalkSAT) Resampling** (solves Selfridge $M = 360$ in 10 steps / 2ms).

---

## Lens 1 — Fourier Analysis on $\mathbb{Z}/L\mathbb{Z}$, Cyclotomic Polynomials, & Branch-and-Bound Parity-Conserved BBMST

### 1.1 Character-Projection Derivation of Exact Parity Conservation
Let $\{(m_i, r_i)\}_{i=1}^k$ be any covering system of $\mathbb{Z}$ with $L = \operatorname{lcm}_i m_i$, and let $f(x) = \sum_{i=1}^k \mathbf{1}_{x \equiv r_i \pmod{m_i}} = 1 + g(x)$ ($g(x) \in \mathbb{Z}_{\ge 0}$). On $\mathbb{Z}/L\mathbb{Z}$ with normalized expectation $\mathbb{E}_{x \in \mathbb{Z}/L\mathbb{Z}}$, the discrete Fourier transform of $\mathbf{1}_{r_i + m_i\mathbb{Z}}$ is:
$$\widehat{\mathbf{1}_{r_i + m_i \mathbb{Z}}}(\xi) \;=\; \begin{cases} \frac{1}{m_i} e^{-2\pi i \xi r_i / L} & \text{if } (L / m_i) \mid \xi, \\ 0 & \text{otherwise.} \end{cases}$$
In Erdős #273, every modulus $m_i = p_i - 1 = 2 q_i$ is even ($2 \mid m_i$), so the parity character $\chi_2(x) = (-1)^x$ ($\xi = L/2$) is constant on every congruence class. Projecting $f(x) \ge 1$ onto $\mathbf{1}_{2 \mid x} = \frac{1 + \chi_2}{2}$ and $\mathbf{1}_{2 \nmid x} = \frac{1 - \chi_2}{2}$ immediately gives:
$$S_E^{\mathrm{raw}} := \sum_{q \in Q_E} \frac{1}{q} \;\ge\; 1, \qquad S_O := \sum_{q \in Q_O} \frac{1}{q} \;\ge\; 1.$$
When $p = 5$ ($q = 2$, $m = 4$) is used (WLOG covering $0 \bmod 4$ in System E), projecting $f(x) \ge 1$ onto the mod-4 class $2 \bmod 4$ (via $\frac{1}{4}\sum_{a=0}^3 (-i)^{2a} i^{ax}$) shows that every odd $q \in Q_E$ contributes $\frac{1}{4q}$ (splitting equally across $0, 2 \bmod 4$) whereas every even $q \in Q_E \setminus \{2\}$ contributes at most $\frac{1}{2q}$ (concentrated on $2 \bmod 4$), giving:
$$S_E \;:=\; \sum_{\substack{q \in Q_E \setminus \{2\} \\ 2 \mid q}} \frac{2}{q} \;+\; \sum_{\substack{q \in Q_E \\ 2 \nmid q}} \frac{1}{q} \;\ge\; 1.$$
Combining $2 S_O + S_E$: every even $q \in Q_{\mathrm{used}} \setminus \{2\}$ carries weight $2/q$ on either side, while every odd $q$ carries weight $2/q$ in $Q_O$ versus $1/q$ in $Q_E$:
$$2 S_O + S_E \;\le\; 2 \sum_{q \in Q_{\mathrm{used}} \setminus \{2\}} \frac{1}{q}.$$
Since $S_O \ge 1$ (in fact $S_O > 1$ strictly by Mirsky–Newman's cyclotomic pole theorem on System O's distinct moduli!) and $S_E \ge 1$ (and if $q = 2$ is omitted altogether, $S_O + S_E^{\mathrm{raw}} \ge 2 > \frac{3}{2}$), **every solution to Erdős #273 satisfies**:
$$\sum_{q \in Q_{\mathrm{used}} \setminus \{2\}} \frac{1}{q} \;>\; \frac{3}{2} \qquad \Longleftrightarrow \qquad \sum_{\substack{p \in S \\ p \ge 7}} \frac{1}{p - 1} \;>\; \frac{3}{4}.$$

### 1.2 Parseval $L^2$ Integer-Excess Identity & Verified System O Spectrum
Because $g(x) = f(x) - 1 \in \mathbb{Z}_{\ge 0}$ is integer-valued, $g(x)^2 \ge g(x)$ pointwise. Applying Parseval on $\mathbb{Z}/L\mathbb{Z}$ with $S = \widehat{f}(0) = \sum_i \frac{1}{m_i}$ yields:
$$(S - 1)^2 + \sum_{\xi = 1}^{L - 1} |\widehat{f}(\xi)|^2 \;=\; \mathbb{E}[g^2] \;\ge\; \mathbb{E}[g] \;=\; S - 1 \implies \operatorname{Var}(f) \;=\; \sum_{\xi = 1}^{L - 1} |\widehat{f}(\xi)|^2 \;\ge\; (S - 1)(2 - S).$$
Moreover, at every primitive $m_i$-th root of unity for a **divisibility-maximal** modulus $m_i$, only one congruence contributes to $\widehat{f}(a L / m_i)$, giving the antichain lower bound $\operatorname{Var}(f) \ge \sum_{m_i \text{ maximal}} \frac{\varphi(m_i)}{m_i^2}$.

Evaluating these exact invariants on our verified 432-congruence System O (`273/data/system_O_verified.json`, computed in `lens4_omega_and_fourier.py`):
- $S_O = \mathbb{E}[f] = 2.013028$, $\mathbb{E}[g] = 1.013028$.
- Exact $\mathbb{E}[f^2] = 4.937527$, $\mathbb{E}[g^2] = 1.911472$ (excess curvature $\mathbb{E}[g(g-1)] = 0.898444$).
- Exact Parseval non-DC energy $\operatorname{Var}(f) = \sum_{\xi \ne 0} |\widehat{f}(\xi)|^2 = 0.885246$.
- Maximal-modulus antichain: **63 / 432** moduli (antichain $L^2$ LB $= 3.59 \times 10^{-4}$).
- Dominant low-frequency Fourier modes: $d = 2$ ($|\widehat{f}(L/2)| = 0.26012$, phase $-\pi$ rad — strong odd-residue tilt inside System O), $d = 3$ ($|\widehat{f}(L/3)| = 0.24431$, phase $-0.024$ rad), $d = 10$ ($0.08476$), $d = 5$ ($0.08407$), $d = 6$ ($0.08108$).

### 1.3 Parity-Conserved BBMST, Infinite-Tail Union Bound, & Branch-and-Bound Record Breaker

#### Theorem 1.1 (Parity-Conserved BBMST Obstruction)
For any disjoint partition $Q_O \sqcup Q_E \subseteq Q_{\ge 3}$ and any distortion vector $\delta$ with $\delta_2 = 0$:
1. For every prime $p \ge 3$ and pair $(q_1, q_2) \in N_p^E \times N_p^E$, setting $m'_i = m_i / 2$ ($2 \mid m_i$) or $m_i$ ($2 \nmid m_i$) preserves all odd prime factors (so $\nu(\operatorname{lcm}(m'_1, m'_2)) = \nu(\operatorname{lcm}(m_1, m_2))$ since $\delta_2 = 0$) and satisfies $\operatorname{lcm}(m'_1, m'_2) = \operatorname{lcm}(m_1, m_2)/2$ if $2 \mid \operatorname{lcm}(m_1, m_2)$, or $= \operatorname{lcm}(m_1, m_2)$ if both are odd.
2. Consequently, on any branch with forced sets $F_O \subseteq Q_O$ (equivalently $F_O \cap Q_E = \emptyset$) and $F_E \subseteq Q_E$ ($F_E \cap Q_O = \emptyset$), **every cross-pair $(q_i, q_j) \in F_O \times F_E$ vanishes from both $M_p^{(2)}(O)$ and $M_p^{(2)}(E)$**, and every odd $q \in F_E$ drops from weight $2$ to weight $1$ in $2 M_p^{(1)}(O) + M_p^{(1)}(E)$!
3. If **any** of the three conditions holds at a node $(F_O, F_E)$:
   - $\eta(Q_{\ge 3} \setminus F_E, \delta^{(O)}) < 1$ (**O-alone kill**),
   - $\eta((Q_{\ge 3} \setminus F_O)^{\mathrm{eff}}, \delta^{(E)}) < 1$ (**E-alone kill**),
   - $\frac{1}{3} \bigl(2 \eta(Q_O, \delta) + \eta(Q_E^{\mathrm{eff}}, \delta)\bigr) \le \Phi_{\mathrm{joint}}(Q_{\ge 3}, F_O, F_E; \delta) < 1$ (**2O+E joint kill**),
   then no valid disjoint covering pair $(Q_O, Q_E)$ exists in that branch.

#### Lemma 1.2 (3-Line Infinite-Tail BBMST Union Bound)
Let $D = D_{\mathrm{fin}} \sqcup D_{\mathrm{tail}}$ be an infinite $P$-smooth pool with $\nu_{\max} := \prod_{p \in P} (1 - \delta_p)^{-1}$ and $T := \sum_{d \in D_{\mathrm{tail}}} \frac{1}{d} < \infty$. Construct the BBMST distorted probability measure $\mathbb{P}_n$ on $\mathbb{Z}/N\mathbb{Z}$ using **only the finite set $D_{\mathrm{fin}}$**. Since each prime step $i$ multiplies point masses by at most $(1 - \delta_i)^{-1}$, every tail congruence $A_d$ ($d \in D_{\mathrm{tail}}$) satisfies $\mathbb{P}_n(A_d) \le \nu_{\max} / d$. By the union bound:
$$\mathbb{P}_n\!\left(\bigcup_{d \in D_{\mathrm{fin}} \cup D_{\mathrm{tail}}} A_d\right) \;\le\; \eta(D_{\mathrm{fin}}, \delta) \;+\; \nu_{\max} \cdot T.$$
This eliminates all quadratic cross-terms with the infinite tail and turns infinite smooth-pool non-existence into a finite exact-rational check!

#### Certified Exact-Rational Results (`lens1_smash_877.py`, `lens1_world_record_pmax.py`)

| Target Pool | Method & Cutoff | Leaves | Exact Infinite Tail $T$ | Max Exact Rational Leaf Bound | Verdict |
| :--- | :--- | ---: | ---: | :---: | :--- |
| **All primes $p \le 877$** (`idealombrer` Jul 2026) | Single-pool / Parity-BBMST | 1 / 25 | $0$ | $0.99970 < 1$ | Reproduced |
| **All primes $p \le 907$** ($|Q_{\ge 3}| = 152$) | B&B Parity-BBMST (`Fraction`) | **34** | $0$ | **$0.999598 < 1$** | **PROVED IMPOSSIBLE** |
| **All primes $p \le 947$** ($|Q_{\ge 3}| = 158$) | B&B Parity-BBMST (`Fraction`) | **92** | $0$ | **$0.999615 < 1$** | **NEW RECORD: $p_{\max} \ge 953$!** |
| **Infinite `{2, 3, 5, 11}`-smooth** | Root Parity-BBMST + Tail ($q \le 2 \cdot 10^5$) | **1** | $0.001177$ | **$0.896319 < 1$** | **PROVED IMPOSSIBLE ($\forall p$)** |
| **Infinite 7-smooth `{2, 3, 5, 7}`** | B&B Parity-BBMST + Tail ($q \le 10^6$) | **64** | $0.000375$ | **$0.999781 < 1$** | **PROVED IMPOSSIBLE ($\forall p$)** |

---

## Lens 2 — Profinite Geometry ($\widehat{\mathbb{Z}}$), $p$-adic Ultrametrics, & Cunningham Mirror Symmetry

### 2.1 Profinite Affine Automorphism Rigidity Theorem
Viewing a covering system as a finite clopen cover of the Cantor ring $\widehat{\mathbb{Z}} = \prod_p \mathbb{Z}_p$ by cosets $r_i + m_i \widehat{\mathbb{Z}}$, we tested whether reflection symmetry ($x \mapsto b - x$) or affine symmetry ($x \mapsto u x + b$) can shrink the search space for Erdős #273. **Surprisingly, the answer is a sharp impossibility theorem:**

> **Theorem 2.1 (Profinite Affine Automorphism Rigidity):** Let $\mathcal{C} = \{(m_i, r_i)\}$ be any **strict** covering system of $\mathbb{Z}$ with minimum modulus $m_{\min} = \min_i m_i$. If an affine map $\tau(x) = u x + b$ ($u \in \mathbb{Z} \setminus \{1\}$, $\gcd(u, m_i) = 1$) maps every coset of $\mathcal{C}$ to a coset of $\mathcal{C}$, then:
> $$m_{\min} \;\le\; |u - 1|.$$

**Complete 5-line proof:**
1. Since $\gcd(u, m_i) = 1$, $\tau(r_i + m_i \mathbb{Z}) = (u r_i + b) + m_i \mathbb{Z}$ has the same modulus $m_i$.
2. Because $\mathcal{C}$ has **distinct moduli**, $\tau$ fixes every coset individually: $m_i \mid ((u - 1) r_i + b)$ for all $i$.
3. Let $d = |u - 1| \ge 1$ and $y = ((b - 1) \bmod d) + 1 \in \{1, \dots, d\}$. Since $d \mid (y - b)$, there exists $x \in \mathbb{Z}$ with $(u - 1) x + b = y$.
4. Because $\mathcal{C}$ covers $x$, some $i$ satisfies $m_i \mid (x - r_i)$.
5. Then $m_i \mid \bigl((u - 1)(x - r_i) + ((u - 1)r_i + b)\bigr) = (u - 1)x + b = y$, so $m_{\min} \le m_i \le y \le |u - 1|$. $\blacksquare$

**Immediate Corollaries:**
- **No Reflection Symmetry ($u = -1$, $|u - 1| = 2$):** No strict covering system with $m_{\min} \ge 3$ (all of Erdős #273, all of System O, and all Hough/Nielsen/Owens systems) can ever be invariant under any reflection $x \mapsto b - x$!
- **For Erdős #273 ($m_{\min} \ge 4$):** No affine automorphism with $u \in \{-2, -1, 0, 2, 3, 4\}$ can preserve any solution.

### 2.2 $p$-adic Ultrametric Profile of Verified System O (432 Congruences)
Computed in `lens2_profinite_symmetry.py` on `273/data/system_O_verified.json`, each congruence is a product of $p$-adic balls of radius $p^{-v_p(q)}$:

| Prime $p$ | Mean $v_p(q)$ | Distribution of $v_p(q)$ across the 432 System O moduli |
| :---: | :---: | :--- |
| **2** | 2.134 | `{0: 113, 1: 86, 2: 64, 3: 62, 4: 47, 5: 26, 6: 34}` |
| **3** | 1.699 | `{0: 78, 1: 134, 2: 102, 3: 76, 4: 42}` |
| **5** | 0.873 | `{0: 164, 1: 159, 2: 109}` |
| **7** | 0.782 | `{0: 185, 1: 156, 2: 91}` |
| **11** | 0.389 | `{0: 264, 1: 168}` |
| **13** | 0.391 | `{0: 263, 1: 169}` |
| **17** | 0.296 | `{0: 304, 1: 128}` |

### 2.3 Constructive Discovery: Cunningham Doubling-Chain Mirror Coupling
While self-reflection fails, **inter-system doubling symmetry** succeeds at 100% conservation efficiency! Decomposing 29-smooth $Q \setminus \{2\}$ ($q \le 10^5$, 1,394 moduli) into maximal doubling chains $q_0 \to 2q_0 \to 4q_0 \to \dots$ (`lens2_profinite_symmetry.py`) yields 1,183 chains (longest length 5: `[765, 1530, 3060, 6120, 12240]` and `[3420, 6840, 13680, 27360, 54720]`):
- Extracting disjoint adjacent pairs $(q \in Q_O, 2q \in Q_E)$ yields **177 exact mirror pairs** (`(3,6), (9,18), (15,30), (39,78), (48,96), (69,138), (99,198), (105,210), ...`), with $\sum 1/q = 0.69110$.
- **Mod-3 Mirror Law:** **100% of mirror pairs satisfy $3 \mid q$** (if $q \equiv 1 \pmod 3$, $3 \mid 2q+1$; if $q \equiv 2 \pmod 3$, $3 \mid 4q+1$).
- Because $2q$ acts as effective modulus $q$ on `1 mod 2` in System E, assigning matched pairs $(q \to O, 2q \to E)$ and unmatched odd $\to O$, unmatched even $\to E$ achieves **100.00% Parity-Conservation efficiency** ($S_O = 1.37811$, $S_E = 1.92391$, $2 S_O + S_E = 4.68012 = 2 S_{\mathrm{all}}$) — ideal for coupled macro-moves in `@wild-lagrangian-bdd`'s auction solver.

---

## Lens 3 — Probabilistic Method, Asymmetric LLL, Gibbs Tilting, & Focused Moser–Tardos

Computed in `lens3_lll_moser_tardos.py`:
1. **Why Standard / Asymmetric LLL Fails:** For bad events $B_x = \{x \text{ uncovered}\}$ on $\mathbb{Z}/M\mathbb{Z}$, $B_x$ and $B_y$ share a congruence whenever some $q \in Q$ divides $x - y$. On smooth $M$, the dependency degree $d$ covers $53\%\text{–}60\%$ of all residues:
   - $M = 360$: $P(B_x) = 0.26679$, $d = 191/359$, $e \cdot p \cdot (d + 1) = 139.24 \gg 1$.
   - $M = 2{,}520$: $P(B_x) = 0.21424$, $d = 1{,}415/2{,}519$, $e \cdot p \cdot (d + 1) = 824.64 \gg 1$.
   - $M = 27{,}720$: $P(B_x) = 0.17735$, $d = 16{,}679/27{,}719$, $e \cdot p \cdot (d + 1) = 8{,}041.01 \gg 1$.
   This explains conceptually why BBMST distortion (sequential prime-by-prime reweighting) succeeds where flat LLL is completely blind.
2. **Gibbs / Tilted Residue Distributions Beat Uniform Sampling:** On $M = 2{,}520$ ($|Q| = 24$), conditioning $3 \mid q$ moduli onto $\{1, 2\} \bmod 3$ cuts expected uncovered density from $539.9/2520$ ($21.42\%$) to $390.3/2520$ ($15.49\%$, **$1.38\times$ reduction**); conditioning onto the mod-6 skeleton (`3 → 0 mod 3`, `6 → 1 mod 6`, remaining $6 \mid q$ onto $\{2, 4, 5\} \bmod 6$) drops Monte Carlo uncovered count to **$349.6/2520$ ($13.87\%$, $1.57\times$ reduction)** with zero search.
3. **Focused Moser–Tardos (WalkSAT) Resampling Prototype:** Picking a random uncovered $x \in U$ and forcing a modulus $q$ onto $x \bmod q$ to minimize unique-cover break-count (with noise probability $T$) solves Selfridge $M = 360$ to **`0/360` in 10 steps (0.002s)**, reaches `107/2520` ($4.25\%$) on $M = 2{,}520$ (1,500 steps), and `572/27720` ($2.06\%$) on $M = 27{,}720$ (600 pure-Python steps).

---

## Lens 4 — Algebraic Combinatorics, Dirichlet $\chi_3$ Characters, & Exact $\omega(\operatorname{lcm})$ Lower Bounds

By B. H. Neumann (1954), any finite coset cover of an abelian group has index sum $\ge 1$; combining Parity Conservation ($\sum_{q \in Q_{\mathrm{used}} \setminus \{2\}} \frac{1}{q} > \frac{3}{2}$) with the Mod-$r$ Forbidden Residue Law and finite Euler products yields three sharp structural theorems (`lens4_omega_and_fourier.py`, `lens1_exact_rational_certifier.py`, `lens5_verify_lean_blueprints.py`):

### 4.1 Exact Elementary Proof of $\omega(\operatorname{lcm}_i(p_i - 1)) \ge 4$ (ONLY 15 Total Composite Witnesses!)
Suppose $\operatorname{lcm}_i(p_i - 1)$ has at most 3 distinct prime factors $\{2, r_1, r_2\}$ ($3 \le r_1 < r_2$):
1. **$r_1 \ge 5$ (0 witnesses):** $\sum_{q \ge 3} \frac{1}{q} \le 2 \cdot \frac{5}{4} \cdot \frac{7}{6} - 1 - \frac{1}{2} = \frac{17}{12} = 1.416667 < \frac{3}{2}$.
2. **$r_1 = 3, r_2 \ge 11$ (2 witnesses: $q \in \{4, 16\}$):** $\le 2 \cdot \frac{3}{2} \cdot \frac{11}{10} - \frac{3}{2} - \frac{1}{4} - \frac{1}{16} = \frac{119}{80} = 1.487500 < \frac{3}{2}$.
3. **$r_1 = 3, r_2 = 7$ (4 witnesses: $q \in \{4, 7, 12, 16\}$):** $\le \frac{7}{2} - \frac{3}{2} - \frac{181}{336} = \frac{491}{336} = 1.461310 < \frac{3}{2}$.
4. **$r_1 = 3, r_2 = 5$ (5-smooth; 14 witnesses):** Subtracting ONLY the 14 composite $q \in \{4, 10, 12, 16, 24, 25, 27, 32, 40, 45, 60, 64, 72, 80\}$ ($2q + 1 \in \{9, 21, 25, 33, 49, 51, 55, 65, 81, 91, 121, 129, 145, 161\}$) whose reciprocals sum to $\frac{32473}{43200} > \frac{3}{4}$ gives $\le \frac{15}{4} - \frac{3}{2} - \frac{32473}{43200} = \frac{64727}{43200} = 1.498310 < \frac{3}{2}$!

### 4.2 Exact-Rational Proof of $\omega(\operatorname{lcm}_i(p_i - 1)) \ge 5$ (All 4-Prime LCMs Impossible!)
Suppose $\operatorname{lcm}_i(p_i - 1)$ has 4 prime factors $\{2, r_1, r_2, r_3\}$ ($3 \le r_1 < r_2 < r_3$):
- **$r_1 \ge 5$ (3-free):** Dirichlet $\chi_3$ bound (Section 4.3 below) gives $\le 0.80710 < \frac{3}{2}$ (0 witnesses).
- **$r_1 = 3, r_2 \ge 11$:** $\frac{143}{40} - \frac{3}{2}$ minus the first 17 3-smooth composites $= \frac{932371}{622080} = 1.498796 < \frac{3}{2}$.
- **$r_1 = 3, r_2 = 7, r_3 \ge 11$:** $\frac{77}{20} - \frac{3}{2}$ minus the first 29 `{2, 3, 7}`-smooth composites $= \frac{17772523}{11854080} = 1.499275 < \frac{3}{2}$.
- **$r_1 = 3, r_2 = 5, r_3 \ge 19$:** 5-smooth prime bound $1.36820 + \frac{15}{4(r_3 - 1)}$ minus exact Mod-3 exclusion on $r_3 m$ ($\frac{55}{36 r_3}$ or $\frac{35}{36 r_3}$) $\le 1.49638 < \frac{3}{2}$.
- **$\{2, 3, 5, 13\}$ and $\{2, 3, 5, 17\}$:** Exact finite prime sum $\le 50{,}000$ + exact infinite tail $= 1.49163 < \frac{3}{2}$ and $1.42962 < \frac{3}{2}$.
- **$\{2, 3, 5, 11\}$:** Exact-rational infinite-tail Parity-BBMST (1 root leaf) $= 0.896319 < 1$.
- **$\{2, 3, 5, 7\}$ (7-smooth):** Exact-rational infinite-tail B&B Parity-BBMST (64 leaves) $= 0.999781 < 1$.

### 4.3 Dirichlet $\chi_3$-Character Obstruction for 3-Free Solutions ($3 \nmid \operatorname{lcm}$)
For any finite set of primes $S$ with $2 \in S$ and $3 \notin S$, let $\chi_3(r) = +1$ ($r \equiv 1 \bmod 3$) or $-1$ ($r \equiv 2 \bmod 3$). Because $\chi_3$ is completely multiplicative on $\langle S \rangle$, finite geometric series yield the exact identity:
$$\sum_{\substack{q \in \langle S \rangle \\ q \equiv 2 \pmod 3}} \frac{1}{q} \;=\; \frac{P_+(S) - P_-(S)}{2}, \qquad P_+(S) = \prod_{r \in S} \frac{r}{r - 1}, \quad P_-(S) = \prod_{r \in S} \frac{r}{r - \chi_3(r)}.$$
Since $q \equiv 1 \pmod 3$ is forbidden for all $p = 2q + 1 \ge 5$, subtracting $q = 2$ gives $\sum_{q \ge 3, q \equiv 2 \bmod 3} \frac{1}{q} = \frac{P_+(S) - P_-(S)}{2} - \frac{1}{2}$. For **every** 3-free set $S$ with $|S| = k$:
- $P_+(S)$ is maximized by the $k - 1$ smallest primes $\ge 5$ (since $\frac{r}{r-1}$ decreases with $r$);
- $P_-(S) \ge \frac{2}{3} \prod_{j=1}^{k-1} \frac{q_j}{q_j + 1}$ where $q_j$ are the smallest primes $\equiv 2 \pmod 3$ (since factors with $r \equiv 1 \pmod 3$ exceed $1$, and $\frac{r}{r+1}$ increases with $r$).
At $k = 10$, this universal upper bound is **$1.47524 < \frac{3}{2}$** (zero composite witnesses needed beyond $3 \mid (2q+1)$!), proving unconditionally that **if $3 \nmid \operatorname{lcm}_i(p_i - 1)$, then $\omega(\operatorname{lcm}_i(p_i - 1)) \ge 11$**! (And for consecutive primes starting at $5$, it remains $< \frac{3}{2}$ up to $k = 12$, i.e. $1.48923 < \frac{3}{2}$.)

---

## Lens 5 — Exact Lean 4 Theorem Blueprints for `@lean-273`

All theorems below target `273/Erdos273/` (e.g., a new module `Erdos273/Obstructions.lean`) using `Erdos273Statement` and `StrictCoveringSystem ℤ` from `273/Erdos273/Statement.lean` + `Basic.lean`, requiring **zero `sorry`**, **zero `native_decide`**, and only standard Mathlib axioms `[propext, Classical.choice, Quot.sound]`.

### Tier 1 — Immediate Elementary Theorems (~20–80 lines each in Lean 4)

#### Blueprint 1: `mod_prime_forbidden_residue` (~15 lines)
```lean
theorem mod_prime_forbidden_residue {r q : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r)
    (hp : (2 * q + 1).Prime) (hmod : (2 * q + 1) % r = 0) :
    2 * q + 1 = r ∧ q = (r - 1) / 2
```
- **Proof:** `Nat.dvd_of_mod_eq_zero hmod` + `(Nat.prime_dvd_prime_iff_eq hr hp).mp` gives `r = 2 * q + 1`, and `omega` finishes `q = (r - 1) / 2`.

#### Blueprint 2: `profinite_affine_rigidity` & `no_reflection_symmetry` (~35 lines)
```lean
theorem profinite_affine_rigidity (c : StrictCoveringSystem ℤ)
    (m : c.ι → ℕ) (hm : ∀ i, c.moduli i = Ideal.span {(m i : ℤ)})
    (u b : ℤ) (hu : u ≠ 1)
    (hfix : ∀ i, (m i : ℤ) ∣ ((u - 1) * c.residue i + b)) :
    ∃ i, m i ≤ (u - 1).natAbs

theorem no_reflection_symmetry (c : StrictCoveringSystem ℤ)
    (m : c.ι → ℕ) (hm : ∀ i, c.moduli i = Ideal.span {(m i : ℤ)})
    (hm3 : ∀ i, 3 ≤ m i) (b : ℤ)
    (hfix : ∀ i, (m i : ℤ) ∣ (b - 2 * c.residue i)) : False
```
- **Proof:** Instantiate `profinite_affine_rigidity` at `u = -1`, `|u - 1| = 2`, contradicting `3 ≤ m i`. For `profinite_affine_rigidity`: let `d := (u - 1).natAbs ≥ 1`, pick `y := ((b - 1) % (d : ℤ)) + 1 ∈ [1, d]`, write `y - b = (u - 1) * x`, cover `x` by some `i`, combine `(m i : ℤ) ∣ (x - c.residue i)` and `hfix i` to obtain `(m i : ℤ) ∣ y`, hence `m i ≤ y.toNat ≤ d`.

#### Blueprint 3: `parity_conservation_law` (~70 lines)
```lean
/-- For any finite covering system of `ℤ` with positive moduli `m : ι → ℕ`, the counting
argument on `Fin L` (`L = lcm m`) yields `∑ i, (1 : ℚ) / m i ≥ 1`. -/
theorem covering_reciprocal_sum_ge_one (c : CoveringSystem ℤ)
    (m : c.ι → ℕ) (hm_pos : ∀ i, 0 < m i)
    (hm : ∀ i, c.moduli i = Ideal.span {(m i : ℤ)}) :
    (1 : ℚ) ≤ ∑ i, (1 : ℚ) / (m i)

/-- **Parity Conservation Law for Erdős #273**: Every solution `c` to `Erdos273Statement`
with prime list `p : c.ι → ℕ` (`p i ≥ 5`, `p` injective) satisfies
`∑ i with p i ≥ 7, (1 : ℚ) / (p i - 1) ≥ 3 / 4` (equivalently `∑_{q ≥ 3} 1/q ≥ 3/2`). -/
theorem parity_conservation_ge_three_fourths
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    (3 : ℚ) / 4 ≤ ∑ i ∈ Finset.univ.filter (fun i => 7 ≤ p i), (1 : ℚ) / (p i - 1)
```
- **Proof:** Partition `Finset.univ` by `(c.residue i) % 2` into `S_E` (even) and `S_O` (odd).
  - Restricting `c` to odd integers `2k + 1` gives a covering of `ℤ` with moduli `q_i = (p i - 1) / 2` for `i ∈ S_O`, so `S_O_sum := ∑_{i ∈ S_O} 1/q_i ≥ 1`.
  - If `p i ≠ 5` for all `i ∈ S_E`, restricting to even integers gives `∑_{i ∈ S_E} 1/q_i ≥ 1`, so total `≥ 2 ≥ 3/2`.
  - If some `i₀ ∈ S_E` has `p i₀ = 5` (`m = 4`, covering `r₀ mod 4`), restricting to the uncovered even class `r₀ + 2 mod 4` (`4k + (r₀ + 2)`) gives a covering of `ℤ` where each `i ∈ S_E \ {i₀}` acts with modulus `q_i / 2` (if `2 ∣ q_i`) or `q_i` (if `2 ∤ q_i`), so `S_E_eff ≥ 1`.
  - Hence `2 * ∑_{q ≥ 3} 1/q ≥ 2 * S_O_sum + S_E_eff ≥ 3`, dividing by `4` yields `∑_{p ≥ 7} 1/(p - 1) ≥ 3/4`!
  - *(Note: Every single upper bound in Blueprints 4–7 is STRICTLY `< 3/4` or `< 3/2`, so `≥ 3/4` ALREADY suffices — no Mirsky–Newman needed!)*

#### Blueprint 4: `erdos273_min_max_prime_71` & `erdos273_min_card_18` (~30 lines)
- **Statement:** Every solution to `Erdos273Statement` has `∃ i, 71 ≤ p i` and `18 ≤ Fintype.card c.ι` (and if `∀ i, p i ≠ 5`, then `∃ i, 241 ≤ p i` and `50 ≤ Fintype.card c.ι`).
- **Proof:** By `parity_conservation_ge_three_fourths`, if all `p i ≤ 67`, then the image of `{i | 7 ≤ p i}` is a subset of the 16 primes `{7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67}`, whose exact rational sum is `120047779 / 160240080 < 3 / 4` (verified by `norm_num`!), contradiction! Likewise, since `p ↦ 1/(p-1)` is decreasing, any `≤ 16` primes `≥ 7` have sum `≤ 120047779 / 160240080 < 3 / 4`, forcing `≥ 17` primes `≥ 7` (plus `p = 5` if used, else `≥ 50` primes `≥ 7` needed to reach `≥ 1`), hence `≥ 18` total!

#### Blueprint 5: `no_erdos273_five_smooth` (~45 lines)
- **Statement:** No solution to `Erdos273Statement` has every `p i - 1` being `5`-smooth (all prime factors `∈ {2, 3, 5}`).
- **Proof:**
  1. For any finite set `F` of `5`-smooth integers `q ≥ 1`, pick `N` exceeding all exponents in `F`; then `∑_{q ∈ F} (1 : ℚ) / q ≤ (∑_{a < N} 2^{-a}) * (∑_{b < N} 3^{-b}) * (∑_{c < N} 5^{-c}) < 2 * (3/2) * (5/4) = 15/4`.
  2. Define the 16 excluded `5`-smooth numbers `W := {1, 2, 4, 10, 12, 16, 24, 25, 27, 32, 40, 45, 60, 64, 72, 80}`. None of `W` can lie in `Q_used \ {2}` (14 trivial composite factorizations `2*q + 1 = a * b` proved by `norm_num`).
  3. Since `Q_used \ {2}` and `W` are disjoint subsets of `5`-smooth integers, `∑_{q ∈ Q_used \ {2}} 1/q + ∑_{q ∈ W} 1/q < 15/4`, giving `∑_{q ∈ Q_used \ {2}} 1/q < 15/4 - 3/2 - 32473/43200 = 64727/43200 < 3/2`, contradicting `parity_conservation_ge_three_fourths`!

#### Blueprint 6: `omega_lcm_ge_four` (~65 lines)
- **Statement:** For any solution to `Erdos273Statement`, `4 ≤ (lcm_moduli.primeFactors).card`.
- **Proof:** Exact 4-case split from Section 4.1 (`r₁ ≥ 5`, `(3, r₂ ≥ 11)`, `(3, 7)`, `(3, 5)`), reusing Blueprint 5's finite geometric-series lemma with **only 15 total composite witnesses** (`W` above plus `q = 7 → 15 = 3 * 5`)!

#### Blueprint 7: `three_free_omega_ge_eleven` (~50 lines)
- **Statement:** For any solution to `Erdos273Statement`, if `∀ i, ¬ (3 ∣ (p i - 1))`, then `11 ≤ (lcm_moduli.primeFactors).card`.
- **Proof:** Finite Dirichlet `χ₃` product identity `(∑_{q ∈ B, q ≡ 2 mod 3} 1/q) = (P_+ - P_-) / 2` on the finite exponent box `B = ∏_{r ∈ S} [0, N)` (pure `Finset.sum_mul_sum`!), plus the 2-line monotonicity bounds `P_+(S) ≤ P_+(first 10)` and `P_-(S) ≥ (2/3) * ∏_{j=1}^9 q_j/(q_j + 1)`, verified by `norm_num` (`< 3/2`).

#### Blueprint 8: `composite_leaf_killing_disjoint` (~30 lines)
- **Statement:** Formalize `273/docs/analysis.md` Section 5.1: for any `M ≥ 1` and `q ≥ 1`, recovering `K := q / Nat.gcd q M` shows the pools `P(M; K)` are pairwise disjoint across `K ≥ 2`, and any `K` distinct divisors `d₀, ..., d_{K-1} ∣ M'_K` cover `u mod M` via a `CoverTree.split` of arity `K`.

### Tier 2 — High-Impact Formalization (~200 lines of finite probability in Lean 4)

#### Blueprint 9: Lean 4 Formalization of BBMST (2022) Distortion Theorem + Infinite-Tail Union Bound
- **Why it's feasible in ~200 lines of Lean 4:** BBMST Theorems 3.1–3.2 (`arXiv:1811.03547`) require **zero measure theory**: just a rational weight function `μ : ZMod N → ℚ` updated inductively along `p₁^{e₁}, ..., pₙ^{eₙ}` using the 1-line quadratic inequality `(α - 2δ)² ≥ 0` (`nlinarith`!).
- **Immediate Machine-Checked Corollaries:**
  1. `no_erdos273_seven_smooth` (64 exact-rational leaves + Lemma 1.2 infinite tail, max $= 0.999781 < 1$),
  2. `omega_lcm_ge_five` (all 4-prime LCMs impossible!),
  3. `erdos273_max_prime_gt_947` (92 exact-rational leaves, max $= 0.999615 < 1$ — **a Lean-4-certified world record smashing `idealombrer`'s $p > 877$!**).

---

## Reproducible Scripts (`273/scripts/wild_algebra/`)

- `lens1_fourier_smooth.py`: Pure Parity Conservation bounds ($p_{\max} \ge 71, |S| \ge 18$) and $P$-smooth infinite sum bounds ($P \in \{2, 3, 5, 7, 11, 13\}$).
- `lens1_bb_record_breaker.py`: NumPy-vectorized warm-started Branch-and-Bound Parity-Conserved BBMST engine.
- `lens1_exact_rational_certifier.py`: Exact `Fraction` (zero-float) infinite-tail BBMST verifier and exact composite-witness verification of all 4-prime sets outside `{2, 3, 5, 7}` and `{2, 3, 5, 11}`.
- `lens1_smash_877.py`: Exact-rational 64-leaf certification of infinite 7-smooth impossibility (`0.999781 < 1`, including infinite tail $> 10^6$).
- `lens1_world_record_pmax.py`: Exact-rational 1-leaf certification of infinite `{2, 3, 5, 11}`-smooth (`0.896319 < 1`) and exact-rational **world-record largest-prime lower bound $p_{\max} > 947$** (34 leaves for $p \le 907$, 92 leaves for $p \le 947$, max exact $= 0.999615 < 1$).
- `lens2_profinite_symmetry.py`: Empirical check of Profinite Affine Automorphism Rigidity, $p$-adic ultrametric profile of System O (432 congruences), and Cunningham Doubling-Chain Mirror Coupling (177 mirror pairs, 100.00% conservation efficiency).
- `lens3_lll_moser_tardos.py`: Asymmetric LLL dependency-degree audit, Mod-3/Mod-6 Gibbs tilting ($1.57\times$ reduction), and Focused Moser–Tardos (WalkSAT) resampling solver prototype.
- `lens4_omega_and_fourier.py`: Minimal 14-witness 5-smooth & 15-witness $\omega(\operatorname{lcm}) \ge 4$ certificates, Dirichlet $\chi_3$ 3-free Euler product table, and exact Fourier/Parseval $L^2$ spectrum of verified System O.
- `lens5_verify_lean_blueprints.py`: Standalone exact-rational sanity check of all Tier 1 Lean 4 theorem blueprints.
