# Audited Top 10 Open Erdős Problems (`lean=0`)

A living, devil's-advocate-audited research queue of open Erdős problems selected for **genuine mathematical solvability** (constructive witnesses, finite counterexamples, or clean elementary/combinatorial/spectral proofs) and **direct Lean 4 kernel formalization** against Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

---

## Selection & Audit Methodology

Candidates were screened through a three-stage pipeline (last audited **December 22, 2026**):

1. **Stage 1 — Live Corpus Filtering:** Cross-referenced `erdosproblems.com`, `erdosproblemaday.com`, `teorth/erdosproblems` (`problems.yaml`), and `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/*.lean`), focusing on unformalized (`lean=0`) open problems — primarily `state=plain` (`OPEN`) plus high-leverage `state=finite` (`FALSIFIABLE`) targets. **140+ stale problems** listed as open on legacy trackers (resolved in 2025–2026 arXiv preprints, forum proofs, or already carrying Lean 4 formalizations) were filtered out up front.
2. **Stage 2 — Domain Deep Dives & Computational Probing:** Specialist evaluations across Number Theory, Combinatorics, and Discrete Geometry / Analysis narrowed the pool to 15 finalists, each paired with explicit attack plans and prototype computational probes.
3. **Stage 3 — Devil's-Advocate Live Audit:** Every finalist was independently verified against `erdosproblems.com` (`Recent developments` banners and comment threads), `erdosproblemaday.com`, DeepMind `.lean` files, and live **2025–2026 arXiv preprints**, alongside line-by-line mathematical stress-testing of every proposed lemma and probe script.

### Why `#506` and 140+ Stale 2026 Problems Were Excluded

- **Critical Catch — Erdős Problem `#506` (Disqualified as Solved):** Although `erdosproblems.com/506` and `erdosproblemaday.com/problem/506` still listed `#506` as open (`DECIDABLE`), direct arXiv verification uncovered **two published 2026 preprints completely resolving it**:
  - Liyan Wang (Aug 2026), [`arXiv:2608.19844`](https://arxiv.org/abs/2608.19844), *Circles determined by planar point sets* — determines the exact minimum $c(n)$ for every $n \ge 4$ (matching $F(n) = 1 + \binom{n-1}{2} - \lfloor (n-1)/2 \rfloor$ except at $n = 6, 7, 8$), plus the no-3-collinear variant.
  - Stijn Cambie, Denis Paliy, and Rafał Wrona (Oct 2026), [`arXiv:2610.18918`](https://arxiv.org/abs/2610.18918), *Short Proofs for the Minimum Number of Determined Circles* — proves the sharp formula for all $n \ge 15$ via Melchior's inequality + Langer's incidence bound and $c(8) = 17$ via inversion.
  - Consequently, `#506` was removed from our *open* problem queue (it remains a clean Lean 4 formalization exercise, not an open research problem).
- **140+ Stale 2026 Entries Excluded:** Rapid 2025–2026 progress across AI-assisted and human collaborations left over 140 problems stale across public trackers. All 10 targets below were independently confirmed **100% open** with no full resolution on arXiv or forum threads as of December 22, 2026.

---

## Ranked Attack Queue (Top 10)

All 10 problems have clean, exact Google DeepMind `FormalConjectures/ErdosProblems/<N>.lean` statements, and **8 of 10** (including all of **#1–#7**) sit directly on the `state=plain&lean=0` board.

| Rank | Problem | Status / Board | DeepMind `.lean` | Area | Attack Type | Honest Full-Solve Est. |
| ---: | :--- | :--- | :--- | :--- | :--- | ---: |
| **1** | **[#273](#1--erdős-problem-273)** | `PARTIAL BREAKTHROUGH` (`273/` — Lean 4 BBMST $p_{\max} > 947$, $\omega \ge 5$, 252-cong System O; full `(O, E)` open) | [`273.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean) | Number Theory (Covering Systems) | **Constructive YES (252-cong System O + BBMST $p_{\max} \ge 953$; full `(O, E)` at $P \ge 53\text{–}101+$)** | **25–40%** |
| **2** | **[#195](#2--erdős-problem-195)** | `OPEN — SUBSTANTIAL PROGRESS` (`195/` — 14-module Lean 4 library, machine-checked $k \in \{3, 4\}$ bracket, $3 \le k_{\mathrm{cont}}^{\mathrm{a.e.}} \le 4$; full discrete $k$ open) | [`195.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean) | Additive NT / Permutations of $\mathbb{Z}$ | **Binary Proof ($k \in \{3, 4\}$)** | **20–35%** |
| **3** | **[#654](#3--erdős-problem-654-part-2--general-position)** *(Part 2 / Gen. Pos.)* | `OPEN` (`state=plain`) | [`654.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/654.lean) | Discrete Geometry (Distances) | **Elementary Incidence Proof** | **20–30%** *(gen. pos.)* / **15–25%** *(Part 2)* |
| **4** | **[#719](#4--erdős-problem-719)** | `OPEN` (`state=plain`) | [`719.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/719.lean) | Hypergraph Decomposition | **Structural Proof ($3 \le r \le 16{,}382$)** | **15–25%** *(competition risk)* |
| **5** | **[#778](#5--erdős-problem-778-part-iii--i)** *(Part iii / i)* | `OPEN` (`state=plain`) | [`778.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/778.lean) | Graph Coloring Games | **Local Strategy Proof / Alpha-Beta Disproof** | **15–25%** *(Part iii or i)* |
| **6** | **[#864](#6--erdős-problem-864)** | `OPEN` (`state=plain`) | [`864.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/864.lean) | Almost-Sidon Sets | **Fourier / Autocorrelation LP Proof** | **15–25%** |
| **7** | **[#357](#7--erdős-problem-357-part-i)** *(Part i)* | `OPEN` (`state=plain`) | [`357.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/357.lean) | Convex Sidon / Contiguous Sums | **Elementary Additive Proof ($f(n)=o(n)$)** | **15–25%** |
| **8** | **[#151](#8--erdős-problem-151)** | `FALSIFIABLE` (`state=finite`) | [`151.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/151.lean) | Graph Clique Transversals | **Finite Counterexample ($n \in [40, 60]$)** | **10–15%** |
| **9** | **[#644](#9--erdős-problem-644-part-i)** *(Part i)* | `OPEN` (`state=plain`) | [`644.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/644.lean) | Hypergraph $(7,2)$-Transversals | **LP / Fano-Stability Proof** | **10–15%** |
| **10** | **[#699](#10--erdős-problem-699)** | `FALSIFIABLE` (`state=finite`) | [`699.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/699.lean) | Binomial Coefficient GCDs | **Smooth-Shifted Disproof / $i=3$ Closure** | **10–20%** |

---

## Detailed Audited Profiles

### #1 — Erdős Problem `#273`
- **Links:** [erdosproblems.com/273](https://www.erdosproblems.com/273) · [erdosproblemaday.com/problem/273](https://www.erdosproblemaday.com/problem/273) · [`FormalConjectures/ErdosProblems/273.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean)
- **Board / Area:** `state=plain` (`OPEN`) · Number Theory (Covering Systems)
- **Statement:** Does there exist a finite covering system of $\mathbb{Z}$ with distinct moduli all of the form $p - 1$ for primes $p \ge 5$?
- **Audit Notes:** 100% open with **zero theoretical obstruction**. Neither Hough (2015) nor Balister–Bollobás–Morris–Sahasrabudhe–Tiba (2022) blocks `#273`: the minimum modulus is tiny ($4$, and $q = 3$ in the odd half), and $\sum_{p \ge 5} \frac{1}{p - 1} = \infty$ diverges. Prior computational attempts failed because they used flat greedy scans up to $\operatorname{lcm} \le 8 \times 10^6$, where reciprocal density barely exceeds $1$.
- **Attack Vector:**
  1. Decompose into two disjoint coverings of $\mathbb{Z}$ with half-moduli $q = (p - 1)/2$ ($2q + 1$ prime): **System E** (may use $q = 2$) and **System O** ($q \ge 3$, navigating missing composite-shifted values $q \in \{4, 10, 12, 16, 24, 27, 32, 40, \dots\}$).
  2. Build a 19- to 31-smooth shifted-prime pool ($\sum 1/(p - 1) \ge 1.37$, branch-normalized densities $1.79\text{--}3.85$) and construct a **Selfridge–Gibson–Owens hierarchical residue tree** paired with parallel C branch-and-bound + SAT/ILP leaf closing (avoiding flat bitsets).
  3. **Lean 4 path:** A single finite covering yields an automatic, kernel-checked proof — a finite `mod p` decision tree covering `ℤ` plus Pocklington/Lucas primality certificates for each modulus $p_i - 1$ directly discharges `erdos_273`.
- **Progress Update (Dec 2026 — [`273/`](273/README.md)):** **Verified Partial Breakthrough & World-Record Obstructions (8 Lean 4 modules, 16,632 LOC, 362 pub / 477 total theorems, 0 `sorry`, 0 `native_decide`, 0 `set_option`).**
  - *Obstructions (`BBMST.lean`, `BBMSTData.lean`, `Obstructions.lean`):* First Lean 4 formalization of BBMST (2022) + Infinite-Tail Union Bound, proving a **new world record** **$p_{\max} > 947$ ($p_{\max} \ge 953$)** (smashing `idealombrer`'s Jul 2026 $p > 877$), **infinite 7-smooth impossibility** (`no_erdos273_seven_smooth`), **$\omega(\operatorname{lcm}_i(p_i - 1)) \ge 5$** (`omega_lcm_ge_five`), **Dirichlet $\chi_3$ 3-free $\omega \ge 11$** (`three_free_omega_ge_eleven`), **Profinite Affine Automorphism Rigidity / No Reflection Symmetry**, and **Exact Parity Conservation**.
  - *Constructive (`SystemOCompact.lean`, `SystemO.lean`):* Machine-verified **252-congruence** 17-smooth **Compact System O World Record** ($\max p = 604{,}801$, 1,013-node `CoverTree`, 200.2× smaller largest prime than our 432-cong witness), yielding a **253-congruence** covering system avoiding $p = 5$ (`exists_erdos273_avoiding_five_253`).
  - *Full Joint `(O, E)` Status:* BBMST distortion confirms zero sieve obstruction ($\eta_O = 1.1964, \eta_E = 1.1098$ via Mod-3 Chebotarev Complementarity; Coupled Dynamic Lagrangian cuts minimax density $-20.5\%$; Symbolic Box-Tree BDDs reach $\operatorname{lcm} = 10^{45.67}$), while Parity Conservation $S_O + \frac{1}{2} S_E \le S_{\mathrm{all}}(P)$ places full joint `(O, E)` closure around $P \ge 53\text{–}101+$. Full Erdős #273 remains open.
- **Solvability & Risk:** **Tier 1 (25–40%).** Primary risk: missing small moduli in System O may force a deep hierarchical tree (~200–2,000+ congruences) requiring careful multi-level tree engineering (or, far less likely, the answer could be NO).

---

### #2 — Erdős Problem `#195`
- **Links:** [erdosproblems.com/195](https://www.erdosproblems.com/195) · [erdosproblemaday.com/problem/195](https://www.erdosproblemaday.com/problem/195) · [`FormalConjectures/ErdosProblems/195.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean)
- **Board / Area:** `state=plain` (`OPEN`) · Additive Combinatorics / Permutations of $\mathbb{Z}$
- **Statement:** What is the largest $k$ such that every bijection $f : \mathbb{N} \simeq \mathbb{Z}$ contains a monotone $k$-term arithmetic progression? *(Known: $k \in \{3, 4\}$.)*
- **Audit Notes:** 100% open. Direct arXiv verification confirmed Ho ([`arXiv:2609.12780`](https://arxiv.org/abs/2609.12780), Sep 2026) resolved only $\mathbb{N}$ and Thompson ([`arXiv:2609.13350`](https://arxiv.org/abs/2609.13350), Sep 2026) resolved only finite starting sets $A \subset \mathbb{Z}$. Márquez (Dec 2026) already proved the exact Lean equivalence `three_iff_no_cross` (two clean rays with no crossing rectangle).
- **Attack Vector:**
  - *Path A ($k = 3$):* Use SAT on sliding windows $[-R, R]$ to discover an **asymmetric, non-zero-centered self-similar block transducer** (adapting Ho's binary-colex / Thompson's finite-prerequisite framework while breaking the zero-centered symmetry ruled out by Rosales's Theorem 1) satisfying `three_iff_no_cross`.
  - *Path B ($k = 4$):* Use SAT/ILP to isolate the forced-crossing gadget behind Martini's rank-growth bound ($\limsup T(r)/r \ge 3.6563$) and prove an inductive amplification contradiction $T(Cr) \ge \alpha T(r)$ ($\alpha > C$).
  - **Lean 4 path:** Pure discrete combinatorics on `ℕ ≃ ℤ` directly discharging `erdos_195`.
- **Progress Update (Dec 2026 — [`195/`](195/README.md)):** **Open, with substantial structural and continuous progress (14 Lean 4 modules + root, 14,309 LOC, 351 pub / 416 total theorems, 451/451 public declarations on standard axioms, 0 `sorry`, 0 `native_decide`, 0 `set_option`).**
  - *Bracket:* The $k \in \{3, 4\}$ bracket is machine-checked (`erdos_195_three_or_four`), including a full Lean formalization of Adenwalla's (2022) 5-AP-free bijection matching DeepMind's `leq_4_bound`, and the full Márquez equivalence `erdos195Answer_three_iff_noCross`.
  - *Continuous analogue (`Continuous.lean`, `MixedRadix.lean`):* $h(x) = x \oplus \tfrac{1}{3}$ on staggered polarity shells $(R, s) = (4, 2)$ proves $3 \le k_{\mathrm{cont}}^{\mathrm{a.e.}}([0,\infty) \to \mathbb{R}) \le 4$, an exact continuous counterpart of Adenwalla; every mixed-radix digit-permutation map on $[0,1)$ has a monotone 4-AP, so $k_{\mathrm{cont}}^{\mathrm{mixed\text{-}radix}}([0,1)) = 4$.
  - *Obstructions:* A branch-free 7-line refutation of bounded-ratio orders for all $C < 15/7$ on $\mathbb{Z}$ (improving Roma-Shem's $\lambda = 2$), the Base-3 Cantor Trap and Coset-Barrier No-Go, Joint $(2,3)$-scale rigidity, the Automatic Pumping Bound, and finite deadlocks refuting 4-stream and twin Ho lifts on $\mathbb{Z}$.
  - *Path B (rank growth):* An exact-rational flag-algebra dual certificate gives $\limsup T_f(r)/r \ge 3.4708$ (not yet beating Martini's $3.6563$ Lean / $3.7386$ paper bounds); multi-scale SAT kills $T_f(r) \le cr$ on finite windows (DRAT-certified through $c = 3.75$, certificates in `195/lab/sat_tworay/`; solver-verified UNSAT through $c = 4.25$); and a sound Ghost-Halo SAT + $D^{(\infty)}$ CEGAR engine exposes ambient-halo cycles outside $[-R, R]$.
  - *Knowledge Graph:* All literature, bridges, experiments, and Lean modules are recorded in a 102-node / 491-edge Living Knowledge Graph (`195/kg/`, 0 dangling edges, 0 orphans).
  - *Full Status:* Neither direction is settled. No construction avoiding monotone 4-APs on $\mathbb{Z}$ is known, and no proof that every bijection contains one; full Erdős #195 remains open.
- **Solvability & Risk:** **Tier 1 (20–35%).** Primary risk: recent Dec 2026 SAT/Lean attempts stalled on simple safe-completion schemes; settling $3$ vs $4$ likely requires a subtle multi-scale invariant.

---

### #3 — Erdős Problem `#654` *(Part 2 & General Position)*
- **Links:** [erdosproblems.com/654](https://www.erdosproblems.com/654) · [erdosproblemaday.com/problem/654](https://www.erdosproblemaday.com/problem/654) · [`FormalConjectures/ErdosProblems/654.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/654.lean)
- **Board / Area:** `state=plain` (`OPEN`) · Discrete Geometry (Distinct Distances)
- **Statement:** Given $n$ points in $\mathbb{R}^2$ with no four concyclic (and optionally no three collinear), is there an absolute constant $c > 0$ such that some point determines $> (\frac{1}{3} + c)n$ distinct distances for all sufficiently large $n$? *(Part 1, $(1-o(1))n$ with collinear points, was disproved at $\frac{3}{4}n$.)*
- **Audit Notes:** 100% open (`parts.ii` and `variants.general_position` both open). Only *any* fixed $c > 0$ over the trivial $1/3$ is required. Audit independently confirmed the core geometric rigidity lemma: under no-4-concyclic + no-3-collinear, **all $\binom{n}{2}$ perpendicular bisectors are strictly distinct** (two disjoint pairs sharing a bisector form a concyclic isosceles trapezoid), each holds $\le 2$ points, yet failing $(\frac{1}{3} + c)n$ forces $I \ge (2 - 6c)\binom{n}{2} - O(n)$ point-bisector incidences against the ceiling $I \le 2\binom{n}{2}$.
- **Attack Vector:**
  1. First close `erdos_654.variants.general_position`: turn the near-tight incidence saturation $I \ge (2 - 6c)\binom{n}{2}$ (almost every pair is the base of two isosceles triangles and almost every pair's line is a bisector) into an elementary contradiction via convex-hull/extreme-vertex radial ordering or Beck/Szemerédi–Trotter-style structural rigidity.
  2. Lift to full `erdos_654.parts.ii` via a line-richness dichotomy (a line with $\delta n$ points gives its endpoint many distinct distances; otherwise collinearity contributes bounded bisector multiplicity).
  3. **Lean 4 path:** Elementary Euclidean geometry and `Finset` double-counting in `Mathlib.Geometry.Euclidean`.
- **Solvability & Risk:** **Tier 2 (20–30% for `general_position`; 15–25% for full `parts.ii`).** Primary risk: converting near-tight $I \approx 2\binom{n}{2}$ into an airtight contradiction without algebraic geometry (Guth–Katz) requires a sharp elementary rigidity step.

---

### #4 — Erdős Problem `#719`
- **Links:** [erdosproblems.com/719](https://www.erdosproblems.com/719) · [erdosproblemaday.com/problem/719](https://www.erdosproblemaday.com/problem/719) · [`FormalConjectures/ErdosProblems/719.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/719.lean)
- **Board / Area:** `state=plain` (`OPEN`) · Hypergraph Decomposition
- **Statement:** Can every $r$-uniform hypergraph $H$ on $n$ vertices be partitioned into at most $\mathrm{ex}_r(n; K_{r+1}^r)$ edge-disjoint copies of $K_{r+1}^r$ and single $r$-edges? *(Open for $3 \le r \le 16{,}382$.)*
- **Audit Notes:** 100% open, strong structural hook, with active recent competition (Javi Lopez lowered the large-$r$ threshold from $2^{1024}$ to $16{,}383$ in Dec 2026 using generic hypergraph Tuza bounds). Exploiting rigid simplex intersection geometry — pairwise-intersecting copies of $K_{r+1}^r$ are either stars ($\tau = 1$) or lie in $K_{r+2}^r$ with $\tau \le \lceil(r+2)/2\rceil < r$ for $r \ge 4$ — directly targets the open window.
- **Attack Vector:**
  1. Prove $\tau(\mathcal{K}_r(H)) \le r\nu(\mathcal{K}_r(H))$ for all $r \ge 4$ by exploiting the strict slack $\lceil(r+2)/2\rceil < r$ on $K_{r+2}^r$ clusters via fractional packing / inductive charging (closing $4 \le r \le 16{,}382$).
  2. Attack $r = 3$ (where $K_5^3$ achieves $\tau = 3\nu = 3$) via direct vertex-induction on $m - 3\nu \le \mathrm{ex}_3(n; K_4^3)$ or stability around $K_5^3$ components, guided by SAT/ILP sanity checks on $n = 10\text{--}14$.
  3. **Lean 4 path:** Pure finite hypergraph combinatorics directly discharging `erdos_719`.
- **Solvability & Risk:** **Tier 2 (15–25% full solve; 30–45% for $r \ge 4$).** Primary risk: active competition and Tuza-style tightness on $K_5^3$ at $r = 3$.

---

### #5 — Erdős Problem `#778` *(Part iii / i)*
- **Links:** [erdosproblems.com/778](https://www.erdosproblems.com/778) · [erdosproblemaday.com/problem/778](https://www.erdosproblemaday.com/problem/778) · [`FormalConjectures/ErdosProblems/778.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/778.lean)
- **Board / Area:** `state=plain` (`OPEN`) · Combinatorial Games on Graphs
- **Statement:** In alternating red (Alice) / blue (Bob) edge-coloring games on $K_n$: (i) 1:1 largest clique, (ii) 1:2 largest clique, (iii) 1:1 maximum degree (`Star(n)`). Who wins for all sufficiently large $n$?
- **Audit Notes:** 100% open, with an executable `FirstWins` predicate in `778.lean`. Cleanest standalone target is `parts.iii` (`Star(n)`, where Bob wins $n = 4..8$ and asymptotic density $\ge 2/3$ is known by Malekshahian–Spiro 2024), since $\Delta$ is a local degree invariant. Preliminary probes ruled out naive greedy and static involutions at $n = 4, 5$.
- **Attack Vector:**
  - *Primary (`parts.iii`):* Extract Bob's exact minimax winning responses on `Star(n)` for $n = 4, 5, 6, 7$ to distill a **dynamic degree-potential / residual-pairing invariant** proving Bob wins all $n \ge 4$, and formalize directly against `FirstWins`.
  - *Secondary (`parts.i`):* Parallel C++ alpha-beta search with canonical graph-isomorphism hashing at $n = 9, 10$ hunting for an Alice win (a single finite strategy tree disproves `parts.i` in Lean 4).
- **Solvability & Risk:** **Tier 2 (15–25% for `parts.iii` or disproving `parts.i`; 5–10% all 3 parts).** Primary risk: solving one subquestion leaves the other parts open (notably Part ii's gap $10 \le n < 3^{158}$).

---

### #6 — Erdős Problem `#864`
- **Links:** [erdosproblems.com/864](https://www.erdosproblems.com/864) · [erdosproblemaday.com/problem/864](https://www.erdosproblemaday.com/problem/864) · [`FormalConjectures/ErdosProblems/864.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/864.lean)
- **Board / Area:** `state=plain` (`OPEN`) · Additive Combinatorics (Almost-Sidon Sets)
- **Statement:** If $A \subseteq \{1, \dots, N\}$ has at most one integer $n$ with $> 1$ representation $n = a + b$ ($a \le b \in A$), is $|A| \le (1 + o(1))\frac{2}{\sqrt{3}}\sqrt{N}$?
- **Audit Notes:** 100% open and uncrowded. The best known upper bound remains Weisenberg's elementary $(\sqrt{2} + o(1))\sqrt{N}$ ($1.4142$ vs $1.1547$), which ignores that the paired subset $X = \{x < n/2 : n - x \in A\}$ must satisfy strict disjointness $(X + X) \cap (n - (X - X)_{>0}) = \emptyset$.
- **Attack Vector:**
  1. Run SAT/CP-SAT up to $N \approx 400\text{--}500$ to confirm empirical convergence toward $2/\sqrt{3}$ versus any beating family.
  2. Formulate a Fourier / autocorrelation LP dual enforcing $1_{X+X} + 1_{n-(X-X)_{>0}} \le 1$ together with Sidon equidistribution / $L^4$ Parseval constraints; an explicit rational dual certificate yields an elementary Cauchy–Schwarz / Fourier proof in Lean 4.
- **Solvability & Risk:** **Tier 2 (15–25% full sharp $2/\sqrt{3}$; >70% to beat $\sqrt{2}$).** Primary risk: pinning down the exact sharp constant $2/\sqrt{3}$ may require delicate stability analysis.

---

### #7 — Erdős Problem `#357` *(Part i)*
- **Links:** [erdosproblems.com/357](https://www.erdosproblems.com/357) · [erdosproblemaday.com/problem/357](https://www.erdosproblemaday.com/problem/357) · [`FormalConjectures/ErdosProblems/357.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/357.lean)
- **Board / Area:** `state=plain` (`OPEN`) · Additive Combinatorics (Convex Sidon / Contiguous Sums)
- **Statement:** Let $f(n)$ be the maximum $k$ such that $1 \le a_1 < \dots < a_k \le n$ has all contiguous run sums $\sum_{u \le i \le v} a_i$ distinct. Is $f(n) = o(n)$?
- **Audit Notes:** 100% open. Verified `Recent developments` banner covers only a lower bound $f(n) \gg \sqrt{n \log n}$; best upper bound is $f(n) \le n/2 + \sqrt{n} + O(1)$. Equivalent to bounding the size of a convex Sidon set with consecutive gaps in $[1, n]$.
- **Attack Vector:**
  - Assume $k \ge \delta n$, isolate a dense window $[M, M + \epsilon n]$, and combine multi-length overlapping run-sum double-counting ($L$-term vs $(L+1)$-term sums inside $[LM, L(M+\epsilon n)]$) with Cauchy–Schwarz / additive energy to drive linear density down to $o(n)$. Completely elementary and Lean-4 formalizable.
- **Solvability & Risk:** **Tier 3 (15–25% for `parts.i`).** Primary risk: finite sequences can cluster tightly near $n$ (unlike infinite sequences where averaging forces density $0$), resisting single-scale pigeonhole.

---

### #8 — Erdős Problem `#151`
- **Links:** [erdosproblems.com/151](https://www.erdosproblems.com/151) · [erdosproblemaday.com/problem/151](https://www.erdosproblemaday.com/problem/151) · [`FormalConjectures/ErdosProblems/151.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/151.lean)
- **Board / Area:** `state=finite` (`FALSIFIABLE`) · Graph Theory (Clique Transversals)
- **Statement:** For every $n$-vertex graph $G$, is $\tau(G) \le n - H(n)$ — equivalently, does $G$ have a maximal-clique-free vertex set of size $\beta(G) \ge H(n)$, where $H(n) = \max\{k : R(3, k) \le n\}$? *(Proved for $n \le 39$; open for $n \ge 40$, with $H(42) = 10$.)*
- **Audit Notes:** 100% open (`state=finite` falsifiable target). Erdős himself suspected it might be false. Late-2026 computational searches restricted attention to $K_4$-free graphs, leaving **non-$K_4$-free** $(K_3, K_3)_e$-arrowing graphs at $n \in [40, 60]$ with $\Delta, \alpha \le H(n) - 1$ unexplored.
- **Attack Vector:**
  - Seed parallel C simulated annealing / tabu search + MaxSAT at $n = 42$ ($H = 10, \Delta \le 9$) and $n \in [51, 60]$ ($H = 11\text{--}12$) using minimal $(K_3, K_3)_e$-arrowing cores glued to tight triangle-free $(3, k)$-Ramsey graphs, minimizing $\beta(G)$. A single counterexample paired with $R(3, 10) \le 42$ disproves `erdos_151` and kernel-verifies in Lean 4.
- **Solvability & Risk:** **Tier 3 (10–15%).** Primary risk: the conjecture may be true, or the smallest counterexample may lie beyond $n = 60$.

---

### #9 — Erdős Problem `#644` *(Part i)*
- **Links:** [erdosproblems.com/644](https://www.erdosproblems.com/644) · [erdosproblemaday.com/problem/644](https://www.erdosproblemaday.com/problem/644) · [`FormalConjectures/ErdosProblems/644.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/644.lean)
- **Board / Area:** `state=plain` (`OPEN`) · Hypergraph Transversals
- **Statement:** If every $7$ sets in a $k$-uniform family $\mathcal{F}$ admit a $2$-element transversal, is $\tau(\mathcal{F}) \le (1 + o(1))\frac{3}{4}k$?
- **Audit Notes:** 100% open. Audit caught a 2026 refinement tightening the upper bound from FDFKW's $\frac{7}{8}k = 0.875k$ to $\frac{11}{13}k \approx 0.846k$, narrowing the remaining gap to under $0.10k$. Pure intersecting-family stability on $2^{[7]}$ around the Fano plane, with zero heavy machinery.
- **Attack Vector:**
  - Analyze dual fractional transversals $\tau^*$ via intersecting-family stability on $2^{[7]}$ (extending the Fano constant-slack-4 barrier) to close $[\frac{3}{4}, \frac{11}{13}]$, alongside ILP checks over modular families to test tightness at $\frac{3}{4}k$.
- **Solvability & Risk:** **Tier 3 (10–15% for `parts.i`).** Primary risk: closing the final $\sim 0.096k$ gap after specialist work (FDFKW 1999, Kostochka 2002, and the 2026 $\frac{11}{13}$ refinement) requires a genuine new stability step.

---

### #10 — Erdős Problem `#699`
- **Links:** [erdosproblems.com/699](https://www.erdosproblems.com/699) · [erdosproblemaday.com/problem/699](https://www.erdosproblemaday.com/problem/699) · [`FormalConjectures/ErdosProblems/699.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/699.lean)
- **Board / Area:** `state=finite` (`FALSIFIABLE`) · Number Theory (Binomial Coefficients)
- **Statement:** For all $1 \le i < j \le n/2$, does there exist a prime $p \ge i$ dividing $\gcd\bigl(\binom{n}{i}, \binom{n}{j}\bigr)$?
- **Audit Notes:** 100% open (`state=finite` falsifiable target). Confirmed `Recent developments` banner covers only $j \le \frac{3}{2}i$ and $n = 2j$; even $i = 3, 4 \mid n$ and the wide regime $j \gg i \log^2 i$ remain open.
- **Attack Vector:**
  - Enumerate $i$-smooth-shifted $n$ ($i \in \{3..10\}$, $n \le 10^{15}+$) via $S$-unit generation and filter $j$ via factor-by-factor Kummer-CRT divisibility $Q_t \mid \prod_{r=0}^t (j - r)$; in parallel, attack $i = 3, 4 \mid n$ via $p$-adic carry / smooth-interval bounds. A single counterexample $(n, i, j)$ disproves `erdos_699` in ~10 lines of Lean 4 (`decide`).
- **Solvability & Risk:** **Tier 3 (10–20%).** Primary risk: widely expected to be TRUE, and a full proof requires uniform control over smooth intervals when $j \gg i \log^2 i$.

---

## Disqualified & Demoted Stage 2 Finalists

| Problem | Stage 2 Slot | Disposition | Audit Reason |
| :--- | :--- | :--- | :--- |
| **#506** (`state=finite`) | Geometry #1 | **Disqualified (Solved)** | Completely resolved on arXiv in Aug/Oct 2026 by Liyan Wang (`arXiv:2608.19844`, all $n \ge 4$) and Cambie–Paliy–Wrona (`arXiv:2610.18918`, short proof $n \ge 15$). Stale on `erdosproblems.com`. |
| **#1082** (`state=finite`) | Geometry #3 | **Demoted (#11)** | Zero slack at $\lfloor n/2 \rfloor$ and probe evidence strongly favors TRUE — poor fit for both falsification and short proof. |
| **#660** (`state=plain`) | Geometry #4 | **Demoted (#12)** | Lifting Altman's $1/2$ constant to 3D polyhedra without 1D cyclic ordering is very hard. |
| **#149** (`state=finite`) | Combinatorics #5 | **Demoted (#13)** | Famous 1985 Erdős–Nešetřil strong chromatic index conjecture; even the $\Delta = 4$ gap (20 vs 21) is a low-probability moonshot. |
| **#602** (`state=plain`) | Geometry #5 | **Demoted (#14)** | Komjáth's Property B problem carries serious ZFC-independence risk in standard Lean 4 type theory. |
