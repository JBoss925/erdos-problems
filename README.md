# Erdős Problems in Lean 4

Machine-checked **Lean 4 + Mathlib** formalizations, computational certificates, and frontier research on open [Erdős problems](https://www.erdosproblems.com/), targeting exact mathematical predicates from Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

Every Lean 4 subproject in this repository enforces strict axiom hygiene:
- **0 `sorry`**, **0 `admit`**, **0 custom axioms**, **0 `native_decide`**, and **0 compiler warnings**
- Standard Lean kernel axioms only (`[propext, Classical.choice, Quot.sound]`)
- Independent verification of all computational witness certificates

---

## Repository Layout

```text
erdos-problems/
├── README.md              # Repository overview and problem index
├── RANKED_PROBLEMS.md     # Devil's-advocate-audited Top 10 open Erdős targets (lean=0)
├── 558/                   # Erdős Problem #558 — Multicolor bipartite Ramsey numbers R_k(K_{s,t})
│   ├── Erdos558/          # 12 Lean 4 + Mathlib v4.35.0 modules (0 sorry, 0 warnings)
│   ├── Erdos558.lean      # Root library barrel
│   ├── docs/              # Literature dossier & proof architecture
│   ├── data/              # Raw computational witness certificates
│   ├── scripts/           # Frontier search scripts & independent verifier
│   └── README.md          # Complete Problem #558 theorem catalog
├── 273/                   # Erdős Problem #273 — BBMST world record (p_max > 947), obstructions & 252-cong System O
│   ├── Erdos273/          # 7 Lean 4 + Mathlib v4.35.0 modules (16,632 LOC, 362 pub / 477 total theorems)
│   ├── Erdos273.lean      # Root library barrel
│   ├── docs/              # BBMST distortion, parity conservation & 5-lens Wild Algebra synthesis
│   ├── data/              # Verified 252-cong & 432-cong System O certificates + Wild Lab benchmarks
│   ├── scripts/           # C/Python BLS/Lagrangian/BDD/copy-kill solvers, BBMST certifiers & verifier
│   └── README.md          # Complete Problem #273 theorem catalog & Wild Math Lab summary
└── 195/                   # Erdős Problem #195 — monotone APs in bijections ℕ ≃ ℤ (open, k ∈ {3, 4})
    ├── Erdos195/          # 14 Lean 4 + Mathlib v4.35.0 modules (14,309 LOC incl. root, 351 pub / 416 total theorems)
    ├── Erdos195.lean      # Root library barrel
    ├── kg/                # Living Knowledge Graph: 102 nodes, 491 edges, zero-dependency kg.py + Obsidian vault
    ├── lab/               # 6 research corridors: SAT/DRAT, D^(∞) CEGAR, p-adic, Fourier, flag-algebra LP, continuous
    └── README.md          # Campaign overview, corridor results & module catalog
```

---

## Completed Formalizations & Frontier Results

### [Problem #558](558/README.md) — Multicolor Bipartite Ramsey Numbers $R_k(K_{s,t})$

- **Target:** [`FormalConjectures/ErdosProblems/558.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/558.lean) · **Toolchain:** Lean 4 / Mathlib `v4.35.0`
- **Summary of Lean-Verified Results ([`558/Erdos558/Summary.lean`](558/Erdos558/Summary.lean)):**
  - **Exact infinite families & small values:** $R_1(K_{s,t}) = s + t$, $R_k(K_{1,1}) = 2$, the full **Burr–Roberts (1973)** star Ramsey formula $R_k(K_{1,t})$, and exact small values $R_2(C_4) = 6$, $R_3(C_4) = 11$, $R_2(K_{2,3}) = 10$.
  - **General bounds & two-sided asymptotic sandwiches:** Pure-$\mathbb{N}$ Kővári–Sós–Turán upper bound & well-definedness (`exists_erdos558Statement`), unified real-symmetric spectral trace obstruction (`SpectralUpperBounds.lean`), $R_k(C_4) = \Theta(k^2)$, $R_k(K_{2,t}) = \Theta_t(k^2)$ with exact leading constant $t - 1$, and $R_k(K_{3,3}) = \Theta(k^3)$ via an Alon–Rónyai–Szabó projective norm graph (`QuadExt`).
  - **3 New Symmetric Generalized Hadamard (GH) Coprime-Regime Frontier Records ([`558/Erdos558/Frontier.lean`](558/Erdos558/Frontier.lean)):** Kernel-verified via `decide`, paired with sharp spectral upper bounds:
    - **$R_3(K_{2,5}) \in [37, 40]$** — new $12 \times 12$ Symmetric $\mathrm{GH}(\mathbb{Z}_3, 4)$ lower bound (`erdos558_3_2_5_bounds`)
    - **$R_4(K_{2,4}) \in [49, 53]$** — new $12 \times 12$ Symmetric $\mathrm{GH}(\mathbb{Z}_2 \times \mathbb{Z}_2, 3)$ lower bound (`erdos558_4_2_4_bounds`)
    - **$R_5(K_{2,3}) \in [51, 56]$** — new $10 \times 10$ Symmetric $\mathrm{GH}(\mathbb{Z}_5, 2)$ lower bound (`erdos558_5_2_3_bounds`)
  - Plus tightly boxed intervals for $R_3(K_{2,3}) \in [20, 22]$, $R_3(K_{2,4}) \in [28, 31]$, $R_4(K_{2,3}) \in [33, 37]$, $R_4(K_{2,5}) \in [65, 69]$, $R_4(C_4) \in [18, 21]$, $R_5(C_4) \in [27, 31]$, and $R_3(K_{3,3}) \in [19, 67]$.

> See [`558/README.md`](558/README.md) for the full theorem catalog, module breakdown, and literature notes.

### [Problem #273](273/README.md) — Shifted-Prime Covering Systems ($p - 1$, $p \ge 5$) *(World-Record Obstructions & Compact System O Breakthrough)*

- **Target:** [`FormalConjectures/ErdosProblems/273.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean) · **Toolchain:** Lean 4 / Mathlib `v4.35.0` (**8 modules, 16,632 LOC, 362 public / 477 total theorems**)
- **Status:** **Verified Partial Breakthrough & World-Record Obstructions** — First Lean 4 formalization of BBMST (2022) proving a new largest-prime world record **$p_{\max} > 947$** plus infinite 7-smooth impossibility and $\omega(\operatorname{lcm}) \ge 5$, alongside a **252-congruence Compact System O** world record ($\max p = 604{,}801$); full joint `(System O, System E)` Erdős #273 remains open.
- **Summary of Lean-Verified Results ([`273/Erdos273/`](273/Erdos273/)):**
  - **First Lean 4 Formalization of BBMST (2022, *Invent. Math.*) + Infinite-Tail Union Bound ([`BBMST.lean`](273/Erdos273/BBMST.lean), [`BBMSTData.lean`](273/Erdos273/BBMSTData.lean)):**
    - **NEW WORLD RECORD `erdos273_max_prime_gt_947` / `erdos273_max_prime_ge_953`:** Every Erdős #273 solution contains a prime **$p > 947$ ($p \ge 953$)** (92-leaf exact-rational Parity-Conserved BBMST certificate, smashing `idealombrer`'s Jul 2026 record $p > 877$).
    - **`no_erdos273_seven_smooth` & `omega_lcm_ge_five`:** No solution can be 7-smooth (53-leaf certificate + infinite tail), and every solution satisfies **$\omega(\operatorname{lcm}_i(p_i - 1)) \ge 5$**.
  - **8 Structural & Obstruction Families ([`Obstructions.lean`](273/Erdos273/Obstructions.lean)):** Profinite Affine Automorphism Rigidity & Geometric Reflection Impossibility (`no_reflection_symmetry`), Exact Parity Conservation (`2 * S_O + S_E_eff ≤ 2 * S_all`, $\sum_{p \ge 7} \frac{1}{p-1} \ge \frac{3}{4}$), Dirichlet $\chi_3$ 3-free obstruction (`three_free_omega_ge_eleven`), 5-smooth impossibility, $\omega(\operatorname{lcm}) \ge 4$, Mod-$r$ Forbidden Residue Law, and Generalized Composite Leaf-Killing.
  - **Compact System O World Record ([`SystemOCompact.lean`](273/Erdos273/SystemOCompact.lean), [`SystemO.lean`](273/Erdos273/SystemO.lean)):** Explicit **252-congruence**, **17-smooth** `StrictCoveringSystem ℤ` with distinct $q \ge 3$ and **$2q + 1 \le 604{,}801$** prime (200.2× smaller largest prime than our 432-congruence `SystemO.lean` witness, 1,013-node adaptive `CoverTree`), yielding a **253-congruence** covering system with distinct $p - 1$ moduli avoiding $p = 5$ (`exists_erdos273_avoiding_five_253`).
  - **Wild Math Lab Synthesis ([`273/docs/wild_algebra.md`](273/docs/wild_algebra.md), [`273/docs/analysis.md`](273/docs/analysis.md)):** Cunningham Doubling-Chain Mirror Coupling (100% conservation efficiency), Coupled Dynamic Lagrangian Primal-Dual C engine ($-20.5\%$ vs static), Mod-3 Chebotarev Complementarity, Symbolic Box-Tree BDDs to $\operatorname{lcm} = 10^{45.67}$, Max-Flow 250/250 box closure, 621 $p \equiv 1 \pmod 4$ covering $2\mathbb{Z}$, and Low-Density Copy-Killing Scaling Law.

> See [`273/README.md`](273/README.md) for the full theorem catalog, module table, and verification commands.

### [Problem #195](195/README.md) — Monotone Arithmetic Progressions in Bijections $\mathbb{N} \simeq \mathbb{Z}$ *(Open; Structural & Continuous Subproblems Resolved)*

- **Target:** [`FormalConjectures/ErdosProblems/195.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean) · **Toolchain:** Lean 4 / Mathlib `v4.35.0` (**14 modules + root, 14,309 LOC, 351 public / 416 total theorems, 451/451 public declarations on standard axioms, `lake build` 2,874 jobs**)
- **Status:** **Open.** The full discrete problem remains bracketed at $k \in \{3, 4\}$; that bracket is now machine-checked (`erdos_195_three_or_four`, with a full Lean formalization of Adenwalla's 2022 5-AP-free bijection matching DeepMind's `leq_4_bound`). The campaign resolves several continuous and structural subproblems and records every result in a 102-node knowledge graph.
- **Summary of Lean-Verified Results ([`195/Erdos195/`](195/Erdos195/)):**
  - **Statement & bracket ([`Statement.lean`](195/Erdos195/Statement.lean), [`Basic.lean`](195/Erdos195/Basic.lean), [`UpperBound.lean`](195/Erdos195/UpperBound.lean)):** Verbatim DeepMind definitions (`Erdos195Answer` matches by `rfl`), elementary $k \ge 3$, and the full Adenwalla (2022) construction giving $k \le 4$.
  - **Continuous Erdős #195 ([`Continuous.lean`](195/Erdos195/Continuous.lean), [`MixedRadix.lean`](195/Erdos195/MixedRadix.lean)):** The measure-preserving involution $h(x) = x \oplus \tfrac{1}{3}$ (base-4 digit map `(1,0,3,2)`) on staggered polarity shells $(R, s) = (4, 2)$ has no monotone 5-AP, proving $3 \le k_{\mathrm{cont}}^{\mathrm{a.e.}}([0,\infty) \to \mathbb{R}) \le 4$ (refuting the conjecture $k_{\mathrm{cont}} = \infty$). A universal theorem shows every mixed-radix digit-permutation map on $[0,1)$ has a monotone 4-AP, so $k_{\mathrm{cont}}^{\mathrm{mixed\text{-}radix}}([0,1)) = 4$.
  - **Bounded-ratio & automatic orders ([`Joint23AndSharpRatio.lean`](195/Erdos195/Joint23AndSharpRatio.lean), [`BoundedRatioAndBase3.lean`](195/Erdos195/BoundedRatioAndBase3.lean), [`Obstructions.lean`](195/Erdos195/Obstructions.lean)):** A branch-free 7-line refutation of every bounded-ratio order with $C < 15/7$ on $\mathbb{Z}$ (improving Roma-Shem's $\lambda = 2$), Joint $(2,3)$-scale rigidity ($x \prec -4x$), the Base-3 Cantor Trap and Coset-Barrier No-Go, and the Automatic Pumping Bound.
  - **Two-ray & forced-precedence structure ([`TwoRay.lean`](195/Erdos195/TwoRay.lean), [`ForcedDigraph.lean`](195/Erdos195/ForcedDigraph.lean), [`Phase2Discoveries.lean`](195/Erdos195/Phase2Discoveries.lean)):** The full Márquez equivalence `erdos195Answer_three_iff_noCross`, twin-ray sufficiency, the forced-precedence digraph $D(P_n)$ with acyclicity, the 6-term Pincer obstruction, Convex-Hull Cycle Localization, sound $D^{(\infty)}$ closure, and deadlocks refuting 4-stream and twin Ho lifts.
  - **Fourier, flag-algebra & torus results ([`LanglandsBridges.lean`](195/Erdos195/LanglandsBridges.lean), [`FlagBarriersAndTwinNoGo.lean`](195/Erdos195/FlagBarriersAndTwinNoGo.lean), [`WaveTheorems.lean`](195/Erdos195/WaveTheorems.lean)):** Coset-Bias Contraction, 2-adic/3-adic valuation triangles, the Single-Cut 2-Adic Escape Barrier, Gabor sideband lifting, the Domain-Wall Collision Dichotomy, the sharp aspect-ratio $\rho^* = 2$ continuous 3-AP theorem, and the Connected-Torus 2-Slice Crossover Obstruction.
- **Computational certificates ([`195/lab/`](195/lab/)):** An exact-rational (`fractions.Fraction`) flag-algebra dual certificate for $\limsup T_f(r)/r \ge 3.4708$ (beating Martini's Lean v1.0.0 bound $3.4515$, below his $3.6563$ Lean v1.1.0 bound), a coset-averaged RC2 MaxSAT bound $\limsup T_f(r)/r \ge 2.96552$, multi-scale extinction of $T_f(r) \le cr$ on finite windows (DRAT-certified through $c = 3.75$, certificates in [`195/lab/sat_tworay/`](195/lab/sat_tworay/); solver-verified UNSAT through $c = 4.25$), and a sound Ghost-Halo SAT + $D^{(\infty)}$ CEGAR engine.
- **Living Knowledge Graph ([`195/kg/`](195/kg/)):** 102 nodes across 12 domains, 491 resolved edges (76.78% cross-domain), 0 dangling edges, 0 orphans, 0 schema errors; searchable with the zero-dependency `kg.py` (SQLite FTS5) and browsable as an Obsidian vault.

> See [`195/README.md`](195/README.md) for the full module table, corridor results, and verification commands.

---

## Active Research Queue — [`RANKED_PROBLEMS.md`](RANKED_PROBLEMS.md)

After auditing 150+ candidate open problems against live 2025–2026 arXiv preprints (excluding `#506`, solved in Aug/Oct 2026, and 140+ stale tracker entries), our next targets are ranked in [`RANKED_PROBLEMS.md`](RANKED_PROBLEMS.md):

| Rank | Problem | Area | Primary Attack Strategy |
| ---: | :--- | :--- | :--- |
| **1** | **[#273](273/README.md)** *(World-Record Obstructions & Compact System O)* | Number Theory (Covering Systems) | **BBMST in Lean 4:** $p_{\max} > 947$, 7-smooth impossible, $\omega(\operatorname{lcm}) \ge 5$, $\chi_3$ 3-free $\omega \ge 11$, No Reflection Symmetry, + **252-cong System O** ($\max p = 604{,}801$); full joint `(O, E)` open ($P \ge 53\text{–}101+$) |
| **2** | **[#195](195/README.md)** *(Open; Continuous & Structural Subproblems Resolved)* | Permutations of $\mathbb{Z}$ / 4-APs | **14-module Lean 4 library:** machine-checked $k \in \{3, 4\}$ bracket, $3 \le k_{\mathrm{cont}}^{\mathrm{a.e.}} \le 4$, $k_{\mathrm{cont}}^{\mathrm{mixed\text{-}radix}} = 4$, bounded-ratio $C < 15/7$ no-go; full discrete $k$ open |
| **3** | **[#654](RANKED_PROBLEMS.md#3--erdős-problem-654-part-2--general-position)** *(Part 2 / Gen. Pos.)* | Discrete Geometry (Distances) | Elementary bisector-incidence rigidity beating $1/3$ under no-4-concyclic |
| **4** | **[#719](RANKED_PROBLEMS.md#4--erdős-problem-719)** | Hypergraph Decomposition | Exploit strict $K_{r+2}^r$ simplex slack ($\tau \le r\nu$) across $3 \le r \le 16{,}382$ |
| **5** | **[#778](RANKED_PROBLEMS.md#5--erdős-problem-778-part-iii--i)** *(Part iii / i)* | Graph Coloring Games | Extract dynamic degree-potential strategy for `Star(n)` (`parts.iii`) + alpha-beta search on `parts.i` |

Full audited profiles for all 10 ranked targets (`#273`, `#195`, `#654`, `#719`, `#778`, `#864`, `#357`, `#151`, `#644`, `#699`) are documented in [`RANKED_PROBLEMS.md`](RANKED_PROBLEMS.md).

---

## Reproducing Verification

Each problem lives in its own self-contained Lake package directory.

### Problem #558
```bash
cd 558
lake exe cache get                # Download prebuilt Mathlib v4.35.0 oleans (first time only)
lake build                        # Builds all 12 modules with 0 errors and 0 warnings
python scripts/verify_all_data.py # Independently verifies all raw witness certificates
```

### Problem #273
```bash
cd 273
lake exe cache get                                                                 # Download prebuilt Mathlib v4.35.0 oleans (first time only)
lake build                                                                         # Builds all 8 modules (1,641 jobs) with 0 errors and 0 warnings
python scripts/search/verify_273.py data/wild_copy_kill/system_O_compact_verified.json # Pure-Python zero-trust verifier for the 252-cong System O world record
```

### Problem #195
```bash
cd 195
lake exe cache get                     # Download prebuilt Mathlib v4.35.0 oleans (first time only)
lake build                             # Builds all 14 modules (2,874 jobs) with 0 errors and 0 warnings
python kg/kg.py index                  # Rebuild the Knowledge Graph index, graph.json and MOC.md (stdlib only)
python kg/kg.py validate --strict      # 102 nodes, 491 edges, 0 dangling, 0 orphans, 0 schema errors
python kg/tests/test_kg.py             # Knowledge Graph engine unit tests (10/10)
```
