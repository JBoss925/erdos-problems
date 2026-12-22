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
└── 273/                   # Erdős Problem #273 — Shifted-prime covering systems (System O solved in Lean 4)
    ├── Erdos273/          # 3 Lean 4 + Mathlib v4.35.0 modules (0 sorry, 0 warnings)
    ├── Erdos273.lean      # Root library barrel
    ├── docs/              # BBMST distortion, P^+(q) partition & conservation analysis
    ├── data/              # Verified 432-congruence System O certificate (Pratt + CoverTree)
    ├── scripts/           # C/Python BLS/funnel solvers, theory scripts & independent verifiers
    └── README.md          # Complete Problem #273 theorem & diagnostic summary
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

### [Problem #273](273/README.md) — Shifted-Prime Covering Systems ($p - 1$, $p \ge 5$) *(Verified Partial Breakthrough)*

- **Target:** [`FormalConjectures/ErdosProblems/273.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean) · **Toolchain:** Lean 4 / Mathlib `v4.35.0`
- **Status:** **Verified Partial Breakthrough** — Complete harder half (**System O**) solved & machine-verified in Lean 4; full joint `(System O, System E)` Erdős #273 remains open.
- **Summary of Lean-Verified Results ([`273/Erdos273/SystemO.lean`](273/Erdos273/SystemO.lean), [`273/Erdos273/Basic.lean`](273/Erdos273/Basic.lean)):**
  - **Complete System O (`exists_system_O_covering_432`):** Explicit **432-congruence**, **17-smooth** `StrictCoveringSystem ℤ` with distinct moduli $q = (p - 1)/2 \ge 3$ ($p = 2q + 1 \ge 7$ prime, $\operatorname{lcm}(q) = 15{,}437{,}822{,}400$, $\max p = 121{,}080{,}961$), verified inside Lean's kernel via a 1,880-node adaptive `CoverTree` and 6 base + 432 Lucas/Pratt primality certificates.
  - **No-$p=5$ Covering Theorem (`exists_erdos273_avoiding_five_433`):** Combining System O on odd integers with $0 \pmod 2$ ($p = 3$) on even integers yields an explicit **433-congruence** `StrictCoveringSystem ℤ` with distinct moduli $p - 1$, $p \ge 3$ prime, and **$p \neq 5$**.
  - **Reusable Kernel Certificate Infrastructure (`Basic.lean`):** Even/Odd Split Theorem (`exists_erdos273_of_even_odd_split`), $O(\text{tree size} \cdot \log N)$ `lcm`-independent `CoverTree`, `CongMap`, structurally recursive GMP `powMod`, recursive `PrattCert`, and DAG `PrimeBST`/`PrattStep`.
  - **Exact Feasibility & Conservation Analysis (`273/docs/analysis.md`):** BBMST distortion confirms zero sieve obstruction for full #273 ($\eta_O = 1.1175, \eta_E = 1.2168$ via $P^+(q)$ zero-cross-term split), while the parity conservation law $S_O + \frac{1}{2} S_E \le S_{\mathrm{all}}(P)$ places the joint closure threshold around $P \ge 53\text{–}101+$.

> See [`273/README.md`](273/README.md) for the full theorem catalog, certificate metrics, and build instructions.

---

## Active Research Queue — [`RANKED_PROBLEMS.md`](RANKED_PROBLEMS.md)

After auditing 150+ candidate open problems against live 2025–2026 arXiv preprints (excluding `#506`, solved in Aug/Oct 2026, and 140+ stale tracker entries), our next targets are ranked in [`RANKED_PROBLEMS.md`](RANKED_PROBLEMS.md):

| Rank | Problem | Area | Primary Attack Strategy |
| ---: | :--- | :--- | :--- |
| **1** | **[#273](273/README.md)** *(Partial Breakthrough)* | Number Theory (Covering Systems) | **System O solved & verified in Lean 4** (432 congs, 17-smooth, + 433-cong no-$p=5$ theorem); full joint `(O, E)` open ($P \ge 53\text{–}101+$ threshold) |
| **2** | **[#195](RANKED_PROBLEMS.md#2--erdős-problem-195)** | Permutations of $\mathbb{Z}$ / 4-APs | Settle $k \in \{3, 4\}$ via asymmetric block transducer or forced-crossing rank amplification |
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
lake exe cache get                                             # Download prebuilt Mathlib v4.35.0 oleans (first time only)
lake build                                                     # Builds all 4 modules with 0 errors and 0 warnings
python scripts/search/verify_273.py data/system_O_verified.json # Pure-Python zero-trust verifier for the 432-cong System O certificate
```
