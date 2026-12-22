# Erdős Problem #273 in Lean 4 — BBMST Distortion World Record (`p_max > 947`), Obstruction Suite, & Compact System O

A self-contained, zero-`sorry`, zero-`native_decide`, zero-`set_option`, kernel-checked **Lean 4 + Mathlib** formalization and computational/theoretical investigation of **Erdős Problem #273**, targeting the exact mathematical predicate of Google DeepMind's [`FormalConjectures/ErdosProblems/273.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean):

$$\exists c : \operatorname{StrictCoveringSystem}\ \mathbb{Z},\quad \forall i,\; \exists p \in \mathbb{N},\; p.\operatorname{Prime} \land 5 \le p \land c.\operatorname{moduli}\ i = \operatorname{Ideal.span}\{\uparrow(p - 1)\}.$$

- **Toolchain:** `leanprover/lean4:v4.35.0` and `mathlib` `v4.35.0` (matching `formal-conjectures` verbatim).
- **Scale & Axiom Hygiene:** **8 modules** (**16,632 LOC**, **362 public / 477 total theorems**), every declaration depending strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with **0 `sorry`**, **0 `admit`**, **0 custom axioms**, **0 `native_decide`**, **0 `set_option` overrides**, and **0 compiler warnings**.

> **Honest status of Erdős Problem #273:** The full conjecture (simultaneously closing **both** System O and System E with disjoint moduli $q = (p - 1)/2$, $p \ge 5$ prime) **remains open**. In this directory we establish **both sides of the frontier** inside Lean's pure kernel:
> 1. **Obstructions & First Lean 4 Formalization of BBMST (2022):** We formalize the Balister–Bollobás–Morris–Sahasrabudhe–Tiba (2022, *Inventiones Mathematicae*) Distortion Method + our 3-line Infinite-Tail Union Bound, proving a **new world record** **$p_{\max} > 947$ ($p_{\max} \ge 953$)** (beating `idealombrer`'s July 2026 record $p > 877$), **infinite 7-smooth impossibility**, **$\omega(\operatorname{lcm}_i(p_i - 1)) \ge 5$**, **Dirichlet $\chi_3$ 3-free $\omega \ge 11$**, and **Profinite Affine Automorphism Rigidity / No Reflection Symmetry**.
> 2. **Constructive System O World Record:** We completely solve and machine-verify the harder half (**System O**, $p \ge 7$) in just **252 congruences** (**253** avoiding $p = 5$), **17-smooth**, with **$\max p = 604{,}801$** (200.2× smaller than our initial 432-congruence / $\max p = 121{,}080{,}961$ solution) and a **1,013-node** adaptive `CoverTree`.

---

## Verified Main Theorems (`Erdos273`)

### 1. First Lean 4 Formalization of BBMST (2022) & World-Record Obstructions (`BBMST.lean`, `BBMSTData.lean`)

| Theorem | Statement Summary |
| :--- | :--- |
| `Erdos273.BBMST.bbmst_covering_lower_bound` | **Exact Finite-Rational BBMST Distortion Theorem + Infinite-Tail Union Bound:** Pure-`ℚ` inductive distortion chain proving non-covering whenever $\eta(D_{\mathrm{fin}}, \delta) + \nu_{\max} \sum_{d \in D_{\mathrm{tail}}} 1/d < 1$. |
| `Erdos273.BBMST.not_exists_paritySplit_of_bbTree` | Soundness of Parity-Conserved BBMST Branch-and-Bound exploiting $F_O \times F_E$ cross-term cancellation and odd-in-E weight drop. |
| **`Erdos273.erdos273_max_prime_gt_947`** / `erdos273_max_prime_ge_953` | **NEW WORLD RECORD:** Every solution to Erdős #273 contains a prime **$p > 947$ ($p \ge 953$)** — certified via a 92-leaf exact-rational B&B certificate (beating `idealombrer`'s Jul 2026 record $p > 877$). |
| **`Erdos273.no_erdos273_seven_smooth`** | **Infinite 7-Smooth Impossibility:** No Erdős #273 solution can have all $p_i - 1$ be $\{2, 3, 5, 7\}$-smooth (53-leaf certificate + 774-witness infinite tail bound). |
| **`Erdos273.omega_lcm_ge_five`** | **Prime-Support Lower Bound:** Every Erdős #273 solution satisfies **$\omega(\operatorname{lcm}_i (p_i - 1)) \ge 5$** (divisible by $2$ plus at least 4 distinct odd primes). |

### 2. Elementary Structural & Obstruction Suite (`Obstructions.lean`)

| Theorem | Statement Summary |
| :--- | :--- |
| `Erdos273.mod_prime_forbidden_residue` / `not_mod_three_eq_one` | **Mod-$r$ Forbidden Residue Law:** Odd prime $r \mid (2q+1)$ forces $2q+1 = r$, so $q \equiv 1 \pmod 3$ is absent for all $q \ge 2$. |
| `Erdos273.profinite_affine_rigidity` / `no_reflection_symmetry` | **Profinite Affine Automorphism Rigidity:** Any `StrictCoveringSystem ℤ` preserved by $x \mapsto u x + b$ ($u \neq 1$) has a modulus $m \le |u - 1|$; hence **no reflection symmetry ($x \mapsto b - x$)** exists for all moduli $\ge 3$ (all of #273 and System O). |
| `Erdos273.parity_conservation_ineq` / `parity_conservation_ge_three_fourths` | **Exact Parity Conservation Law:** $2 S_O + S_E^{\mathrm{eff}} \le 2 S_{\mathrm{all}}$, forcing $\sum_{p \ge 7} \frac{1}{p - 1} \ge \frac{3}{4}$ ($\sum_{q \ge 3} \frac{1}{q} \ge \frac{3}{2}$; or $\ge 1$ when $p = 5$ is absent). |
| `Erdos273.erdos273_min_max_prime_71` / `erdos273_min_card_18` | Elementary pure-parity bounds: every solution has $p_{\max} \ge 71$ and $|S| \ge 18$ (and $p_{\max} \ge 241$, $|S| \ge 50$ when $p = 5$ is absent). |
| `Erdos273.no_erdos273_five_smooth` / `omega_lcm_ge_four` | Elementary 5-smooth impossibility (14 composite witnesses) and $\omega(\operatorname{lcm}) \ge 4$ (15 total witnesses). |
| **`Erdos273.three_free_omega_ge_eleven`** | **Dirichlet $\chi_3$ 3-Free Obstruction:** If $3 \nmid (p_i - 1)$ for all congruences, then **$\omega(\operatorname{lcm}_i (p_i - 1)) \ge 11$** (odd-exponent finite box identity). |
| `Erdos273.composite_leaf_killing_disjoint` / `composite_leaf_kill_covers` | **Generalized Composite Leaf-Killing:** $K = q / \gcd(q, M)$ uniquely recovers $K$, proving pools $\mathcal{P}(M; K)$ are pairwise disjoint across all $K \ge 1$. |

### 3. Constructive System O World Records & Certificate Infrastructure (`Statement.lean`, `Basic.lean`, `SystemOCompact.lean`, `SystemO.lean`)

| Theorem | Module | Statement Summary |
| :--- | :--- | :--- |
| `Erdos273.erdos273Statement_rfl` | `Statement.lean` | Definitional (`rfl`) identity matching DeepMind's `FormalConjectures/ErdosProblems/273.lean` verbatim. |
| `Erdos273.exists_erdos273_of_even_odd_split` | `Basic.lean` | **Even/Odd Split Theorem** + `CongMap`, `CoverTree` ($O(\text{tree size} \cdot \log N)$ `lcm`-independent verifier), structurally recursive GMP `powMod`, `PrattCert`, `PrimeBST`/`PrattStep`, and `EvenOddCert`/`DirectCert`. |
| **`Erdos273.exists_system_O_covering_252`** | `SystemOCompact.lean` | **Compact System O World Record:** Explicit **252-congruence**, **17-smooth** `StrictCoveringSystem ℤ` with distinct $q \ge 3$, **$2q + 1 \le 604{,}801$** prime, $\operatorname{lcm}(q) = 15{,}437{,}822{,}400$, $S_O = 1.967956$, and a **1,013-node** (799-leaf) adaptive `CoverTree`. |
| **`Erdos273.exists_erdos273_avoiding_five_253`** | `SystemOCompact.lean` | **Compact No-$p=5$ World Record:** Explicit **253-congruence** `StrictCoveringSystem ℤ` with distinct moduli $p - 1$, $p \ge 3$ prime, **$p \neq 5$**, and **$p \le 604{,}801$**. |
| `Erdos273.exists_system_O_covering_432` / `exists_erdos273_avoiding_five_433` | `SystemO.lean` | Original 432-congruence System O ($\max p = 121{,}080{,}961$, 1,880-node `CoverTree`) and 433-congruence no-$p=5$ covering theorems. |

---

## Wild Math Lab Research Findings & Status of Full Joint `(System O, System E)`

Our multi-angle theoretical and computational investigation (`docs/analysis.md`, `docs/wild_algebra.md`, `scripts/theory/`, `scripts/search/`, `scripts/wild_algebra/`, `scripts/wild_copy_kill/`, `scripts/wild_lagrangian/`) maps out the exact landscape for full Erdős #273:

1. **No BBMST / Sieve Obstruction (Constructively Feasible):** System O crosses $\eta = 1$ at $q \le 100$ ($\eta = 1.1965$) and hits $\eta = 1.8781$ on 23-smooth. Our **$P^+(q)$ Zero-Cross-Term Partition** ($\eta_O = 1.1175, \eta_E = 1.2168$) and parameter-free **Mod-3 Chebotarev Complementarity Law** ($p \equiv 2 \bmod 3 \to O$, $p \equiv 1 \bmod 3 \to E$: $\eta_O = 1.1964, \eta_E = 1.1098$ on 31-smooth) confirm zero distortion barrier.
2. **Exact Parity Conservation Ceiling:** $S_O + \frac{1}{2} S_E \le S_{\mathrm{all}}(P) \implies \min(S_O, S_E) \le S^*(P) = \frac{2}{3} S_{\mathrm{all}}(P)$, which only crosses the empirical $S \approx 1.72$ BLS closure threshold at **$P \ge 47\text{–}101+$** ($P \le 17$: $1.393$; $P \le 31$: $1.590$; $P \le 47$: $1.707$; $P \le 101$: $1.889$).
3. **Cross-Disciplinary Wild Math Lab Breakthroughs:**
   - **Cunningham Doubling-Chain Mirror Coupling:** 177 exact mirror pairs $(q \in O, 2q \in E)$ in 29-smooth (100% satisfying $3 \mid q$) achieving **100.00% conservation efficiency** ($2 S_O + S_E = 2 S_{\mathrm{all}}$).
   - **Coupled Dynamic Lagrangian Primal-Dual C Engine (`scripts/wild_lagrangian/coupled_lagrangian.c`):** Jointly optimizes `(owner, residue)` across `U_O` and `U_E` via MWU shadow prices, cutting minimax uncovered density by **$-20.5\%$** over static partitions at $M_O = 831{,}600$ (`0.14176` vs `0.17841`).
   - **Symbolic Factored Box-Tree / BDDs (`scripts/wild_lagrangian/symbolic_box_bdd.py`):** Runs cleanly to **$\max(M_{\mathrm{box}}) = 10^{42.01}$, $\operatorname{lcm} = 10^{45.67}$** in 1,960 heterogeneous boxes ($5.35\times$ compression), with Owens factored-product takeoff quantified to $M > 10^{80}$.
   - **Max-Flow Multi-Leaf Killing & Even-$2\mathbb{Z}$ Collapse:** Closed **250/250** surviving boxes at $M = 3.37 \times 10^{12}$ in `0.59s` (`avg 2.34 primes/box`), and covered **100% of all even integers $2\mathbb{Z}$** using **621 distinct primes $p \equiv 1 \pmod 4, p \ge 13$**.
   - **Low-Density Zero-Growth Copy-Killing Scaling Law (`scripts/wild_copy_kill/`):** Empirically established $|U|_{\mathrm{crit}}(M, r) \approx c \frac{N_r(M)}{r - 1} \exp\!\bigl(\frac{W_r(M)}{r - 1}\bigr)$ and demonstrated a live constant-memory (`800 B` RAM) implosion cascade `100 → 73 → 44 → 0` in `0.14s` at $M = 41.9\text{B}$.

---

## Project Layout (`8` Lean Modules, `16,632` LOC)

| File | LOC | Pub / All Theorems | Purpose |
| :--- | ---: | :---: | :--- |
| `Erdos273/Statement.lean` | 114 | 2 / 2 | Verbatim DeepMind `CoveringSystem`, `StrictCoveringSystem`, `Erdos273Statement` (`rfl`). |
| `Erdos273/Basic.lean` | 1,335 | 43 / 55 | Even/Odd Split, `CongMap`, `CoverTree`, GMP `powMod`, `PrattCert`, `PrimeBST`, toy tests. |
| `Erdos273/SystemO.lean` | 3,119 | 96 / 96 | 432-cong System O ($\max p = 121{,}080{,}961$, 1,880-node tree) & 433-cong no-$p=5$ theorem. |
| `Erdos273/SystemOCompact.lean` | 1,814 | 68 / 68 | **252-cong Compact System O World Record** ($\max p = 604{,}801$, 1,013-node tree) & 253-cong no-$p=5$. |
| `Erdos273/Obstructions.lean` | 2,085 | 28 / 57 | All 8 Tier-1 structural & obstruction theorems (Affine Rigidity, Parity Conservation, $\chi_3$ $\omega \ge 11$, etc.). |
| `Erdos273/BBMSTData.lean` | 1,355 | 46 / 46 | 45 pure-kernel `by decide` exact-rational BBMST & composite-witness certificates. |
| `Erdos273/BBMST.lean` | 6,783 | 79 / 153 | First Lean 4 formalization of BBMST (2022) + Infinite-Tail Union Bound, `p_max > 947`, `7`-smooth, `ω(lcm) ≥ 5`. |
| `Erdos273.lean` | 27 | 0 / 0 | Root library barrel importing all 7 submodules. |
| **Total** | **16,632** | **362 / 477** | **0 `sorry`, 0 `native_decide`, 0 `set_option`, 0 warnings, strictly `[propext, Classical.choice, Quot.sound]`.** |

Supporting docs, data, and scripts:
- `docs/analysis.md` & `docs/wild_algebra.md` — Literature survey, BBMST distortion, parity conservation, and all 5 Wild Math Lab lenses.
- `data/wild_copy_kill/system_O_compact_verified.json` & `data/system_O_verified.json` — Raw verified System O certificates (252-cong record and 432-cong original).
- `scripts/{search,theory,wild_algebra,wild_copy_kill,wild_lagrangian}/` — Reproducible C/Python solvers, BBMST exact-rational certifiers, and pure-Python stdlib verifier `scripts/search/verify_273.py`.

---

## Reproducing Verification

### Build and verify all 8 Lean 4 modules
```bash
cd 273
lake exe cache get   # Download prebuilt Mathlib v4.35.0 oleans (first time only)
lake build           # Builds all 8 modules (1,641 jobs) with 0 errors and 0 warnings
```

### Independently verify the raw computational certificates (pure Python stdlib)
```bash
cd 273
# Verify Compact System O World Record (252 congs, max p = 604,801, 1,013-node CoverTree + 600k stress tests)
python scripts/search/verify_273.py data/wild_copy_kill/system_O_compact_verified.json

# Verify original 432-cong System O certificate
python scripts/search/verify_273.py data/system_O_verified.json
```
