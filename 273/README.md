# Erdős Problem #273 in Lean 4 — Verified System O Breakthrough

A self-contained, zero-`sorry`, zero-`native_decide`, kernel-checked **Lean 4 + Mathlib** formalization and computational/theoretical investigation of **Erdős Problem #273**, targeting the exact mathematical predicate of Google DeepMind's [`FormalConjectures/ErdosProblems/273.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/273.lean):

$$\exists c : \operatorname{StrictCoveringSystem}\ \mathbb{Z},\quad \forall i,\; \exists p \in \mathbb{N},\; p.\operatorname{Prime} \land 5 \le p \land c.\operatorname{moduli}\ i = \operatorname{Ideal.span}\{\uparrow(p - 1)\}.$$

- **Toolchain:** `leanprover/lean4:v4.35.0` and `mathlib` `v4.35.0` (matching `formal-conjectures` verbatim).
- **Axiom hygiene:** Every declaration in `Erdos273` (`Statement`, `Basic`, `SystemO`) depends strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with **0 `sorry`**, **0 `admit`**, **0 custom axioms**, **0 `native_decide`**, **0 `set_option` overrides**, and **0 compiler warnings**.

> **Honest status of Erdős Problem #273:** The full problem (simultaneously closing **both** System O and System E with disjoint moduli $q = (p - 1)/2$, $p \ge 5$ prime) **remains open**. In this directory we prove and machine-verify the **complete harder half (System O)** — a **432-congruence, 17-smooth** strict covering system of $\mathbb{Z}$ with distinct moduli $q \ge 3$ ($2q + 1$ prime, avoiding both $p = 3$ and $p = 5$), together with its immediate **433-congruence covering system avoiding $p = 5$** — and document the exact BBMST distortion feasibility and parity-conservation threshold for full joint `(System O, System E)` closure (`docs/analysis.md`).

---

## Verified Main Theorems (`Erdos273`)

| Theorem | Module | Statement Summary |
| :--- | :--- | :--- |
| `Erdos273.erdos273Statement_rfl` | `Erdos273/Statement.lean` | Definitional (`rfl`) identity matching DeepMind's `FormalConjectures/ErdosProblems/273.lean` verbatim (including `CoveringSystem` and `StrictCoveringSystem`). |
| `Erdos273.exists_erdos273_of_even_odd_split` | `Erdos273/Basic.lean` | **Even/Odd Split Theorem:** Any two disjoint strict covering systems of $\mathbb{Z}$ with moduli $q \ge 2$ ($2q + 1$ prime) combine into a complete solution of `Erdos273Statement`. |
| `Erdos273.CoverTree.covers_all_withMap` | `Erdos273/Basic.lean` | **Inductive `CoverTree` Verifier:** Certifies 100% coverage of $\mathbb{Z}$ in $O(\text{tree size} \cdot \log N)$ kernel steps — completely independent of $\operatorname{lcm}$. |
| `Erdos273.PrattCert.isPrime` / `Erdos273.PrattStep.isPrime` | `Erdos273/Basic.lean` | **Fast Kernel Primality Verifiers:** Structurally recursive GMP modular exponentiation (`powMod`) + recursive `PrattCert` and DAG `PrimeBST`/`PrattStep` backed by Mathlib's `lucas_primality`. |
| `Erdos273.EvenOddCert.erdos273_of_check` / `DirectCert.erdos273_of_check` | `Erdos273/Basic.lean` | End-to-end kernel certificate theorems ready to discharge full `Erdos273Statement` from any verified joint `(System E, System O)` or direct witness. |
| **`Erdos273.exists_system_O_covering_432`** | `Erdos273/SystemO.lean` | **Complete System O Breakthrough:** Explicit **432-congruence** `StrictCoveringSystem ℤ` with distinct 17-smooth moduli $q \ge 3$ ($2q + 1$ prime, strictly avoiding $p = 3$ and $p = 5$). |
| **`Erdos273.exists_erdos273_avoiding_five_433`** | `Erdos273/SystemO.lean` | **No-$p=5$ Covering Theorem:** Combining System O on odd integers $(2q, 2r+1)$ with $0 \pmod 2$ ($p = 3$) on even integers yields an explicit **433-congruence** `StrictCoveringSystem ℤ` with distinct moduli $p - 1$, $p \ge 3$ prime, and **$p \neq 5$**. |

### System O Certificate Summary (`data/system_O_verified.json` → `Erdos273/SystemO.lean`)

- **Congruences:** **432** strictly distinct half-moduli $q \in [3, 60{,}540{,}480]$, all $2q + 1$ prime ($\min p = 7$, $\max p = 121{,}080{,}961$, $\sum 1/q \approx 2.013028$).
- **Smoothness:** **17-smooth**, $\operatorname{lcm}(q) = 2^6 \cdot 3^4 \cdot 5^2 \cdot 7^2 \cdot 11 \cdot 13 \cdot 17 = 15{,}437{,}822{,}400$.
- **Primality certificates:** 6 base primes (`3, 5, 7, 11, 13, 17`) in `systemOPrimeBST` + 432 Lucas/Pratt witnesses organized in a height-9 balanced `SystemOWitnessTree`.
- **Covering certificate:** 1,880-node (1,535-leaf) adaptive `CoverTree` factored into subtrees of $\le 220$ nodes, verified completely inside Lean's kernel within default heartbeat and recursion limits.

---

## Status of Full Joint `(System O, System E)` Erdős #273

Our theoretical and computational analysis (`docs/analysis.md`, `scripts/theory/`, `scripts/search/`) establishes two complementary findings:

1. **No BBMST / Sieve Obstruction (Constructively Feasible):** Exact evaluation of the Balister–Bollobás–Morris–Sahasrabudhe–Tiba (2022) distortion invariant confirms System O already crosses $\eta = 1$ at $q \le 100$ ($\eta = 1.1965$) and reaches $\eta = 1.8781$ on 23-smooth moduli. Using our **$P^+(q)$ Zero-Cross-Term Partition**, disjoint pools simultaneously achieve $\eta_O = 1.1175$ and $\eta_E = 1.2168$ already at 31-smooth ($q \le 10^5$).
2. **Exact Parity Conservation Law & Closure Threshold:** Because every even modulus $q = 2k$ contributes $2\times$ effective reciprocal density on System E's `1 mod 2` branch versus $1\times$ on System O, any disjoint partition satisfies the exact conservation bound
   $$S_O + \tfrac{1}{2} S_E \le S_{\mathrm{all}}(P) \implies \min(S_O, S_E) \le S^*(P) = \tfrac{2}{3} S_{\mathrm{all}}(P).$$
   Across 8 C/Python solver architectures (Barrett flat BLS, CSR sparse BLS, weighted cascade, affine change-of-variables RG, copy-killing, zero-overlap skeletons, and Sieve-Then-Funnel), local search closes cleanly once $S \gtrsim 1.72$ (closing System O alone in 23s at 17-smooth), whereas $S^*(P)$ only reaches $\approx 1.71\text{--}1.89$ at **$P \ge 47\text{–}101+$** ($P \le 17$: $1.393$; $P \le 31$: $1.590$; $P \le 47$: $1.707$; $P \le 101$: $1.889$). Closing both halves simultaneously remains an open computational challenge requiring multi-stage symbolic / Owens-style distortion constructions beyond $M \sim 10^6$.

---

## Project Layout

- `Erdos273/Statement.lean` — Verbatim `CoveringSystem`, `StrictCoveringSystem`, and `Erdos273Statement` from DeepMind's `formal-conjectures`.
- `Erdos273/Basic.lean` — Ideal/congruence bridge, `exists_erdos273_of_even_odd_split`, `CongMap` ($O(N)$ BST distinctness & $O(\log N)$ lookup), `CoverTree`, `powMod`, `PrattCert`, `PrimeBST`/`PrattStep`, end-to-end certificate bundles, and toy tests (`{2, 3, 4, 6, 12}` and primes `5, 7, 13, 65537`).
- `Erdos273/SystemO.lean` — Kernel-verified 432-congruence System O and 433-congruence no-$p=5$ covering theorems.
- `Erdos273.lean` — Root library barrel.
- `docs/analysis.md` — Literature survey (through 2026), BBMST distortion analysis, $P^+(q)$ zero-cross-term partition, and generalized composite leaf-killing theorem.
- `data/system_O_verified.json` — Raw verified System O certificate (Pratt witnesses + adaptive `CoverTree`).
- `scripts/search/` & `scripts/theory/` — C/Python solvers, BBMST/conservation scripts, and independent verifiers (`verify_273.py`, `export_verify_system_O.py`).

---

## Reproducing Verification

### Build and verify all Lean 4 proofs
```bash
cd 273
lake exe cache get   # Download prebuilt Mathlib v4.35.0 oleans (first time only)
lake build           # Builds all 4 modules (1,626 jobs) with 0 errors and 0 warnings
```

### Independently verify the raw computational certificates (pure Python stdlib)
```bash
cd 273
# Re-verify System O (Pratt certificates + CoverTree + 600k integer stress tests)
python scripts/search/verify_273.py data/system_O_verified.json

# Also supports any full joint (System E, System O) certificate JSON:
python scripts/search/verify_273.py <solution_273.json>
```
