<img src="assets/icon.svg" width="64" height="64" alt="">

# Erdős Problem #558 in Lean 4 ($R_k(K_{s,t})$)

A self-contained, zero-`sorry`, zero-`native_decide`, kernel-checked **Lean 4 + Mathlib** formalization of multicolor bipartite Ramsey numbers $R_k(K_{s,t})$, targeting the exact mathematical predicate of Google DeepMind's [`FormalConjectures/ErdosProblems/558.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/558.lean):

$$\forall k \ge 1,\; \forall s \ge 1,\; \forall t \ge 1,\quad \operatorname{IsLeast}\bigl\{m \in \mathbb{N} \mid \forall C : \operatorname{TopEdgeLabeling} (\operatorname{Fin} m) (\operatorname{Fin} k),\; \exists i,\; K_{s,t} \sqsubseteq C.\operatorname{labelGraph}\ i\bigr\}\ (R(k,s,t)).$$

- **Toolchain:** `leanprover/lean4:v4.35.0` and `mathlib` `v4.35.0` (matching `formal-conjectures` exactly).
- **Axiom hygiene:** Every declaration in `Erdos558` depends strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with **0 `sorry`**, **0 `admit`**, **0 custom axioms**, **0 `native_decide`**, and **0 compiler warnings**.

> **Honest status of Erdős Problem #558:** Determining a closed-form formula for $R_k(K_{s,t})$ for *all* $k, s, t \ge 1$ remains an open research problem (tied to the Zarankiewicz problem for $s, t \ge 4$ and conference-graph existence already at $R_2(K_{2,17})$). Accordingly, `exists_erdos558Statement` proves only well-definedness (existence of the Ramsey function), while the library establishes exact infinite families, exact small values, sharp general upper bounds, universal asymptotic sandwiches, and new coprime-regime research-frontier lower bounds.

---

## Theorem Catalog (`Erdos558.Summary`)

All master results below are proved in `Erdos558/Summary.lean` for any `R : ℕ → ℕ → ℕ → ℕ` satisfying `Erdos558Statement R`:

### Exact Infinite Families & Small Values

| Result | Formula / Value | Module | Master Theorem |
| :--- | :--- | :--- | :--- |
| Single color ($k = 1$) | $R_1(K_{s,t}) = s + t$ | `Erdos558/ExactFamilies.lean` | `erdos558_one_color` |
| Single edge ($s = t = 1$) | $R_k(K_{1,1}) = 2$ | `Erdos558/ExactFamilies.lean` | `erdos558_one_one` |
| **Burr–Roberts (1973)** stars | $R_k(K_{1,t}) = R_k(K_{t,1}) = k(t-1) + \begin{cases}1 & 2 \mid k, t \\ 2 & \text{else}\end{cases}$ | `Erdos558/BurrRoberts.lean` | `erdos558_star_left`, `erdos558_star_right` |
| Exact $R_2(C_4)$ | $R_2(K_{2,2}) = 6$ ($\operatorname{ex}(6, C_4) \le 7$) | `Erdos558/SmallValues.lean` | `erdos558_2_2_2` |
| Exact $R_3(C_4)$ | $R_3(K_{2,2}) = 11$ ($\operatorname{ex}(11, C_4) \le 18$) | `Erdos558/SmallValues.lean` | `erdos558_3_2_2` |
| Exact $R_2(K_{2,3})$ | $R_2(K_{2,3}) = R_2(K_{3,2}) = 10$ ($\operatorname{ex}(10, K_{2,3}) \le 22$) | `Erdos558/SmallValues.lean` | `erdos558_2_2_3`, `erdos558_2_3_2` |

### General Bounds & Two-Sided Asymptotic Sandwiches

| Family | Proved Bounds | Key Methods | Master Theorem |
| :--- | :--- | :--- | :--- |
| General $R_k(K_{s,t})$ | $\le (t-1)k^s + (\frac{s(s-1)}{2}+1)k + 1$ & existence | Pure-$\mathbb{N}$ KST double-counting + discrete Jensen | `ramsey_le_kst_general`, `exists_erdos558Statement` |
| Prime-power $C_4$ | $q^2 + 2 \le R_q(K_{2,2}) \le q^2 + q + 1$ ($\forall q = p^r$) | Lazebnik–Woldar/Ling + unified spectral obstruction | `erdos558_c4_prime_power` |
| All $k \ge 2$ for $C_4$ | $\lfloor k^2/4 \rfloor + 2 \le R_k(K_{2,2}) \le k^2 + k + 1$ | Bertrand's postulate + spectral trace obstruction | `erdos558_c4_theta` |
| All $t \ge 2$ for $K_{2,t}$ | $R_k(K_{2,t}) = \Theta_t(k^2)$, exact leading constant $t-1$ | Lazebnik–Mubayi + Füredi quotient + Euler's totient | `erdos558_k2t_theta`, `exists_hasAvoidingColoring_k2t_leading_const` |
| All $k \ge 1$ for $K_{3,3}$ | $\lfloor k/4 \rfloor^3 + 1 \le R_k(K_{3,3}) \le 2k^3 + 4k + 1$ | Alon–Rónyai–Szabó projective norm graph (`QuadExt`) | `erdos558_k33_theta` |

### Tightly Boxed Frontier Intervals & New Coprime-Regime Records

Using our unified spectral trace obstruction (`Erdos558/SpectralUpperBounds.lean`) and a general **Symmetric Generalized Hadamard (GH)** construction (`Erdos558/Frontier.lean`, kernel-verified via `decide`, extending Lazebnik–Mubayi into coprime $(k, t-1)$ regimes):

| Target | Lean-Certified Interval | Gap | Lower-Bound Construction | Upper-Bound Method | Master Theorem |
| :--- | :---: | :---: | :--- | :--- | :--- |
| $R_3(K_{2,3})$ | **$[20, 22]$** | 2 | $\mathbb{Z}_{19}$ cubic residues (Wave 6b) | Spectral ($m = 5$) | `erdos558_3_2_3_bounds` |
| $R_3(K_{2,4})$ | **$[28, 31]$** | 3 | Lazebnik–Mubayi ($\mathbb{F}_9 \times \mathbb{F}_3$) | Spectral ($m = 7$) | `erdos558_3_2_4_bounds` |
| $R_4(K_{2,3})$ | **$[33, 37]$** | 4 | Lazebnik–Mubayi ($\mathbb{F}_8 \times \mathbb{F}_4$) | Spectral ($m = 7$) | `erdos558_4_2_3_bounds` |
| **$R_3(K_{2,5})$** | **$[37, 40]$** | **3** | **NEW** $12 \times 12$ Symmetric $\text{GH}(\mathbb{Z}_3, 4)$ | Spectral ($m = 9, 3 \nmid 13$) | `erdos558_3_2_5_bounds` |
| **$R_4(K_{2,4})$** | **$[49, 53]$** | **4** | **NEW** $12 \times 12$ Symmetric $\text{GH}(\mathbb{Z}_2 \times \mathbb{Z}_2, 3)$ | Spectral ($m = 10$) | `erdos558_4_2_4_bounds` |
| **$R_5(K_{2,3})$** | **$[51, 56]$** | **5** | **NEW** $10 \times 10$ Symmetric $\text{GH}(\mathbb{Z}_5, 2)$ | Spectral ($m = 9, 3 \nmid 11$) | `erdos558_5_2_3_bounds` |
| $R_4(K_{2,5})$ | **$[65, 69]$** | 4 | Lazebnik–Mubayi ($\mathbb{F}_{16} \times \mathbb{F}_4$) | Spectral ($m = 13$) | `erdos558_4_2_5_bounds` |
| $R_4(C_4)$ | $[18, 21]$ | 3 | Lazebnik–Woldar ($\mathbb{F}_4$) | Spectral | `erdos558_4_2_2_bounds` |
| $R_5(C_4)$ | $[27, 31]$ | 4 | Lazebnik–Woldar ($\mathbb{F}_5$) | Spectral | `erdos558_5_2_2_bounds` |
| $R_3(K_{3,3})$ | $[19, 67]$ | — | ARS projective norm graph ($p = 3$) | General KST | `erdos558_3_3_3_bounds` |

---

## Project Layout

- `Erdos558/Statement.lean` — Verbatim mathematical statement from DeepMind's `FormalConjectures/ErdosProblems/558.lean`.
- `Erdos558/Basic.lean` — Shared `Finset` / common-neighbor bridge, coloring builders, equivalence transport, symmetry, monotonicity, degree/edge counting, and Turán decoupling.
- `Erdos558/ExactFamilies.lean` — $R_1(K_{s,t}) = s + t$ and $R_k(K_{1,1}) = 2$.
- `Erdos558/BurrRoberts.lean` — Full Burr–Roberts (1973) multicolor star Ramsey theorem.
- `Erdos558/UpperBounds.lean` — Kővári–Sós–Turán double-counting, discrete Jensen, general Chung–Graham bound, existence, extremal regularity rigidity.
- `Erdos558/SpectralUpperBounds.lean` — Unified real-symmetric spectral trace/integrality obstruction (`Matrix.IsHermitian.spectral_theorem`).
- `Erdos558/LowerBoundsC4.lean` — Lazebnik–Woldar/Ling coloring for all prime powers + Bertrand $\Theta(k^2)$.
- `Erdos558/LowerBoundsK2t.lean` — Lazebnik–Mubayi + Füredi-type quotient construction with exact leading constant $t - 1$ for all $t \ge 2$.
- `Erdos558/LowerBoundsK33.lean` — Self-contained `QuadExt` + Alon–Rónyai–Szabó projective norm coloring giving $R_k(K_{3,3}) = \Theta(k^3)$.
- `Erdos558/SmallValues.lean` — Exact Turán proofs for $R_2(C_4) = 6$, $R_3(C_4) = 11$, $R_2(K_{2,3}) = 10$, plus $\mathbb{Z}_{19}$ and $\mathbb{Z}_{31}$ cubic-residue certificates.
- `Erdos558/Frontier.lean` — Symmetric Generalized Hadamard lemma + kernel-verified witnesses for $R_3(K_{2,5}) \ge 37$, $R_4(K_{2,4}) \ge 49$, and $R_5(K_{2,3}) \ge 51$.
- `Erdos558/Summary.lean` & `Erdos558.lean` — Master summary theorems and root library barrel.
- `docs/literature_dossier.md`, `docs/strategy.md` — Literature survey (through 2026) and proof architecture.
- `scripts/`, `data/` — Computational frontier search scripts, raw witness certificates, and independent brute-force verifier (`scripts/verify_all_data.py`).

---

## Reproducing the Verification

### Build & verify all Lean 4 proofs
```bash
lake exe cache get   # Download prebuilt Mathlib v4.35.0 oleans (first time only)
lake build           # Builds all 12 modules with 0 errors and 0 warnings
```

### Independently verify all raw computational certificates
```bash
python scripts/verify_all_data.py
```
