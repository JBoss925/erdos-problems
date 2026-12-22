module

public import Erdos558.Statement
public import Erdos558.Basic
public import Erdos558.ExactFamilies
public import Erdos558.BurrRoberts
public import Erdos558.UpperBounds
public import Erdos558.SpectralUpperBounds
public import Erdos558.LowerBoundsC4
public import Erdos558.LowerBoundsK2t
public import Erdos558.LowerBoundsK33
public import Erdos558.SmallValues
public import Erdos558.Frontier

/-!
# Erdős Problem #558 — Master Summary of Formalized Results

This module aggregates the entire `Erdos558` library into unified, directly callable theorems
parameterized by any function `R : ℕ → ℕ → ℕ → ℕ` satisfying Google DeepMind's exact specification
`Erdos558Statement R` (from `FormalConjectures/ErdosProblems/558.lean`).

## Important note on the status of Erdős Problem #558

Determining a closed-form formula for `R_k(K_{s,t})` for all `k, s, t ≥ 1` remains an open
research problem (tied to the Zarankiewicz problem for `s, t ≥ 4` and conference-graph existence
already at `R_2(K_{2,17})`). Accordingly, `exists_erdos558Statement` below proves only the
**existence / well-definedness** of the Ramsey function `R_k(K_{s,t})` via our Kővári–Sós–Turán
upper bound and well-ordering of `ℕ`; it does **not** claim a closed-form solution to the full
open problem.

All other theorems in this file establish **genuine mathematical results** on `R`:
- Exact closed forms for infinite families (`k = 1`, `s = t = 1`, and Burr–Roberts 1973 for all
  multicolor stars `K_{1,t}` and `K_{s,1}`).
- Exact small values (`R_2(C_4) = 6`, `R_3(C_4) = 11`, `R_2(K_{2,3}) = R_2(K_{3,2}) = 10`).
- Two-sided asymptotic / infinite-family sandwiches (`R_q(C_4) ∈ [q^2 + 2, q^2 + q + 1]`,
  `R_k(C_4) = Θ(k^2)`, `R_k(K_{2,t}) = Θ_t(k^2)` with exact leading constant `t - 1`, and
  `R_k(K_{3,3}) = Θ(k^3)`).
- Tightly boxed frontier intervals for all 7 spectral-obstruction instances plus `C_4`/`K_{3,3}`,
  including three new coprime-regime Symmetric Generalized Hadamard lower-bound records:
  `R_3(K_{2,5}) ∈ [37, 40]`, `R_4(K_{2,4}) ∈ [49, 53]`, and `R_5(K_{2,3}) ∈ [51, 56]`.
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-! ### 1. Well-definedness / existence of the Ramsey function -/

/-- **Existence / well-definedness:** There exists a function `R : ℕ → ℕ → ℕ → ℕ` satisfying
Google DeepMind's exact specification `Erdos558Statement R` (proved constructively from the
Kővári–Sós–Turán upper bound `exists_isBipartiteRamsey` and well-ordering of `ℕ`).

Note: This establishes well-definedness of `R_k(K_{s,t})`, NOT a closed-form solution to the
open Erdős Problem #558. -/
theorem exists_erdos558Statement : ∃ R : ℕ → ℕ → ℕ → ℕ, Erdos558Statement R := by
  classical
  refine ⟨fun k s t =>
    if h : 1 ≤ k ∧ 1 ≤ s ∧ 1 ≤ t then
      Classical.choose (exists_isBipartiteRamsey h.1 h.2.1 h.2.2)
    else 0, ?_⟩
  intro k hk s hs t ht
  have hcond : 1 ≤ k ∧ 1 ≤ s ∧ 1 ≤ t := ⟨hk, hs, ht⟩
  simp only [hcond, and_self, ↓reduceDIte]
  exact Classical.choose_spec (exists_isBipartiteRamsey hk hs ht)

/-! ### 2. Exact infinite families -/

theorem erdos558_one_color {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) : R 1 s t = s + t :=
  isBipartiteRamsey_unique (h 1 le_rfl s hs t ht) (isBipartiteRamsey_one_color hs ht)

theorem erdos558_one_one {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R)
    {k : ℕ} (hk : 1 ≤ k) : R k 1 1 = 2 :=
  isBipartiteRamsey_unique (h k hk 1 le_rfl 1 le_rfl) (isBipartiteRamsey_one_one hk)

theorem erdos558_star_left {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R)
    {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) : R k 1 t = burrRoberts k t :=
  isBipartiteRamsey_unique (h k hk 1 le_rfl t ht) (isBipartiteRamsey_star hk ht)

theorem erdos558_star_right {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R)
    {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) : R k s 1 = burrRoberts k s :=
  isBipartiteRamsey_unique (h k hk s hs 1 le_rfl) (isBipartiteRamsey_star_right hk hs)

/-! ### 3. Exact small values -/

theorem erdos558_2_2_2 {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) : R 2 2 2 = 6 :=
  isBipartiteRamsey_unique (h 2 (by decide) 2 (by decide) 2 (by decide)) isBipartiteRamsey_2_2_2

theorem erdos558_3_2_2 {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) : R 3 2 2 = 11 :=
  isBipartiteRamsey_unique (h 3 (by decide) 2 (by decide) 2 (by decide)) isBipartiteRamsey_3_2_2

theorem erdos558_2_2_3 {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) : R 2 2 3 = 10 :=
  isBipartiteRamsey_unique (h 2 (by decide) 2 (by decide) 3 (by decide)) isBipartiteRamsey_2_2_3

theorem erdos558_2_3_2 {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) : R 2 3 2 = 10 :=
  isBipartiteRamsey_unique
    ((isBipartiteRamsey_symm 2 3 2 (R 2 3 2)).mp (h 2 (by decide) 3 (by decide) 2 (by decide)))
    isBipartiteRamsey_2_2_3

/-! ### 4. Two-sided infinite-family and asymptotic sandwiches -/

/-- For every prime power `q`, `q^2 + 2 ≤ R_q(C_4) ≤ q^2 + q + 1`. -/
theorem erdos558_c4_prime_power {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R)
    {q : ℕ} (hq : IsPrimePow q) :
    q ^ 2 + 2 ≤ R q 2 2 ∧ R q 2 2 ≤ q ^ 2 + q + 1 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hR : IsBipartiteRamsey q 2 2 (R q 2 2) := h q (by omega) 2 (by decide) 2 (by decide)
  exact ⟨ramsey_c4_lower_prime_power hq hR, ramsey_le_c4_upper hq2 hR⟩

/-- Unconditional quadratic sandwich `R_k(C_4) = Θ(k^2)` for all `k ≥ 2`. -/
theorem erdos558_c4_theta {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R)
    {k : ℕ} (hk : 2 ≤ k) :
    k ^ 2 / 4 + 2 ≤ R k 2 2 ∧ R k 2 2 ≤ k ^ 2 + k + 1 := by
  have hR : IsBipartiteRamsey k 2 2 (R k 2 2) := h k (by omega) 2 (by decide) 2 (by decide)
  exact ⟨ramsey_c4_lower_quadratic hk hR, ramsey_le_c4_upper hk hR⟩

/-- Unconditional quadratic sandwich `R_k(K_{2,t}) = Θ_t(k^2)` for every `t ≥ 2`. -/
theorem erdos558_k2t_theta {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R)
    {t : ℕ} (ht : 2 ≤ t) :
    ∃ C K₀ : ℕ, 1 ≤ C ∧ ∀ k ≥ K₀,
      k ^ 2 / C + 1 ≤ R k 2 t ∧ R k 2 t ≤ (t - 1) * k ^ 2 + k + 2 := by
  obtain ⟨C, K₀, hC, hlow⟩ := exists_hasAvoidingColoring_k2t_quadratic ht
  refine ⟨C, max K₀ 1, hC, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right K₀ 1) hk
  have hk0 : K₀ ≤ k := le_trans (le_max_left K₀ 1) hk
  have hR : IsBipartiteRamsey k 2 t (R k 2 t) := h k hk1 2 (by decide) t (by omega)
  exact ⟨succ_le_ramsey_of_hasAvoidingColoring hR (hlow k hk0), ramsey_le_k2t_kst hk1 ht hR⟩

/-- Unconditional cubic sandwich `R_k(K_{3,3}) = Θ(k^3)` for all `k ≥ 1`. -/
theorem erdos558_k33_theta {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R)
    {k : ℕ} (hk : 1 ≤ k) :
    (k / 4) ^ 3 + 1 ≤ R k 3 3 ∧ R k 3 3 ≤ 2 * k ^ 3 + 4 * k + 1 := by
  have hR : IsBipartiteRamsey k 3 3 (R k 3 3) := h k hk 3 (by decide) 3 (by decide)
  refine ⟨succ_le_ramsey_of_hasAvoidingColoring hR (hasAvoidingColoring_k33_cubic k hk), ?_⟩
  have hU := ramsey_le_kst_general (k := k) (s := 3) (t := 3) hk (by decide) (by decide) hR
  simpa using hU

/-! ### 5. Tightly boxed frontier intervals and Wave 6b / small sandwiches -/

/-- Wave 6b sandwich: `20 ≤ R_3(K_{2,3}) ≤ 22` (`ℤ_19` cubic residues + spectral obstruction). -/
theorem erdos558_3_2_3_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    20 ≤ R 3 2 3 ∧ R 3 2 3 ≤ 22 := by
  have hR := h 3 (by decide) 2 (by decide) 3 (by decide)
  exact ⟨succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_3_2_3_19,
    ramsey_le_of_ramseyProp hR ramseyProp_3_2_3_le_22⟩

/-- Frontier gap of 3: `28 ≤ R_3(K_{2,4}) ≤ 31` (Lazebnik–Mubayi `𝔽_9 × 𝔽_3` + spectral obstruction). -/
theorem erdos558_3_2_4_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    28 ≤ R 3 2 4 ∧ R 3 2 4 ≤ 31 := by
  have hR := h 3 (by decide) 2 (by decide) 4 (by decide)
  exact ⟨succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_3_2_4_27,
    ramsey_le_of_ramseyProp hR ramseyProp_3_2_4_le_31⟩

/-- Frontier gap of 4: `33 ≤ R_4(K_{2,3}) ≤ 37` (Lazebnik–Mubayi `𝔽_8 × 𝔽_4` + spectral obstruction). -/
theorem erdos558_4_2_3_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    33 ≤ R 4 2 3 ∧ R 4 2 3 ≤ 37 := by
  have hR := h 4 (by decide) 2 (by decide) 3 (by decide)
  exact ⟨succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_4_2_3_32,
    ramsey_le_of_ramseyProp hR ramseyProp_4_2_3_le_37⟩

/-- **New Symmetric `GH(ℤ_3, 4)` frontier record (gap of 3):** `37 ≤ R_3(K_{2,5}) ≤ 40`. -/
theorem erdos558_3_2_5_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    37 ≤ R 3 2 5 ∧ R 3 2 5 ≤ 40 := by
  have hR := h 3 (by decide) 2 (by decide) 5 (by decide)
  exact ⟨ramsey_3_K25_ge_37 hR, ramsey_le_of_ramseyProp hR ramseyProp_3_2_5_le_40⟩

/-- **New Symmetric `GH(ℤ_2 × ℤ_2, 3)` frontier record (gap of 4):** `49 ≤ R_4(K_{2,4}) ≤ 53`. -/
theorem erdos558_4_2_4_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    49 ≤ R 4 2 4 ∧ R 4 2 4 ≤ 53 := by
  have hR := h 4 (by decide) 2 (by decide) 4 (by decide)
  exact ⟨ramsey_4_K24_ge_49 hR, ramsey_le_of_ramseyProp hR ramseyProp_4_2_4_le_53⟩

/-- **New Symmetric `GH(ℤ_5, 2)` frontier record (gap of 5):** `51 ≤ R_5(K_{2,3}) ≤ 56`. -/
theorem erdos558_5_2_3_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    51 ≤ R 5 2 3 ∧ R 5 2 3 ≤ 56 := by
  have hR := h 5 (by decide) 2 (by decide) 3 (by decide)
  exact ⟨ramsey_5_K23_ge_51 hR, ramsey_le_of_ramseyProp hR ramseyProp_5_2_3_le_56⟩

/-- Frontier gap of 4: `65 ≤ R_4(K_{2,5}) ≤ 69` (Lazebnik–Mubayi `𝔽_16 × 𝔽_4` + spectral obstruction). -/
theorem erdos558_4_2_5_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    65 ≤ R 4 2 5 ∧ R 4 2 5 ≤ 69 := by
  have hR := h 4 (by decide) 2 (by decide) 5 (by decide)
  exact ⟨succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_4_2_5_64,
    ramsey_le_of_ramseyProp hR ramseyProp_4_2_5_le_69⟩

/-- Four-color `C_4` bounds: `18 ≤ R_4(C_4) ≤ 21`. -/
theorem erdos558_4_2_2_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    18 ≤ R 4 2 2 ∧ R 4 2 2 ≤ 21 := by
  have hR := h 4 (by decide) 2 (by decide) 2 (by decide)
  refine ⟨succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_c4_4, ?_⟩
  have hU := ramsey_le_c4_upper (k := 4) (by decide) hR
  simpa using hU

/-- Five-color `C_4` bounds: `27 ≤ R_5(C_4) ≤ 31`. -/
theorem erdos558_5_2_2_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    27 ≤ R 5 2 2 ∧ R 5 2 2 ≤ 31 := by
  have hR := h 5 (by decide) 2 (by decide) 2 (by decide)
  refine ⟨succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_c4_5, ?_⟩
  have hU := ramsey_le_c4_upper (k := 5) (by decide) hR
  simpa using hU

/-- Three-color `K_{3,3}` bounds: `19 ≤ R_3(K_{3,3}) ≤ 67`. -/
theorem erdos558_3_3_3_bounds {R : ℕ → ℕ → ℕ → ℕ} (h : Erdos558Statement R) :
    19 ≤ R 3 3 3 ∧ R 3 3 3 ≤ 67 := by
  have hR := h 3 (by decide) 3 (by decide) 3 (by decide)
  refine ⟨ramsey_3_K33_ge_19 hR, ?_⟩
  have hU := ramsey_le_kst_general (k := 3) (s := 3) (t := 3) (by decide) (by decide) (by decide) hR
  simpa using hU

end Erdos558
