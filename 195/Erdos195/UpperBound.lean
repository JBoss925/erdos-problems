module

public import Erdos195.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — Explicit `k ≤ 4` Upper Bound (Adenwalla 2022) and Exact `{3, 4}` Bracket

This module formalizes Sarosh Adenwalla's Theorem 1 (arXiv:2211.04451, 2022): an explicit
bijection `f : ℕ ≃ ℤ` avoiding all monotone 5-term arithmetic progressions.

Combined with `Erdos195.unavoidable_three` (`Erdos195/Basic.lean`), this yields a completely
sorry-free, axiom-clean formal proof of:
- `erdos_195_leq_4_bound`: `4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}` (matching
  DeepMind's `FormalConjectures/ErdosProblems/195.lean` `erdos_195.variants.leq_4_bound` verbatim)
- `erdos_195_leq_5_bound`: `5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`
- `erdos_195_geq_3_bound`: `3 ≤ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`
- `erdos_195_three_or_four`: `Erdos195Answer 3 ∨ Erdos195Answer 4`
- `erdos195Answer_three_iff` and `erdos195Answer_four_iff`

## Construction Outline (Adenwalla 2022, Theorem 1)

We partition `ℤ` into `{0}`, `{-1}`, and dyadic-base-8 blocks
`X_i = [-8^i, -8^(i-1) - 1] ∪ [8^(i-1), 8^i - 1]` (`i ≥ 1`), ordered as:
`P = 0, X_1, -1, X_2, X_3, X_4, ...`
where:
- `X_1 = [-8, -4, 4, -6, 2, -2, 6, -7, 1, -3, 5, -5, 3, 7]` (14 elements, residue classes mod 8
  ordered as `0, 4, 2, 6, 1, 5, 3, 7`),
- `X_{i+1}` groups elements by residue class mod 8 in order `7, 3, 5, 1, 6, 2, 4, 0` (even `i+1`)
  or `0, 4, 2, 6, 1, 5, 3, 7` (odd `i+1`), ordering each sub-block `8 X_i + r` recursively via
  Euclidean quotient `x / 8 ∈ X_i`.

Using the unified magnitude `magNat x := if 0 ≤ x then x.toNat else (-1 - x).toNat` (which
satisfies `magNat (x / 8) = magNat x / 8` for all `x : ℤ`), we define the injective rank
function `adenRank : ℤ → ℕ`, prove it avoids strictly increasing 5-APs, and compress it via
`exists_equiv_avoiding_iff_exists_injective_rank` to obtain the bijection `ℕ ≃ ℤ`.
-/

@[expose] public section

namespace Erdos195

namespace Adenwalla

/-! ### Part 1: 3-bit Reversal Residue Order mod 8 -/

/-- 3-bit reversal on `{0, ..., 7}`, ordering residues as `0, 4, 2, 6, 1, 5, 3, 7`. -/
def revBits3 (r : Fin 8) : ℕ :=
  match r.1 with
  | 0 => 0
  | 1 => 4
  | 2 => 2
  | 3 => 6
  | 4 => 1
  | 5 => 5
  | 6 => 3
  | _ => 7

/-- Residue rank in odd-indexed blocks (`0, 4, 2, 6, 1, 5, 3, 7`) vs even-indexed blocks
(`7, 3, 5, 1, 6, 2, 4, 0`). -/
def resRank (i : ℕ) (r : Fin 8) : ℕ :=
  if i % 2 = 1 then revBits3 r else 7 - revBits3 r

theorem revBits3_lt_eight (r : Fin 8) : revBits3 r < 8 := by
  fin_cases r <;> decide

theorem resRank_lt_eight (i : ℕ) (r : Fin 8) : resRank i r < 8 := by
  unfold resRank
  split_ifs
  · exact revBits3_lt_eight r
  · have := revBits3_lt_eight r
    omega

theorem revBits3_injective : Function.Injective revBits3 := by
  intro r₁ r₂ h
  fin_cases r₁ <;> fin_cases r₂ <;> simp_all [revBits3]

theorem resRank_injective (i : ℕ) : Function.Injective (resRank i) := by
  intro r₁ r₂ h
  unfold resRank at h
  split_ifs at h
  · exact revBits3_injective h
  · have h1 := revBits3_lt_eight r₁
    have h2 := revBits3_lt_eight r₂
    exact revBits3_injective (by omega)

/-- Neither the odd nor even residue ordering mod 8 contains a 3-AP mod 8 with nonzero step. -/
theorem resRank_no_3AP_mod8 (i : ℕ) (a d : Fin 8) (hd : d ≠ 0) :
    ¬ (resRank i a < resRank i (a + d) ∧ resRank i (a + d) < resRank i (a + d + d)) := by
  have hodd : ∀ a d : Fin 8, d ≠ 0 →
      ¬ (revBits3 a < revBits3 (a + d) ∧ revBits3 (a + d) < revBits3 (a + d + d)) := by
    decide
  have heven : ∀ a d : Fin 8, d ≠ 0 →
      ¬ (7 - revBits3 a < 7 - revBits3 (a + d) ∧
         7 - revBits3 (a + d) < 7 - revBits3 (a + d + d)) := by
    decide
  unfold resRank
  split_ifs
  · exact hodd a d hd
  · exact heven a d hd

/-- Across two consecutive blocks `X_i` and `X_{i+1}`, the opposite residue orderings forbid any
4-AP mod 8 with `d ≠ 0 (mod 8)` having its first two terms in `X_i` and last two in `X_{i+1}`.
This single finite check covers both Case 2a (`4 ∤ d`) and Case 2b (`d ≡ 4 (mod 8)`). -/
theorem resRank_cross_no_4AP_mod8 (i : ℕ) (a d : Fin 8) (hd : d ≠ 0) :
    ¬ (resRank i a < resRank i (a + d) ∧
       resRank (i + 1) (a + d + d) < resRank (i + 1) (a + d + d + d)) := by
  have h1 : ∀ a d : Fin 8, d ≠ 0 →
      ¬ (revBits3 a < revBits3 (a + d) ∧
         7 - revBits3 (a + d + d) < 7 - revBits3 (a + d + d + d)) := by
    decide
  have h2 : ∀ a d : Fin 8, d ≠ 0 →
      ¬ (7 - revBits3 a < 7 - revBits3 (a + d) ∧
         revBits3 (a + d + d) < revBits3 (a + d + d + d)) := by
    decide
  unfold resRank
  by_cases hi : i % 2 = 1
  · have hi1 : (i + 1) % 2 ≠ 1 := by omega
    simp only [hi, hi1, ↓reduceIte]
    exact h1 a d hd
  · have hi1 : (i + 1) % 2 = 1 := by omega
    simp only [hi, hi1, ↓reduceIte]
    exact h2 a d hd

/-! ### Part 2: Base Block `X_1` -/

/-- Position in `X_1 = [-8, -4, 4, -6, 2, -2, 6, -7, 1, -3, 5, -5, 3, 7]` (in `0..13`). -/
def posX1 (x : ℤ) : ℕ :=
  match x with
  | -8 => 0
  | -4 => 1
  | 4  => 2
  | -6 => 3
  | 2  => 4
  | -2 => 5
  | 6  => 6
  | -7 => 7
  | 1  => 8
  | -3 => 9
  | 5  => 10
  | -5 => 11
  | 3  => 12
  | 7  => 13
  | _  => 0

/-- Membership predicate for `X_1 = [-8, -2] ∪ [1, 7]`. -/
def inX1 (x : ℤ) : Prop :=
  (-8 ≤ x ∧ x ≤ -2) ∨ (1 ≤ x ∧ x ≤ 7)

theorem posX1_lt_14 (x : ℤ) : posX1 x < 14 := by
  unfold posX1
  split <;> omega

theorem posX1_injective_on_X1 {x y : ℤ} (hx : inX1 x) (hy : inX1 y)
    (h : posX1 x = posX1 y) : x = y := by
  rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
    interval_cases x <;> interval_cases y <;> simp_all [posX1]

/-- Helper: `posX1` respects the odd residue order `0, 4, 2, 6, 1, 5, 3, 7` mod 8. -/
theorem posX1_lt_imp_resRank_le {x y : ℤ} (hx : inX1 x) (hy : inX1 y)
    (hlt : posX1 x < posX1 y) :
    resRank 1 ⟨(x % 8).toNat, by omega⟩ ≤ resRank 1 ⟨(y % 8).toNat, by omega⟩ := by
  rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
    interval_cases x <;> interval_cases y <;> simp_all [posX1, resRank, revBits3]

/-- `X_1` contains no monotone 3-AP. -/
theorem X1_no_3AP {a d : ℤ} (hd : d ≠ 0)
    (h0 : inX1 a) (h1 : inX1 (a + d)) (h2 : inX1 (a + 2 * d)) :
    ¬ (posX1 a < posX1 (a + d) ∧ posX1 (a + d) < posX1 (a + 2 * d)) := by
  have hcheck : ∀ x y : Fin 16,
      ((-8 ≤ (x.1 : ℤ) - 8 ∧ (x.1 : ℤ) - 8 ≤ -2) ∨ (1 ≤ (x.1 : ℤ) - 8 ∧ (x.1 : ℤ) - 8 ≤ 7)) →
      ((-8 ≤ (y.1 : ℤ) - 8 ∧ (y.1 : ℤ) - 8 ≤ -2) ∨ (1 ≤ (y.1 : ℤ) - 8 ∧ (y.1 : ℤ) - 8 ≤ 7)) →
      ((-8 ≤ 2 * ((y.1 : ℤ) - 8) - ((x.1 : ℤ) - 8) ∧ 2 * ((y.1 : ℤ) - 8) - ((x.1 : ℤ) - 8) ≤ -2) ∨
       (1 ≤ 2 * ((y.1 : ℤ) - 8) - ((x.1 : ℤ) - 8) ∧ 2 * ((y.1 : ℤ) - 8) - ((x.1 : ℤ) - 8) ≤ 7)) →
      (x.1 : ℤ) - 8 ≠ (y.1 : ℤ) - 8 →
      ¬ (posX1 ((x.1 : ℤ) - 8) < posX1 ((y.1 : ℤ) - 8) ∧
         posX1 ((y.1 : ℤ) - 8) < posX1 (2 * ((y.1 : ℤ) - 8) - ((x.1 : ℤ) - 8))) := by
    decide
  have ha_lo : -8 ≤ a ∧ a ≤ 7 := by rcases h0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hb_lo : -8 ≤ a + d ∧ a + d ≤ 7 := by rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  let x : Fin 16 := ⟨(a + 8).toNat, by omega⟩
  let y : Fin 16 := ⟨(a + d + 8).toNat, by omega⟩
  have hx : (x.1 : ℤ) - 8 = a := by dsimp [x]; omega
  have hy : (y.1 : ℤ) - 8 = a + d := by dsimp [y]; omega
  have hz : 2 * ((y.1 : ℤ) - 8) - ((x.1 : ℤ) - 8) = a + 2 * d := by omega
  have hres := hcheck x y (hx.symm ▸ h0) (hy.symm ▸ h1) (hz.symm ▸ h2) (by omega)
  rwa [hz, hx, hy] at hres

/-- For any pair `x, y ∈ X_1` with `8 ∣ (y - x)` and `posX1 x < posX1 y`, we must have
`y = x + 8` and `1 ≤ y ≤ 6` (hence `y + 8 ∈ [9, 14]` and `y + 16 ∈ [17, 22]`). -/
theorem X1_div8_pair {x y : ℤ} (hx : inX1 x) (hy : inX1 y) (hne : x ≠ y)
    (hdvd : (8 : ℤ) ∣ (y - x)) (hlt : posX1 x < posX1 y) :
    y - x = 8 ∧ 1 ≤ y ∧ y ≤ 6 := by
  rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
    interval_cases x <;> interval_cases y <;> simp_all [posX1]

/-- No 3-AP `(x, y, -1)` exists inside the prefix `0, X_1, -1`. -/
theorem prefix_no_3AP_ending_neg1 {x y : ℤ}
    (hx : x = 0 ∨ inX1 x) (hy : inX1 y) (hmid : x + (-1) = 2 * y) :
    ¬ ((if x = 0 then 0 else 1 + posX1 x) < 1 + posX1 y) := by
  rcases hx with rfl | hx1
  · omega
  · rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
      interval_cases x <;> interval_cases y <;> simp_all [posX1]

/-! ### Part 3: Unified Base-8 Magnitude & Block Decomposition -/

/-- Unified nonnegative magnitude on `ℤ` pairing `0 ↔ -1`, `[1, 7] ↔ [-8, -2]`,
`[8^(i-1), 8^i - 1] ↔ [-8^i, -8^(i-1) - 1]`. -/
def magNat (x : ℤ) : ℕ :=
  if 0 ≤ x then x.toNat else (-1 - x).toNat

theorem magNat_eq_zero_iff (x : ℤ) : magNat x = 0 ↔ x = 0 ∨ x = -1 := by
  unfold magNat
  split_ifs <;> omega

/-- Key arithmetic identity: `magNat` commutes with Euclidean division by 8 for ALL `x : ℤ`. -/
theorem magNat_ediv_eight (x : ℤ) : magNat (x / 8) = magNat x / 8 := by
  unfold magNat
  split_ifs with h1 h2 h2
  · omega
  · omega
  · omega
  · omega

/-- Membership predicate for block `X_i` (`i ≥ 1`): `8^(i-1) ≤ magNat x < 8^i`. -/
def inBlock (i : ℕ) (x : ℤ) : Prop :=
  1 ≤ i ∧ 8 ^ (i - 1) ≤ magNat x ∧ magNat x < 8 ^ i

theorem inBlock_one_iff (x : ℤ) : inBlock 1 x ↔ inX1 x := by
  unfold inBlock inX1 magNat
  split_ifs <;> omega

theorem inBlock_bounds {i : ℕ} {x : ℤ} (hx : inBlock i x) :
    -((8 : ℤ) ^ i) ≤ x ∧ x ≤ (8 : ℤ) ^ i - 1 := by
  rcases hx with ⟨_, _, hlt⟩
  have hltZ : (magNat x : ℤ) < (8 : ℤ) ^ i := by exact_mod_cast hlt
  unfold magNat at hltZ
  split_ifs at hltZ <;> omega

theorem inBlock_succ_iff {i : ℕ} (hi : 1 ≤ i) (x : ℤ) :
    inBlock (i + 1) x ↔ inBlock i (x / 8) := by
  unfold inBlock
  simp only [Nat.add_sub_cancel]
  rw [magNat_ediv_eight]
  have h1 : 8 ^ i = 8 * 8 ^ (i - 1) := by
    conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  have h2 : 8 ^ (i + 1) = 8 * 8 ^ i := by rw [pow_succ']
  constructor
  · rintro ⟨_, hlo, hhi⟩
    refine ⟨hi, ?_, ?_⟩ <;> omega
  · rintro ⟨_, hlo, hhi⟩
    refine ⟨by omega, ?_, ?_⟩ <;> omega

/-- Every integer `x ∉ {0, -1}` belongs to a unique block `X_i` with `i = Nat.log 8 (magNat x) + 1`. -/
def blockIdx (x : ℤ) : ℕ :=
  Nat.log 8 (magNat x) + 1

theorem inBlock_blockIdx {x : ℤ} (hx0 : x ≠ 0) (hxm1 : x ≠ -1) :
    inBlock (blockIdx x) x := by
  have hne : magNat x ≠ 0 := by
    intro h
    rcases (magNat_eq_zero_iff x).mp h with rfl | rfl <;> contradiction
  refine ⟨by unfold blockIdx; omega, ?_, ?_⟩
  · simpa [blockIdx] using Nat.pow_log_le_self 8 hne
  · simpa [blockIdx] using Nat.lt_pow_succ_log_self (by omega : 1 < 8) (magNat x)

theorem inBlock_unique {i j : ℕ} {x : ℤ} (hi : inBlock i x) (hj : inBlock j x) : i = j := by
  rcases hi with ⟨hi1, hlo1, hhi1⟩
  rcases hj with ⟨hj1, hlo2, hhi2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 8 ^ i ≤ 8 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hpow : 8 ^ j ≤ 8 ^ (i - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-! ### Part 4: Within-Block Position and Global Rank Function -/

/-- Position of `x ∈ X_i` within block `X_i` (in `[0, 14 * 8^(i-1))`). -/
def posInBlock : ℕ → ℤ → ℕ
  | 0, _ => 0
  | 1, x => posX1 x
  | i + 2, x =>
    resRank (i + 2) ⟨(x % 8).toNat, by omega⟩ * (14 * 8 ^ i) + posInBlock (i + 1) (x / 8)

theorem posInBlock_lt (i : ℕ) (hi : 1 ≤ i) (x : ℤ) : posInBlock i x < 14 * 8 ^ (i - 1) := by
  induction i generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [posInBlock] using posX1_lt_14 x
    | succ m =>
      simp only [posInBlock, Nat.add_sub_cancel]
      have hr : resRank (m + 2) ⟨(x % 8).toNat, by omega⟩ ≤ 7 := by
        have := resRank_lt_eight (m + 2) ⟨(x % 8).toNat, by omega⟩
        omega
      have hrec : posInBlock (m + 1) (x / 8) < 14 * 8 ^ m := by
        simpa using ih (by omega) (x / 8)
      have hpow : 14 * 8 ^ (m + 1) = 8 * (14 * 8 ^ m) := by ring
      rw [hpow]
      nlinarith

/-- Within block `X_i`, `posInBlock i` is injective. -/
theorem posInBlock_injective (i : ℕ) (hi : 1 ≤ i) :
    ∀ {x y : ℤ}, inBlock i x → inBlock i y → posInBlock i x = posInBlock i y → x = y := by
  induction i with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro x y hx hy h
      exact posX1_injective_on_X1 ((inBlock_one_iff x).mp hx) ((inBlock_one_iff y).mp hy) h
    | succ m =>
      intro x y hx hy h
      simp only [posInBlock] at h
      have hrecx : posInBlock (m + 1) (x / 8) < 14 * 8 ^ m := by
        simpa using posInBlock_lt (m + 1) (by omega) (x / 8)
      have hrecy : posInBlock (m + 1) (y / 8) < 14 * 8 ^ m := by
        simpa using posInBlock_lt (m + 1) (by omega) (y / 8)
      have hB : 0 < 14 * 8 ^ m := by positivity
      have hres_eq : resRank (m + 2) ⟨(x % 8).toNat, by omega⟩ =
          resRank (m + 2) ⟨(y % 8).toNat, by omega⟩ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have hpos_eq : posInBlock (m + 1) (x / 8) = posInBlock (m + 1) (y / 8) := by
        nlinarith
      have hmod_fin : (⟨(x % 8).toNat, by omega⟩ : Fin 8) = ⟨(y % 8).toNat, by omega⟩ :=
        resRank_injective (m + 2) hres_eq
      have hmod : x % 8 = y % 8 := by
        have := congrArg Fin.val hmod_fin
        dsimp at this
        omega
      have hdiv : x / 8 = y / 8 :=
        ih (by omega) ((inBlock_succ_iff (by omega) x).mp hx)
          ((inBlock_succ_iff (by omega) y).mp hy) hpos_eq
      omega

/-- Within ANY block `X_i` (`i ≥ 1`), `posInBlock i x < posInBlock i y` implies
`resRank i (x % 8) ≤ resRank i (y % 8)`. -/
theorem posInBlock_lt_imp_resRank_le {i : ℕ} (hi : 1 ≤ i) {x y : ℤ}
    (hx : inBlock i x) (hy : inBlock i y) (hlt : posInBlock i x < posInBlock i y) :
    resRank i ⟨(x % 8).toNat, by omega⟩ ≤ resRank i ⟨(y % 8).toNat, by omega⟩ := by
  cases i with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      exact posX1_lt_imp_resRank_le ((inBlock_one_iff x).mp hx) ((inBlock_one_iff y).mp hy) hlt
    | succ m =>
      simp only [posInBlock] at hlt
      have hrecx : posInBlock (m + 1) (x / 8) < 14 * 8 ^ m := by
        simpa using posInBlock_lt (m + 1) (by omega) (x / 8)
      have hrecy : posInBlock (m + 1) (y / 8) < 14 * 8 ^ m := by
        simpa using posInBlock_lt (m + 1) (by omega) (y / 8)
      by_contra hgt
      push Not at hgt
      nlinarith

/-- When `x, y ∈ X_{i+1}` (`i ≥ 1`) have the same residue mod 8, their order in `X_{i+1}` is the
order of `x / 8, y / 8` in `X_i`. -/
theorem posInBlock_succ_lt_of_mod_eq {i : ℕ} (hi : 1 ≤ i) {x y : ℤ}
    (hmod : x % 8 = y % 8) (hlt : posInBlock (i + 1) x < posInBlock (i + 1) y) :
    posInBlock i (x / 8) < posInBlock i (y / 8) := by
  cases i with
  | zero => omega
  | succ m =>
    simp only [posInBlock] at hlt
    have hfin : (⟨(x % 8).toNat, by omega⟩ : Fin 8) = ⟨(y % 8).toNat, by omega⟩ := by
      ext
      simp [hmod]
    rw [hfin] at hlt
    exact Nat.lt_of_add_lt_add_left hlt

/-- Helper converting `(a + k * d) % 8` into `Fin 8` arithmetic. -/
private theorem mod8_add_fin (x y : ℤ) :
    (⟨((x + y) % 8).toNat, by omega⟩ : Fin 8) =
      ⟨(x % 8).toNat, by omega⟩ + ⟨(y % 8).toNat, by omega⟩ := by
  ext
  change ((x + y) % 8).toNat = ((x % 8).toNat + (y % 8).toNat) % 8
  omega

private theorem mod8_eq_of_eq {x y : ℤ} (h : x = y) :
    (⟨(x % 8).toNat, by omega⟩ : Fin 8) = ⟨(y % 8).toNat, by omega⟩ := by
  subst h
  rfl

/-- Every block `X_i` (`i ≥ 1`) avoids monotone 3-APs. -/
theorem block_no_3AP (i : ℕ) (hi : 1 ≤ i) :
    ∀ {a d : ℤ}, d ≠ 0 → inBlock i a → inBlock i (a + d) → inBlock i (a + 2 * d) →
      ¬ (posInBlock i a < posInBlock i (a + d) ∧
         posInBlock i (a + d) < posInBlock i (a + 2 * d)) := by
  induction i with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro a d hd h0 h1 h2
      exact X1_no_3AP hd ((inBlock_one_iff _).mp h0)
        ((inBlock_one_iff _).mp h1) ((inBlock_one_iff _).mp h2)
    | succ m =>
      intro a d hd h0 h1 h2 ⟨hlt1, hlt2⟩
      by_cases hd8 : d % 8 = 0
      · have hmod1 : a % 8 = (a + d) % 8 := by omega
        have hmod2 : (a + d) % 8 = (a + 2 * d) % 8 := by omega
        have hq1 : posInBlock (m + 1) (a / 8) < posInBlock (m + 1) ((a + d) / 8) :=
          posInBlock_succ_lt_of_mod_eq (by omega) hmod1 hlt1
        have hq2 : posInBlock (m + 1) ((a + d) / 8) < posInBlock (m + 1) ((a + 2 * d) / 8) :=
          posInBlock_succ_lt_of_mod_eq (by omega) hmod2 hlt2
        have hdiv1 : (a + d) / 8 = a / 8 + d / 8 := by omega
        have hdiv2 : (a + 2 * d) / 8 = a / 8 + 2 * (d / 8) := by omega
        have hqne : d / 8 ≠ 0 := by omega
        have hb0 := (inBlock_succ_iff (by omega) a).mp h0
        have hb1 := (inBlock_succ_iff (by omega) (a + d)).mp h1
        have hb2 := (inBlock_succ_iff (by omega) (a + 2 * d)).mp h2
        rw [hdiv1] at hq1 hq2 hb1
        rw [hdiv2] at hq2 hb2
        exact ih (by omega) hqne hb0 hb1 hb2 ⟨hq1, hq2⟩
      · have hr1 := posInBlock_lt_imp_resRank_le (by omega) h0 h1 hlt1
        have hr2 := posInBlock_lt_imp_resRank_le (by omega) h1 h2 hlt2
        have hne1 : resRank (m + 2) ⟨(a % 8).toNat, by omega⟩ ≠
            resRank (m + 2) ⟨((a + d) % 8).toNat, by omega⟩ := by
          intro h
          have := congrArg Fin.val (resRank_injective (m + 2) h)
          dsimp at this
          omega
        have hne2 : resRank (m + 2) ⟨((a + d) % 8).toNat, by omega⟩ ≠
            resRank (m + 2) ⟨((a + 2 * d) % 8).toNat, by omega⟩ := by
          intro h
          have := congrArg Fin.val (resRank_injective (m + 2) h)
          dsimp at this
          omega
        have hlt1' : resRank (m + 2) ⟨(a % 8).toNat, by omega⟩ <
            resRank (m + 2) ⟨((a + d) % 8).toNat, by omega⟩ := lt_of_le_of_ne hr1 hne1
        have hlt2' : resRank (m + 2) ⟨((a + d) % 8).toNat, by omega⟩ <
            resRank (m + 2) ⟨((a + 2 * d) % 8).toNat, by omega⟩ := lt_of_le_of_ne hr2 hne2
        let af : Fin 8 := ⟨(a % 8).toNat, by omega⟩
        let df : Fin 8 := ⟨(d % 8).toNat, by omega⟩
        have hdf : df ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          dsimp [df] at this
          omega
        have he1 : (⟨((a + d) % 8).toNat, by omega⟩ : Fin 8) = af + df := mod8_add_fin a d
        have he2 : (⟨((a + 2 * d) % 8).toNat, by omega⟩ : Fin 8) = af + df + df := by
          refine (mod8_eq_of_eq (by ring : a + 2 * d = (a + d) + d)).trans ?_
          rw [mod8_add_fin, he1]
        rw [he1] at hlt1' hlt2'
        rw [he2] at hlt2'
        exact resRank_no_3AP_mod8 (m + 2) af df hdf ⟨hlt1', hlt2'⟩

/-- **No 4-AP Across Consecutive Blocks** (Adenwalla Case 2): for every `i ≥ 1`, no 4-AP
`(b, b + d, b + 2d, b + 3d)` (`d ≠ 0`) can have `b, b + d ∈ X_i` and `b + 2d, b + 3d ∈ X_{i+1}`
in increasing order within each block. -/
theorem no_4AP_consecutive (i : ℕ) (hi : 1 ≤ i) :
    ∀ {b d : ℤ}, d ≠ 0 →
      inBlock i b → inBlock i (b + d) →
      inBlock (i + 1) (b + 2 * d) → inBlock (i + 1) (b + 3 * d) →
      ¬ (posInBlock i b < posInBlock i (b + d) ∧
         posInBlock (i + 1) (b + 2 * d) < posInBlock (i + 1) (b + 3 * d)) := by
  induction i with
  | zero => omega
  | succ k ih =>
    intro b d hd hb0 hb1 hb2 hb3 ⟨hlt1, hlt2⟩
    by_cases hd8 : d % 8 = 0
    · cases k with
      | zero =>
        -- Base case i = 1: b, b+d ∈ X_1 with 8 ∣ d forces d = 8, b+d ∈ [1, 6],
        -- so (b+2d)/8 = 1 and (b+3d)/8 = 2; yet posX1 2 = 4 < 8 = posX1 1!
        have hpair := X1_div8_pair ((inBlock_one_iff _).mp hb0) ((inBlock_one_iff _).mp hb1)
          (by omega) (Int.dvd_of_emod_eq_zero (by omega)) hlt1
        have hd_eq : d = 8 := by omega
        have hmod : (b + 2 * d) % 8 = (b + 3 * d) % 8 := by omega
        have hq := posInBlock_succ_lt_of_mod_eq (by omega) hmod hlt2
        have hq2 : (b + 2 * d) / 8 = 1 := by omega
        have hq3 : (b + 3 * d) / 8 = 2 := by omega
        rw [hq2, hq3] at hq
        simp [posInBlock, posX1] at hq
      | succ m =>
        -- Inductive step i = m + 2 ≥ 2: divide all 4 terms by 8 and apply IH to m + 1.
        have hmod1 : b % 8 = (b + d) % 8 := by omega
        have hmod2 : (b + 2 * d) % 8 = (b + 3 * d) % 8 := by omega
        have hq1 := posInBlock_succ_lt_of_mod_eq (by omega) hmod1 hlt1
        have hq2 := posInBlock_succ_lt_of_mod_eq (by omega) hmod2 hlt2
        have hdiv1 : (b + d) / 8 = b / 8 + d / 8 := by omega
        have hdiv2 : (b + 2 * d) / 8 = b / 8 + 2 * (d / 8) := by omega
        have hdiv3 : (b + 3 * d) / 8 = b / 8 + 3 * (d / 8) := by omega
        have hqne : d / 8 ≠ 0 := by omega
        have h0' := (inBlock_succ_iff (by omega) b).mp hb0
        have h1' := (inBlock_succ_iff (by omega) (b + d)).mp hb1
        have h2' := (inBlock_succ_iff (by omega) (b + 2 * d)).mp hb2
        have h3' := (inBlock_succ_iff (by omega) (b + 3 * d)).mp hb3
        rw [hdiv1] at hq1 h1'
        rw [hdiv2] at hq2 h2'
        rw [hdiv3] at hq2 h3'
        exact ih (by omega) hqne h0' h1' h2' h3' ⟨hq1, hq2⟩
    · -- Case 2a & 2b combined: d % 8 ≠ 0 contradicts resRank_cross_no_4AP_mod8.
      have hr1 := posInBlock_lt_imp_resRank_le (by omega) hb0 hb1 hlt1
      have hr2 := posInBlock_lt_imp_resRank_le (by omega) hb2 hb3 hlt2
      have hne1 : resRank (k + 1) ⟨(b % 8).toNat, by omega⟩ ≠
          resRank (k + 1) ⟨((b + d) % 8).toNat, by omega⟩ := by
        intro h
        have := congrArg Fin.val (resRank_injective (k + 1) h)
        dsimp at this
        omega
      have hne2 : resRank (k + 2) ⟨((b + 2 * d) % 8).toNat, by omega⟩ ≠
          resRank (k + 2) ⟨((b + 3 * d) % 8).toNat, by omega⟩ := by
        intro h
        have := congrArg Fin.val (resRank_injective (k + 2) h)
        dsimp at this
        omega
      have hlt1' := lt_of_le_of_ne hr1 hne1
      have hlt2' := lt_of_le_of_ne hr2 hne2
      let bf : Fin 8 := ⟨(b % 8).toNat, by omega⟩
      let df : Fin 8 := ⟨(d % 8).toNat, by omega⟩
      have hdf : df ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        dsimp [df] at this
        omega
      have he1 : (⟨((b + d) % 8).toNat, by omega⟩ : Fin 8) = bf + df := mod8_add_fin b d
      have he2 : (⟨((b + 2 * d) % 8).toNat, by omega⟩ : Fin 8) = bf + df + df := by
        refine (mod8_eq_of_eq (by ring : b + 2 * d = (b + d) + d)).trans ?_
        rw [mod8_add_fin, he1]
      have he3 : (⟨((b + 3 * d) % 8).toNat, by omega⟩ : Fin 8) = bf + df + df + df := by
        refine (mod8_eq_of_eq (by ring : b + 3 * d = (b + 2 * d) + d)).trans ?_
        rw [mod8_add_fin, he2]
      rw [he1] at hlt1'
      rw [he2, he3] at hlt2'
      exact resRank_cross_no_4AP_mod8 (k + 1) bf df hdf ⟨hlt1', hlt2'⟩

/-! ### Part 5: Global Rank Function `adenRank` and Proof of 5-AP Avoidance -/

/-- Starting index of block `X_i` (`i ≥ 1`) in Adenwalla's sequence `0, X_1, -1, X_2, X_3, ...`. -/
def blockOffset : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => 2 * 8 ^ (i + 1)

/-- Global rank `adenRank : ℤ → ℕ` of Adenwalla's permutation `0, X_1, -1, X_2, X_3, ...`. -/
def adenRank (x : ℤ) : ℕ :=
  if x = 0 then 0
  else if x = -1 then 15
  else blockOffset (blockIdx x) + posInBlock (blockIdx x) x

theorem adenRank_zero : adenRank 0 = 0 := rfl

theorem adenRank_neg_one : adenRank (-1) = 15 := rfl

theorem adenRank_of_inBlock {i : ℕ} {x : ℤ} (hx : inBlock i x) :
    adenRank x = blockOffset i + posInBlock i x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rcases hx with ⟨hi, hlo, _⟩
    have : 1 ≤ 8 ^ (i - 1) := Nat.one_le_pow _ _ (by omega)
    simp [magNat] at hlo
  have hxm1 : x ≠ -1 := by
    rintro rfl
    rcases hx with ⟨hi, hlo, _⟩
    have : 1 ≤ 8 ^ (i - 1) := Nat.one_le_pow _ _ (by omega)
    simp [magNat] at hlo
  have hidx : blockIdx x = i := inBlock_unique (inBlock_blockIdx hx0 hxm1) hx
  simp [adenRank, hx0, hxm1, hidx]

theorem adenRank_inBlock_bounds {i : ℕ} {x : ℤ} (hx : inBlock i x) :
    blockOffset i ≤ adenRank x ∧
      adenRank x < (if i = 1 then 15 else 2 * 8 ^ i) := by
  rw [adenRank_of_inBlock hx]
  have hpos := posInBlock_lt i hx.1 x
  cases i with
  | zero => exact absurd hx.1 (by omega)
  | succ k =>
    cases k with
    | zero =>
      simp only [blockOffset, ↓reduceIte]
      omega
    | succ m =>
      have hpos' : posInBlock (m + 1 + 1) x < 14 * 8 ^ (m + 1) := by
        simpa using hpos
      simp only [blockOffset, show m + 2 ≠ 1 by omega, ↓reduceIte]
      have hpow : 2 * 8 ^ (m + 2) = 2 * 8 ^ (m + 1) + 14 * 8 ^ (m + 1) := by ring
      omega

theorem blockOffset_lt_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    (if i = 1 then 15 else 2 * 8 ^ i) ≤ blockOffset j := by
  cases j with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ m =>
      simp only [blockOffset]
      by_cases hi1 : i = 1
      · subst hi1
        simp only [↓reduceIte]
        have : 8 ^ 1 ≤ 8 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · simp only [hi1, ↓reduceIte]
        have : 8 ^ i ≤ 8 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega

/-- `adenRank : ℤ → ℕ` is injective. -/
theorem adenRank_injective : Function.Injective adenRank := by
  intro x y hxy
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · exact hy0.symm
    · by_cases hym1 : y = -1
      · subst hym1; simp [adenRank] at hxy
      · have hyb := inBlock_blockIdx hy0 hym1
        have hbd := adenRank_inBlock_bounds hyb
        have hpos : 0 < blockOffset (blockIdx y) := by
          cases h : blockIdx y with
          | zero => exact absurd (h ▸ hyb.1) (by omega)
          | succ k =>
            cases k with
            | zero => simp [blockOffset]
            | succ m => simp [blockOffset]
        rw [adenRank_zero] at hxy
        omega
  · by_cases hy0 : y = 0
    · subst hy0
      by_cases hxm1 : x = -1
      · subst hxm1; simp [adenRank] at hxy
      · have hxb := inBlock_blockIdx hx0 hxm1
        have hbd := adenRank_inBlock_bounds hxb
        have hpos : 0 < blockOffset (blockIdx x) := by
          cases h : blockIdx x with
          | zero => exact absurd (h ▸ hxb.1) (by omega)
          | succ k =>
            cases k with
            | zero => simp [blockOffset]
            | succ m => simp [blockOffset]
        rw [adenRank_zero] at hxy
        omega
    · by_cases hxm1 : x = -1
      · subst hxm1
        by_cases hym1 : y = -1
        · exact hym1.symm
        · have hyb := inBlock_blockIdx hy0 hym1
          have hbd := adenRank_inBlock_bounds hyb
          rw [adenRank_neg_one] at hxy
          by_cases h1 : blockIdx y = 1
          · simp [h1] at hbd; omega
          · have hge : 16 ≤ blockOffset (blockIdx y) := by
              cases h : blockIdx y with
              | zero => exact absurd (h ▸ hyb.1) (by omega)
              | succ k =>
                cases k with
                | zero => exact absurd h h1
                | succ m =>
                  simp only [blockOffset]
                  have : 8 ^ 1 ≤ 8 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
            omega
      · by_cases hym1 : y = -1
        · subst hym1
          have hxb := inBlock_blockIdx hx0 hxm1
          have hbd := adenRank_inBlock_bounds hxb
          rw [adenRank_neg_one] at hxy
          by_cases h1 : blockIdx x = 1
          · simp [h1] at hbd; omega
          · have hge : 16 ≤ blockOffset (blockIdx x) := by
              cases h : blockIdx x with
              | zero => exact absurd (h ▸ hxb.1) (by omega)
              | succ k =>
                cases k with
                | zero => exact absurd h h1
                | succ m =>
                  simp only [blockOffset]
                  have : 8 ^ 1 ≤ 8 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
            omega
        · have hxb := inBlock_blockIdx hx0 hxm1
          have hyb := inBlock_blockIdx hy0 hym1
          have heq_idx : blockIdx x = blockIdx y := by
            by_contra hne
            have hbdx := adenRank_inBlock_bounds hxb
            have hbdy := adenRank_inBlock_bounds hyb
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := blockOffset_lt_of_lt hxb.1 hlt; omega
            · have := blockOffset_lt_of_lt hyb.1 hgt; omega
          rw [adenRank_of_inBlock hxb, adenRank_of_inBlock hyb, heq_idx] at hxy
          have hpos : posInBlock (blockIdx y) x = posInBlock (blockIdx y) y := by omega
          exact posInBlock_injective (blockIdx y) hyb.1 (heq_idx ▸ hxb) hyb hpos

/-- Elements appearing before or inside `X_i` (`adenRank x < blockOffset (i + 1)`) satisfy
`-8^i ≤ x ≤ 8^i - 1`. -/
theorem bounds_of_rank_lt_next {i : ℕ} (hi : 1 ≤ i) {x : ℤ}
    (hr : adenRank x < blockOffset (i + 1)) :
    -((8 : ℤ) ^ i) ≤ x ∧ x ≤ (8 : ℤ) ^ i - 1 := by
  have hpow : (8 : ℤ) ^ 1 ≤ (8 : ℤ) ^ i := pow_le_pow_right₀ (by omega) hi
  by_cases hx0 : x = 0
  · subst hx0; omega
  · by_cases hxm1 : x = -1
    · subst hxm1; omega
    · have hxb := inBlock_blockIdx hx0 hxm1
      have hle : blockIdx x ≤ i := by
        by_contra hgt
        push Not at hgt
        have hbd := adenRank_inBlock_bounds hxb
        have hoff : blockOffset (i + 1) ≤ blockOffset (blockIdx x) := by
          have : i + 1 ≤ blockIdx x := by omega
          cases hi' : i + 1 with
          | zero => omega
          | succ k =>
            cases k with
            | zero => omega
            | succ m =>
              cases hj' : blockIdx x with
              | zero => omega
              | succ k2 =>
                cases k2 with
                | zero => omega
                | succ m2 =>
                  simp only [blockOffset]
                  have : 8 ^ (m + 1) ≤ 8 ^ (m2 + 1) :=
                    Nat.pow_le_pow_right (by omega) (by omega)
                  omega
        omega
      have hbx := inBlock_bounds hxb
      have hpow2 : (8 : ℤ) ^ blockIdx x ≤ (8 : ℤ) ^ i := pow_le_pow_right₀ (by omega) hle
      omega

/-- Any element `x` with `adenRank x ≥ blockOffset (i + 1)` and `-8^(i+1) ≤ x ≤ 8^(i+1) - 1`
must belong to block `X_{i+1}`. -/
theorem inBlock_succ_of_rank_ge_and_bounds {i : ℕ} (hi : 1 ≤ i) {x : ℤ}
    (hr : blockOffset (i + 1) ≤ adenRank x)
    (hlo : -((8 : ℤ) ^ (i + 1)) ≤ x) (hhi : x ≤ (8 : ℤ) ^ (i + 1) - 1) :
    inBlock (i + 1) x := by
  have h16 : 16 ≤ blockOffset (i + 1) := by
    cases i with
    | zero => omega
    | succ m =>
      simp only [blockOffset]
      have : 8 ^ 1 ≤ 8 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hx0 : x ≠ 0 := by rintro rfl; simp [adenRank] at hr; omega
  have hxm1 : x ≠ -1 := by rintro rfl; simp [adenRank] at hr; omega
  have hxb := inBlock_blockIdx hx0 hxm1
  have hge : i + 1 ≤ blockIdx x := by
    by_contra hlt
    push Not at hlt
    have hbd := adenRank_inBlock_bounds hxb
    have hsep := blockOffset_lt_of_lt hxb.1 hlt
    omega
  have hle : blockIdx x ≤ i + 1 := by
    by_contra hgt
    push Not at hgt
    rcases hxb with ⟨_, hmlo, _⟩
    have hpow : 8 ^ (i + 1) ≤ 8 ^ (blockIdx x - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hmag_lt : magNat x < 8 ^ (i + 1) := by
      have hlo' : -((8 : ℤ) ^ (i + 1)) ≤ x := hlo
      have hhi' : x ≤ (8 : ℤ) ^ (i + 1) - 1 := hhi
      have hpowZ : ((8 ^ (i + 1) : ℕ) : ℤ) = (8 : ℤ) ^ (i + 1) := by push_cast; rfl
      unfold magNat
      split_ifs <;> omega
    omega
  have heq : blockIdx x = i + 1 := by omega
  exact heq ▸ hxb

/-- No integer `x` with `adenRank x < 15` can equal `-1`, and every such `x` is either `0` or
in `X_1`. -/
theorem zero_or_inX1_of_rank_lt_15 {x : ℤ} (hr : adenRank x < 15) :
    x = 0 ∨ inX1 x := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · right
    have hxm1 : x ≠ -1 := by rintro rfl; simp [adenRank] at hr
    have hxb := inBlock_blockIdx hx0 hxm1
    have h1 : blockIdx x = 1 := by
      by_contra hne
      have hge2 : 2 ≤ blockIdx x := by have := hxb.1; omega
      have hbd := adenRank_inBlock_bounds hxb
      have h16 : 16 ≤ blockOffset (blockIdx x) := by
        cases h : blockIdx x with
        | zero => omega
        | succ k =>
          cases k with
          | zero => omega
          | succ m =>
            simp only [blockOffset]
            have : 8 ^ 1 ≤ 8 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
      omega
    exact (inBlock_one_iff x).mp (h1 ▸ hxb)

/-- Helper: no 3-AP `(x, y, -1)` exists with `adenRank x < adenRank y < adenRank (-1)`. -/
theorem no_3AP_ending_neg_one {x y : ℤ}
    (h1 : adenRank x < adenRank y) (h2 : adenRank y < adenRank (-1))
    (hmid : x + (-1) = 2 * y) : False := by
  rw [adenRank_neg_one] at h2
  have hx : x = 0 ∨ inX1 x := zero_or_inX1_of_rank_lt_15 (by omega)
  have hy0 : y ≠ 0 := by rintro rfl; simp [adenRank] at h1
  have hy : inX1 y := (zero_or_inX1_of_rank_lt_15 h2).resolve_left hy0
  have hrx : adenRank x = if x = 0 then 0 else 1 + posX1 x := by
    rcases hx with rfl | hx1
    · rfl
    · have hne0 : x ≠ 0 := by rcases hx1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      simp only [hne0, ↓reduceIte]
      simpa [blockOffset, posInBlock] using adenRank_of_inBlock ((inBlock_one_iff x).mpr hx1)
  have hry : adenRank y = 1 + posX1 y := by
    simpa [blockOffset, posInBlock] using adenRank_of_inBlock ((inBlock_one_iff y).mpr hy)
  rw [hrx, hry] at h1
  exact prefix_no_3AP_ending_neg1 hx hy hmid h1

/-- **Adenwalla's Theorem 1 (Rank-Function Form)**: `adenRank` contains no strictly increasing
5-term arithmetic progression. -/
theorem adenRank_no_5AP :
    ∀ a d : ℤ, d ≠ 0 →
      ¬ (adenRank a < adenRank (a + d) ∧
         adenRank (a + d) < adenRank (a + 2 * d) ∧
         adenRank (a + 2 * d) < adenRank (a + 3 * d) ∧
         adenRank (a + 3 * d) < adenRank (a + 4 * d)) := by
  intro a d hd ⟨h01, h12, h23, h34⟩
  set a1 := a
  set a2 := a + d
  set a3 := a + 2 * d
  set a4 := a + 3 * d
  set a5 := a + 4 * d
  -- First eliminate all cases where any of a2, a3, a4, a5 is 0 or -1.
  have ha2_ne0 : a2 ≠ 0 := by rintro h; rw [h, adenRank_zero] at h01; omega
  have ha3_ne0 : a3 ≠ 0 := by rintro h; rw [h, adenRank_zero] at h12; omega
  have ha4_ne0 : a4 ≠ 0 := by rintro h; rw [h, adenRank_zero] at h23; omega
  have ha5_ne0 : a5 ≠ 0 := by rintro h; rw [h, adenRank_zero] at h34; omega
  have ha3_nem1 : a3 ≠ -1 := by
    intro h
    exact no_3AP_ending_neg_one h01 (h ▸ h12) (by omega)
  have ha4_nem1 : a4 ≠ -1 := by
    intro h
    exact no_3AP_ending_neg_one h12 (h ▸ h23) (by omega)
  have ha5_nem1 : a5 ≠ -1 := by
    intro h
    exact no_3AP_ending_neg_one h23 (h ▸ h34) (by omega)
  -- Case 3: a2 = -1
  by_cases ha2_m1 : a2 = -1
  · have hr1 : adenRank a1 < blockOffset 2 := by
      have : adenRank a2 = 15 := by rw [ha2_m1, adenRank_neg_one]
      simp only [blockOffset]
      omega
    have hbd1 := bounds_of_rank_lt_next (i := 1) (by omega) hr1
    have hr3 : blockOffset 2 ≤ adenRank a3 := by
      have : adenRank a2 = 15 := by rw [ha2_m1, adenRank_neg_one]
      simp only [blockOffset]
      omega
    have hr4 : blockOffset 2 ≤ adenRank a4 := by omega
    have hr5 : blockOffset 2 ≤ adenRank a5 := by omega
    have hb3 : inBlock 2 a3 :=
      inBlock_succ_of_rank_ge_and_bounds (i := 1) (by omega) hr3 (by omega) (by omega)
    have hb4 : inBlock 2 a4 :=
      inBlock_succ_of_rank_ge_and_bounds (i := 1) (by omega) hr4 (by omega) (by omega)
    have hb5 : inBlock 2 a5 :=
      inBlock_succ_of_rank_ge_and_bounds (i := 1) (by omega) hr5 (by omega) (by omega)
    have hp34 : posInBlock 2 a3 < posInBlock 2 (a3 + d) := by
      have he4 : a3 + d = a4 := by omega
      rw [he4]
      have r3 := adenRank_of_inBlock hb3
      have r4 := adenRank_of_inBlock hb4
      omega
    have hp45 : posInBlock 2 (a3 + d) < posInBlock 2 (a3 + 2 * d) := by
      have he4 : a3 + d = a4 := by omega
      have he5 : a3 + 2 * d = a5 := by omega
      rw [he4, he5]
      have r4 := adenRank_of_inBlock hb4
      have r5 := adenRank_of_inBlock hb5
      omega
    have hb4' : inBlock 2 (a3 + d) := by convert hb4 using 1; omega
    have hb5' : inBlock 2 (a3 + 2 * d) := by convert hb5 using 1; omega
    exact block_no_3AP 2 (by omega) hd hb3 hb4' hb5' ⟨hp34, hp45⟩
  · -- Now a2 ∈ X_i and a3 ∈ X_j for some i, j ≥ 1.
    have hb2 := inBlock_blockIdx ha2_ne0 ha2_m1
    have hb3 := inBlock_blockIdx ha3_ne0 ha3_nem1
    set i := blockIdx a2
    set j := blockIdx a3
    have hi : 1 ≤ i := hb2.1
    have hr2_lt : adenRank a2 < blockOffset (i + 1) := by
      have hbd := adenRank_inBlock_bounds hb2
      have hsep := blockOffset_lt_of_lt hi (by omega : i < i + 1)
      omega
    have hr1_lt : adenRank a1 < blockOffset (i + 1) := by omega
    have hbd1 := bounds_of_rank_lt_next hi hr1_lt
    have hbd2 := inBlock_bounds hb2
    -- Magnitude bounds: |d| ≤ 2 * 8^i - 1, so a3, a4, a5 ∈ [-8^(i+1), 8^(i+1) - 1].
    have hpow_step : (8 : ℤ) ^ (i + 1) = 8 * (8 : ℤ) ^ i := by ring
    have ha3_lo : -((8 : ℤ) ^ (i + 1)) ≤ a3 := by linarith
    have ha3_hi : a3 ≤ (8 : ℤ) ^ (i + 1) - 1 := by linarith
    have ha4_lo : -((8 : ℤ) ^ (i + 1)) ≤ a4 := by linarith
    have ha4_hi : a4 ≤ (8 : ℤ) ^ (i + 1) - 1 := by linarith
    have ha5_lo : -((8 : ℤ) ^ (i + 1)) ≤ a5 := by linarith
    have ha5_hi : a5 ≤ (8 : ℤ) ^ (i + 1) - 1 := by linarith
    by_cases hij : i = j
    · -- Case 2: a2 and a3 are in the same block X_i.
      have hb3i : inBlock i a3 := hij ▸ hb3
      have hr2 := adenRank_of_inBlock hb2
      have hr3 := adenRank_of_inBlock hb3i
      have hp23 : posInBlock i a2 < posInBlock i a3 := by omega
      -- a4 cannot be in X_i (else a2, a3, a4 is a 3-AP in X_i).
      have hr4_ge : blockOffset (i + 1) ≤ adenRank a4 := by
        by_contra hlt
        push Not at hlt
        have hb4 := inBlock_blockIdx ha4_ne0 ha4_nem1
        have hidx4 : blockIdx a4 = i := by
          have hle4 : blockIdx a4 ≤ i := by
            by_contra hgt
            push Not at hgt
            have hbd4 := adenRank_inBlock_bounds hb4
            have hsep : blockOffset (i + 1) ≤ blockOffset (blockIdx a4) := by
              cases h1' : i + 1 with
              | zero => omega
              | succ k1 =>
                cases k1 with
                | zero => omega
                | succ m1 =>
                  cases h2' : blockIdx a4 with
                  | zero => omega
                  | succ k2 =>
                    cases k2 with
                    | zero => omega
                    | succ m2 =>
                      simp only [blockOffset]
                      have : 8 ^ (m1 + 1) ≤ 8 ^ (m2 + 1) :=
                        Nat.pow_le_pow_right (by omega) (by omega)
                      omega
            omega
          have hge4 : i ≤ blockIdx a4 := by
            by_contra hlt4
            push Not at hlt4
            have hbd4 := adenRank_inBlock_bounds hb4
            have hsep := blockOffset_lt_of_lt hb4.1 hlt4
            have hbd3 := adenRank_inBlock_bounds hb3i
            omega
          omega
        have hb4i : inBlock i a4 := hidx4 ▸ hb4
        have hr4 := adenRank_of_inBlock hb4i
        have hp34 : posInBlock i a3 < posInBlock i a4 := by omega
        have he3 : a2 + d = a3 := by omega
        have he4 : a2 + 2 * d = a4 := by omega
        exact block_no_3AP i hi hd hb2 (he3.symm ▸ hb3i) (he4.symm ▸ hb4i)
          ⟨he3.symm ▸ hp23, by rw [he3, he4]; exact hp34⟩
      have hb4 : inBlock (i + 1) a4 :=
        inBlock_succ_of_rank_ge_and_bounds hi hr4_ge ha4_lo ha4_hi
      have hb5 : inBlock (i + 1) a5 :=
        inBlock_succ_of_rank_ge_and_bounds hi (by omega) ha5_lo ha5_hi
      have hr4 := adenRank_of_inBlock hb4
      have hr5 := adenRank_of_inBlock hb5
      have hp45 : posInBlock (i + 1) a4 < posInBlock (i + 1) a5 := by omega
      have he3 : a2 + d = a3 := by omega
      have he4 : a2 + 2 * d = a4 := by omega
      have he5 : a2 + 3 * d = a5 := by omega
      exact no_4AP_consecutive i hi hd hb2 (he3.symm ▸ hb3i) (he4.symm ▸ hb4) (he5.symm ▸ hb5)
        ⟨he3.symm ▸ hp23, by rw [he4, he5]; exact hp45⟩
    · -- Case 1: a2 and a3 are in different blocks, so j ≥ i + 1, hence a3, a4, a5 ∈ X_{i+1}.
      have hj_gt : i < j := by
        by_contra hle
        have hlt : j < i := by omega
        have hbd2 := adenRank_inBlock_bounds hb2
        have hbd3 := adenRank_inBlock_bounds hb3
        have hsep := blockOffset_lt_of_lt hb3.1 hlt
        omega
      have hr3_ge : blockOffset (i + 1) ≤ adenRank a3 := by
        have hbd3 := adenRank_inBlock_bounds hb3
        have hsep : blockOffset (i + 1) ≤ blockOffset j := by
          cases h1' : i + 1 with
          | zero => omega
          | succ k1 =>
            cases k1 with
            | zero => omega
            | succ m1 =>
              cases h2' : j with
              | zero => omega
              | succ k2 =>
                cases k2 with
                | zero => omega
                | succ m2 =>
                  simp only [blockOffset]
                  have : 8 ^ (m1 + 1) ≤ 8 ^ (m2 + 1) :=
                    Nat.pow_le_pow_right (by omega) (by omega)
                  omega
        omega
      have hb3' : inBlock (i + 1) a3 :=
        inBlock_succ_of_rank_ge_and_bounds hi hr3_ge ha3_lo ha3_hi
      have hb4' : inBlock (i + 1) a4 :=
        inBlock_succ_of_rank_ge_and_bounds hi (by omega) ha4_lo ha4_hi
      have hb5' : inBlock (i + 1) a5 :=
        inBlock_succ_of_rank_ge_and_bounds hi (by omega) ha5_lo ha5_hi
      have hr3 := adenRank_of_inBlock hb3'
      have hr4 := adenRank_of_inBlock hb4'
      have hr5 := adenRank_of_inBlock hb5'
      have hp34 : posInBlock (i + 1) a3 < posInBlock (i + 1) a4 := by omega
      have hp45 : posInBlock (i + 1) a4 < posInBlock (i + 1) a5 := by omega
      have he4 : a3 + d = a4 := by omega
      have he5 : a3 + 2 * d = a5 := by omega
      exact block_no_3AP (i + 1) (by omega) hd hb3' (he4.symm ▸ hb4') (he5.symm ▸ hb5')
        ⟨he4.symm ▸ hp34, by rw [he4, he5]; exact hp45⟩

end Adenwalla

/-! ## Headline Upper Bound & `{3, 4}` Bracket Theorems -/

/-- **Adenwalla (2022), Theorem 1**: There exists a bijection `f : ℕ ≃ ℤ` containing no monotone
5-term arithmetic progression. -/
theorem exists_equiv_avoiding_five : ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 5 := by
  rw [exists_equiv_avoiding_iff_exists_injective_rank (by omega)]
  refine ⟨Adenwalla.adenRank, Adenwalla.adenRank_injective, ?_⟩
  rintro ⟨a, d, hd, h⟩
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
    show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num,
    show ((2 + 1 : ℕ) : ℤ) = 3 by norm_num,
    show ((3 + 1 : ℕ) : ℤ) = 4 by norm_num] at h0 h1 h2 h3
  exact Adenwalla.adenRank_no_5AP a d hd ⟨h0, h1, h2, h3⟩

/-- `5` does not belong to `Erdos195Set`. -/
theorem five_notMem_erdos195Set : 5 ∉ Erdos195Set := by
  intro h5
  obtain ⟨f, hno⟩ := exists_equiv_avoiding_five
  exact hno (h5 f)

/-- Every element of `Erdos195Set` is at most `4`. -/
theorem le_four_of_mem_erdos195Set {k : ℕ} (hk : k ∈ Erdos195Set) : k ≤ 4 := by
  by_contra hgt
  have h5le : 5 ≤ k := by omega
  exact five_notMem_erdos195Set (erdos195Set_downward_closed h5le hk)

/-- `Erdos195Set` is bounded above by `4`. -/
theorem erdos195Set_bddAbove : BddAbove Erdos195Set :=
  ⟨4, fun _ hk => le_four_of_mem_erdos195Set hk⟩

/-- **DeepMind `erdos_195.variants.leq_4_bound` (Adenwalla 2022)**:
`4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`. -/
theorem erdos_195_leq_4_bound :
    4 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  exact csSup_le ⟨3, three_mem_erdos195Set⟩ (fun _ hk => le_four_of_mem_erdos195Set hk)

/-- **DeepMind `erdos_195.variants.leq_5_bound` (Geneson 2019)**:
`5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`. -/
theorem erdos_195_leq_5_bound :
    5 ≥ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} :=
  le_trans erdos_195_leq_4_bound (by omega)

/-- **Unconditional Lower Bound**: `3 ≤ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}`. -/
theorem erdos_195_geq_3_bound :
    3 ≤ sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} :=
  le_csSup erdos195Set_bddAbove three_mem_erdos195Set

/-- **Exact Open-Problem Bracket**: the answer to Erdős Problem #195 is either `3` or `4`. -/
theorem erdos_195_three_or_four :
    Erdos195Answer 3 ∨ Erdos195Answer 4 := by
  have hlo := erdos_195_geq_3_bound
  have hhi := erdos_195_leq_4_bound
  unfold Erdos195Answer
  omega

/-- Exact dichotomy for `k = 4`: `Erdos195Answer 4` iff every bijection `ℕ ≃ ℤ` contains a
monotone 4-term AP. -/
theorem erdos195Answer_four_iff :
    Erdos195Answer 4 ↔ ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4 := by
  constructor
  · intro h4
    by_contra hno
    have h4not : 4 ∉ Erdos195Set := hno
    have hle3 : sSup Erdos195Set ≤ 3 := by
      refine csSup_le ⟨3, three_mem_erdos195Set⟩ fun k hk => ?_
      have hle4 := le_four_of_mem_erdos195Set hk
      by_cases hk4 : k = 4
      · exact absurd (hk4 ▸ hk) h4not
      · omega
    unfold Erdos195Answer at h4
    change 4 = sSup Erdos195Set at h4
    omega
  · intro h4
    apply erdos195Answer_of_isGreatest
    exact ⟨h4, fun _ hk => le_four_of_mem_erdos195Set hk⟩

/-- Exact dichotomy for `k = 3`: `Erdos195Answer 3` iff there exists a bijection `ℕ ≃ ℤ` avoiding
monotone 4-term APs. -/
theorem erdos195Answer_three_iff :
    Erdos195Answer 3 ↔ ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 := by
  constructor
  · intro h3
    by_contra hno
    push Not at hno
    have h4 : Erdos195Answer 4 := erdos195Answer_four_iff.mpr hno
    unfold Erdos195Answer at h3 h4
    omega
  · rintro ⟨f, hno⟩
    rcases erdos_195_three_or_four with h3 | h4
    · exact h3
    · exact absurd (erdos195Answer_four_iff.mp h4 f) hno

/-- Márquez's `three_iff` ranking characterization: `Erdos195Answer 3` iff there exists an
injective ranking `p : ℤ → ℕ` satisfying `FourFree p`. -/
theorem erdos195Answer_three_iff_fourFree :
    Erdos195Answer 3 ↔ ∃ p : ℤ → ℕ, Function.Injective p ∧ FourFree p :=
  erdos195Answer_three_iff.trans exists_equiv_avoiding_four_iff

end Erdos195
