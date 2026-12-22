module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous Erdős Problem #195 — Alternating-Bit-Flip Involution & Polarity-Matched Shells

This module formally refutes the Continuous Divisibility Collapse Hypothesis (`k_cont = ∞`)
for Lebesgue-measure-preserving bijections `[0, ∞) → ℝ` (equivalently `ℝ → [0, ∞)`), and
establishes BOTH the Wave 2 sharp bound `k_cont^{a.e.} ≤ 5` AND the Wave 3 exact continuous
counterpart of Adenwalla's (2022) upper bound `k_cont^{a.e.} ≤ 4`:

1. **Alternating-Bit-Flip Involution `bitFlip` (`h(x) = x ⊕ 1/3`)** on `[0, 1) \ ⅓ℤ[1/2]`:
   - Exact functional equations:
     * `bitFlip_func_eq_left`: `h(x) = (1 - h(2x)) / 2` on `[0, 1/2)`.
     * `bitFlip_func_eq_right`: `h(x) = 1 - h(2x - 1) / 2` on `[1/2, 1)`.
   - Exact symmetries, bijection & Lebesgue measure preservation:
     * `bitFlip_involutive`: `h(h(x)) = x` on `unitDom = [0, 1) \ triadicDyadics`.
     * `bitFlip_one_sub`: `h(1 - x) = 1 - h(x)` on `unitDom`.
     * `bitFlip_bijOn_unitDom`: `Set.BijOn bitFlip unitDom unitDom`.
     * `bitFlip_measurePreserving`:
       `MeasurePreserving bitFlip (volume.restrict [0, 1)) (volume.restrict [0, 1))`.
2. **Core Avoidance & Wall Lemmas**:
   - `continuous_bitflip_boundary_3ap_free`: NO monotone 3-AP (increasing or decreasing) in
     `unitDom` starts within one step of `0` (`u₀ ≤ d`) or ends within one step of `1`
     (`1 - (u₀ + 2d) ≤ d`).
   - `continuous_bitflip_five_ap_free`: `bitFlip` has ZERO monotone 5-APs on `unitDom`.
   - `midpoint_crossing_wall` & `sharp_half_length_wall`: On any affine-scaled shell `[a, b)`
     with map `1 - h` (resp. `h`), no increasing (resp. decreasing) pair crosses the midpoint
     `(a + b) / 2`, so any increasing (resp. decreasing) AP with `d ≥ (b - a) / 2` (or both
     entering from below and exiting above) places at most ONE term in `[a, b)`.
3. **Symmetric `R = 4` Polarity-Matched Shells `polarityShellMap` (`k_cont^{a.e.} ≤ 5`)**:
   - `polarityShellMap_bijOn`, `polarityShellMap_measurePreserving`, and
     `continuous_polarity_shells_six_ap_free`: explicit measure-preserving bijection
     `ℝ \ polarityShellExc ≃ [0, ∞) \ polarityShellImgExc` with ZERO monotone 6-APs.
4. **Staggered `(R = 4, s = 2)` Polarity-Matched Shells `staggeredShellMap` (`k_cont^{a.e.} ≤ 4`)**:
   - `staggeredShellMap_bijOn`, `staggeredShellMap_measurePreserving`, and
     `continuous_staggered_shells_five_ap_free`: explicit measure-preserving bijection
     `ℝ \ dyadicRationals ≃ [0, ∞) \ dyadicRationals` with ZERO monotone 5-APs!
5. The companion module `Erdos195.MixedRadix` proves the **Universal Mixed-Radix Digit-Permutation
   4-AP Theorem** (`#231`), which together with `continuous_bitflip_five_ap_free` pins down
   `k_cont^{mixed-radix}([0, 1)) = 4` exactly.
-/

@[expose] public section

namespace Erdos195

open MeasureTheory Set Filter
open scoped Topology BigOperators

/-! ## Section 1: Monotone Continuous AP Predicate and Exception Sets -/

/-- A function `g : ℝ → ℝ` contains a monotone `k`-term arithmetic progression inside `D ⊆ ℝ`
if there exist `x₀ ∈ ℝ` and real step `d > 0` such that all `k` terms `x₀ + i * d` lie in `D`
and `g` is either strictly increasing or strictly decreasing along the progression. -/
def MonotoneContAP (g : ℝ → ℝ) (D : Set ℝ) (k : ℕ) : Prop :=
  ∃ x₀ d : ℝ, 0 < d ∧
    (∀ i : Fin k, x₀ + (i.1 : ℝ) * d ∈ D) ∧
    ((∀ i j : Fin k, i < j → g (x₀ + (i.1 : ℝ) * d) < g (x₀ + (j.1 : ℝ) * d)) ∨
     (∀ i j : Fin k, i < j → g (x₀ + (j.1 : ℝ) * d) < g (x₀ + (i.1 : ℝ) * d)))

/-- The countable set of dyadic rationals `ℤ[1/2] ⊂ ℝ`. -/
def dyadicRationals : Set ℝ :=
  {x : ℝ | ∃ (M : ℕ) (k : ℤ), (2 : ℝ) ^ M * x = (k : ℝ)}

/-- The countable set `⅓ ℤ[1/2] = ⅓ ℤ[1/4] ⊂ ℝ`. -/
def triadicDyadics : Set ℝ :=
  {x : ℝ | ∃ (M : ℕ) (k : ℤ), 3 * (2 : ℝ) ^ M * x = (k : ℝ)}

/-- The full-measure domain `[0, 1) \ ⅓ℤ[1/2]` on which `bitFlip` is an involution. -/
def unitDom : Set ℝ :=
  Set.Ico (0 : ℝ) 1 \ triadicDyadics

theorem dyadicRationals_subset_triadicDyadics : dyadicRationals ⊆ triadicDyadics := by
  rintro x ⟨M, k, hk⟩
  refine ⟨M, 3 * k, ?_⟩
  push_cast
  linarith

theorem dyadicRationals_countable : dyadicRationals.Countable := by
  have h : dyadicRationals = ⋃ M : ℕ, ⋃ k : ℤ, {(k : ℝ) / (2 : ℝ) ^ M} := by
    ext x
    simp only [dyadicRationals, mem_iUnion, mem_singleton_iff]
    change (∃ (M : ℕ) (k : ℤ), (2 : ℝ) ^ M * x = (k : ℝ)) ↔ _
    constructor
    · rintro ⟨M, k, hk⟩
      refine ⟨M, k, ?_⟩
      have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
      exact (eq_div_iff hpos).mpr (by linarith)
    · rintro ⟨M, k, rfl⟩
      refine ⟨M, k, ?_⟩
      have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [hpos]
  rw [h]
  exact countable_iUnion fun _ => countable_iUnion fun _ => countable_singleton _

theorem triadicDyadics_countable : triadicDyadics.Countable := by
  have h : triadicDyadics = ⋃ M : ℕ, ⋃ k : ℤ, {(k : ℝ) / (3 * (2 : ℝ) ^ M)} := by
    ext x
    simp only [triadicDyadics, mem_iUnion, mem_singleton_iff]
    change (∃ (M : ℕ) (k : ℤ), 3 * (2 : ℝ) ^ M * x = (k : ℝ)) ↔ _
    constructor
    · rintro ⟨M, k, hk⟩
      refine ⟨M, k, ?_⟩
      have hpos : 3 * (2 : ℝ) ^ M ≠ 0 := by positivity
      exact (eq_div_iff hpos).mpr (by linarith)
    · rintro ⟨M, k, rfl⟩
      refine ⟨M, k, ?_⟩
      have hpos : 3 * (2 : ℝ) ^ M ≠ 0 := by positivity
      field_simp [hpos]
  rw [h]
  exact countable_iUnion fun _ => countable_iUnion fun _ => countable_singleton _

theorem dyadicRationals_volume_zero : volume dyadicRationals = 0 :=
  dyadicRationals_countable.measure_zero volume

theorem triadicDyadics_volume_zero : volume triadicDyadics = 0 :=
  triadicDyadics_countable.measure_zero volume

theorem zero_mem_triadicDyadics : (0 : ℝ) ∈ triadicDyadics :=
  ⟨0, 0, by norm_num⟩

theorem half_mem_triadicDyadics : (1 / 2 : ℝ) ∈ triadicDyadics :=
  ⟨1, 3, by norm_num⟩

theorem mul_two_mem_triadicDyadics_iff (x : ℝ) :
    2 * x ∈ triadicDyadics ↔ x ∈ triadicDyadics := by
  constructor
  · rintro ⟨M, k, hk⟩
    refine ⟨M + 1, k, ?_⟩
    rw [pow_succ]
    linarith
  · rintro ⟨M, k, hk⟩
    refine ⟨M, 2 * k, ?_⟩
    push_cast
    linarith

theorem sub_one_mem_triadicDyadics_iff (x : ℝ) :
    x - 1 ∈ triadicDyadics ↔ x ∈ triadicDyadics := by
  constructor
  · rintro ⟨M, k, hk⟩
    refine ⟨M, k + 3 * (2 : ℤ) ^ M, ?_⟩
    push_cast
    linarith
  · rintro ⟨M, k, hk⟩
    refine ⟨M, k - 3 * (2 : ℤ) ^ M, ?_⟩
    push_cast
    linarith

theorem one_sub_mem_triadicDyadics_iff (x : ℝ) :
    1 - x ∈ triadicDyadics ↔ x ∈ triadicDyadics := by
  constructor
  · rintro ⟨M, k, hk⟩
    refine ⟨M, 3 * (2 : ℤ) ^ M - k, ?_⟩
    push_cast
    linarith
  · rintro ⟨M, k, hk⟩
    refine ⟨M, 3 * (2 : ℤ) ^ M - k, ?_⟩
    push_cast
    linarith

theorem unitDom_pos {x : ℝ} (hx : x ∈ unitDom) : 0 < x := by
  rcases lt_or_eq_of_le hx.1.1 with h | h
  · exact h
  · exfalso
    exact hx.2 (h ▸ zero_mem_triadicDyadics)

theorem unitDom_ne_half {x : ℝ} (hx : x ∈ unitDom) : x ≠ 1 / 2 := by
  intro h
  exact hx.2 (h ▸ half_mem_triadicDyadics)

theorem unitDom_one_sub {x : ℝ} (hx : x ∈ unitDom) : 1 - x ∈ unitDom := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [hx.1.2]
  · linarith [unitDom_pos hx]
  · exact (one_sub_mem_triadicDyadics_iff x).not.mpr hx.2

theorem unitDom_two_mul {x : ℝ} (hx : x ∈ unitDom) (hxh : x < 1 / 2) : 2 * x ∈ unitDom := by
  refine ⟨⟨by linarith [hx.1.1], by linarith⟩, ?_⟩
  exact (mul_two_mem_triadicDyadics_iff x).not.mpr hx.2

theorem unitDom_two_mul_sub_one {x : ℝ} (hx : x ∈ unitDom) (hxh : 1 / 2 ≤ x) :
    2 * x - 1 ∈ unitDom := by
  refine ⟨⟨by linarith, by linarith [hx.1.2]⟩, ?_⟩
  rw [sub_one_mem_triadicDyadics_iff, mul_two_mem_triadicDyadics_iff]
  exact hx.2

/-! ## Section 2: Binary Digits and the Alternating-Bit-Flip Involution `bitFlip` -/

/-- The `n`-th binary digit (`n = 0` is the `2⁻¹` place) of `x ∈ [0, 1)`. -/
noncomputable def binDigit (n : ℕ) (x : ℝ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ (n + 1) * x) % 2

/-- The flipped binary digit: flip every odd-indexed bit (`2⁻², 2⁻⁴, ...`), corresponding to
XOR with `1/3 = ∑ 2^{-(2k+2)}` and base-4 permutation `(1, 0, 3, 2)`. -/
noncomputable def bitFlipDigit (n : ℕ) (x : ℝ) : ℕ :=
  if n % 2 = 0 then binDigit n x else 1 - binDigit n x

/-- The alternating-bit-flip involution `h(x) = x ⊕ 1/3` defined via its convergent dyadic
series. -/
noncomputable def bitFlip (x : ℝ) : ℝ :=
  ∑' n : ℕ, (bitFlipDigit n x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)

theorem binDigit_lt_two (n : ℕ) (x : ℝ) : binDigit n x < 2 :=
  Nat.mod_lt _ (by omega)

theorem binDigit_le_one (n : ℕ) (x : ℝ) : binDigit n x ≤ 1 := by
  have := binDigit_lt_two n x
  omega

theorem bitFlipDigit_le_one (n : ℕ) (x : ℝ) : bitFlipDigit n x ≤ 1 := by
  unfold bitFlipDigit
  split_ifs <;> have := binDigit_le_one n x <;> omega

theorem summable_inv_two_pow_succ : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1)) := by
  have h : Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact h.comp_injective Nat.succ_injective

theorem tsum_inv_two_pow_succ : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
  have h : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = (2 : ℝ)⁻¹ * ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    rw [pow_succ']
  rw [h, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem summable_digit_series (d : ℕ → ℕ) (hd : ∀ n, d n ≤ 1) :
    Summable (fun n : ℕ => (d n : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    summable_inv_two_pow_succ
  have hle : (d n : ℝ) ≤ 1 := by exact_mod_cast hd n
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) (n + 1)]

theorem summable_bitFlip_term (x : ℝ) :
    Summable (fun n : ℕ => (bitFlipDigit n x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) :=
  summable_digit_series _ (fun n => bitFlipDigit_le_one n x)

private theorem exists_four_pow_gt (r : ℝ) : ∃ n : ℕ, r < (4 : ℝ) ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine ⟨N, lt_trans hN ?_⟩
  have h1 : N < 2 ^ N := Nat.lt_two_pow_self
  have h2 : 2 ^ N ≤ 4 ^ N := Nat.pow_le_pow_left (by omega) N
  exact_mod_cast lt_of_lt_of_le h1 h2

/-- Self-contained even-plus-odd split for summable real series over `ℕ`. -/
private theorem tsum_even_add_odd_real {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, f n) = (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) := by
  have hE : Summable (fun k : ℕ => f (2 * k)) := hf.comp_injective (fun _ _ h => by omega)
  have hO : Summable (fun k : ℕ => f (2 * k + 1)) := hf.comp_injective (fun _ _ h => by omega)
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range (2 * N), f n) =
        (∑ k ∈ Finset.range N, f (2 * k)) + ∑ k ∈ Finset.range N, f (2 * k + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hlim1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), f n) atTop (𝓝 (∑' n, f n)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N by omega) tendsto_id)
  have hlim2 : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range N, f (2 * k)) + ∑ k ∈ Finset.range N, f (2 * k + 1))
      atTop (𝓝 ((∑' k, f (2 * k)) + (∑' k, f (2 * k + 1)))) :=
    hE.hasSum.tendsto_sum_nat.add hO.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim1 (by simpa only [← hpart] using hlim2)

theorem floor_two_mul_eq (y : ℝ) (hy : 0 ≤ y) :
    Nat.floor (2 * y) = 2 * Nat.floor y + Nat.floor (2 * y) % 2 := by
  have h1 : (Nat.floor y : ℝ) ≤ y := Nat.floor_le hy
  have h2 : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
  have hlo : 2 * Nat.floor y ≤ Nat.floor (2 * y) := by
    rw [Nat.le_floor_iff (by positivity)]
    push_cast
    linarith
  have hhi : Nat.floor (2 * y) < 2 * Nat.floor y + 2 := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith
  omega

theorem sum_binDigit_eq_floor (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, (binDigit n x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) =
      (Nat.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, div_one]
    have hfl : Nat.floor x = 0 := Nat.floor_eq_zero.mpr hx1
    simp [hfl]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hfl := floor_two_mul_eq ((2 : ℝ) ^ N * x) (by positivity)
    have hmul : 2 * ((2 : ℝ) ^ N * x) = (2 : ℝ) ^ (N + 1) * x := by rw [pow_succ']; ring
    rw [hmul] at hfl
    have hbd : binDigit N x = Nat.floor ((2 : ℝ) ^ (N + 1) * x) % 2 := rfl
    have hcast : (Nat.floor ((2 : ℝ) ^ (N + 1) * x) : ℝ) =
        2 * (Nat.floor ((2 : ℝ) ^ N * x) : ℝ) + (binDigit N x : ℝ) := by
      rw [← hbd] at hfl
      exact_mod_cast hfl
    rw [hcast, inv_pow, pow_succ']
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp [h2N]

theorem hasSum_binDigit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => (binDigit n x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) x := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have hEq : (fun N => ∑ n ∈ Finset.range N, (binDigit n x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) =
      fun N => (Nat.floor ((2 : ℝ) ^ N * x) : ℝ) / (2 : ℝ) ^ N := by
    ext N
    exact sum_binDigit_eq_floor x hx0 hx1 N
  rw [hEq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun N : ℕ => x - (2 : ℝ)⁻¹ ^ N) (h := fun _ : ℕ => x) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub h0
  · intro N
    dsimp only
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hlt : (2 : ℝ) ^ N * x < (Nat.floor ((2 : ℝ) ^ N * x) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [inv_pow, le_div_iff₀ hpos]
    have : (x - ((2 : ℝ) ^ N)⁻¹) * (2 : ℝ) ^ N = (2 : ℝ) ^ N * x - 1 := by
      field_simp [hpos.ne']
    linarith
  · intro N
    dsimp only
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [div_le_iff₀ hpos]
    have := Nat.floor_le (show (0 : ℝ) ≤ (2 : ℝ) ^ N * x by positivity)
    linarith

theorem binDigit_zero_of_lt_half {x : ℝ} (_hx0 : 0 ≤ x) (hxh : x < 1 / 2) :
    binDigit 0 x = 0 := by
  unfold binDigit
  have hfl : Nat.floor ((2 : ℝ) ^ (0 + 1) * x) = 0 :=
    Nat.floor_eq_zero.mpr (by rw [pow_one]; linarith)
  rw [hfl]

theorem binDigit_zero_of_half_le {x : ℝ} (hxh : 1 / 2 ≤ x) (hx1 : x < 1) :
    binDigit 0 x = 1 := by
  unfold binDigit
  have h1 : 1 ≤ Nat.floor ((2 : ℝ) ^ (0 + 1) * x) :=
    Nat.le_floor (by norm_num; linarith)
  have h2 : Nat.floor ((2 : ℝ) ^ (0 + 1) * x) < 2 :=
    Nat.floor_lt (by positivity) |>.mpr (by norm_num; linarith)
  omega

theorem binDigit_succ_of_lt_half (n : ℕ) (x : ℝ) :
    binDigit (n + 1) x = binDigit n (2 * x) := by
  unfold binDigit
  congr 2
  rw [pow_succ]
  ring

theorem binDigit_succ_of_half_le (n : ℕ) {x : ℝ} (hxh : 1 / 2 ≤ x) :
    binDigit (n + 1) x = binDigit n (2 * x - 1) := by
  unfold binDigit
  have heq : (2 : ℝ) ^ (n + 1 + 1) * x = (2 : ℝ) ^ (n + 1) * (2 * x - 1) + ((2 ^ (n + 1) : ℕ) : ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  rw [heq, Nat.floor_add_natCast (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (n + 1)])]
  have heven : 2 ∣ 2 ^ (n + 1) := ⟨2 ^ n, by ring⟩
  obtain ⟨m, hm⟩ := heven
  rw [hm]
  omega

theorem bitFlipDigit_succ_eq_one_sub_left (n : ℕ) (x : ℝ) :
    bitFlipDigit (n + 1) x = 1 - bitFlipDigit n (2 * x) := by
  unfold bitFlipDigit
  rw [binDigit_succ_of_lt_half]
  have hb := binDigit_le_one n (2 * x)
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]
    omega

theorem bitFlipDigit_succ_eq_one_sub_right (n : ℕ) {x : ℝ} (hxh : 1 / 2 ≤ x) :
    bitFlipDigit (n + 1) x = 1 - bitFlipDigit n (2 * x - 1) := by
  unfold bitFlipDigit
  rw [binDigit_succ_of_half_le n hxh]
  have hb := binDigit_le_one n (2 * x - 1)
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]
    omega

/-- **Exact Functional Equation (Left Half)**: for all `x ∈ [0, 1/2)`,
`bitFlip x = (1 - bitFlip (2 * x)) / 2`. -/
theorem bitFlip_func_eq_left {x : ℝ} (hx0 : 0 ≤ x) (hxh : x < 1 / 2) :
    bitFlip x = (1 - bitFlip (2 * x)) / 2 := by
  unfold bitFlip
  rw [(summable_bitFlip_term x).tsum_eq_zero_add]
  have hc0 : bitFlipDigit 0 x = 0 := by
    simp [bitFlipDigit, binDigit_zero_of_lt_half hx0 hxh]
  simp only [hc0, Nat.cast_zero, zero_mul, zero_add]
  have hshift :
      (∑' n : ℕ, (bitFlipDigit (n + 1) x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1 + 1)) =
      (2 : ℝ)⁻¹ * ∑' n : ℕ, ((1 : ℝ) - (bitFlipDigit n (2 * x) : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    rw [bitFlipDigit_succ_eq_one_sub_left]
    have hle : bitFlipDigit n (2 * x) ≤ 1 := bitFlipDigit_le_one n (2 * x)
    rw [Nat.cast_sub hle, Nat.cast_one, pow_succ']
    ring
  rw [hshift]
  have hsub :
      (∑' n : ℕ, ((1 : ℝ) - (bitFlipDigit n (2 * x) : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 1)) =
      (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) -
        ∑' n : ℕ, (bitFlipDigit n (2 * x) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    have hfn : (fun n : ℕ => ((1 : ℝ) - (bitFlipDigit n (2 * x) : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 1)) =
        fun n => (2 : ℝ)⁻¹ ^ (n + 1) - (bitFlipDigit n (2 * x) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
      ext n; ring
    rw [hfn, summable_inv_two_pow_succ.tsum_sub (summable_bitFlip_term (2 * x))]
  rw [hsub, tsum_inv_two_pow_succ]
  ring

/-- **Exact Functional Equation (Right Half)**: for all `x ∈ [1/2, 1)`,
`bitFlip x = 1 - bitFlip (2 * x - 1) / 2`. -/
theorem bitFlip_func_eq_right {x : ℝ} (hxh : 1 / 2 ≤ x) (hx1 : x < 1) :
    bitFlip x = 1 - bitFlip (2 * x - 1) / 2 := by
  unfold bitFlip
  rw [(summable_bitFlip_term x).tsum_eq_zero_add]
  have hc0 : bitFlipDigit 0 x = 1 := by
    simp [bitFlipDigit, binDigit_zero_of_half_le hxh hx1]
  simp only [hc0, Nat.cast_one, one_mul, zero_add, pow_one]
  have hshift :
      (∑' n : ℕ, (bitFlipDigit (n + 1) x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1 + 1)) =
      (2 : ℝ)⁻¹ * ∑' n : ℕ, ((1 : ℝ) - (bitFlipDigit n (2 * x - 1) : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [← tsum_mul_left]
    congr 1
    ext n
    rw [bitFlipDigit_succ_eq_one_sub_right n hxh]
    have hle : bitFlipDigit n (2 * x - 1) ≤ 1 := bitFlipDigit_le_one n (2 * x - 1)
    rw [Nat.cast_sub hle, Nat.cast_one, pow_succ']
    ring
  rw [hshift]
  have hsub :
      (∑' n : ℕ, ((1 : ℝ) - (bitFlipDigit n (2 * x - 1) : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 1)) =
      (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) -
        ∑' n : ℕ, (bitFlipDigit n (2 * x - 1) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    have hfn : (fun n : ℕ => ((1 : ℝ) - (bitFlipDigit n (2 * x - 1) : ℝ)) * (2 : ℝ)⁻¹ ^ (n + 1)) =
        fun n => (2 : ℝ)⁻¹ ^ (n + 1) - (bitFlipDigit n (2 * x - 1) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
      ext n; ring
    rw [hfn, summable_inv_two_pow_succ.tsum_sub (summable_bitFlip_term (2 * x - 1))]
  rw [hsub, tsum_inv_two_pow_succ]
  ring

/-! ## Section 3: Non-Eventually-1 Digits, Involution, Symmetry, and Measure Preservation -/

private theorem tsum_even_tail (M : ℕ) :
    (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (2 * M + 2 * k + 1)) = (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (2 * M) := by
  have h : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (2 * M + 2 * k + 1)) =
      fun k : ℕ => ((2 : ℝ)⁻¹ ^ (2 * M + 1)) * (4 : ℝ)⁻¹ ^ k := by
    ext k
    rw [show 2 * M + 2 * k + 1 = (2 * M + 1) + 2 * k by omega, pow_add, pow_mul]
    norm_num
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
  ring

private theorem tsum_odd_tail (M : ℕ) :
    (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (2 * M + 2 * k + 2)) = (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (2 * M) := by
  have h : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (2 * M + 2 * k + 2)) =
      fun k : ℕ => ((2 : ℝ)⁻¹ ^ (2 * M + 2)) * (4 : ℝ)⁻¹ ^ k := by
    ext k
    rw [show 2 * M + 2 * k + 2 = (2 * M + 2) + 2 * k by omega, pow_add, pow_mul]
    norm_num
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_add]
  ring

theorem bitFlipDigit_not_eventually_one {x : ℝ} (hx : x ∈ unitDom) (N : ℕ) :
    ∃ m ≥ N, bitFlipDigit m x = 0 := by
  by_contra h
  push Not at h
  have hall : ∀ m ≥ N, bitFlipDigit m x = 1 := fun m hm => by
    have hle := bitFlipDigit_le_one m x
    have hne := h m hm
    omega
  let M : ℕ := N
  have htail_even : ∀ k : ℕ, binDigit (2 * M + 2 * k) x = 1 := fun k => by
    have hm := hall (2 * M + 2 * k) (by omega)
    unfold bitFlipDigit at hm
    simpa [show (2 * M + 2 * k) % 2 = 0 by omega] using hm
  have htail_odd : ∀ k : ℕ, binDigit (2 * M + 2 * k + 1) x = 0 := fun k => by
    have hm := hall (2 * M + 2 * k + 1) (by omega)
    unfold bitFlipDigit at hm
    have hb := binDigit_le_one (2 * M + 2 * k + 1) x
    simp only [show (2 * M + 2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte] at hm
    omega
  have hsum := (hasSum_binDigit hx.1.1 hx.1.2).tsum_eq
  have hsplit := (summable_digit_series (fun n => binDigit n x)
    (fun n => binDigit_le_one n x)).sum_add_tsum_nat_add (2 * M)
  rw [hsum, sum_binDigit_eq_floor x hx.1.1 hx.1.2 (2 * M)] at hsplit
  have htail_eq :
      (∑' j : ℕ, (binDigit (j + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (j + 2 * M + 1)) =
      (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (2 * M) := by
    have hsum_tail : Summable (fun j : ℕ => (binDigit (j + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (j + 2 * M + 1)) :=
      (summable_digit_series (fun n => binDigit n x) (fun n => binDigit_le_one n x)).comp_injective
        (fun _ _ h => by omega)
    rw [tsum_even_add_odd_real hsum_tail]
    have hE : (∑' k : ℕ, (binDigit (2 * k + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k + 2 * M + 1)) =
        (2 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (2 * M) := by
      rw [← tsum_even_tail M]
      congr 1; ext k
      rw [show 2 * k + 2 * M = 2 * M + 2 * k by omega, htail_even k]
      simp
    have hO : (∑' k : ℕ, (binDigit (2 * k + 1 + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k + 1 + 2 * M + 1)) = 0 := by
      convert tsum_zero with k
      rw [show 2 * k + 1 + 2 * M = 2 * M + 2 * k + 1 by omega, htail_odd k]
      simp
    rw [hE, hO, add_zero]
  rw [htail_eq] at hsplit
  set fl : ℕ := Nat.floor ((2 : ℝ) ^ (2 * M) * x)
  apply hx.2
  refine ⟨2 * M, 3 * (fl : ℤ) + 2, ?_⟩
  have h2pos : (2 : ℝ) ^ (2 * M) ≠ 0 := by positivity
  have hx_eq : x = (fl : ℝ) / (2 : ℝ) ^ (2 * M) + (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 * M))⁻¹ := by
    simpa [inv_pow] using hsplit.symm
  rw [hx_eq]
  push_cast
  field_simp [h2pos]

theorem floor_digit_series_eq {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 1)
    (h0 : ∀ N, ∃ m ≥ N, d m = 0) (N : ℕ) :
    let y := ∑' n : ℕ, (d n : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)
    Nat.floor ((2 : ℝ) ^ N * y) = ∑ n ∈ Finset.range N, d n * 2 ^ (N - 1 - n) := by
  intro y
  have hsum := summable_digit_series d hd
  have hsplit := hsum.sum_add_tsum_nat_add N
  set P : ℕ := ∑ n ∈ Finset.range N, d n * 2 ^ (N - 1 - n)
  set T : ℝ := ∑' k : ℕ, (d (k + N) : ℝ) * (2 : ℝ)⁻¹ ^ (k + N + 1)
  have hpref : (2 : ℝ) ^ N * (∑ n ∈ Finset.range N, (d n : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) = (P : ℝ) := by
    rw [Finset.mul_sum]
    simp only [P, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlt : n < N := Finset.mem_range.mp hn
    have hexp : N = (N - 1 - n) + (n + 1) := by omega
    conv_lhs => rw [hexp, pow_add]
    have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [inv_pow]
    field_simp [h2]
  have hT_nonneg : 0 ≤ (2 : ℝ) ^ N * T :=
    mul_nonneg (by positivity) (tsum_nonneg fun k => by positivity)
  have hT_lt_one : (2 : ℝ) ^ N * T < 1 := by
    obtain ⟨m, hmN, hdm⟩ := h0 N
    have hTailSum : Summable (fun k : ℕ => (d (k + N) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1)) :=
      summable_digit_series (fun k => d (k + N)) (fun k => hd (k + N))
    have hScale : (2 : ℝ) ^ N * T = ∑' k : ℕ, (d (k + N) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      dsimp only [T]
      rw [← tsum_mul_left]
      congr 1; ext k
      rw [show k + N + 1 = N + (k + 1) by omega, pow_add, inv_pow]
      have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [h2]
    rw [hScale, ← tsum_inv_two_pow_succ]
    refine hTailSum.tsum_lt_tsum (i := m - N) (fun k => ?_) ?_ summable_inv_two_pow_succ
    · have hle : (d (k + N) : ℝ) ≤ 1 := by exact_mod_cast hd (k + N)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) (k + 1)]
    · rw [show m - N + N = m by omega, hdm]
      simp only [Nat.cast_zero, zero_mul]
      positivity
  have hmul : (2 : ℝ) ^ N * y = (P : ℝ) + (2 : ℝ) ^ N * T := by
    change (2 : ℝ) ^ N * (∑' n : ℕ, (d n : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) = _
    rw [← hsplit, mul_add, hpref]
  rw [hmul, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

theorem binDigit_digit_series_eq {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 1)
    (h0 : ∀ N, ∃ m ≥ N, d m = 0) (N : ℕ) :
    binDigit N (∑' n : ℕ, (d n : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) = d N := by
  unfold binDigit
  rw [floor_digit_series_eq hd h0 (N + 1), Finset.sum_range_succ]
  have hsub : N + 1 - 1 - N = 0 := by omega
  rw [hsub, pow_zero, mul_one]
  have heven : 2 ∣ ∑ n ∈ Finset.range N, d n * 2 ^ (N + 1 - 1 - n) := by
    refine Finset.dvd_sum fun n hn => ?_
    have hlt : n < N := Finset.mem_range.mp hn
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  obtain ⟨q, hq⟩ := heven
  rw [hq]
  have := hd N
  omega

theorem binDigit_bitFlip {x : ℝ} (hx : x ∈ unitDom) (n : ℕ) :
    binDigit n (bitFlip x) = bitFlipDigit n x :=
  binDigit_digit_series_eq (fun k => bitFlipDigit_le_one k x) (bitFlipDigit_not_eventually_one hx) n

theorem bitFlip_nonneg (x : ℝ) : 0 ≤ bitFlip x :=
  tsum_nonneg fun _ => by positivity

theorem bitFlip_lt_one {x : ℝ} (hx : x ∈ unitDom) : bitFlip x < 1 := by
  have hfl := floor_digit_series_eq (fun k => bitFlipDigit_le_one k x)
    (bitFlipDigit_not_eventually_one hx) 0
  simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty] at hfl
  exact (Nat.floor_eq_zero.mp hfl)

theorem bitFlip_lt_half_of_lt_half {x : ℝ} (hx : x ∈ unitDom) (hxh : x < 1 / 2) :
    bitFlip x < 1 / 2 := by
  rw [bitFlip_func_eq_left hx.1.1 hxh]
  have h2x := unitDom_two_mul hx hxh
  have hpos : 0 < bitFlip (2 * x) := by
    by_contra hle
    push Not at hle
    have h0 : bitFlip (2 * x) = 0 := le_antisymm hle (bitFlip_nonneg _)
    have hall : ∀ n, bitFlipDigit n (2 * x) = 0 := fun n => by
      have := binDigit_bitFlip h2x n
      rw [h0] at this
      simp [binDigit] at this
      exact this.symm
    have heven : ∀ k, binDigit (2 * k) (2 * x) = 0 := fun k => by
      have hk := hall (2 * k)
      unfold bitFlipDigit at hk
      simpa [show (2 * k) % 2 = 0 by omega] using hk
    have hodd : ∀ k, binDigit (2 * k + 1) (2 * x) = 1 := fun k => by
      have hk := hall (2 * k + 1)
      unfold bitFlipDigit at hk
      have hb := binDigit_le_one (2 * k + 1) (2 * x)
      simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte] at hk
      omega
    have hsum := (hasSum_binDigit h2x.1.1 h2x.1.2).tsum_eq
    have hS := summable_digit_series (fun n => binDigit n (2 * x)) (fun n => binDigit_le_one n _)
    rw [tsum_even_add_odd_real hS] at hsum
    have hE : (∑' k : ℕ, (binDigit (2 * k) (2 * x) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k + 1)) = 0 := by
      convert tsum_zero with k; simp [heven k]
    have hO : (∑' k : ℕ, (binDigit (2 * k + 1) (2 * x) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k + 1 + 1)) = 1 / 3 := by
      have := tsum_odd_tail 0
      simp only [Nat.mul_zero, zero_add, pow_zero, mul_one] at this
      rw [← this]
      congr 1; ext k; simp [hodd k]
    rw [hE, hO, zero_add] at hsum
    exact h2x.2 ⟨0, 1, by norm_num; linarith⟩
  linarith

theorem half_le_bitFlip_of_half_le {x : ℝ} (hx : x ∈ unitDom) (hxh : 1 / 2 ≤ x) :
    1 / 2 ≤ bitFlip x := by
  rw [bitFlip_func_eq_right hxh hx.1.2]
  have h2x := unitDom_two_mul_sub_one hx hxh
  have hlt := bitFlip_lt_one h2x
  linarith

theorem bitFlip_mem_unitDom {x : ℝ} (hx : x ∈ unitDom) : bitFlip x ∈ unitDom := by
  refine ⟨⟨bitFlip_nonneg x, bitFlip_lt_one hx⟩, ?_⟩
  intro hmem
  obtain ⟨M, k, hk⟩ := hmem
  have h4 : 3 * (2 : ℝ) ^ (2 * M) * bitFlip x = (((2 : ℤ) ^ M * k : ℤ) : ℝ) := by
    push_cast
    rw [show 2 * M = M + M by omega, pow_add]
    calc 3 * ((2 : ℝ) ^ M * (2 : ℝ) ^ M) * bitFlip x
        = (2 : ℝ) ^ M * (3 * (2 : ℝ) ^ M * bitFlip x) := by ring
      _ = (2 : ℝ) ^ M * (k : ℝ) := by rw [hk]
  set K : ℤ := (2 : ℤ) ^ M * k
  have hy0 : 0 ≤ bitFlip x := bitFlip_nonneg x
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ (K : ℝ) := by rw [← h4]; positivity
    exact_mod_cast this
  set K' : ℕ := K.toNat
  have hK' : (K' : ℝ) = (K : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hK0
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * M) := by positivity
  have hq : bitFlip x = ((K' / 3 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * M) +
      ((K' % 3 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ (2 * M)) := by
    have hdiv : (K' : ℝ) = 3 * ((K' / 3 : ℕ) : ℝ) + ((K' % 3 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod K' 3).symm
    rw [← hK'] at h4
    field_simp [h2M_pos.ne'] at h4 ⊢
    linarith
  have hrem : K' % 3 = 0 ∨ K' % 3 = 1 ∨ K' % 3 = 2 := by omega
  have hbin_y_eq : ∀ n, binDigit n (bitFlip x) = bitFlipDigit n x := binDigit_bitFlip hx
  have hS_x := summable_digit_series (fun n => binDigit n x) (fun n => binDigit_le_one n x)
  have hsplit_x := hS_x.sum_add_tsum_nat_add (2 * M)
  rw [(hasSum_binDigit hx.1.1 hx.1.2).tsum_eq, sum_binDigit_eq_floor x hx.1.1 hx.1.2 (2 * M)] at hsplit_x
  have hS_tail : Summable (fun j : ℕ => (binDigit (j + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (j + 2 * M + 1)) :=
    hS_x.comp_injective (fun _ _ h => by omega)
  have hEO_x := tsum_even_add_odd_real hS_tail
  set fl : ℕ := Nat.floor ((2 : ℝ) ^ (2 * M) * x)
  rcases hrem with hr | hr | hr
  · have hy_dyad : bitFlip x = ((K' / 3 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * M) := by
      rw [hq, hr]; simp
    have hzero_y : ∀ j, binDigit (2 * M + j) (bitFlip x) = 0 := fun j => by
      unfold binDigit
      have hmul : (2 : ℝ) ^ (2 * M + j + 1) * bitFlip x = (((K' / 3) * 2 ^ (j + 1) : ℕ) : ℝ) := by
        rw [hy_dyad, show 2 * M + j + 1 = 2 * M + (j + 1) by omega, pow_add]
        push_cast
        field_simp [h2M_pos.ne']
      rw [hmul, Nat.floor_natCast]
      have h2 : 2 ∣ 2 ^ (j + 1) := ⟨2 ^ j, by ring⟩
      rcases h2 with ⟨m, hm⟩
      rw [hm, ← mul_assoc, mul_comm (K' / 3) 2, mul_assoc]; omega
    have hE_x : ∀ k, binDigit (2 * M + 2 * k) x = 0 := fun k => by
      have := hzero_y (2 * k); rw [hbin_y_eq] at this
      unfold bitFlipDigit at this
      simpa [show (2 * M + 2 * k) % 2 = 0 by omega] using this
    have hO_x : ∀ k, binDigit (2 * M + 2 * k + 1) x = 1 := fun k => by
      have := hzero_y (2 * k + 1); rw [hbin_y_eq] at this
      unfold bitFlipDigit at this
      have hb := binDigit_le_one (2 * M + 2 * k + 1) x
      rw [show 2 * M + (2 * k + 1) = 2 * M + 2 * k + 1 by omega] at this
      simp only [show (2 * M + 2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte] at this
      omega
    have htail : (∑' j : ℕ, (binDigit (j + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (j + 2 * M + 1)) =
        (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (2 * M) := by
      rw [hEO_x]
      have h1 : (∑' k : ℕ, (binDigit (2 * k + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k + 2 * M + 1)) = 0 := by
        convert tsum_zero with k
        rw [show 2 * k + 2 * M = 2 * M + 2 * k by omega, hE_x k]; simp
      have h2 : (∑' k : ℕ, (binDigit (2 * k + 1 + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k + 1 + 2 * M + 1)) =
          (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ (2 * M) := by
        rw [← tsum_odd_tail M]; congr 1; ext k
        rw [show 2 * k + 1 + 2 * M = 2 * M + 2 * k + 1 by omega, hO_x k]; simp
      rw [h1, h2, zero_add]
    rw [htail] at hsplit_x
    apply hx.2
    refine ⟨2 * M, 3 * (fl : ℤ) + 1, ?_⟩
    have hx_eq : x = (fl : ℝ) / (2 : ℝ) ^ (2 * M) + (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 * M))⁻¹ := by
      simpa [inv_pow] using hsplit_x.symm
    rw [hx_eq]; push_cast; field_simp [h2M_pos.ne']
  · have htail_y : ∀ k, binDigit (2 * M + 2 * k) (bitFlip x) = 0 ∧
        binDigit (2 * M + 2 * k + 1) (bitFlip x) = 1 := fun k => by
      have h4k_mod : 4 ^ k % 3 = 1 := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
      have hpow_even : (2 : ℝ) ^ (2 * M + 2 * k + 1) * bitFlip x =
          (((K' / 3) * 2 ^ (2 * k + 1) : ℕ) : ℝ) + (2 : ℝ) * (4 : ℝ) ^ k / 3 := by
        rw [hq, hr, show 2 * M + 2 * k + 1 = 2 * M + (2 * k + 1) by omega, pow_add]
        push_cast
        rw [show (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k by rw [pow_succ, pow_mul]; norm_num; ring]
        field_simp [h2M_pos.ne']
      have hfl_even : Nat.floor ((2 : ℝ) ^ (2 * M + 2 * k + 1) * bitFlip x) =
          (K' / 3) * 2 ^ (2 * k + 1) + (2 * 4 ^ k) / 3 := by
        rw [hpow_even, Nat.floor_eq_iff (by positivity)]
        have hdiv : ((2 * 4 ^ k : ℕ) : ℝ) = 3 * (((2 * 4 ^ k) / 3 : ℕ) : ℝ) + 2 := by
          have := Nat.div_add_mod (2 * 4 ^ k) 3
          have hmod : (2 * 4 ^ k) % 3 = 2 := by omega
          rw [hmod] at this
          exact_mod_cast this.symm
        push_cast at hdiv ⊢
        constructor <;> linarith
      have heven_q : ((2 * 4 ^ k) / 3) % 2 = 0 := by
        have := Nat.div_add_mod (2 * 4 ^ k) 3
        have hmod : (2 * 4 ^ k) % 3 = 2 := by omega
        rw [hmod] at this
        have h2 : 2 ∣ 2 * 4 ^ k := ⟨4 ^ k, by ring⟩
        omega
      have h1 : binDigit (2 * M + 2 * k) (bitFlip x) = 0 := by
        unfold binDigit; rw [hfl_even]
        have h2 : 2 ∣ 2 ^ (2 * k + 1) := ⟨2 ^ (2 * k), by ring⟩
        rcases h2 with ⟨m, hm⟩
        rw [hm, ← mul_assoc, mul_comm (K' / 3) 2, mul_assoc]; omega
      have hpow_odd : (2 : ℝ) ^ (2 * M + 2 * k + 2) * bitFlip x =
          (((K' / 3) * 2 ^ (2 * k + 2) : ℕ) : ℝ) + (4 : ℝ) * (4 : ℝ) ^ k / 3 := by
        rw [hq, hr, show 2 * M + 2 * k + 2 = 2 * M + (2 * k + 2) by omega, pow_add]
        push_cast
        rw [show (2 : ℝ) ^ (2 * k + 2) = 4 * (4 : ℝ) ^ k by rw [pow_add, pow_mul]; norm_num; ring]
        field_simp [h2M_pos.ne']
      have hfl_odd : Nat.floor ((2 : ℝ) ^ (2 * M + 2 * k + 1 + 1) * bitFlip x) =
          (K' / 3) * 2 ^ (2 * k + 2) + (4 * 4 ^ k) / 3 := by
        rw [show 2 * M + 2 * k + 1 + 1 = 2 * M + 2 * k + 2 by omega, hpow_odd,
          Nat.floor_eq_iff (by positivity)]
        have hdiv : ((4 * 4 ^ k : ℕ) : ℝ) = 3 * (((4 * 4 ^ k) / 3 : ℕ) : ℝ) + 1 := by
          have := Nat.div_add_mod (4 * 4 ^ k) 3
          have hmod : (4 * 4 ^ k) % 3 = 1 := by omega
          rw [hmod] at this
          exact_mod_cast this.symm
        push_cast at hdiv ⊢
        constructor <;> linarith
      have hodd_q : ((4 * 4 ^ k) / 3) % 2 = 1 := by
        have := Nat.div_add_mod (4 * 4 ^ k) 3
        have hmod : (4 * 4 ^ k) % 3 = 1 := by omega
        rw [hmod] at this
        have h2 : 2 ∣ 4 * 4 ^ k := ⟨2 * 4 ^ k, by ring⟩
        omega
      have h2 : binDigit (2 * M + 2 * k + 1) (bitFlip x) = 1 := by
        unfold binDigit; rw [hfl_odd]
        have h2 : 2 ∣ 2 ^ (2 * k + 2) := ⟨2 ^ (2 * k + 1), by ring⟩
        rcases h2 with ⟨m, hm⟩
        rw [hm, ← mul_assoc, mul_comm (K' / 3) 2, mul_assoc]; omega
      exact ⟨h1, h2⟩
    have hall_zero_x : ∀ j, binDigit (2 * M + j) x = 0 := fun j => by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by omega]
        have h := (htail_y k).1; rw [hbin_y_eq] at h; unfold bitFlipDigit at h
        simpa [show (2 * M + 2 * k) % 2 = 0 by omega] using h
      · have h := (htail_y k).2; rw [hbin_y_eq] at h; unfold bitFlipDigit at h
        rw [show 2 * M + (2 * k + 1) = 2 * M + 2 * k + 1 by omega]
        have hb := binDigit_le_one (2 * M + 2 * k + 1) x
        simp only [show (2 * M + 2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte] at h
        omega
    have htail : (∑' j : ℕ, (binDigit (j + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (j + 2 * M + 1)) = 0 := by
      convert tsum_zero with j
      rw [show j + 2 * M = 2 * M + j by omega, hall_zero_x j]; simp
    rw [htail, add_zero] at hsplit_x
    apply hx.2
    refine ⟨2 * M, 3 * (fl : ℤ), ?_⟩
    have hx_eq : x = (fl : ℝ) / (2 : ℝ) ^ (2 * M) := hsplit_x.symm
    rw [hx_eq]; push_cast; field_simp [h2M_pos.ne']
  · have htail_y : ∀ k, binDigit (2 * M + 2 * k) (bitFlip x) = 1 ∧
        binDigit (2 * M + 2 * k + 1) (bitFlip x) = 0 := fun k => by
      have h4k_mod : 4 ^ k % 3 = 1 := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
      have hpow_even : (2 : ℝ) ^ (2 * M + 2 * k + 1) * bitFlip x =
          (((K' / 3) * 2 ^ (2 * k + 1) : ℕ) : ℝ) + (4 : ℝ) * (4 : ℝ) ^ k / 3 := by
        rw [hq, hr, show 2 * M + 2 * k + 1 = 2 * M + (2 * k + 1) by omega, pow_add]
        push_cast
        rw [show (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k by rw [pow_succ, pow_mul]; norm_num; ring]
        field_simp [h2M_pos.ne']; ring
      have hfl_even : Nat.floor ((2 : ℝ) ^ (2 * M + 2 * k + 1) * bitFlip x) =
          (K' / 3) * 2 ^ (2 * k + 1) + (4 * 4 ^ k) / 3 := by
        rw [hpow_even, Nat.floor_eq_iff (by positivity)]
        have hdiv : ((4 * 4 ^ k : ℕ) : ℝ) = 3 * (((4 * 4 ^ k) / 3 : ℕ) : ℝ) + 1 := by
          have := Nat.div_add_mod (4 * 4 ^ k) 3
          have hmod : (4 * 4 ^ k) % 3 = 1 := by omega
          rw [hmod] at this
          exact_mod_cast this.symm
        push_cast at hdiv ⊢
        constructor <;> linarith
      have hodd_q : ((4 * 4 ^ k) / 3) % 2 = 1 := by
        have := Nat.div_add_mod (4 * 4 ^ k) 3
        have hmod : (4 * 4 ^ k) % 3 = 1 := by omega
        rw [hmod] at this
        have h2 : 2 ∣ 4 * 4 ^ k := ⟨2 * 4 ^ k, by ring⟩
        omega
      have h1 : binDigit (2 * M + 2 * k) (bitFlip x) = 1 := by
        unfold binDigit; rw [hfl_even]
        have h2 : 2 ∣ 2 ^ (2 * k + 1) := ⟨2 ^ (2 * k), by ring⟩
        rcases h2 with ⟨m, hm⟩
        rw [hm, ← mul_assoc, mul_comm (K' / 3) 2, mul_assoc]; omega
      have hpow_odd : (2 : ℝ) ^ (2 * M + 2 * k + 2) * bitFlip x =
          (((K' / 3) * 2 ^ (2 * k + 2) : ℕ) : ℝ) + (8 : ℝ) * (4 : ℝ) ^ k / 3 := by
        rw [hq, hr, show 2 * M + 2 * k + 2 = 2 * M + (2 * k + 2) by omega, pow_add]
        push_cast
        rw [show (2 : ℝ) ^ (2 * k + 2) = 4 * (4 : ℝ) ^ k by rw [pow_add, pow_mul]; norm_num; ring]
        field_simp [h2M_pos.ne']; ring
      have hfl_odd : Nat.floor ((2 : ℝ) ^ (2 * M + 2 * k + 1 + 1) * bitFlip x) =
          (K' / 3) * 2 ^ (2 * k + 2) + (8 * 4 ^ k) / 3 := by
        rw [show 2 * M + 2 * k + 1 + 1 = 2 * M + 2 * k + 2 by omega, hpow_odd,
          Nat.floor_eq_iff (by positivity)]
        have hdiv : ((8 * 4 ^ k : ℕ) : ℝ) = 3 * (((8 * 4 ^ k) / 3 : ℕ) : ℝ) + 2 := by
          have := Nat.div_add_mod (8 * 4 ^ k) 3
          have hmod : (8 * 4 ^ k) % 3 = 2 := by omega
          rw [hmod] at this
          exact_mod_cast this.symm
        push_cast at hdiv ⊢
        constructor <;> linarith
      have heven_q : ((8 * 4 ^ k) / 3) % 2 = 0 := by
        have := Nat.div_add_mod (8 * 4 ^ k) 3
        have hmod : (8 * 4 ^ k) % 3 = 2 := by omega
        rw [hmod] at this
        have h2 : 2 ∣ 8 * 4 ^ k := ⟨4 * 4 ^ k, by ring⟩
        omega
      have h2 : binDigit (2 * M + 2 * k + 1) (bitFlip x) = 0 := by
        unfold binDigit; rw [hfl_odd]
        have h2 : 2 ∣ 2 ^ (2 * k + 2) := ⟨2 ^ (2 * k + 1), by ring⟩
        rcases h2 with ⟨m, hm⟩
        rw [hm, ← mul_assoc, mul_comm (K' / 3) 2, mul_assoc]; omega
      exact ⟨h1, h2⟩
    have hall_one_x : ∀ j, binDigit (2 * M + j) x = 1 := fun j => by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by omega]
        have h := (htail_y k).1; rw [hbin_y_eq] at h; unfold bitFlipDigit at h
        simpa [show (2 * M + 2 * k) % 2 = 0 by omega] using h
      · have h := (htail_y k).2; rw [hbin_y_eq] at h; unfold bitFlipDigit at h
        rw [show 2 * M + (2 * k + 1) = 2 * M + 2 * k + 1 by omega]
        have hb := binDigit_le_one (2 * M + 2 * k + 1) x
        simp only [show (2 * M + 2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte] at h
        omega
    have htail : (∑' j : ℕ, (binDigit (j + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (j + 2 * M + 1)) =
        (2 : ℝ)⁻¹ ^ (2 * M) := by
      have hfn : (fun j : ℕ => (binDigit (j + 2 * M) x : ℝ) * (2 : ℝ)⁻¹ ^ (j + 2 * M + 1)) =
          fun j : ℕ => (2 : ℝ)⁻¹ ^ (2 * M) * (2 : ℝ)⁻¹ ^ (j + 1) := by
        ext j
        rw [show j + 2 * M = 2 * M + j by omega, hall_one_x j, Nat.cast_one, one_mul,
          show 2 * M + j + 1 = 2 * M + (j + 1) by omega, pow_add]
      rw [hfn, tsum_mul_left, tsum_inv_two_pow_succ, mul_one]
    rw [htail] at hsplit_x
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ (2 * M) * x)
    have heq : (2 : ℝ) ^ (2 * M) * x = (fl : ℝ) + 1 := by
      have hx_eq : x = (fl : ℝ) / (2 : ℝ) ^ (2 * M) + ((2 : ℝ) ^ (2 * M))⁻¹ := by
        simpa [inv_pow] using hsplit_x.symm
      rw [hx_eq]; field_simp [h2M_pos.ne']
    linarith

/-- **Exact Involution**: `bitFlip (bitFlip x) = x` for all `x ∈ unitDom`. -/
theorem bitFlip_involutive {x : ℝ} (hx : x ∈ unitDom) : bitFlip (bitFlip x) = x := by
  have hdig : ∀ n, bitFlipDigit n (bitFlip x) = binDigit n x := fun n => by
    unfold bitFlipDigit
    rw [binDigit_bitFlip hx n]
    unfold bitFlipDigit
    have hb := binDigit_le_one n x
    split_ifs <;> omega
  have hfn : (fun n : ℕ => (bitFlipDigit n (bitFlip x) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) =
      fun n => (binDigit n x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    ext n; rw [hdig n]
  change ∑' n : ℕ, (bitFlipDigit n (bitFlip x) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) = x
  rw [hfn]
  exact (hasSum_binDigit hx.1.1 hx.1.2).tsum_eq

/-- `bitFlip` is an exact bijection from `unitDom` onto itself. -/
theorem bitFlip_bijOn_unitDom : Set.BijOn bitFlip unitDom unitDom := by
  refine ⟨fun x hx => bitFlip_mem_unitDom hx, ?_, ?_⟩
  · intro x hx y hy hxy
    have := congrArg bitFlip hxy
    rwa [bitFlip_involutive hx, bitFlip_involutive hy] at this
  · intro y hy
    exact ⟨bitFlip y, bitFlip_mem_unitDom hy, bitFlip_involutive hy⟩

/-- **Exact Complement Symmetry**: `bitFlip (1 - x) = 1 - bitFlip x` for all `x ∈ unitDom`. -/
theorem bitFlip_one_sub {x : ℝ} (hx : x ∈ unitDom) : bitFlip (1 - x) = 1 - bitFlip x := by
  have hnotD : x ∉ dyadicRationals := fun h => hx.2 (dyadicRationals_subset_triadicDyadics h)
  have hfl : ∀ N : ℕ, Nat.floor ((2 : ℝ) ^ N * (1 - x)) = 2 ^ N - 1 - Nat.floor ((2 : ℝ) ^ N * x) := by
    intro N
    have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hx_nonint : (2 : ℝ) ^ N * x ≠ (Nat.floor ((2 : ℝ) ^ N * x) : ℝ) := fun heq =>
      hnotD ⟨N, Nat.floor ((2 : ℝ) ^ N * x), by exact_mod_cast heq⟩
    have hgt : (Nat.floor ((2 : ℝ) ^ N * x) : ℝ) < (2 : ℝ) ^ N * x :=
      lt_of_le_of_ne (Nat.floor_le (mul_nonneg h2N_pos.le hx.1.1)) hx_nonint.symm
    have hlt : (2 : ℝ) ^ N * x < (Nat.floor ((2 : ℝ) ^ N * x) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hleN : Nat.floor ((2 : ℝ) ^ N * x) + 1 ≤ 2 ^ N := by
      have h1 : Nat.floor ((2 : ℝ) ^ N * x) < 2 ^ N := by
        rw [Nat.floor_lt (mul_nonneg h2N_pos.le hx.1.1)]
        push_cast
        nlinarith [hx.1.2]
      omega
    rw [Nat.floor_eq_iff (mul_nonneg h2N_pos.le (by linarith [hx.1.2]))]
    have h1le : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have hcast : ((2 ^ N - 1 - Nat.floor ((2 : ℝ) ^ N * x) : ℕ) : ℝ) =
        (2 : ℝ) ^ N - 1 - (Nat.floor ((2 : ℝ) ^ N * x) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub h1le]
      push_cast; rfl
    rw [hcast]
    constructor <;> linarith
  have hbin : ∀ n : ℕ, binDigit n (1 - x) = 1 - binDigit n x := fun n => by
    unfold binDigit
    rw [hfl (n + 1)]
    have h2 : 2 ∣ 2 ^ (n + 1) := ⟨2 ^ n, by ring⟩
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hle : Nat.floor ((2 : ℝ) ^ (n + 1) * x) < 2 ^ (n + 1) := by
      rw [Nat.floor_lt (mul_nonneg h2pos.le hx.1.1)]
      push_cast
      nlinarith [hx.1.2]
    obtain ⟨m, hm⟩ := h2
    omega
  have hflip : ∀ n : ℕ, bitFlipDigit n (1 - x) = 1 - bitFlipDigit n x := fun n => by
    unfold bitFlipDigit
    rw [hbin n]
    have hb := binDigit_le_one n x
    split_ifs <;> omega
  unfold bitFlip
  have h1 : (fun n : ℕ => (bitFlipDigit n (1 - x) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) =
      fun n => (2 : ℝ)⁻¹ ^ (n + 1) - (bitFlipDigit n x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := by
    ext n
    rw [hflip n, Nat.cast_sub (bitFlipDigit_le_one n x), Nat.cast_one]
    ring
  rw [h1, summable_inv_two_pow_succ.tsum_sub (summable_bitFlip_term x), tsum_inv_two_pow_succ]

/-- `1 - bitFlip` is also an involution and bijection on `unitDom`. -/
theorem one_sub_bitFlip_mem_unitDom {x : ℝ} (hx : x ∈ unitDom) : 1 - bitFlip x ∈ unitDom :=
  unitDom_one_sub (bitFlip_mem_unitDom hx)

theorem one_sub_bitFlip_involutive {x : ℝ} (hx : x ∈ unitDom) :
    1 - bitFlip (1 - bitFlip x) = x := by
  rw [bitFlip_one_sub (bitFlip_mem_unitDom hx), bitFlip_involutive hx]
  ring

theorem one_sub_bitFlip_bijOn_unitDom :
    Set.BijOn (fun x => 1 - bitFlip x) unitDom unitDom := by
  refine ⟨fun _ hx => one_sub_bitFlip_mem_unitDom hx, ?_, ?_⟩
  · intro x hx y hy hxy
    have := congrArg (fun z => 1 - bitFlip z) hxy
    dsimp only at this
    rwa [one_sub_bitFlip_involutive hx, one_sub_bitFlip_involutive hy] at this
  · intro y hy
    exact ⟨1 - bitFlip y, one_sub_bitFlip_mem_unitDom hy, one_sub_bitFlip_involutive hy⟩

/-- `bitFlip` is Borel measurable on `ℝ`. -/
theorem measurable_bitFlip : Measurable bitFlip := by
  unfold bitFlip
  have hterm : ∀ n : ℕ, Measurable (fun x : ℝ => (bitFlipDigit n x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) := fun n => by
    have hbd : Measurable (fun x : ℝ => binDigit n x) := by
      unfold binDigit
      exact (measurable_of_countable (fun k : ℕ => k % 2)).comp
        (Nat.floor_mono.measurable.comp (measurable_const.mul measurable_id))
    have hbfd : Measurable (fun x : ℝ => bitFlipDigit n x) := by
      unfold bitFlipDigit
      split_ifs
      · exact hbd
      · exact measurable_const.sub hbd
    exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hbfd).mul_const _
  refine measurable_of_tendsto_metrizable
    (f := fun N x => ∑ n ∈ Finset.range N, (bitFlipDigit n x : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1))
    (fun N => Finset.measurable_sum _ fun n _ => hterm n) ?_
  rw [tendsto_pi_nhds]
  intro x
  exact (summable_bitFlip_term x).hasSum.tendsto_sum_nat

private def dyadicFlipNat (M j : ℕ) : ℕ :=
  ∑ n ∈ Finset.range M,
    (if n % 2 = 0 then (j / 2 ^ (M - 1 - n)) % 2 else 1 - (j / 2 ^ (M - 1 - n)) % 2) *
      2 ^ (M - 1 - n)

private theorem binDigit_of_mem_dyadicCell {M j : ℕ} {x : ℝ}
    (hx1 : (j : ℝ) / (2 : ℝ) ^ M ≤ x) (hx2 : x < ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)
    {n : ℕ} (hn : n < M) :
    binDigit n x = (j / 2 ^ (M - 1 - n)) % 2 := by
  unfold binDigit
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hfln : Nat.floor ((2 : ℝ) ^ (n + 1) * x) = j / 2 ^ (M - 1 - n) := by
    have hmul : (2 : ℝ) ^ M * x = (2 : ℝ) ^ (M - 1 - n) * ((2 : ℝ) ^ (n + 1) * x) := by
      rw [← mul_assoc, ← pow_add, show M - 1 - n + (n + 1) = M by omega]
    have hlo : (j / 2 ^ (M - 1 - n) : ℕ) * 2 ^ (M - 1 - n) ≤ j := Nat.div_mul_le_self j _
    have hhi : j < (j / 2 ^ (M - 1 - n) + 1) * 2 ^ (M - 1 - n) := by
      have := Nat.lt_div_mul_add (a := j) (b := 2 ^ (M - 1 - n)) (by positivity)
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - 1 - n) := by positivity
    have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg j) h2M.le) hx1
    rw [Nat.floor_eq_iff (by positivity)]
    have hxlo : (j : ℝ) ≤ (2 : ℝ) ^ M * x := by rw [div_le_iff₀ h2M] at hx1; linarith
    have hxhi : (2 : ℝ) ^ M * x < (j : ℝ) + 1 := by
      rw [lt_div_iff₀ h2M] at hx2; push_cast at hx2; linarith
    have hlo' : ((j / 2 ^ (M - 1 - n) : ℕ) : ℝ) * (2 : ℝ) ^ (M - 1 - n) ≤ (j : ℝ) := by
      exact_mod_cast hlo
    have hhi' : (j : ℝ) + 1 ≤ (((j / 2 ^ (M - 1 - n) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (M - 1 - n) := by
      have : j + 1 ≤ (j / 2 ^ (M - 1 - n) + 1) * 2 ^ (M - 1 - n) := hhi
      exact_mod_cast this
    constructor <;> nlinarith
  rw [hfln]

private theorem dyadicFlipNat_lt {M j : ℕ} : dyadicFlipNat M j < 2 ^ M := by
  unfold dyadicFlipNat
  have hle : (∑ n ∈ Finset.range M,
      (if n % 2 = 0 then (j / 2 ^ (M - 1 - n)) % 2 else 1 - (j / 2 ^ (M - 1 - n)) % 2) *
        2 ^ (M - 1 - n)) ≤ ∑ n ∈ Finset.range M, 2 ^ (M - 1 - n) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hmod : (j / 2 ^ (M - 1 - n)) % 2 ≤ 1 := by
      have := Nat.mod_lt (j / 2 ^ (M - 1 - n)) (by omega : 0 < 2); omega
    split_ifs
    · exact le_trans (Nat.mul_le_mul_right (2 ^ (M - 1 - n)) hmod) (by simp)
    · exact le_trans (Nat.mul_le_mul_right (2 ^ (M - 1 - n)) (show 1 - (j / 2 ^ (M - 1 - n)) % 2 ≤ 1 by omega)) (by simp)
  have hsum : (∑ n ∈ Finset.range M, 2 ^ (M - 1 - n)) < 2 ^ M := by
    clear hle
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have h1 : (∑ n ∈ Finset.range M, 2 ^ (M + 1 - 1 - n)) =
          2 * ∑ n ∈ Finset.range M, 2 ^ (M - 1 - n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hlt : n < M := Finset.mem_range.mp hn
        rw [show M + 1 - 1 - n = (M - 1 - n) + 1 by omega, pow_succ']
      rw [h1, show M + 1 - 1 - M = 0 by omega, pow_zero, pow_succ']
      omega
  exact lt_of_le_of_lt hle hsum

private theorem bitFlip_mem_dyadicCell_iff {M j : ℕ} (hj : j < 2 ^ M) {x : ℝ}
    (hx : x ∈ unitDom) :
    bitFlip x ∈ Set.Ico ((j : ℝ) / (2 : ℝ) ^ M) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) ↔
      x ∈ Set.Ico ((dyadicFlipNat M j : ℝ) / (2 : ℝ) ^ M)
        (((dyadicFlipNat M j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
  have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hfwd : ∀ (j' : ℕ) (z : ℝ) (hz : z ∈ unitDom),
      z ∈ Set.Ico ((j' : ℝ) / (2 : ℝ) ^ M) (((j' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) →
      bitFlip z ∈ Set.Ico ((dyadicFlipNat M j' : ℝ) / (2 : ℝ) ^ M)
        (((dyadicFlipNat M j' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
    intro j' z hz ⟨hz1, hz2⟩
    have hfl := floor_digit_series_eq (fun k => bitFlipDigit_le_one k z)
      (bitFlipDigit_not_eventually_one hz) M
    change Nat.floor ((2 : ℝ) ^ M * bitFlip z) = _ at hfl
    have heq : (∑ n ∈ Finset.range M, bitFlipDigit n z * 2 ^ (M - 1 - n)) = dyadicFlipNat M j' := by
      unfold dyadicFlipNat
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlt : n < M := Finset.mem_range.mp hn
      unfold bitFlipDigit
      rw [binDigit_of_mem_dyadicCell hz1 hz2 hlt]
    rw [heq] at hfl
    have hlo := Nat.floor_le (mul_nonneg h2M.le (bitFlip_nonneg z))
    have hhi := Nat.lt_floor_add_one ((2 : ℝ) ^ M * bitFlip z)
    rw [hfl] at hlo hhi
    refine ⟨(div_le_iff₀ h2M).mpr (by linarith), (lt_div_iff₀ h2M).mpr (by push_cast; linarith)⟩
  have hinv : dyadicFlipNat M (dyadicFlipNat M j) = j := by
    have hvol : volume (Set.Ico ((j : ℝ) / (2 : ℝ) ^ M) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) \ triadicDyadics) ≠ 0 := by
      rw [measure_sdiff_null triadicDyadics_volume_zero, Real.volume_Ico]
      have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M - (j : ℝ) / (2 : ℝ) ^ M := by
        rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left]
        positivity
      exact (ENNReal.ofReal_pos.mpr hpos).ne'
    obtain ⟨z, hzI, hzC⟩ := nonempty_of_measure_ne_zero hvol
    have hz : z ∈ unitDom := by
      refine ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg j) h2M.le) hzI.1, lt_of_lt_of_le hzI.2 ?_⟩, hzC⟩
      rw [div_le_one h2M]
      have : j + 1 ≤ 2 ^ M := hj
      exact_mod_cast this
    have hz1 := hfwd j z hz hzI
    have hz2 := hfwd (dyadicFlipNat M j) (bitFlip z) (bitFlip_mem_unitDom hz) hz1
    rw [bitFlip_involutive hz] at hz2
    have h1 : (dyadicFlipNat M (dyadicFlipNat M j) : ℝ) < (j : ℝ) + 1 := by
      have : (dyadicFlipNat M (dyadicFlipNat M j) : ℝ) / (2 : ℝ) ^ M < ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M :=
        lt_of_le_of_lt hz2.1 hzI.2
      rw [div_lt_div_iff_of_pos_right h2M] at this
      exact_mod_cast this
    have h2 : (j : ℝ) < (dyadicFlipNat M (dyadicFlipNat M j) : ℝ) + 1 := by
      have : (j : ℝ) / (2 : ℝ) ^ M < ((dyadicFlipNat M (dyadicFlipNat M j) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M :=
        lt_of_le_of_lt hzI.1 hz2.2
      rw [div_lt_div_iff_of_pos_right h2M] at this
      exact_mod_cast this
    have h1' : dyadicFlipNat M (dyadicFlipNat M j) < j + 1 := by exact_mod_cast h1
    have h2' : j < dyadicFlipNat M (dyadicFlipNat M j) + 1 := by exact_mod_cast h2
    omega
  constructor
  · intro h
    have := hfwd j (bitFlip x) (bitFlip_mem_unitDom hx) h
    rwa [bitFlip_involutive hx] at this
  · intro h
    have := hfwd (dyadicFlipNat M j) x hx h
    rwa [hinv] at this

/-- **Exact Lebesgue Measure Preservation**: `bitFlip` preserves Lebesgue measure on `[0, 1)`. -/
theorem bitFlip_measurePreserving :
    MeasurePreserving bitFlip (volume.restrict (Set.Ico (0 : ℝ) 1))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  refine ⟨measurable_bitFlip, ?_⟩
  set μ := (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)
  have hfin_μ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  have hfin_map : IsFiniteMeasure (μ.map bitFlip) := Measure.isFiniteMeasure_map μ bitFlip
  -- Step 1: equality on dyadic cells `[j/2^M, (j+1)/2^M)`.
  have hcell : ∀ (M j : ℕ), j < 2 ^ M →
      (μ.map bitFlip) (Set.Ico ((j : ℝ) / (2 : ℝ) ^ M) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)) =
        ENNReal.ofReal ((2 : ℝ) ^ M)⁻¹ := by
    intro M j hj
    rw [Measure.map_apply measurable_bitFlip measurableSet_Ico,
      Measure.restrict_apply (measurableSet_Ico.preimage measurable_bitFlip)]
    have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    set I' := Set.Ico ((dyadicFlipNat M j : ℝ) / (2 : ℝ) ^ M)
      (((dyadicFlipNat M j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)
    have hI'_sub : I' ⊆ Set.Ico (0 : ℝ) 1 := by
      intro x hx
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) h2M.le) hx.1, lt_of_lt_of_le hx.2 ?_⟩
      rw [div_le_one h2M]
      have : dyadicFlipNat M j + 1 ≤ 2 ^ M := dyadicFlipNat_lt
      exact_mod_cast this
    have hae : ((bitFlip ⁻¹' Set.Ico ((j : ℝ) / (2 : ℝ) ^ M) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) ∩
        Set.Ico (0 : ℝ) 1) : Set ℝ) =ᵐ[volume] I' := by
      filter_upwards [compl_mem_ae_iff.mpr triadicDyadics_volume_zero] with x hxC
      have hxC' : x ∉ triadicDyadics := hxC
      apply propext
      change (bitFlip x ∈ Set.Ico ((j : ℝ) / (2 : ℝ) ^ M) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) ∧
        x ∈ Set.Ico (0 : ℝ) 1) ↔ x ∈ I'
      constructor
      · rintro ⟨h1, h2⟩
        exact (bitFlip_mem_dyadicCell_iff hj ⟨h2, hxC'⟩).mp h1
      · intro h1
        have h2 := hI'_sub h1
        exact ⟨(bitFlip_mem_dyadicCell_iff hj ⟨h2, hxC'⟩).mpr h1, h2⟩
    rw [measure_congr hae, Real.volume_Ico]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left, one_div]
  -- Step 2: equality on `[0, k / 2^M)` for all `k ≤ 2^M`.
  have hprefix : ∀ (M k : ℕ), k ≤ 2 ^ M →
      (μ.map bitFlip) (Set.Ico (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ M)) =
        ENNReal.ofReal ((k : ℝ) / (2 : ℝ) ^ M) := by
    intro M k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hklt : k < 2 ^ M := by omega
      have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have hunion : Set.Ico (0 : ℝ) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) =
          Set.Ico (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ M) ∪
          Set.Ico ((k : ℝ) / (2 : ℝ) ^ M) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
        ext x
        simp only [mem_Ico, mem_union]
        have hle1 : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ M := by positivity
        have hle2 : (k : ℝ) / (2 : ℝ) ^ M ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
          rw [div_le_div_iff_of_pos_right h2M]; push_cast; linarith
        constructor
        · rintro ⟨h0, h1⟩
          rcases lt_or_ge x ((k : ℝ) / (2 : ℝ) ^ M) with hlt | hge
          · exact Or.inl ⟨h0, hlt⟩
          · exact Or.inr ⟨hge, h1⟩
        · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
          · exact ⟨h0, lt_of_lt_of_le h1 hle2⟩
          · exact ⟨le_trans hle1 h0, h1⟩
      have hdisj : Disjoint (Set.Ico (0 : ℝ) ((k : ℝ) / (2 : ℝ) ^ M))
          (Set.Ico ((k : ℝ) / (2 : ℝ) ^ M) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M)) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.2, hx2.1]
      rw [hunion, measure_union hdisj measurableSet_Ico, ih (by omega), hcell M k hklt,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [Nat.cast_add, Nat.cast_one, add_div, one_div]
  -- Step 3: equality on `[0, t)` for all `t ∈ [0, 1]`.
  have hIco : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (μ.map bitFlip) (Set.Ico (0 : ℝ) t) = ENNReal.ofReal t := by
    intro t ht0 ht1
    let seq : ℕ → ℝ := fun M => (Nat.floor ((2 : ℝ) ^ M * t) : ℝ) / (2 : ℝ) ^ M
    have hseq_mono : Monotone seq := by
      intro M₁ M₂ hM
      dsimp only [seq]
      have h1 : (0 : ℝ) < (2 : ℝ) ^ M₁ := by positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ M₂ := by positivity
      rw [div_le_div_iff₀ h1 h2]
      have hpow : (2 : ℝ) ^ M₂ = (2 : ℝ) ^ M₁ * (2 : ℝ) ^ (M₂ - M₁) := by
        rw [← pow_add, Nat.add_sub_cancel' hM]
      have hnat : Nat.floor ((2 : ℝ) ^ M₁ * t) * 2 ^ (M₂ - M₁) ≤ Nat.floor ((2 : ℝ) ^ M₂ * t) := by
        rw [Nat.le_floor_iff (by positivity)]
        push_cast
        have hfl := Nat.floor_le (show (0 : ℝ) ≤ (2 : ℝ) ^ M₁ * t by positivity)
        rw [hpow]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (M₂ - M₁)]
      have hcast : ((Nat.floor ((2 : ℝ) ^ M₁ * t) : ℝ) * (2 : ℝ) ^ (M₂ - M₁)) ≤
          (Nat.floor ((2 : ℝ) ^ M₂ * t) : ℝ) := by exact_mod_cast hnat
      have hmul : (Nat.floor ((2 : ℝ) ^ M₁ * t) : ℝ) * (2 : ℝ) ^ M₂ =
          ((Nat.floor ((2 : ℝ) ^ M₁ * t) : ℝ) * (2 : ℝ) ^ (M₂ - M₁)) * (2 : ℝ) ^ M₁ := by
        rw [hpow]; ring
      nlinarith
    have hseq_le : ∀ M, seq M ≤ t := fun M => by
      dsimp only [seq]
      have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      rw [div_le_iff₀ h2M]
      linarith [Nat.floor_le (mul_nonneg h2M.le ht0)]
    have hseq_k : ∀ M, Nat.floor ((2 : ℝ) ^ M * t) ≤ 2 ^ M := fun M => by
      have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have : (Nat.floor ((2 : ℝ) ^ M * t) : ℝ) ≤ (2 : ℝ) ^ M := by
        have := Nat.floor_le (show (0 : ℝ) ≤ (2 : ℝ) ^ M * t by positivity)
        nlinarith
      exact_mod_cast this
    have hunion : Set.Ico (0 : ℝ) t = ⋃ M : ℕ, Set.Ico (0 : ℝ) (seq M) := by
      ext x
      simp only [mem_Ico, mem_iUnion]
      constructor
      · rintro ⟨hx0, hxt⟩
        have hpos : 0 < t - x := by linarith
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hpos (show (2 : ℝ)⁻¹ < 1 by norm_num)
        refine ⟨M, hx0, ?_⟩
        dsimp only [seq]
        have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
        rw [lt_div_iff₀ h2M]
        have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ M * t)
        rw [inv_pow] at hM
        have h1 : 1 < (t - x) * (2 : ℝ) ^ M := by
          have := mul_lt_mul_of_pos_right hM h2M
          rwa [inv_mul_cancel₀ h2M.ne'] at this
        linarith
      · rintro ⟨M, hx0, hxM⟩
        exact ⟨hx0, lt_of_lt_of_le hxM (hseq_le M)⟩
    have hset_mono : Monotone (fun M => Set.Ico (0 : ℝ) (seq M)) :=
      fun _ _ h => Set.Ico_subset_Ico_right (hseq_mono h)
    rw [hunion, hset_mono.measure_iUnion]
    have hval : ∀ M, (μ.map bitFlip) (Set.Ico (0 : ℝ) (seq M)) = ENNReal.ofReal (seq M) :=
      fun M => hprefix M (Nat.floor ((2 : ℝ) ^ M * t)) (hseq_k M)
    simp_rw [hval]
    apply le_antisymm
    · exact iSup_le fun M => ENNReal.ofReal_le_ofReal (hseq_le M)
    · -- `seq M → t` so `ENNReal.ofReal t ≤ ⨆ M, ENNReal.ofReal (seq M)`.
      have htend : Tendsto (fun M => ENNReal.ofReal (seq M)) atTop (𝓝 (ENNReal.ofReal t)) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun M : ℕ => t - (2 : ℝ)⁻¹ ^ M) (h := fun _ : ℕ => t) ?_ tendsto_const_nhds ?_ hseq_le
        · have h0 : Tendsto (fun M : ℕ => (2 : ℝ)⁻¹ ^ M) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa using tendsto_const_nhds.sub h0
        · intro M
          dsimp only [seq]
          have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
          have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ M * t)
          rw [inv_pow, le_div_iff₀ h2M]
          have : (t - ((2 : ℝ) ^ M)⁻¹) * (2 : ℝ) ^ M = (2 : ℝ) ^ M * t - 1 := by
            field_simp [h2M.ne']
          linarith
      exact le_of_tendsto htend (Eventually.of_forall fun M => le_iSup (fun n => ENNReal.ofReal (seq n)) M)
  -- Step 4: `(μ.map bitFlip)` is supported on `[0, 1)`, so it agrees with `μ` on all `Ico a b`.
  have hsupp : (μ.map bitFlip) (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_bitFlip measurableSet_Ico.compl,
      Measure.restrict_apply (measurableSet_Ico.compl.preimage measurable_bitFlip)]
    refine measure_mono_null ?_ triadicDyadics_volume_zero
    intro x ⟨hnot, hxI⟩
    by_contra hxC
    exact hnot (bitFlip_mem_unitDom ⟨hxI, hxC⟩).1
  have hIco_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (μ.map bitFlip) (Set.Ico a b) = ENNReal.ofReal (b - a) := by
    intro a b ha hab hb
    have hunion : Set.Ico (0 : ℝ) b = Set.Ico (0 : ℝ) a ∪ Set.Ico a b :=
      (Set.Ico_union_Ico_eq_Ico ha hab).symm
    have hdisj : Disjoint (Set.Ico (0 : ℝ) a) (Set.Ico a b) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h2.1 h1.2
    have hsum := measure_union (μ := μ.map bitFlip) hdisj measurableSet_Ico
    rw [← hunion, hIco b (le_trans ha hab) hb, hIco a ha (le_trans hab hb)] at hsum
    have hadd : ENNReal.ofReal b = ENNReal.ofReal a + ENNReal.ofReal (b - a) := by
      rw [← ENNReal.ofReal_add ha (by linarith)]; congr 1; ring
    rw [hadd] at hsum
    exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsum).symm
  refine Measure.ext_of_Ico _ _ fun a b hab => ?_
  have hmap_eq : (μ.map bitFlip) (Set.Ico a b) = (μ.map bitFlip) (Set.Ico a b ∩ Set.Ico (0 : ℝ) 1) := by
    have h1 := measure_inter_add_sdiff (μ := μ.map bitFlip) (Set.Ico a b)
      (measurableSet_Ico : MeasurableSet (Set.Ico (0 : ℝ) 1))
    have hnull : (μ.map bitFlip) (Set.Ico a b \ Set.Ico (0 : ℝ) 1) = 0 :=
      measure_mono_null (fun x hx => hx.2) hsupp
    rw [hnull, add_zero] at h1
    exact h1.symm
  rw [hmap_eq, Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ico]
  rcases le_or_gt (min b 1) (max a 0) with hle | hlt
  · rw [Set.Ico_eq_empty_of_le hle, measure_empty, measure_empty]
  · rw [hIco_sub (max a 0) (min b 1) (le_max_right a 0) hlt.le (min_le_right b 1), Real.volume_Ico]

/-- `1 - bitFlip` also preserves Lebesgue measure on `[0, 1)`. -/
theorem one_sub_bitFlip_measurePreserving :
    MeasurePreserving (fun x => 1 - bitFlip x) (volume.restrict (Set.Ico (0 : ℝ) 1))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have href : MeasurePreserving (fun x : ℝ => 1 - x)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    refine ⟨measurable_const.sub measurable_id, ?_⟩
    have hfin : IsFiniteMeasure ((volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun x : ℝ => 1 - x)) := by
      have hfin0 : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
        ⟨by simp [Real.volume_Ico]⟩
      exact Measure.isFiniteMeasure_map _ _
    have hmeas_ref : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
    refine Measure.ext_of_Ico _ _ fun a b hab => ?_
    rw [Measure.map_apply hmeas_ref measurableSet_Ico,
      Measure.restrict_apply (measurableSet_Ico.preimage hmeas_ref),
      Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ico]
    have hpre : ((fun x : ℝ => 1 - x) ⁻¹' Set.Ico a b ∩ Set.Ico (0 : ℝ) 1) =ᵐ[volume]
        Set.Ioo (max (1 - b) 0) (min (1 - a) 1) := by
      have hnull : volume ({0, 1, 1 - a, 1 - b} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      have hne0 : x ≠ 0 := fun h => hx (by simp [h])
      have hne1 : x ≠ 1 := fun h => hx (by simp [h])
      have hnea : x ≠ 1 - a := fun h => hx (by simp [h])
      have hneb : x ≠ 1 - b := fun h => hx (by simp [h])
      apply propext
      simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_Ioo, max_lt_iff, lt_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨⟨by linarith, lt_of_le_of_ne h3 hne0.symm⟩,
          ⟨lt_of_le_of_ne (by linarith) hnea, h4⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨h2.le, h4⟩⟩
    rw [measure_congr hpre, Real.volume_Ioo, Real.volume_Ico]
    congr 1
    have h1 : min (1 - a) 1 = 1 - max a 0 := by
      rcases le_total a 0 with h | h
      · rw [max_eq_right h, min_eq_right (by linarith)]; ring
      · rw [max_eq_left h, min_eq_left (by linarith)]
    have h2 : max (1 - b) 0 = 1 - min b 1 := by
      rcases le_total b 1 with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]; ring
    rw [h1, h2]; ring
  exact href.comp bitFlip_measurePreserving

/-! ## Section 4: Boundary-3-AP Exclusion & 5-AP-Freeness of `bitFlip` -/

/-- Left-boundary 3-AP exclusion (both increasing and decreasing simultaneously by scale
induction on `N` with `1 ≤ 2^N * d`): NO monotone 3-AP in `unitDom` satisfies `u₀ ≤ d`. -/
private theorem continuous_bitflip_left_boundary_3ap_free :
    ∀ (N : ℕ) (u₀ d : ℝ), 0 < d → 1 ≤ (2 : ℝ) ^ N * d →
      u₀ ∈ unitDom → u₀ + d ∈ unitDom → u₀ + 2 * d ∈ unitDom → u₀ ≤ d →
      ¬ ((bitFlip u₀ < bitFlip (u₀ + d) ∧ bitFlip (u₀ + d) < bitFlip (u₀ + 2 * d)) ∨
         (bitFlip (u₀ + 2 * d) < bitFlip (u₀ + d) ∧ bitFlip (u₀ + d) < bitFlip u₀)) := by
  intro N
  induction N with
  | zero =>
    intro u₀ d hd h1 hu0 _ hu2 _
    simp only [pow_zero, one_mul] at h1
    linarith [hu0.1.1, hu2.1.2]
  | succ N ih =>
    intro u₀ d hd h1 hu0 hu1 hu2 hbd hmono
    have hpow_step : 1 ≤ (2 : ℝ) ^ N * (2 * d) := by
      rw [pow_succ'] at h1; linarith
    rcases hmono with ⟨h01, h12⟩ | ⟨h21, h10⟩
    · -- Strictly increasing: `h u₀ < h u₁ < h u₂` with `u₀ ≤ d` and `u₂ < 1`.
      by_cases h2_half : u₀ + 2 * d < 1 / 2
      · -- All three in `[0, 1/2)`: doubling flips to strictly decreasing!
        have h0_half : u₀ < 1 / 2 := by linarith
        have h1_half : u₀ + d < 1 / 2 := by linarith
        rw [bitFlip_func_eq_left hu0.1.1 h0_half, bitFlip_func_eq_left hu1.1.1 h1_half] at h01
        rw [bitFlip_func_eq_left hu1.1.1 h1_half, bitFlip_func_eq_left hu2.1.1 h2_half] at h12
        have h2u0 := unitDom_two_mul hu0 h0_half
        have h2u1 := unitDom_two_mul hu1 h1_half
        have h2u2 := unitDom_two_mul hu2 h2_half
        refine ih (2 * u₀) (2 * d) (by linarith) hpow_step h2u0
          (by convert h2u1 using 1; ring) (by convert h2u2 using 1; ring) (by linarith) (Or.inr ⟨?_, ?_⟩)
        · convert (show bitFlip (2 * (u₀ + 2 * d)) < bitFlip (2 * (u₀ + d)) by linarith) using 2 <;> ring
        · convert (show bitFlip (2 * (u₀ + d)) < bitFlip (2 * u₀) by linarith) using 2
          ring
      · push Not at h2_half
        by_cases h0_half : 1 / 2 ≤ u₀
        · -- `u₀ ≥ 1/2` and `u₀ ≤ d` forces `u₀ + 2d ≥ 3/2 > 1`.
          linarith [hu2.1.2]
        · push Not at h0_half
          by_cases h1_half : 1 / 2 ≤ u₀ + d
          · -- `u₀ < 1/2 ≤ u₁ < u₂ < 1`: since `u₁ ≠ 1/2`, `u₁ > 1/2`, so `2d > 1/2`.
            have hu1_gt : 1 / 2 < u₀ + d := lt_of_le_of_ne h1_half (unitDom_ne_half hu1).symm
            have h2d_gt : 1 / 2 < 2 * d := by linarith
            rw [bitFlip_func_eq_right h1_half hu1.1.2,
              bitFlip_func_eq_right h2_half hu2.1.2] at h12
            set w₁ := 2 * (u₀ + d) - 1
            set w₂ := 2 * (u₀ + 2 * d) - 1
            have hw1 : w₁ ∈ unitDom := unitDom_two_mul_sub_one hu1 h1_half
            have hw2 : w₂ ∈ unitDom := unitDom_two_mul_sub_one hu2 h2_half
            have hw1_lt : w₁ < 1 / 2 := by dsimp only [w₁, w₂]; linarith [hw2.1.2]
            have hw2_ge : 1 / 2 ≤ w₂ := by dsimp only [w₁, w₂]; linarith [hw1.1.1]
            have hlt1 := bitFlip_lt_half_of_lt_half hw1 hw1_lt
            have hge2 := half_le_bitFlip_of_half_le hw2 hw2_ge
            linarith
          · -- `u₀ < u₁ < 1/2 ≤ u₂ < 1`: set `w₀ = 2 u₀`, `w₁ = 2 u₁`.
            push Not at h1_half
            rw [bitFlip_func_eq_left hu0.1.1 h0_half,
              bitFlip_func_eq_left hu1.1.1 h1_half] at h01
            set w₀ := 2 * u₀
            set w₁ := 2 * (u₀ + d)
            have hw0 : w₀ ∈ unitDom := unitDom_two_mul hu0 h0_half
            have hw1 : w₁ ∈ unitDom := unitDom_two_mul hu1 h1_half
            by_cases hw0_half : 1 / 2 ≤ w₀
            · have hw0_gt : 1 / 2 < w₀ := lt_of_le_of_ne hw0_half (unitDom_ne_half hw0).symm
              have : 1 < w₁ := by dsimp only [w₀, w₁] at hw0_gt ⊢; linarith
              linarith [hw1.1.2]
            · push Not at hw0_half
              by_cases hw1_half : 1 / 2 ≤ w₁
              · have hlt0 := bitFlip_lt_half_of_lt_half hw0 hw0_half
                have hge1 := half_le_bitFlip_of_half_le hw1 hw1_half
                linarith
              · push Not at hw1_half
                have : 1 / 2 < 2 * d := by dsimp only [w₁] at hw1_half; linarith
                have : 1 / 2 < w₁ := by dsimp only [w₁]; linarith [hu0.1.1]
                linarith
    · -- Strictly decreasing: `h u₀ > h u₁ > h u₂` with `u₀ ≤ d` and `u₂ < 1`.
      by_cases h0_half : 1 / 2 ≤ u₀
      · linarith [hu2.1.2]
      · push Not at h0_half
        by_cases h2_half : 1 / 2 ≤ u₀ + 2 * d
        · have hlt0 := bitFlip_lt_half_of_lt_half hu0 h0_half
          have hge2 := half_le_bitFlip_of_half_le hu2 h2_half
          linarith
        · push Not at h2_half
          have h1_half : u₀ + d < 1 / 2 := by linarith
          rw [bitFlip_func_eq_left hu0.1.1 h0_half, bitFlip_func_eq_left hu1.1.1 h1_half] at h10
          rw [bitFlip_func_eq_left hu1.1.1 h1_half, bitFlip_func_eq_left hu2.1.1 h2_half] at h21
          have h2u0 := unitDom_two_mul hu0 h0_half
          have h2u1 := unitDom_two_mul hu1 h1_half
          have h2u2 := unitDom_two_mul hu2 h2_half
          refine ih (2 * u₀) (2 * d) (by linarith) hpow_step h2u0
            (by convert h2u1 using 1; ring) (by convert h2u2 using 1; ring) (by linarith) (Or.inl ⟨?_, ?_⟩)
          · convert (show bitFlip (2 * u₀) < bitFlip (2 * (u₀ + d)) by linarith) using 2
            ring
          · convert (show bitFlip (2 * (u₀ + d)) < bitFlip (2 * (u₀ + 2 * d)) by linarith) using 2 <;> ring

/-- **Universal Boundary-3-AP Exclusion Lemma (Both Directions & Both Boundaries!)**:
In `bitFlip` on `unitDom`, there is NO monotone 3-AP `(u₀, u₀ + d, u₀ + 2d)` (increasing OR
decreasing) starting within one step of `0` (`u₀ ≤ d`) OR ending within one step of `1`
(`1 - (u₀ + 2d) ≤ d`). -/
theorem continuous_bitflip_boundary_3ap_free {u₀ d : ℝ} (hd : 0 < d)
    (hu0 : u₀ ∈ unitDom) (hu1 : u₀ + d ∈ unitDom) (hu2 : u₀ + 2 * d ∈ unitDom)
    (hbd : u₀ ≤ d ∨ 1 - (u₀ + 2 * d) ≤ d) :
    ¬ ((bitFlip u₀ < bitFlip (u₀ + d) ∧ bitFlip (u₀ + d) < bitFlip (u₀ + 2 * d)) ∨
       (bitFlip (u₀ + 2 * d) < bitFlip (u₀ + d) ∧ bitFlip (u₀ + d) < bitFlip u₀)) := by
  have hexN : ∃ N : ℕ, 1 ≤ (2 : ℝ) ^ N * d := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine ⟨N, ?_⟩
    rw [inv_pow] at hN
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have := mul_lt_mul_of_pos_left hN h2N
    rw [mul_inv_cancel₀ h2N.ne'] at this
    linarith
  obtain ⟨N, hN⟩ := hexN
  rcases hbd with hleft | hright
  · exact continuous_bitflip_left_boundary_3ap_free N u₀ d hd hN hu0 hu1 hu2 hleft
  · -- Right boundary reduces to left boundary via `x ↦ 1 - x` and `bitFlip (1 - x) = 1 - bitFlip x`.
    intro hmono
    set v₀ := 1 - (u₀ + 2 * d)
    have hv0 : v₀ ∈ unitDom := unitDom_one_sub hu2
    have hv1 : v₀ + d ∈ unitDom := by
      have : v₀ + d = 1 - (u₀ + d) := by dsimp only [v₀]; ring
      rw [this]; exact unitDom_one_sub hu1
    have hv2 : v₀ + 2 * d ∈ unitDom := by
      have : v₀ + 2 * d = 1 - u₀ := by dsimp only [v₀]; ring
      rw [this]; exact unitDom_one_sub hu0
    have he0 : bitFlip v₀ = 1 - bitFlip (u₀ + 2 * d) := bitFlip_one_sub hu2
    have he1 : bitFlip (v₀ + d) = 1 - bitFlip (u₀ + d) := by
      rw [show v₀ + d = 1 - (u₀ + d) by dsimp only [v₀]; ring, bitFlip_one_sub hu1]
    have he2 : bitFlip (v₀ + 2 * d) = 1 - bitFlip u₀ := by
      rw [show v₀ + 2 * d = 1 - u₀ by dsimp only [v₀]; ring, bitFlip_one_sub hu0]
    refine continuous_bitflip_left_boundary_3ap_free N v₀ d hd hN hv0 hv1 hv2 hright ?_
    rcases hmono with ⟨h01, h12⟩ | ⟨h21, h10⟩
    · exact Or.inl ⟨by linarith [he0, he1, he2], by linarith [he0, he1, he2]⟩
    · exact Or.inr ⟨by linarith [he0, he1, he2], by linarith [he0, he1, he2]⟩

/-- **Theorem 1 (`continuous_bitflip_five_ap_free`)**:
The alternating-bit-flip involution `bitFlip` (`h(x) = x ⊕ 1/3`) has ZERO monotone 5-APs on
`unitDom = [0, 1) \ ⅓ℤ[1/2]` (for ALL real `x₀` and ALL real `d > 0`). -/
theorem continuous_bitflip_five_ap_free : ¬ MonotoneContAP bitFlip unitDom 5 := by
  have haux : ∀ (N : ℕ) (x₀ d : ℝ), 0 < d → 1 ≤ (2 : ℝ) ^ N * d →
      (∀ i : Fin 5, x₀ + (i.1 : ℝ) * d ∈ unitDom) →
      ¬ ((∀ i j : Fin 5, i < j → bitFlip (x₀ + (i.1 : ℝ) * d) < bitFlip (x₀ + (j.1 : ℝ) * d)) ∨
         (∀ i j : Fin 5, i < j → bitFlip (x₀ + (j.1 : ℝ) * d) < bitFlip (x₀ + (i.1 : ℝ) * d))) := by
    intro N
    induction N with
    | zero =>
      intro x₀ d hd h1 hmem _
      simp only [pow_zero, one_mul] at h1
      have h0 := (hmem ⟨0, by omega⟩).1.1
      have h4 := (hmem ⟨4, by omega⟩).1.2
      simp only [Nat.cast_zero, zero_mul, add_zero] at h0
      norm_num at h4
      linarith
    | succ N ih =>
      intro x₀ d hd h1 hmem hmono
      have hpow_step : 1 ≤ (2 : ℝ) ^ N * (2 * d) := by rw [pow_succ'] at h1; linarith
      have hm0 := hmem ⟨0, by omega⟩; simp only [Nat.cast_zero, zero_mul, add_zero] at hm0
      have hm1 := hmem ⟨1, by omega⟩; simp only [Nat.cast_one, one_mul] at hm1
      have hm2 := hmem ⟨2, by omega⟩; simp only [Nat.cast_ofNat] at hm2
      have hm3 := hmem ⟨3, by omega⟩; simp only [Nat.cast_ofNat] at hm3
      have hm4 := hmem ⟨4, by omega⟩; simp only [Nat.cast_ofNat] at hm4
      by_cases h4_lt : x₀ + 4 * d < 1 / 2
      · -- All 5 terms in `[0, 1/2)`: double and flip monotonicity.
        refine ih (2 * x₀) (2 * d) (by linarith) hpow_step (fun i => ?_) ?_
        · have hi := hmem i
          have hlt : x₀ + (i.1 : ℝ) * d < 1 / 2 := by
            have : (i.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i.2
            nlinarith
          have h2i := unitDom_two_mul hi hlt
          convert h2i using 1; ring
        · rcases hmono with hinc | hdec
          · refine Or.inr fun i j hij => ?_
            have hlt_i : x₀ + (i.1 : ℝ) * d < 1 / 2 := by
              have : (i.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i.2
              nlinarith
            have hlt_j : x₀ + (j.1 : ℝ) * d < 1 / 2 := by
              have : (j.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ j.2
              nlinarith
            have h := hinc i j hij
            rw [bitFlip_func_eq_left (hmem i).1.1 hlt_i,
              bitFlip_func_eq_left (hmem j).1.1 hlt_j] at h
            have h' : bitFlip (2 * (x₀ + (j.1 : ℝ) * d)) < bitFlip (2 * (x₀ + (i.1 : ℝ) * d)) := by
              linarith
            convert h' using 2 <;> ring
          · refine Or.inl fun i j hij => ?_
            have hlt_i : x₀ + (i.1 : ℝ) * d < 1 / 2 := by
              have : (i.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i.2
              nlinarith
            have hlt_j : x₀ + (j.1 : ℝ) * d < 1 / 2 := by
              have : (j.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ j.2
              nlinarith
            have h := hdec i j hij
            rw [bitFlip_func_eq_left (hmem i).1.1 hlt_i,
              bitFlip_func_eq_left (hmem j).1.1 hlt_j] at h
            have h' : bitFlip (2 * (x₀ + (i.1 : ℝ) * d)) < bitFlip (2 * (x₀ + (j.1 : ℝ) * d)) := by
              linarith
            convert h' using 2 <;> ring
      · push Not at h4_lt
        by_cases h0_ge : 1 / 2 ≤ x₀
        · -- All 5 terms in `[1/2, 1)`: apply `2x - 1` and flip monotonicity.
          refine ih (2 * x₀ - 1) (2 * d) (by linarith) hpow_step (fun i => ?_) ?_
          · have hi := hmem i
            have hge : 1 / 2 ≤ x₀ + (i.1 : ℝ) * d := by nlinarith
            have h2i := unitDom_two_mul_sub_one hi hge
            convert h2i using 1; ring
          · rcases hmono with hinc | hdec
            · refine Or.inr fun i j hij => ?_
              have hge_i : 1 / 2 ≤ x₀ + (i.1 : ℝ) * d := by nlinarith
              have hge_j : 1 / 2 ≤ x₀ + (j.1 : ℝ) * d := by nlinarith
              have h := hinc i j hij
              rw [bitFlip_func_eq_right hge_i (hmem i).1.2,
                bitFlip_func_eq_right hge_j (hmem j).1.2] at h
              have h' : bitFlip (2 * (x₀ + (j.1 : ℝ) * d) - 1) <
                  bitFlip (2 * (x₀ + (i.1 : ℝ) * d) - 1) := by linarith
              convert h' using 2 <;> ring
            · refine Or.inl fun i j hij => ?_
              have hge_i : 1 / 2 ≤ x₀ + (i.1 : ℝ) * d := by nlinarith
              have hge_j : 1 / 2 ≤ x₀ + (j.1 : ℝ) * d := by nlinarith
              have h := hdec i j hij
              rw [bitFlip_func_eq_right hge_i (hmem i).1.2,
                bitFlip_func_eq_right hge_j (hmem j).1.2] at h
              have h' : bitFlip (2 * (x₀ + (i.1 : ℝ) * d) - 1) <
                  bitFlip (2 * (x₀ + (j.1 : ℝ) * d) - 1) := by linarith
              convert h' using 2 <;> ring
        · -- Crossing `1/2`: `x₀ < 1/2 ≤ x₀ + 4d`. Must be increasing!
          push Not at h0_ge
          have hinc : ∀ i j : Fin 5, i < j →
              bitFlip (x₀ + (i.1 : ℝ) * d) < bitFlip (x₀ + (j.1 : ℝ) * d) := by
            rcases hmono with hinc | hdec
            · exact hinc
            · exfalso
              have h04 := hdec ⟨0, by omega⟩ ⟨4, by omega⟩ (by decide)
              simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat] at h04
              have hlt0 := bitFlip_lt_half_of_lt_half hm0 h0_ge
              have hge4 := half_le_bitFlip_of_half_le hm4 h4_lt
              linarith
          by_cases h2_ge : 1 / 2 ≤ x₀ + 2 * d
          · -- At least 3 terms `≥ 1/2`: split on whether `x₁ < 1/2` or `x₁ ≥ 1/2`.
            by_cases h1_ge : 1 / 2 ≤ x₀ + d
            · -- `x₀ < 1/2 ≤ x₁ < x₂ < x₃`: map `(x₁, x₂, x₃)` by `2x - 1`.
              have hu0 := unitDom_two_mul_sub_one hm1 h1_ge
              have hu1 := unitDom_two_mul_sub_one hm2 h2_ge
              have hu2 := unitDom_two_mul_sub_one hm3 (by linarith)
              have h12 := hinc ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
              have h23 := hinc ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide)
              simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h12 h23
              rw [bitFlip_func_eq_right h1_ge hm1.1.2,
                bitFlip_func_eq_right h2_ge hm2.1.2] at h12
              rw [bitFlip_func_eq_right h2_ge hm2.1.2,
                bitFlip_func_eq_right (by linarith) hm3.1.2] at h23
              refine continuous_bitflip_boundary_3ap_free (u₀ := 2 * (x₀ + d) - 1) (d := 2 * d)
                (by linarith) hu0 (by convert hu1 using 1; ring) (by convert hu2 using 1; ring)
                (Or.inl (by linarith)) (Or.inr ⟨?_, ?_⟩)
              · convert (show bitFlip (2 * (x₀ + 3 * d) - 1) < bitFlip (2 * (x₀ + 2 * d) - 1) by linarith) using 2 <;> ring
              · convert (show bitFlip (2 * (x₀ + 2 * d) - 1) < bitFlip (2 * (x₀ + d) - 1) by linarith) using 2
                ring
            · -- `x₁ < 1/2 ≤ x₂ < x₃ < x₄`: map `(x₂, x₃, x₄)` by `2x - 1`.
              push Not at h1_ge
              have hu0 := unitDom_two_mul_sub_one hm2 h2_ge
              have hu1 := unitDom_two_mul_sub_one hm3 (by linarith)
              have hu2 := unitDom_two_mul_sub_one hm4 h4_lt
              have h23 := hinc ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide)
              have h34 := hinc ⟨3, by omega⟩ ⟨4, by omega⟩ (by decide)
              simp only [Nat.cast_ofNat] at h23 h34
              rw [bitFlip_func_eq_right h2_ge hm2.1.2,
                bitFlip_func_eq_right (by linarith) hm3.1.2] at h23
              rw [bitFlip_func_eq_right (by linarith) hm3.1.2,
                bitFlip_func_eq_right h4_lt hm4.1.2] at h34
              refine continuous_bitflip_boundary_3ap_free (u₀ := 2 * (x₀ + 2 * d) - 1) (d := 2 * d)
                (by linarith) hu0 (by convert hu1 using 1; ring) (by convert hu2 using 1; ring)
                (Or.inl (by linarith)) (Or.inr ⟨?_, ?_⟩)
              · convert (show bitFlip (2 * (x₀ + 4 * d) - 1) < bitFlip (2 * (x₀ + 3 * d) - 1) by linarith) using 2 <;> ring
              · convert (show bitFlip (2 * (x₀ + 3 * d) - 1) < bitFlip (2 * (x₀ + 2 * d) - 1) by linarith) using 2
                ring
          · -- At least 3 terms `< 1/2`: split on whether `x₃ < 1/2` or `x₃ ≥ 1/2`.
            push Not at h2_ge
            by_cases h3_lt : x₀ + 3 * d < 1 / 2
            · -- `x₁ < x₂ < x₃ < 1/2 ≤ x₄`: map `(x₁, x₂, x₃)` by `2x`.
              have hu0 := unitDom_two_mul hm1 (by linarith)
              have hu1 := unitDom_two_mul hm2 h2_ge
              have hu2 := unitDom_two_mul hm3 h3_lt
              have h12 := hinc ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
              have h23 := hinc ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide)
              simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h12 h23
              rw [bitFlip_func_eq_left hm1.1.1 (by linarith),
                bitFlip_func_eq_left hm2.1.1 h2_ge] at h12
              rw [bitFlip_func_eq_left hm2.1.1 h2_ge,
                bitFlip_func_eq_left hm3.1.1 h3_lt] at h23
              refine continuous_bitflip_boundary_3ap_free (u₀ := 2 * (x₀ + d)) (d := 2 * d)
                (by linarith) hu0 (by convert hu1 using 1; ring) (by convert hu2 using 1; ring)
                (Or.inr (by linarith)) (Or.inr ⟨?_, ?_⟩)
              · convert (show bitFlip (2 * (x₀ + 3 * d)) < bitFlip (2 * (x₀ + 2 * d)) by linarith) using 2 <;> ring
              · convert (show bitFlip (2 * (x₀ + 2 * d)) < bitFlip (2 * (x₀ + d)) by linarith) using 2
                ring
            · -- `x₀ < x₁ < x₂ < 1/2 ≤ x₃`: map `(x₀, x₁, x₂)` by `2x`.
              push Not at h3_lt
              have hu0 := unitDom_two_mul hm0 h0_ge
              have hu1 := unitDom_two_mul hm1 (by linarith)
              have hu2 := unitDom_two_mul hm2 h2_ge
              have h01 := hinc ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide)
              have h12 := hinc ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
              simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
                Nat.cast_ofNat] at h01 h12
              rw [bitFlip_func_eq_left hm0.1.1 h0_ge,
                bitFlip_func_eq_left hm1.1.1 (by linarith)] at h01
              rw [bitFlip_func_eq_left hm1.1.1 (by linarith),
                bitFlip_func_eq_left hm2.1.1 h2_ge] at h12
              refine continuous_bitflip_boundary_3ap_free (u₀ := 2 * x₀) (d := 2 * d)
                (by linarith) hu0 (by convert hu1 using 1; ring) (by convert hu2 using 1; ring)
                (Or.inr (by linarith)) (Or.inr ⟨?_, ?_⟩)
              · convert (show bitFlip (2 * (x₀ + 2 * d)) < bitFlip (2 * (x₀ + d)) by linarith) using 2 <;> ring
              · convert (show bitFlip (2 * (x₀ + d)) < bitFlip (2 * x₀) by linarith) using 2
                ring
  rintro ⟨x₀, d, hd, hmem, hmono⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have h1 : 1 ≤ (2 : ℝ) ^ N * d := by
    rw [inv_pow] at hN
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have := mul_lt_mul_of_pos_left hN h2N
    rw [mul_inv_cancel₀ h2N.ne'] at this
    linarith
  exact haux N x₀ d hd h1 hmem hmono

/-! ## Section 5: Affine Shell Framework, Midpoint Crossing Wall & Sharp Half-Length Wall -/

/-- An affine-rescaled shell mapping `J = [domA, domA + len)` onto `[imgA, imgA + len)` using
either `bitFlip` (`flip = false`) or `1 - bitFlip` (`flip = true`). -/
structure Shell where
  domA : ℝ
  imgA : ℝ
  len : ℝ
  hlen : 0 < len
  flip : Bool

def Shell.dom (s : Shell) : Set ℝ := Set.Ico s.domA (s.domA + s.len)
def Shell.img (s : Shell) : Set ℝ := Set.Ico s.imgA (s.imgA + s.len)
def Shell.excDom (s : Shell) : Set ℝ := {x : ℝ | (x - s.domA) / s.len ∈ triadicDyadics}
def Shell.excImg (s : Shell) : Set ℝ := {y : ℝ | (y - s.imgA) / s.len ∈ triadicDyadics}

noncomputable def Shell.apply (s : Shell) (x : ℝ) : ℝ :=
  s.imgA + s.len * (if s.flip then 1 - bitFlip ((x - s.domA) / s.len) else bitFlip ((x - s.domA) / s.len))

noncomputable def Shell.inv (s : Shell) (y : ℝ) : ℝ :=
  s.domA + s.len * (if s.flip then 1 - bitFlip ((y - s.imgA) / s.len) else bitFlip ((y - s.imgA) / s.len))

theorem Shell.unitDom_of_mem {s : Shell} {x : ℝ} (hx : x ∈ s.dom) (hxc : x ∉ s.excDom) :
    (x - s.domA) / s.len ∈ unitDom := by
  refine ⟨⟨div_nonneg (by linarith [hx.1]) s.hlen.le, (div_lt_one s.hlen).mpr (by linarith [hx.2])⟩, hxc⟩

theorem Shell.apply_mem_img {s : Shell} {x : ℝ} (hx : x ∈ s.dom) (hxc : x ∉ s.excDom) :
    s.apply x ∈ s.img ∧ s.apply x ∉ s.excImg := by
  have hu := s.unitDom_of_mem hx hxc
  have hgu : (if s.flip then 1 - bitFlip ((x - s.domA) / s.len) else bitFlip ((x - s.domA) / s.len)) ∈ unitDom := by
    cases s.flip
    · exact bitFlip_mem_unitDom hu
    · exact one_sub_bitFlip_mem_unitDom hu
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Shell.apply; nlinarith [s.hlen, hgu.1.1]
  · unfold Shell.apply; nlinarith [s.hlen, hgu.1.2]
  · unfold Shell.excImg Shell.apply
    simp only [mem_ofPred_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ s.hlen.ne']
    exact hgu.2

theorem Shell.inv_apply {s : Shell} {x : ℝ} (hx : x ∈ s.dom) (hxc : x ∉ s.excDom) :
    s.inv (s.apply x) = x := by
  have hu := s.unitDom_of_mem hx hxc
  unfold Shell.inv Shell.apply
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ s.hlen.ne']
  cases hfl : s.flip <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [bitFlip_involutive hu]; field_simp [s.hlen.ne']; ring
  · rw [one_sub_bitFlip_involutive hu]; field_simp [s.hlen.ne']; ring

theorem Shell.apply_inv {s : Shell} {y : ℝ} (hy : y ∈ s.img) (hyc : y ∉ s.excImg) :
    s.apply (s.inv y) = y := by
  have hu : (y - s.imgA) / s.len ∈ unitDom :=
    ⟨⟨div_nonneg (by linarith [hy.1]) s.hlen.le, (div_lt_one s.hlen).mpr (by linarith [hy.2])⟩, hyc⟩
  unfold Shell.apply Shell.inv
  simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ s.hlen.ne']
  cases hfl : s.flip <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [bitFlip_involutive hu]; field_simp [s.hlen.ne']; ring
  · rw [one_sub_bitFlip_involutive hu]; field_simp [s.hlen.ne']; ring

theorem Shell.inv_mem_dom {s : Shell} {y : ℝ} (hy : y ∈ s.img) (hyc : y ∉ s.excImg) :
    s.inv y ∈ s.dom ∧ s.inv y ∉ s.excDom := by
  have hu : (y - s.imgA) / s.len ∈ unitDom :=
    ⟨⟨div_nonneg (by linarith [hy.1]) s.hlen.le, (div_lt_one s.hlen).mpr (by linarith [hy.2])⟩, hyc⟩
  have hgu : (if s.flip then 1 - bitFlip ((y - s.imgA) / s.len) else bitFlip ((y - s.imgA) / s.len)) ∈ unitDom := by
    cases s.flip
    · exact bitFlip_mem_unitDom hu
    · exact one_sub_bitFlip_mem_unitDom hu
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Shell.inv; nlinarith [s.hlen, hgu.1.1]
  · unfold Shell.inv; nlinarith [s.hlen, hgu.1.2]
  · unfold Shell.excDom Shell.inv
    simp only [mem_ofPred_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ s.hlen.ne']
    exact hgu.2

/-- Every shell map preserves Lebesgue measure from `volume.restrict s.dom` to
`volume.restrict s.img`. -/
theorem Shell.measurePreserving (s : Shell) :
    MeasurePreserving s.apply (volume.restrict s.dom) (volume.restrict s.img) := by
  -- Decompose `s.apply = affOut ∘ core ∘ affIn`.
  let affIn : ℝ → ℝ := fun x => (x - s.domA) / s.len
  let core : ℝ → ℝ := fun u => if s.flip then 1 - bitFlip u else bitFlip u
  let affOut : ℝ → ℝ := fun u => s.imgA + s.len * u
  have hcore_mp : MeasurePreserving core (volume.restrict (Set.Ico (0 : ℝ) 1))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    cases hfl : s.flip
    · simpa [core, hfl] using bitFlip_measurePreserving
    · simpa [core, hfl] using one_sub_bitFlip_measurePreserving
  have hmeas_in : Measurable affIn := (measurable_id.sub measurable_const).div_const s.len
  have hmeas_out : Measurable affOut := measurable_const.add (measurable_const.mul measurable_id)
  have hmeas_s : Measurable s.apply := hmeas_out.comp (hcore_mp.measurable.comp hmeas_in)
  refine ⟨hmeas_s, ?_⟩
  have hfin_dom : IsFiniteMeasure (volume.restrict s.dom) := ⟨by simp [Shell.dom, Real.volume_Ico]⟩
  have hfin_unit : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ico]⟩
  have hfin_in : IsFiniteMeasure ((volume.restrict s.dom).map affIn) := Measure.isFiniteMeasure_map _ _
  have hfin_out : IsFiniteMeasure ((volume.restrict (Set.Ico (0 : ℝ) 1)).map affOut) :=
    Measure.isFiniteMeasure_map _ _
  have hmap_in : (volume.restrict s.dom).map affIn =
      ENNReal.ofReal s.len • (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    refine Measure.ext_of_Ico _ _ fun a b hab => ?_
    rw [Measure.map_apply hmeas_in measurableSet_Ico,
      Measure.restrict_apply (measurableSet_Ico.preimage hmeas_in),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ico]
    have hpre : affIn ⁻¹' Set.Ico a b ∩ s.dom =
        Set.Ico (max (s.domA + s.len * a) s.domA) (min (s.domA + s.len * b) (s.domA + s.len)) := by
      ext x
      simp only [affIn, Shell.dom, mem_inter_iff, mem_preimage, mem_Ico, max_le_iff, lt_min_iff]
      rw [le_div_iff₀ s.hlen, div_lt_iff₀ s.hlen]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, h3⟩, ⟨by linarith, h4⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨h2, h4⟩⟩
    rw [hpre, Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul s.hlen.le]
    congr 1
    have hmax : max (s.domA + s.len * a) s.domA = s.domA + s.len * max a 0 := by
      rcases le_total a 0 with h | h
      · rw [max_eq_right h, max_eq_right (by nlinarith [s.hlen])]; ring
      · rw [max_eq_left h, max_eq_left (by nlinarith [s.hlen])]
    have hmin : min (s.domA + s.len * b) (s.domA + s.len) = s.domA + s.len * min b 1 := by
      rcases le_total b 1 with h | h
      · rw [min_eq_left h, min_eq_left (by nlinarith [s.hlen])]
      · rw [min_eq_right h, min_eq_right (by nlinarith [s.hlen])]; ring
    rw [hmax, hmin]; ring
  have hmap_core : ((volume.restrict s.dom).map affIn).map core =
      ENNReal.ofReal s.len • (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [hmap_in, Measure.map_smul _ hcore_mp.measurable.aemeasurable, hcore_mp.map_eq]
  have hmap_out : ((volume.restrict (Set.Ico (0 : ℝ) 1))).map affOut =
      ENNReal.ofReal s.len⁻¹ • (volume.restrict s.img) := by
    refine Measure.ext_of_Ico _ _ fun a b hab => ?_
    rw [Measure.map_apply hmeas_out measurableSet_Ico,
      Measure.restrict_apply (measurableSet_Ico.preimage hmeas_out),
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ico]
    simp only [Shell.img, Set.Ico_inter_Ico]
    have hpre : affOut ⁻¹' Set.Ico a b ∩ Set.Ico (0 : ℝ) 1 =
        Set.Ico (max ((a - s.imgA) / s.len) 0) (min ((b - s.imgA) / s.len) 1) := by
      ext x
      simp only [affOut, mem_inter_iff, mem_preimage, mem_Ico, max_le_iff, lt_min_iff]
      rw [div_le_iff₀ s.hlen, lt_div_iff₀ s.hlen]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, h3⟩, ⟨by linarith, h4⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨h2, h4⟩⟩
    rw [hpre, Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (inv_nonneg.mpr s.hlen.le)]
    congr 1
    have hmax : max ((a - s.imgA) / s.len) 0 = (max a s.imgA - s.imgA) / s.len := by
      rcases le_total a s.imgA with h | h
      · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) s.hlen.le)]; simp
      · rw [max_eq_left h, max_eq_left (div_nonneg (by linarith) s.hlen.le)]
    have hmin : min ((b - s.imgA) / s.len) 1 = (min b (s.imgA + s.len) - s.imgA) / s.len := by
      rcases le_total b (s.imgA + s.len) with h | h
      · rw [min_eq_left h, min_eq_left ((div_le_one s.hlen).mpr (by linarith))]
      · rw [min_eq_right h, min_eq_right ((one_le_div s.hlen).mpr (by linarith)),
          add_sub_cancel_left, div_self s.hlen.ne']
    rw [hmax, hmin]; field_simp [s.hlen.ne']; ring
  have hcomp : (volume.restrict s.dom).map s.apply =
      (((volume.restrict s.dom).map affIn).map core).map affOut := by
    rw [Measure.map_map hmeas_out hcore_mp.measurable,
      Measure.map_map (hmeas_out.comp hcore_mp.measurable) hmeas_in]
    rfl
  rw [hcomp, hmap_core, Measure.map_smul _ hmeas_out.aemeasurable, hmap_out, smul_smul,
    ← ENNReal.ofReal_mul s.hlen.le, mul_inv_cancel₀ s.hlen.ne', ENNReal.ofReal_one, one_smul]

/-- **Midpoint Crossing Wall (Both Polarities)**:
- If `s.flip = true` (`1 - h`), NO strictly increasing pair `x₀ < x₁` in `s.dom \ s.excDom`
  can cross the midpoint `m = s.domA + s.len / 2`.
- If `s.flip = false` (`h`), NO strictly decreasing pair `x₀ < x₁` in `s.dom \ s.excDom`
  can cross the midpoint `m = s.domA + s.len / 2`. -/
theorem midpoint_crossing_wall {s : Shell} {x₀ x₁ : ℝ}
    (h0 : x₀ ∈ s.dom) (h0c : x₀ ∉ s.excDom) (h1 : x₁ ∈ s.dom) (h1c : x₁ ∉ s.excDom)
    (hleft : x₀ < s.domA + s.len / 2) (hright : s.domA + s.len / 2 ≤ x₁) :
    (s.flip = true → s.apply x₁ < s.apply x₀) ∧
    (s.flip = false → s.apply x₀ < s.apply x₁) := by
  have hu0 := s.unitDom_of_mem h0 h0c
  have hu1 := s.unitDom_of_mem h1 h1c
  have hlt : (x₀ - s.domA) / s.len < 1 / 2 := by
    rw [div_lt_div_iff₀ s.hlen (by norm_num)]; linarith
  have hge : 1 / 2 ≤ (x₁ - s.domA) / s.len := by
    rw [div_le_div_iff₀ (by norm_num) s.hlen]; linarith
  have hb0 := bitFlip_lt_half_of_lt_half hu0 hlt
  have hb1 := half_le_bitFlip_of_half_le hu1 hge
  constructor
  · intro hf; unfold Shell.apply; simp only [hf, ↓reduceIte]; nlinarith [s.hlen]
  · intro hf; unfold Shell.apply; simp only [hf, Bool.false_eq_true, ↓reduceIte]; nlinarith [s.hlen]

/-- **Sharp Half-Length Wall (1-Line Lemma 3 of Wave 3!)**:
- If `s.flip = true` (`1 - h`), any increasing pair `x₀, x₀ + d` in `s.dom \ s.excDom` obeys
  `d < s.len / 2`. (Equivalently, if `d ≥ s.len / 2`, at most ONE term fits in `s`!)
- If `s.flip = false` (`h`), any decreasing pair `x₀, x₀ + d` in `s.dom \ s.excDom` obeys
  `d < s.len / 2`. -/
theorem sharp_half_length_wall {s : Shell} {x₀ d : ℝ}
    (h0 : x₀ ∈ s.dom) (h0c : x₀ ∉ s.excDom)
    (h1 : x₀ + d ∈ s.dom) (h1c : x₀ + d ∉ s.excDom) :
    (s.flip = true → s.apply x₀ < s.apply (x₀ + d) → d < s.len / 2) ∧
    (s.flip = false → s.apply (x₀ + d) < s.apply x₀ → d < s.len / 2) := by
  constructor
  · intro hf hinc
    by_contra hge
    push Not at hge
    have hleft : x₀ < s.domA + s.len / 2 := by linarith [h1.2]
    have hright : s.domA + s.len / 2 ≤ x₀ + d := by linarith [h0.1]
    have := (midpoint_crossing_wall h0 h0c h1 h1c hleft hright).1 hf
    linarith
  · intro hf hdec
    by_contra hge
    push Not at hge
    have hleft : x₀ < s.domA + s.len / 2 := by linarith [h1.2]
    have hright : s.domA + s.len / 2 ≤ x₀ + d := by linarith [h0.1]
    have := (midpoint_crossing_wall h0 h0c h1 h1c hleft hright).2 hf
    linarith

/-- **Crossing-Shell Wall (Lemma 2 of Wave 2)**:
If a shell `s` has polarity matching the AP direction (`flip = true` for increasing, `flip = false`
for decreasing) and the AP BOTH enters `s` from below (`x₀ - d < s.domA`) AND exits `s` above
(`s.domA + s.len ≤ x₀ + 2d`), then it CANNOT place two terms `x₀, x₀ + d` in `s`! -/
theorem shell_crossed_at_most_one {s : Shell} {x₀ d : ℝ} (_hd : 0 < d)
    (h0 : x₀ ∈ s.dom) (h0c : x₀ ∉ s.excDom)
    (h1 : x₀ + d ∈ s.dom) (h1c : x₀ + d ∉ s.excDom)
    (henter : x₀ - d < s.domA) (hexit : s.domA + s.len ≤ x₀ + 2 * d) :
    (s.flip = true → ¬ (s.apply x₀ < s.apply (x₀ + d))) ∧
    (s.flip = false → ¬ (s.apply (x₀ + d) < s.apply x₀)) := by
  constructor
  · intro hf hinc
    have hlt := (sharp_half_length_wall h0 h0c h1 h1c).1 hf hinc
    by_cases hm : x₀ + d < s.domA + s.len / 2
    · linarith
    · push Not at hm
      by_cases hm0 : x₀ < s.domA + s.len / 2
      · linarith [(midpoint_crossing_wall h0 h0c h1 h1c hm0 hm).1 hf]
      · linarith
  · intro hf hdec
    have hlt := (sharp_half_length_wall h0 h0c h1 h1c).2 hf hdec
    by_cases hm : x₀ + d < s.domA + s.len / 2
    · linarith
    · push Not at hm
      by_cases hm0 : x₀ < s.domA + s.len / 2
      · linarith [(midpoint_crossing_wall h0 h0c h1 h1c hm0 hm).2 hf]
      · linarith

/-- Every shell avoids internal monotone 5-APs on `s.dom \ s.excDom`. -/
theorem Shell.no_five_ap (s : Shell) : ¬ MonotoneContAP s.apply (s.dom \ s.excDom) 5 := by
  rintro ⟨x₀, d, hd, hmem, hmono⟩
  apply continuous_bitflip_five_ap_free
  refine ⟨(x₀ - s.domA) / s.len, d / s.len, div_pos hd s.hlen, fun i => ?_, ?_⟩
  · have hi := s.unitDom_of_mem (hmem i).1 (hmem i).2
    convert hi using 1
    field_simp [s.hlen.ne']
    ring
  · have hscale : ∀ i : Fin 5,
        (x₀ - s.domA) / s.len + (i.1 : ℝ) * (d / s.len) =
          (x₀ + (i.1 : ℝ) * d - s.domA) / s.len := fun i => by
      field_simp [s.hlen.ne']; ring
    cases hf : s.flip
    · rcases hmono with hinc | hdec
      · refine Or.inl fun i j hij => ?_
        have h := hinc i j hij
        unfold Shell.apply at h
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        rw [hscale i, hscale j]
        nlinarith [s.hlen]
      · refine Or.inr fun i j hij => ?_
        have h := hdec i j hij
        unfold Shell.apply at h
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
        rw [hscale i, hscale j]
        nlinarith [s.hlen]
    · rcases hmono with hinc | hdec
      · refine Or.inr fun i j hij => ?_
        have h := hinc i j hij
        unfold Shell.apply at h
        simp only [hf, ↓reduceIte] at h
        rw [hscale i, hscale j]
        nlinarith [s.hlen]
      · refine Or.inl fun i j hij => ?_
        have h := hdec i j hij
        unfold Shell.apply at h
        simp only [hf, ↓reduceIte] at h
        rw [hscale i, hscale j]
        nlinarith [s.hlen]

/-- Every shell obeys Universal Boundary-3-AP Exclusion (both directions, both boundaries):
no monotone 3-AP `(x₀, x₀ + d, x₀ + 2d)` inside `s.dom \ s.excDom` satisfies
`x₀ - d ≤ s.domA` OR `s.domA + s.len ≤ x₀ + 3 * d`. -/
theorem Shell.no_boundary_3ap (s : Shell) {x₀ d : ℝ} (hd : 0 < d)
    (h0 : x₀ ∈ s.dom ∧ x₀ ∉ s.excDom)
    (h1 : x₀ + d ∈ s.dom ∧ x₀ + d ∉ s.excDom)
    (h2 : x₀ + 2 * d ∈ s.dom ∧ x₀ + 2 * d ∉ s.excDom)
    (hbd : x₀ - d ≤ s.domA ∨ s.domA + s.len ≤ x₀ + 3 * d) :
    ¬ ((s.apply x₀ < s.apply (x₀ + d) ∧ s.apply (x₀ + d) < s.apply (x₀ + 2 * d)) ∨
       (s.apply (x₀ + 2 * d) < s.apply (x₀ + d) ∧ s.apply (x₀ + d) < s.apply x₀)) := by
  have hu0 := s.unitDom_of_mem h0.1 h0.2
  have hu1 := s.unitDom_of_mem h1.1 h1.2
  have hu2 := s.unitDom_of_mem h2.1 h2.2
  have e1 : (x₀ - s.domA) / s.len + d / s.len = (x₀ + d - s.domA) / s.len := by
    field_simp [s.hlen.ne']; ring
  have e2 : (x₀ - s.domA) / s.len + 2 * (d / s.len) = (x₀ + 2 * d - s.domA) / s.len := by
    field_simp [s.hlen.ne']; ring
  have hbd' : (x₀ - s.domA) / s.len ≤ d / s.len ∨
      1 - ((x₀ - s.domA) / s.len + 2 * (d / s.len)) ≤ d / s.len := by
    rcases hbd with hl | hr
    · left; rw [div_le_div_iff_of_pos_right s.hlen]; linarith
    · right; rw [e2, sub_le_iff_le_add, ← add_div, one_le_div s.hlen]; linarith
  intro hmono
  refine continuous_bitflip_boundary_3ap_free (div_pos hd s.hlen) hu0 (e1 ▸ hu1) (e2 ▸ hu2) hbd' ?_
  rw [e1, e2]
  cases hf : s.flip
  · rcases hmono with ⟨a, b⟩ | ⟨a, b⟩
    · unfold Shell.apply at a b; simp only [hf, Bool.false_eq_true, ↓reduceIte] at a b
      exact Or.inl ⟨by nlinarith [s.hlen], by nlinarith [s.hlen]⟩
    · unfold Shell.apply at a b; simp only [hf, Bool.false_eq_true, ↓reduceIte] at a b
      exact Or.inr ⟨by nlinarith [s.hlen], by nlinarith [s.hlen]⟩
  · rcases hmono with ⟨a, b⟩ | ⟨a, b⟩
    · unfold Shell.apply at a b; simp only [hf, ↓reduceIte] at a b
      exact Or.inr ⟨by nlinarith [s.hlen], by nlinarith [s.hlen]⟩
    · unfold Shell.apply at a b; simp only [hf, ↓reduceIte] at a b
      exact Or.inl ⟨by nlinarith [s.hlen], by nlinarith [s.hlen]⟩

/-- General piecewise-shell measure-preservation lemma: if a countable family of shells
`S : ℕ → Shell` partitions `ℝ` into pairwise disjoint domains and `[0, ∞)` into pairwise
disjoint images, then the glued map `F` satisfies `MeasurePreserving F volume (volume.restrict (Ici 0))`. -/
theorem piecewise_shell_measurePreserving (S : ℕ → Shell) (F : ℝ → ℝ)
    (hdom_disj : Pairwise (fun i j => Disjoint (S i).dom (S j).dom))
    (hdom_cover : (⋃ i : ℕ, (S i).dom) = Set.univ)
    (himg_disj : Pairwise (fun i j => Disjoint (S i).img (S j).img))
    (himg_cover : (⋃ i : ℕ, (S i).img) = Set.Ici (0 : ℝ))
    (hagree : ∀ i : ℕ, ∀ x ∈ (S i).dom, F x = (S i).apply x) :
    MeasurePreserving F volume (volume.restrict (Set.Ici (0 : ℝ))) := by
  have hmeas_dom : ∀ i, MeasurableSet (S i).dom := fun _ => measurableSet_Ico
  have hmeas_img : ∀ i, MeasurableSet (S i).img := fun _ => measurableSet_Ico
  have hFmeas : Measurable F := by
    intro E hE
    have hsplit : F ⁻¹' E = ⋃ i : ℕ, ((S i).apply ⁻¹' E ∩ (S i).dom) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      constructor
      · intro hx
        have hmem : x ∈ ⋃ i : ℕ, (S i).dom := hdom_cover.symm ▸ mem_univ x
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hmem
        exact ⟨i, by rwa [← hagree i x hxi], hxi⟩
      · rintro ⟨i, hx, hxi⟩
        rwa [hagree i x hxi]
    rw [hsplit]
    exact MeasurableSet.iUnion fun i => (hE.preimage (S i).measurePreserving.measurable).inter (hmeas_dom i)
  refine ⟨hFmeas, ?_⟩
  ext E hE
  rw [Measure.map_apply hFmeas hE, Measure.restrict_apply hE]
  have hL : volume (F ⁻¹' E) = ∑' i : ℕ, volume (F ⁻¹' E ∩ (S i).dom) := by
    have hsplit : F ⁻¹' E = ⋃ i : ℕ, (F ⁻¹' E ∩ (S i).dom) := by
      rw [← Set.inter_iUnion, hdom_cover, Set.inter_univ]
    conv_lhs => rw [hsplit]
    exact measure_iUnion (fun i j hij => (hdom_disj hij).mono inter_subset_right inter_subset_right)
      fun i => (hE.preimage hFmeas).inter (hmeas_dom i)
  have hR : volume (E ∩ Set.Ici (0 : ℝ)) = ∑' i : ℕ, volume (E ∩ (S i).img) := by
    conv_lhs => rw [← himg_cover, Set.inter_iUnion]
    exact measure_iUnion (fun i j hij => (himg_disj hij).mono inter_subset_right inter_subset_right)
      fun i => hE.inter (hmeas_img i)
  rw [hL, hR]
  congr 1
  ext i
  have hterm : F ⁻¹' E ∩ (S i).dom = (S i).apply ⁻¹' E ∩ (S i).dom := by
    ext x
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [← hagree i x h2], h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rwa [hagree i x h2], h2⟩
  rw [hterm]
  have hmp := (S i).measurePreserving
  have hEq := congrArg (fun m : Measure ℝ => m E) hmp.map_eq
  rw [Measure.map_apply hmp.measurable hE,
    Measure.restrict_apply (hE.preimage hmp.measurable),
    Measure.restrict_apply hE] at hEq
  exact hEq

/-! ## Section 6: Staggered `(R = 4, s = 2)` Polarity-Matched Shells `p**` (`k_cont^{a.e.} ≤ 4`!) -/

/-- Exact shell family for the Wave 3 Magic Staggered `(R = 4, s = 2)` bijection `p**`:
- `k = 0`: `I₀ = [-1, 2)` → `[0, 3)` (len `3`, `h`)
- `k = 2n + 1` (`n ≥ 0`): `N_{n+1} = [-4^{n+1}, -4^n)` → `[3·4^n, 6·4^n)` (len `3·4^n`, `h`)
- `k = 2n + 2` (`n ≥ 0`): `P_{n+1} = [2·4^n, 2·4^{n+1})` → `[6·4^n, 12·4^n)` (len `6·4^n`, `1 - h`). -/
noncomputable def staggeredShell (k : ℕ) : Shell :=
  match k with
  | 0 => ⟨-1, 0, 3, by norm_num, false⟩
  | k + 1 =>
    if k % 2 = 0 then
      let n := k / 2
      ⟨-(4 : ℝ) ^ (n + 1), 3 * (4 : ℝ) ^ n, 3 * (4 : ℝ) ^ n, by positivity, false⟩
    else
      let n := k / 2
      ⟨2 * (4 : ℝ) ^ n, 6 * (4 : ℝ) ^ n, 6 * (4 : ℝ) ^ n, by positivity, true⟩

private theorem staggeredShell_zero :
    staggeredShell 0 = ⟨-1, 0, 3, by norm_num, false⟩ := rfl

private theorem staggeredShell_neg (n : ℕ) :
    staggeredShell (2 * n + 1) =
      ⟨-(4 : ℝ) ^ (n + 1), 3 * (4 : ℝ) ^ n, 3 * (4 : ℝ) ^ n, by positivity, false⟩ := by
  unfold staggeredShell
  simp [show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega]

private theorem staggeredShell_pos (n : ℕ) :
    staggeredShell (2 * n + 2) =
      ⟨2 * (4 : ℝ) ^ n, 6 * (4 : ℝ) ^ n, 6 * (4 : ℝ) ^ n, by positivity, true⟩ := by
  unfold staggeredShell
  simp [show (2 * n + 1) / 2 = n by omega]

theorem staggeredShell_excDom (k : ℕ) : (staggeredShell k).excDom = dyadicRationals := by
  rcases k with _ | k
  · ext x
    simp only [staggeredShell_zero, Shell.excDom, mem_ofPred_eq, triadicDyadics, dyadicRationals]
    constructor
    · rintro ⟨M, m, hm⟩
      refine ⟨M, m - (2 : ℤ) ^ M, ?_⟩
      push_cast; linarith
    · rintro ⟨M, m, hm⟩
      refine ⟨M, m + (2 : ℤ) ^ M, ?_⟩
      push_cast; linarith
  · by_cases hev : k % 2 = 0
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
      ext x
      rw [staggeredShell_neg n]
      simp only [Shell.excDom, mem_ofPred_eq, triadicDyadics, dyadicRationals]
      have h4pos : (4 : ℝ) ^ n ≠ 0 := by positivity
      have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      constructor
      · rintro ⟨M, m, hm⟩
        have h3 : (2 : ℝ) ^ M * (x - -(4 : ℝ) ^ (n + 1)) = (m : ℝ) * (4 : ℝ) ^ n := by
          field_simp [h4pos] at hm; linarith
        refine ⟨M, m * (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ (M + 2 * (n + 1)), ?_⟩
        push_cast
        rw [pow_add, show (2 : ℝ) ^ (2 * (n + 1)) = (4 : ℝ) ^ (n + 1) by rw [pow_mul]; norm_num]
        rw [← h4_eq]
        linarith
      · rintro ⟨M, m, hm⟩
        refine ⟨M + 2 * n, m + (2 : ℤ) ^ (M + 2 * (n + 1)), ?_⟩
        push_cast
        have h1 : (2 : ℝ) ^ (M + 2 * n) = (2 : ℝ) ^ M * (4 : ℝ) ^ n := by rw [pow_add, h4_eq]
        have h2 : (2 : ℝ) ^ (M + 2 * (n + 1)) = (2 : ℝ) ^ M * (4 : ℝ) ^ (n + 1) := by
          rw [pow_add, show (2 : ℝ) ^ (2 * (n + 1)) = (4 : ℝ) ^ (n + 1) by rw [pow_mul]; norm_num]
        rw [h1, h2]
        field_simp [h4pos]
        linarith
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 1 := ⟨k / 2, by omega⟩
      ext x
      rw [staggeredShell_pos n]
      simp only [Shell.excDom, mem_ofPred_eq, triadicDyadics, dyadicRationals]
      have h4pos : (4 : ℝ) ^ n ≠ 0 := by positivity
      have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      constructor
      · rintro ⟨M, m, hm⟩
        have h3 : (2 : ℝ) ^ M * (x - 2 * (4 : ℝ) ^ n) = (m : ℝ) * 2 * (4 : ℝ) ^ n := by
          field_simp [h4pos] at hm; linarith
        refine ⟨M, m * 2 * (2 : ℤ) ^ (2 * n) + (2 : ℤ) ^ (M + 1 + 2 * n), ?_⟩
        push_cast
        rw [pow_add, pow_add, pow_one, ← h4_eq]
        linarith
      · rintro ⟨M, m, hm⟩
        refine ⟨M + 1 + 2 * n, m - (2 : ℤ) ^ (M + 1 + 2 * n), ?_⟩
        push_cast
        have h1 : (2 : ℝ) ^ (M + 1 + 2 * n) = (2 : ℝ) ^ M * 2 * (4 : ℝ) ^ n := by
          rw [pow_add, pow_add, pow_one, h4_eq]
        rw [h1]
        field_simp [h4pos]
        linarith

theorem staggeredShell_excImg (k : ℕ) : (staggeredShell k).excImg = dyadicRationals := by
  rcases k with _ | k
  · ext y
    simp only [staggeredShell_zero, Shell.excImg, mem_ofPred_eq, triadicDyadics, dyadicRationals,
      sub_zero]
    constructor
    · rintro ⟨M, m, hm⟩; exact ⟨M, m, by linarith⟩
    · rintro ⟨M, m, hm⟩; exact ⟨M, m, by linarith⟩
  · by_cases hev : k % 2 = 0
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
      ext y
      rw [staggeredShell_neg n]
      simp only [Shell.excImg, mem_ofPred_eq, triadicDyadics, dyadicRationals]
      have h4pos : (4 : ℝ) ^ n ≠ 0 := by positivity
      have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      constructor
      · rintro ⟨M, m, hm⟩
        have h3 : (2 : ℝ) ^ M * (y - 3 * (4 : ℝ) ^ n) = (m : ℝ) * (4 : ℝ) ^ n := by
          field_simp [h4pos] at hm; linarith
        refine ⟨M, m * (2 : ℤ) ^ (2 * n) + 3 * (2 : ℤ) ^ (M + 2 * n), ?_⟩
        push_cast; rw [pow_add, ← h4_eq]; linarith
      · rintro ⟨M, m, hm⟩
        refine ⟨M + 2 * n, m - 3 * (2 : ℤ) ^ (M + 2 * n), ?_⟩
        push_cast
        have h1 : (2 : ℝ) ^ (M + 2 * n) = (2 : ℝ) ^ M * (4 : ℝ) ^ n := by rw [pow_add, h4_eq]
        rw [h1]; field_simp [h4pos]; linarith
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 1 := ⟨k / 2, by omega⟩
      ext y
      rw [staggeredShell_pos n]
      simp only [Shell.excImg, mem_ofPred_eq, triadicDyadics, dyadicRationals]
      have h4pos : (4 : ℝ) ^ n ≠ 0 := by positivity
      have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      constructor
      · rintro ⟨M, m, hm⟩
        have h3 : (2 : ℝ) ^ M * (y - 6 * (4 : ℝ) ^ n) = (m : ℝ) * 2 * (4 : ℝ) ^ n := by
          field_simp [h4pos] at hm; linarith
        refine ⟨M, m * 2 * (2 : ℤ) ^ (2 * n) + 6 * (2 : ℤ) ^ (M + 2 * n), ?_⟩
        push_cast; rw [pow_add, ← h4_eq]; linarith
      · rintro ⟨M, m, hm⟩
        refine ⟨M + 1 + 2 * n, m - 6 * (2 : ℤ) ^ (M + 2 * n), ?_⟩
        push_cast
        have h1 : (2 : ℝ) ^ (M + 1 + 2 * n) = (2 : ℝ) ^ M * 2 * (4 : ℝ) ^ n := by
          rw [pow_add, pow_add, pow_one, h4_eq]
        have h2 : (2 : ℝ) ^ (M + 2 * n) = (2 : ℝ) ^ M * (4 : ℝ) ^ n := by rw [pow_add, h4_eq]
        rw [h1, h2]; field_simp [h4pos]; linarith

/-- Every real number `x` lies in a unique shell `staggeredShell k`! -/
theorem staggeredShell_dom_cover : (⋃ k : ℕ, (staggeredShell k).dom) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases h0 : -1 ≤ x ∧ x < 2
  · refine ⟨0, ?_⟩
    rw [staggeredShell_zero, Shell.dom, mem_Ico]
    exact ⟨h0.1, by linarith [h0.2]⟩
  · push Not at h0
    by_cases hneg : x < -1
    · have hex : ∃ n : ℕ, -(4 : ℝ) ^ (n + 1) ≤ x := by
        obtain ⟨n, hn⟩ := exists_four_pow_gt (-x)
        refine ⟨n, ?_⟩
        have h1 : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        linarith
      classical
      set n := Nat.find hex with hn_def
      refine ⟨2 * n + 1, ?_⟩
      rw [staggeredShell_neg n, Shell.dom, mem_Ico]
      refine ⟨Nat.find_spec hex, ?_⟩
      have hend : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
      rw [hend]
      cases hnc : n with
      | zero => simpa using hneg
      | succ m =>
        have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
        push Not at hmin
        exact hmin
    · push Not at hneg
      have hge2 : 2 ≤ x := h0 hneg
      have hex : ∃ n : ℕ, x < 2 * (4 : ℝ) ^ (n + 1) := by
        obtain ⟨n, hn⟩ := exists_four_pow_gt (x / 2)
        refine ⟨n, ?_⟩
        have h1 : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        linarith
      classical
      set n := Nat.find hex with hn_def
      refine ⟨2 * n + 2, ?_⟩
      rw [staggeredShell_pos n, Shell.dom, mem_Ico]
      have hend : 2 * (4 : ℝ) ^ n + 6 * (4 : ℝ) ^ n = 2 * (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      rw [hend]
      refine ⟨?_, Nat.find_spec hex⟩
      cases hnc : n with
      | zero => simpa using hge2
      | succ m =>
        have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
        push Not at hmin
        exact hmin

theorem staggeredShell_dom_disjoint :
    Pairwise (fun i j => Disjoint (staggeredShell i).dom (staggeredShell j).dom) := by
  have hmem : ∀ {k : ℕ} {x : ℝ}, x ∈ (staggeredShell k).dom →
      (k = 0 ∧ -1 ≤ x ∧ x < 2) ∨
      (∃ n, k = 2 * n + 1 ∧ -(4 : ℝ) ^ (n + 1) ≤ x ∧ x < -(4 : ℝ) ^ n) ∨
      (∃ n, k = 2 * n + 2 ∧ 2 * (4 : ℝ) ^ n ≤ x ∧ x < 2 * (4 : ℝ) ^ (n + 1)) := by
    intro k x hx
    rcases k with _ | k
    · rw [staggeredShell_zero, Shell.dom, mem_Ico] at hx
      exact Or.inl ⟨rfl, hx.1, by linarith [hx.2]⟩
    · by_cases hev : k % 2 = 0
      · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
        rw [staggeredShell_neg n, Shell.dom, mem_Ico] at hx
        have hend : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
        rw [hend] at hx
        exact Or.inr (Or.inl ⟨n, rfl, hx⟩)
      · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 1 := ⟨k / 2, by omega⟩
        rw [staggeredShell_pos n, Shell.dom, mem_Ico] at hx
        have hend : 2 * (4 : ℝ) ^ n + 6 * (4 : ℝ) ^ n = 2 * (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
        rw [hend] at hx
        exact Or.inr (Or.inr ⟨n, rfl, hx⟩)
  have hpow_lt : ∀ {a b : ℕ}, a < b → (4 : ℝ) ^ a < (4 : ℝ) ^ b := fun h =>
    pow_lt_pow_right₀ (by norm_num) h
  have hpow_ge : ∀ n : ℕ, (1 : ℝ) ≤ (4 : ℝ) ^ n := fun n => one_le_pow₀ (by norm_num)
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases hmem hxi with ⟨rfl, hi1, hi2⟩ | ⟨n, rfl, hi1, hi2⟩ | ⟨n, rfl, hi1, hi2⟩ <;>
    rcases hmem hxj with ⟨rfl, hj1, hj2⟩ | ⟨m, rfl, hj1, hj2⟩ | ⟨m, rfl, hj1, hj2⟩
  · exact hij rfl
  · linarith [hpow_ge m]
  · linarith [hpow_ge m]
  · linarith [hpow_ge n]
  · have hnm : n ≠ m := fun h => hij (by omega)
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  · linarith [hpow_ge n, hpow_ge m]
  · linarith [hpow_ge n]
  · linarith [hpow_ge n, hpow_ge m]
  · have hnm : n ≠ m := fun h => hij (by omega)
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith

/-- Contiguous telescoping of target intervals for `staggeredShell`. -/
theorem staggeredShell_img_step (k : ℕ) :
    (staggeredShell k).imgA + (staggeredShell k).len = (staggeredShell (k + 1)).imgA := by
  rcases k with _ | k
  · simp [staggeredShell_zero, staggeredShell_neg 0]
  · by_cases hev : k % 2 = 0
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
      rw [staggeredShell_neg n, staggeredShell_pos n]; dsimp only; ring
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 1 := ⟨k / 2, by omega⟩
      rw [staggeredShell_pos n, show 2 * n + 1 + 1 + 1 = 2 * (n + 1) + 1 by omega,
        staggeredShell_neg (n + 1)]
      dsimp only; rw [pow_succ]; ring

theorem staggeredShell_imgA_mono : StrictMono (fun k => (staggeredShell k).imgA) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [← staggeredShell_img_step k]
  linarith [(staggeredShell k).hlen]

theorem staggeredShell_img_lt_of_idx_lt {i j : ℕ} (hij : i < j) {u v : ℝ}
    (hu : u ∈ (staggeredShell i).img) (hv : v ∈ (staggeredShell j).img) : u < v := by
  have hle : (staggeredShell (i + 1)).imgA ≤ (staggeredShell j).imgA :=
    staggeredShell_imgA_mono.monotone (Nat.succ_le_of_lt hij)
  rw [← staggeredShell_img_step i] at hle
  linarith [hu.2, hv.1]

theorem staggeredShell_img_disjoint :
    Pairwise (fun i j => Disjoint (staggeredShell i).img (staggeredShell j).img) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro y hyi hyj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact lt_irrefl y (staggeredShell_img_lt_of_idx_lt hlt hyi hyj)
  · exact lt_irrefl y (staggeredShell_img_lt_of_idx_lt hgt hyj hyi)

theorem staggeredShell_img_cover : (⋃ k : ℕ, (staggeredShell k).img) = Set.Ici (0 : ℝ) := by
  ext y
  simp only [mem_iUnion, mem_Ici]
  constructor
  · rintro ⟨k, hy⟩
    have h0 : (0 : ℝ) = (staggeredShell 0).imgA := rfl
    have hle : (staggeredShell 0).imgA ≤ (staggeredShell k).imgA :=
      staggeredShell_imgA_mono.monotone (Nat.zero_le k)
    linarith [hy.1]
  · intro hy0
    have hex : ∃ k : ℕ, y < (staggeredShell (k + 1)).imgA := by
      obtain ⟨n, hn⟩ := exists_four_pow_gt (y / 3)
      refine ⟨2 * n, ?_⟩
      rw [staggeredShell_neg n]; dsimp only; linarith
    classical
    set k := Nat.find hex with hk_def
    refine ⟨k, ?_, ?_⟩
    · cases hkc : k with
      | zero => simpa [staggeredShell_zero] using hy0
      | succ m =>
        have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
        push Not at hmin
        exact hmin
    · rw [staggeredShell_img_step k]
      exact Nat.find_spec hex

/-- Unique shell index of `x ∈ ℝ` in the staggered `(R = 4, s = 2)` partition. -/
noncomputable def staggeredShellIdx (x : ℝ) : ℕ :=
  Classical.choose (mem_iUnion.mp (staggeredShell_dom_cover.symm ▸ mem_univ x))

theorem mem_staggeredShell_dom_idx (x : ℝ) : x ∈ (staggeredShell (staggeredShellIdx x)).dom :=
  Classical.choose_spec (mem_iUnion.mp (staggeredShell_dom_cover.symm ▸ mem_univ x))

theorem staggeredShellIdx_eq_of_mem {k : ℕ} {x : ℝ} (hx : x ∈ (staggeredShell k).dom) :
    staggeredShellIdx x = k := by
  by_contra hne
  exact Set.disjoint_left.mp (staggeredShell_dom_disjoint hne) (mem_staggeredShell_dom_idx x) hx

/-- The Wave 3 Magic Staggered `(R = 4, s = 2)` continuous bijection `p** : ℝ → [0, ∞)`. -/
noncomputable def staggeredShellMap (x : ℝ) : ℝ :=
  (staggeredShell (staggeredShellIdx x)).apply x

theorem staggeredShellMap_eq_of_mem {k : ℕ} {x : ℝ} (hx : x ∈ (staggeredShell k).dom) :
    staggeredShellMap x = (staggeredShell k).apply x := by
  unfold staggeredShellMap
  rw [staggeredShellIdx_eq_of_mem hx]

/-- `staggeredShellMap` is an EXACT bijection `ℝ \ ℤ[1/2] ≃ [0, ∞) \ ℤ[1/2]`! -/
theorem staggeredShellMap_bijOn :
    Set.BijOn staggeredShellMap (Set.univ \ dyadicRationals) (Set.Ici (0 : ℝ) \ dyadicRationals) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨_, hxc⟩
    have hdom := mem_staggeredShell_dom_idx x
    have hxc' : x ∉ (staggeredShell (staggeredShellIdx x)).excDom := by
      rwa [staggeredShell_excDom]
    obtain ⟨himg, hnotexc⟩ := (staggeredShell (staggeredShellIdx x)).apply_mem_img hdom hxc'
    rw [staggeredShell_excImg] at hnotexc
    have hIci : staggeredShellMap x ∈ Set.Ici (0 : ℝ) := by
      rw [← staggeredShell_img_cover]
      exact mem_iUnion.mpr ⟨staggeredShellIdx x, himg⟩
    exact ⟨hIci, hnotexc⟩
  · rintro x ⟨_, hxc⟩ y ⟨_, hyc⟩ hxy
    have hxdom := mem_staggeredShell_dom_idx x
    have hydom := mem_staggeredShell_dom_idx y
    have hxim := ((staggeredShell (staggeredShellIdx x)).apply_mem_img hxdom
      (by rwa [staggeredShell_excDom])).1
    have hyim := ((staggeredShell (staggeredShellIdx y)).apply_mem_img hydom
      (by rwa [staggeredShell_excDom])).1
    have hidx : staggeredShellIdx x = staggeredShellIdx y := by
      by_contra hne
      unfold staggeredShellMap at hxy
      exact Set.disjoint_left.mp (staggeredShell_img_disjoint hne) hxim (hxy ▸ hyim)
    unfold staggeredShellMap at hxy
    rw [hidx] at hxy hxdom
    have h1 := (staggeredShell (staggeredShellIdx y)).inv_apply hxdom (by rwa [staggeredShell_excDom])
    have h2 := (staggeredShell (staggeredShellIdx y)).inv_apply hydom (by rwa [staggeredShell_excDom])
    rw [← h1, hxy, h2]
  · rintro y ⟨hy0, hyc⟩
    have hmem : y ∈ ⋃ k : ℕ, (staggeredShell k).img := by rwa [staggeredShell_img_cover]
    obtain ⟨k, hyk⟩ := mem_iUnion.mp hmem
    have hyc' : y ∉ (staggeredShell k).excImg := by rwa [staggeredShell_excImg]
    obtain ⟨hxdom, hxexc⟩ := (staggeredShell k).inv_mem_dom hyk hyc'
    rw [staggeredShell_excDom] at hxexc
    refine ⟨(staggeredShell k).inv y, ⟨mem_univ _, hxexc⟩, ?_⟩
    rw [staggeredShellMap_eq_of_mem hxdom, (staggeredShell k).apply_inv hyk hyc']

/-- `staggeredShellMap` preserves Lebesgue measure (`ℝ → [0, ∞)`). -/
theorem staggeredShellMap_measurePreserving :
    MeasurePreserving staggeredShellMap volume (volume.restrict (Set.Ici (0 : ℝ))) :=
  piecewise_shell_measurePreserving staggeredShell staggeredShellMap
    staggeredShell_dom_disjoint staggeredShell_dom_cover
    staggeredShell_img_disjoint staggeredShell_img_cover
    (fun _ _ hx => staggeredShellMap_eq_of_mem hx)

/-! ### Universal Monotone-AP Helpers for Any Contiguous Shell Family -/

/-- If a monotone `K`-AP (`K ≥ 5`) lies in the complement of shell exceptions for a glued shell
family `S`, then NO single shell `S k` can contain 3 terms of the AP! -/
private theorem shellFamily_at_most_two_terms {S : ℕ → Shell} {F : ℝ → ℝ} {D : Set ℝ}
    (hagree : ∀ k x, x ∈ (S k).dom → F x = (S k).apply x)
    (hexc : ∀ k x, x ∈ D → x ∈ (S k).dom → x ∉ (S k).excDom)
    {K : ℕ} (hK : 5 ≤ K) {x₀ d : ℝ} (hd : 0 < d)
    (hmem : ∀ i : Fin K, x₀ + (i.1 : ℝ) * d ∈ D)
    (hmono : (∀ i j : Fin K, i < j → F (x₀ + (i.1 : ℝ) * d) < F (x₀ + (j.1 : ℝ) * d)) ∨
             (∀ i j : Fin K, i < j → F (x₀ + (j.1 : ℝ) * d) < F (x₀ + (i.1 : ℝ) * d)))
    (k : ℕ) {i : ℕ} (hi : i + 2 < K) :
    ¬ (x₀ + (i : ℝ) * d ∈ (S k).dom ∧ x₀ + ((i + 2 : ℕ) : ℝ) * d ∈ (S k).dom) := by
  rintro ⟨h0, h2⟩
  have h1 : x₀ + ((i + 1 : ℕ) : ℝ) * d ∈ (S k).dom := by
    refine ⟨?_, ?_⟩
    · have : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [h0.1]
    · have : ((i + 1 : ℕ) : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [h2.2]
  have hmono3 :
      ((S k).apply (x₀ + (i : ℝ) * d) < (S k).apply (x₀ + (i : ℝ) * d + d) ∧
       (S k).apply (x₀ + (i : ℝ) * d + d) < (S k).apply (x₀ + (i : ℝ) * d + 2 * d)) ∨
      ((S k).apply (x₀ + (i : ℝ) * d + 2 * d) < (S k).apply (x₀ + (i : ℝ) * d + d) ∧
       (S k).apply (x₀ + (i : ℝ) * d + d) < (S k).apply (x₀ + (i : ℝ) * d)) := by
    have e1 : x₀ + ((i + 1 : ℕ) : ℝ) * d = x₀ + (i : ℝ) * d + d := by push_cast; ring
    have e2 : x₀ + ((i + 2 : ℕ) : ℝ) * d = x₀ + (i : ℝ) * d + 2 * d := by push_cast; ring
    rcases hmono with hinc | hdec
    · left
      have a := hinc ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp)
      have b := hinc ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ (by simp)
      rw [hagree k _ h0, hagree k _ h1] at a
      rw [hagree k _ h1, hagree k _ h2] at b
      rw [e1] at a b; rw [e2] at b
      exact ⟨a, b⟩
    · right
      have a := hdec ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp)
      have b := hdec ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ (by simp)
      rw [hagree k _ h0, hagree k _ h1] at a
      rw [hagree k _ h1, hagree k _ h2] at b
      rw [e1] at a b; rw [e2] at b
      exact ⟨b, a⟩
  -- If `x₀ + i * d - d ≤ (S k).domA` or `(S k).domA + (S k).len ≤ x₀ + i * d + 3 * d`,
  -- `Shell.no_boundary_3ap` finishes immediately!
  have e1 : x₀ + (i : ℝ) * d + d = x₀ + ((i + 1 : ℕ) : ℝ) * d := by push_cast; ring
  have e2 : x₀ + (i : ℝ) * d + 2 * d = x₀ + ((i + 2 : ℕ) : ℝ) * d := by push_cast; ring
  have hnb := (S k).no_boundary_3ap (x₀ := x₀ + (i : ℝ) * d) (d := d) hd
    ⟨h0, hexc k _ (hmem ⟨i, by omega⟩) h0⟩
    ⟨e1 ▸ h1, hexc k _ (e1 ▸ hmem ⟨i + 1, by omega⟩) (e1 ▸ h1)⟩
    ⟨e2 ▸ h2, hexc k _ (e2 ▸ hmem ⟨i + 2, hi⟩) (e2 ▸ h2)⟩
  by_cases hl : x₀ + (i : ℝ) * d - d ≤ (S k).domA
  · exact hnb (Or.inl hl) hmono3
  · by_cases hr : (S k).domA + (S k).len ≤ x₀ + (i : ℝ) * d + 3 * d
    · exact hnb (Or.inr hr) hmono3
    · -- Otherwise ALL 5 points `x₀ + (i-1)d, ..., x₀ + (i+3)d` lie in `(S k).dom`!
      -- Wait: if `i ≥ 1` and `i + 3 < K`, that's a 5-AP in `S k` (`Shell.no_five_ap`);
      -- if `i = 0`, we check `x₀ + 3d, x₀ + 4d`; if `i + 3 = K`, we check `x₀ + (i-2)d, x₀ + (i-1)d`.
      push Not at hl hr
      -- Check if ALL 5 terms `x₀, ..., x₀ + 4d` (or `x₀ + (K-5)d, ..., x₀ + (K-1)d`) lie in `S k`:
      -- In fact, pick the least `r : Fin K` with `x₀ + r * d ∈ (S k).dom` and greatest `s`:
      -- either `r = 0 ∧ s ≥ 4` (5-AP in `S k`!) or `r > 0` (then `y_{r-1} < domA`, boundary!)
      -- or `s + 1 < K` (then `y_{s+1} ≥ domA + len`, boundary!).
      by_cases hall : ∀ j : Fin 5, x₀ + (j.1 : ℝ) * d ∈ (S k).dom
      · apply (S k).no_five_ap
        refine ⟨x₀, d, hd, fun j => ⟨hall j, hexc k _ (hmem ⟨j.1, by omega⟩) (hall j)⟩, ?_⟩
        rcases hmono with hinc | hdec
        · refine Or.inl fun a b hab => ?_
          have h := hinc ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
          rwa [hagree k _ (hall a), hagree k _ (hall b)] at h
        · refine Or.inr fun a b hab => ?_
          have h := hdec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
          rwa [hagree k _ (hall a), hagree k _ (hall b)] at h
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        -- Either `j₀.1 < i` (so some `r < i` is `< domA`, giving a first `r₀ ∈ (S k).dom` with `r₀ ≤ i`
        -- and `r₀ - 1 < domA`, so `r₀, r₀+1, r₀+2 ∈ (S k).dom` hits left boundary!)
        -- OR `j₀.1 > i + 2` (similarly hits right boundary!).
        by_cases hj_lo : j₀.1 < i
        · have hj_lt : x₀ + (j₀.1 : ℝ) * d < (S k).domA := by
            by_contra hge; push Not at hge
            have hlt_cast : (j₀.1 : ℝ) < (i : ℝ) := by exact_mod_cast hj_lo
            have h02 := h0.2
            exact hj₀ ⟨hge, by nlinarith⟩
          have hex : ∃ m : ℕ, x₀ + ((i - m : ℕ) : ℝ) * d < (S k).domA := ⟨i - j₀.1, by
            rw [Nat.sub_sub_self (by omega)]; exact hj_lt⟩
          classical
          set m := Nat.find hex with hm_def
          have hm_pos : 0 < m := by
            by_contra hm0; have hm' : m = 0 := by omega
            have hspec := Nat.find_spec hex
            rw [← hm_def, hm', Nat.sub_zero] at hspec
            linarith [h0.1]
          have hm_le : m ≤ i - j₀.1 := Nat.find_min' hex (by rw [Nat.sub_sub_self (by omega)]; exact hj_lt)
          set r := i - (m - 1)
          have hr_le : r ≤ i := by omega
          have hr_prev : x₀ + (r : ℝ) * d - d < (S k).domA := by
            have hspec := Nat.find_spec hex
            have hsub : (i - m : ℕ) + 1 = r := by omega
            have : x₀ + (r : ℝ) * d - d = x₀ + ((i - m : ℕ) : ℝ) * d := by
              rw [← hsub]; push_cast; ring
            rw [this, hm_def]; exact hspec
          have hr_ge : (S k).domA ≤ x₀ + (r : ℝ) * d := by
            have hmin := Nat.find_min hex (show m - 1 < Nat.find hex by omega)
            push Not at hmin
            exact hmin
          have hr_cast : (r : ℝ) ≤ (i : ℝ) := by exact_mod_cast hr_le
          have h02 := h0.2; have h12 := h1.2; have h22 := h2.2
          have hr0 : x₀ + (r : ℝ) * d ∈ (S k).dom := ⟨hr_ge, by nlinarith⟩
          have hr1 : x₀ + (r : ℝ) * d + d ∈ (S k).dom := ⟨by linarith, by rw [← e1] at h12; nlinarith⟩
          have hr2 : x₀ + (r : ℝ) * d + 2 * d ∈ (S k).dom := ⟨by linarith, by rw [← e2] at h22; nlinarith⟩
          have er1 : x₀ + (r : ℝ) * d + d = x₀ + ((r + 1 : ℕ) : ℝ) * d := by push_cast; ring
          have er2 : x₀ + (r : ℝ) * d + 2 * d = x₀ + ((r + 2 : ℕ) : ℝ) * d := by push_cast; ring
          refine (S k).no_boundary_3ap (x₀ := x₀ + (r : ℝ) * d) (d := d) hd
            ⟨hr0, hexc k _ (hmem ⟨r, by omega⟩) hr0⟩
            ⟨hr1, hexc k _ (er1 ▸ hmem ⟨r + 1, by omega⟩) hr1⟩
            ⟨hr2, hexc k _ (er2 ▸ hmem ⟨r + 2, by omega⟩) hr2⟩
            (Or.inl hr_prev.le) ?_
          rcases hmono with hinc | hdec
          · left
            have a := hinc ⟨r, by omega⟩ ⟨r + 1, by omega⟩ (by simp)
            have b := hinc ⟨r + 1, by omega⟩ ⟨r + 2, by omega⟩ (by simp)
            rw [← er1] at a b; rw [← er2] at b
            rw [hagree k _ hr0, hagree k _ hr1] at a
            rw [hagree k _ hr1, hagree k _ hr2] at b
            exact ⟨a, b⟩
          · right
            have a := hdec ⟨r, by omega⟩ ⟨r + 1, by omega⟩ (by simp)
            have b := hdec ⟨r + 1, by omega⟩ ⟨r + 2, by omega⟩ (by simp)
            rw [← er1] at a b; rw [← er2] at b
            rw [hagree k _ hr0, hagree k _ hr1] at a
            rw [hagree k _ hr1, hagree k _ hr2] at b
            exact ⟨b, a⟩
        · -- Otherwise `j₀.1 > i + 2` (since `i, i+1, i+2` are in `(S k).dom`!)
          have hj_hi : i + 2 < j₀.1 := by
            by_contra hle; push Not at hle
            have hcas : j₀.1 = i ∨ j₀.1 = i + 1 ∨ j₀.1 = i + 2 := by omega
            rcases hcas with heq | heq | heq <;> rw [heq] at hj₀
            · exact hj₀ h0
            · exact hj₀ h1
            · exact hj₀ h2
          have hj_ge : (S k).domA + (S k).len ≤ x₀ + (j₀.1 : ℝ) * d := by
            by_contra hlt; push Not at hlt
            exact hj₀ ⟨by have : (i : ℝ) < (j₀.1 : ℝ) := by exact_mod_cast (show i < j₀.1 by omega)
                          nlinarith [h0.1], hlt⟩
          have hex : ∃ m : ℕ, (S k).domA + (S k).len ≤ x₀ + ((i + 2 + m : ℕ) : ℝ) * d :=
            ⟨j₀.1 - (i + 2), by rw [Nat.add_sub_cancel' (by omega)]; exact hj_ge⟩
          classical
          set m := Nat.find hex with hm_def
          have hm_pos : 0 < m := by
            by_contra hm0; have hm' : m = 0 := by omega
            have hspec := Nat.find_spec hex
            rw [← hm_def, hm', Nat.add_zero] at hspec
            linarith [h2.2]
          set s := i + 2 + (m - 1)
          have hs_ge : i + 2 ≤ s := by omega
          have hs_le : s < j₀.1 := by
            have hle_m : m ≤ j₀.1 - (i + 2) := Nat.find_min' hex (by rw [Nat.add_sub_cancel' (by omega)]; exact hj_ge)
            omega
          have hs_next : (S k).domA + (S k).len ≤ x₀ + ((s - 2 : ℕ) : ℝ) * d + 3 * d := by
            have hspec := Nat.find_spec hex
            have hsub : i + 2 + m = (s - 2) + 3 := by omega
            have : x₀ + ((s - 2 : ℕ) : ℝ) * d + 3 * d = x₀ + ((i + 2 + m : ℕ) : ℝ) * d := by
              rw [hsub]; push_cast; ring
            rw [this, hm_def]; exact hspec
          have hs_lt : x₀ + (s : ℝ) * d < (S k).domA + (S k).len := by
            have hmin := Nat.find_min hex (show m - 1 < Nat.find hex by omega)
            push Not at hmin
            exact hmin
          have hr0 : x₀ + ((s - 2 : ℕ) : ℝ) * d ∈ (S k).dom := by
            have hc1 : (i : ℝ) ≤ ((s - 2 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ s - 2 by omega)
            have hc2 : ((s - 2 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show s - 2 ≤ s by omega)
            have h01 := h0.1
            exact ⟨by nlinarith, by nlinarith⟩
          have hr1 : x₀ + ((s - 2 : ℕ) : ℝ) * d + d ∈ (S k).dom := by
            have hc2 : ((s - 2 : ℕ) : ℝ) + 1 ≤ (s : ℝ) := by
              have : (s - 2) + 1 ≤ s := by omega
              exact_mod_cast this
            exact ⟨by linarith [hr0.1], by nlinarith⟩
          have hr2 : x₀ + ((s - 2 : ℕ) : ℝ) * d + 2 * d ∈ (S k).dom := by
            have hc2 : ((s - 2 : ℕ) : ℝ) + 2 = (s : ℝ) := by
              have : (s - 2) + 2 = s := by omega
              exact_mod_cast this
            exact ⟨by linarith [hr0.1], by nlinarith⟩
          have er1 : x₀ + ((s - 2 : ℕ) : ℝ) * d + d = x₀ + ((s - 1 : ℕ) : ℝ) * d := by
            have : (s - 2) + 1 = s - 1 := by omega
            rw [← this]; push_cast; ring
          have er2 : x₀ + ((s - 2 : ℕ) : ℝ) * d + 2 * d = x₀ + (s : ℝ) * d := by
            have : (s - 2) + 2 = s := by omega
            rw [← this]; push_cast; ring
          refine (S k).no_boundary_3ap (x₀ := x₀ + ((s - 2 : ℕ) : ℝ) * d) (d := d) hd
            ⟨hr0, hexc k _ (hmem ⟨s - 2, by omega⟩) hr0⟩
            ⟨hr1, hexc k _ (er1 ▸ hmem ⟨s - 1, by omega⟩) hr1⟩
            ⟨hr2, hexc k _ (er2 ▸ hmem ⟨s, by omega⟩) hr2⟩
            (Or.inr hs_next) ?_
          rcases hmono with hinc | hdec
          · left
            have a := hinc ⟨s - 2, by omega⟩ ⟨s - 1, by omega⟩ (by simp; omega)
            have b := hinc ⟨s - 1, by omega⟩ ⟨s, by omega⟩ (by simp; omega)
            rw [← er1] at a b; rw [← er2] at b
            rw [hagree k _ hr0, hagree k _ hr1] at a
            rw [hagree k _ hr1, hagree k _ hr2] at b
            exact ⟨a, b⟩
          · right
            have a := hdec ⟨s - 2, by omega⟩ ⟨s - 1, by omega⟩ (by simp; omega)
            have b := hdec ⟨s - 1, by omega⟩ ⟨s, by omega⟩ (by simp; omega)
            rw [← er1] at a b; rw [← er2] at b
            rw [hagree k _ hr0, hagree k _ hr1] at a
            rw [hagree k _ hr1, hagree k _ hr2] at b
            exact ⟨b, a⟩

/-- Universal crossing exclusion for any shell family `S`: if `2 * d < (S m).len` and `S m`'s
polarity matches the monotone direction of the `K`-AP (`K ≥ 5`), then the AP cannot cross `S m`
(cannot satisfy `x₀ < (S m).domA` and `(S m).domA + (S m).len ≤ x₀ + (K - 1) * d`). -/
private theorem shellFamily_no_cross {S : ℕ → Shell} {F : ℝ → ℝ} {D : Set ℝ}
    (hagree : ∀ k x, x ∈ (S k).dom → F x = (S k).apply x)
    (hexc : ∀ k x, x ∈ D → x ∈ (S k).dom → x ∉ (S k).excDom)
    {K : ℕ} (hK : 5 ≤ K) {x₀ d : ℝ} (hd : 0 < d)
    (hmem : ∀ i : Fin K, x₀ + (i.1 : ℝ) * d ∈ D)
    (hmono : (∀ i j : Fin K, i < j → F (x₀ + (i.1 : ℝ) * d) < F (x₀ + (j.1 : ℝ) * d)) ∨
             (∀ i j : Fin K, i < j → F (x₀ + (j.1 : ℝ) * d) < F (x₀ + (i.1 : ℝ) * d)))
    (m : ℕ)
    (hpol_t : (S m).flip = true →
      ∀ i j : Fin K, i < j → F (x₀ + (i.1 : ℝ) * d) < F (x₀ + (j.1 : ℝ) * d))
    (hpol_f : (S m).flip = false →
      ∀ i j : Fin K, i < j → F (x₀ + (j.1 : ℝ) * d) < F (x₀ + (i.1 : ℝ) * d))
    (hlen : 2 * d < (S m).len) :
    ¬ (x₀ < (S m).domA ∧ (S m).domA + (S m).len ≤ x₀ + ((K - 1 : ℕ) : ℝ) * d) := by
  rintro ⟨hlo, hhi⟩
  have hex : ∃ r : ℕ, r < K ∧ (S m).domA ≤ x₀ + (r : ℝ) * d :=
    ⟨K - 1, by omega, by linarith [(S m).hlen]⟩
  classical
  set r := Nat.find hex with hr_def
  obtain ⟨hrK, hr_ge⟩ := Nat.find_spec hex
  have hr_pos : 0 < r := by
    by_contra h0; have hr0 : r = 0 := by omega
    rw [← hr_def, hr0, Nat.cast_zero, zero_mul, add_zero] at hr_ge
    linarith
  have hr_prev' : x₀ + (r : ℝ) * d - d < (S m).domA := by
    have hmin := Nat.find_min hex (show r - 1 < Nat.find hex by omega)
    push Not at hmin
    have h1 := hmin (by omega)
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at h1; linarith
  have hr_lt : r + 1 < K := by
    by_contra hge
    have hr_eq : r = K - 1 := by omega
    rw [hr_eq] at hr_prev'
    linarith
  have hyr_dom : x₀ + (r : ℝ) * d ∈ (S m).dom := ⟨hr_ge, by linarith [(S m).hlen]⟩
  have e1 : x₀ + (r : ℝ) * d + d = x₀ + ((r + 1 : ℕ) : ℝ) * d := by push_cast; ring
  have hyr1_dom : x₀ + ((r + 1 : ℕ) : ℝ) * d ∈ (S m).dom := by rw [← e1]; exact ⟨by linarith, by linarith⟩
  by_cases hr2 : r + 2 < K ∧ x₀ + ((r + 2 : ℕ) : ℝ) * d < (S m).domA + (S m).len
  · refine shellFamily_at_most_two_terms hagree hexc hK hd hmem hmono m hr2.1 ⟨hyr_dom, ?_⟩
    have e2 : x₀ + ((r + 2 : ℕ) : ℝ) * d = x₀ + (r : ℝ) * d + 2 * d := by push_cast; ring
    exact ⟨by rw [e2]; linarith, hr2.2⟩
  · have hexit : (S m).domA + (S m).len ≤ x₀ + (r : ℝ) * d + 2 * d := by
      by_cases hr2_lt : r + 2 < K
      · have hnot : ¬ (x₀ + ((r + 2 : ℕ) : ℝ) * d < (S m).domA + (S m).len) := fun h => hr2 ⟨hr2_lt, h⟩
        push Not at hnot
        have e2 : x₀ + ((r + 2 : ℕ) : ℝ) * d = x₀ + (r : ℝ) * d + 2 * d := by push_cast; ring
        linarith
      · have hr_eq : r + 1 = K - 1 := by omega
        have e2 : x₀ + ((K - 1 : ℕ) : ℝ) * d = x₀ + (r : ℝ) * d + d := by
          rw [← hr_eq]; push_cast; ring
        linarith
    have hcross := shell_crossed_at_most_one (s := S m) (x₀ := x₀ + (r : ℝ) * d) (d := d)
      hd hyr_dom (hexc m _ (hmem ⟨r, hrK⟩) hyr_dom)
      (e1 ▸ hyr1_dom) (e1 ▸ hexc m _ (hmem ⟨r + 1, hr_lt⟩) hyr1_dom)
      hr_prev' hexit
    cases hf : (S m).flip
    · have hdec := hpol_f hf ⟨r, hrK⟩ ⟨r + 1, hr_lt⟩ (by simp)
      rw [hagree m _ hyr_dom, hagree m _ hyr1_dom, ← e1] at hdec
      exact hcross.2 hf hdec
    · have hinc := hpol_t hf ⟨r, hrK⟩ ⟨r + 1, hr_lt⟩ (by simp)
      rw [hagree m _ hyr_dom, hagree m _ hyr1_dom, ← e1] at hinc
      exact hcross.1 hf hinc

private theorem staggered_increasing_no_5ap {x₀ d : ℝ} (hd : 0 < d)
    (hmem : ∀ i : Fin 5, x₀ + (i.1 : ℝ) * d ∈ Set.univ \ dyadicRationals)
    (hinc : ∀ i j : Fin 5, i < j →
      staggeredShellMap (x₀ + (i.1 : ℝ) * d) < staggeredShellMap (x₀ + (j.1 : ℝ) * d)) : False := by
  let y : Fin 5 → ℝ := fun i => x₀ + (i.1 : ℝ) * d
  let k : Fin 5 → ℕ := fun i => staggeredShellIdx (y i)
  have hy_dom : ∀ i : Fin 5, y i ∈ (staggeredShell (k i)).dom := fun i => mem_staggeredShell_dom_idx (y i)
  have hy_exc : ∀ (m : ℕ) (i : Fin 5), y i ∈ (staggeredShell m).dom → y i ∉ (staggeredShell m).excDom :=
    fun m i _ => by rw [staggeredShell_excDom]; exact (hmem i).2
  have hy_img : ∀ i : Fin 5, staggeredShellMap (y i) ∈ (staggeredShell (k i)).img := fun i =>
    ((staggeredShell (k i)).apply_mem_img (hy_dom i) (hy_exc (k i) i (hy_dom i))).1
  have hat2 : ∀ (m : ℕ) (i : ℕ) (hi : i + 2 < 5),
      ¬ (y ⟨i, by omega⟩ ∈ (staggeredShell m).dom ∧ y ⟨i + 2, hi⟩ ∈ (staggeredShell m).dom) := by
    intro m i hi
    exact shellFamily_at_most_two_terms
      (S := staggeredShell) (F := staggeredShellMap) (D := Set.univ \ dyadicRationals)
      (fun _ _ hx => staggeredShellMap_eq_of_mem hx)
      (fun _ _ hx _ => by rw [staggeredShell_excDom]; exact hx.2)
      le_rfl hd hmem (Or.inl hinc) m hi
  have hat2_idx : ∀ (i : ℕ) (hi : i + 2 < 5), k ⟨i, by omega⟩ ≠ k ⟨i + 2, hi⟩ := by
    intro i hi heq
    exact hat2 (k ⟨i, by omega⟩) i hi ⟨hy_dom _, by rw [heq]; exact hy_dom _⟩
  have hno_cross : ∀ (m : ℕ), (staggeredShell m).flip = true → 2 * d < (staggeredShell m).len →
      ¬ (y ⟨0, by omega⟩ < (staggeredShell m).domA ∧
         (staggeredShell m).domA + (staggeredShell m).len ≤ y ⟨4, by omega⟩) := by
    intro m hfl hlen ⟨hlo, hhi⟩
    refine shellFamily_no_cross
      (S := staggeredShell) (F := staggeredShellMap) (D := Set.univ \ dyadicRationals)
      (fun _ _ hx => staggeredShellMap_eq_of_mem hx)
      (fun _ _ hx _ => by rw [staggeredShell_excDom]; exact hx.2)
      le_rfl hd hmem (Or.inl hinc) m (fun _ => hinc) (fun hf => by rw [hfl] at hf; cases hf) hlen ⟨?_, ?_⟩
    · simpa [y] using hlo
    · simpa [y] using hhi
  have hk_mono : ∀ i j : Fin 5, i ≤ j → k i ≤ k j := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_contra hgt; push Not at hgt
      have h1 := staggeredShell_img_lt_of_idx_lt hgt (hy_img j) (hy_img i)
      have h2 := hinc i j hlt
      linarith
  have hk02 : k ⟨0, by omega⟩ < k ⟨2, by omega⟩ :=
    lt_of_le_of_ne (hk_mono _ _ (by simp)) (hat2_idx 0 (by omega))
  have hk24 : k ⟨2, by omega⟩ < k ⟨4, by omega⟩ :=
    lt_of_le_of_ne (hk_mono _ _ (by simp)) (hat2_idx 2 (by omega))
  have hpos_half : ∀ (n : ℕ) (i : ℕ) (hi : i + 1 < 5),
      3 * (4 : ℝ) ^ n ≤ d →
      ¬ (y ⟨i, by omega⟩ ∈ (staggeredShell (2 * n + 2)).dom ∧
         y ⟨i + 1, hi⟩ ∈ (staggeredShell (2 * n + 2)).dom) := by
    rintro n i hi hd_ge ⟨ha, hb⟩
    have e1 : y ⟨i, by omega⟩ + d = y ⟨i + 1, hi⟩ := by simp [y]; ring
    have hlt := (sharp_half_length_wall (s := staggeredShell (2 * n + 2))
      (x₀ := y ⟨i, by omega⟩) (d := d) ha (hy_exc _ _ ha) (e1 ▸ hb) (e1 ▸ hy_exc _ _ hb)).1
      (by rw [staggeredShell_pos n])
    have hlt_app : (staggeredShell (2 * n + 2)).apply (y ⟨i, by omega⟩) <
        (staggeredShell (2 * n + 2)).apply (y ⟨i, by omega⟩ + d) := by
      rw [e1, ← staggeredShellMap_eq_of_mem ha, ← staggeredShellMap_eq_of_mem hb]
      exact hinc ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp)
    have hres := hlt hlt_app
    rw [staggeredShell_pos n] at hres; dsimp only at hres
    linarith
  have hpos_nocross : ∀ n : ℕ, d < 3 * (4 : ℝ) ^ n →
      ¬ (y ⟨0, by omega⟩ < 2 * (4 : ℝ) ^ n ∧ 2 * (4 : ℝ) ^ (n + 1) ≤ y ⟨4, by omega⟩) := by
    intro n hdn ⟨hlo, hhi⟩
    have hnc := hno_cross (2 * n + 2) (by rw [staggeredShell_pos n])
      (by rw [staggeredShell_pos n]; dsimp only; linarith)
    apply hnc
    rw [staggeredShell_pos n]; dsimp only
    refine ⟨hlo, ?_⟩
    have : 2 * (4 : ℝ) ^ n + 6 * (4 : ℝ) ^ n = 2 * (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    linarith
  by_cases hd3 : d < 3
  · by_cases hy0_neg : y ⟨0, by omega⟩ < -1
    · -- `y 0 ∈ N_n` (`k 0 = 2n + 1`): then `y 2` has `k 2 > k 0 = 2n + 1`, so `k 2 ≥ 2n + 2`!
      -- Wait: either `y 1 ∈ N_n` (then `y 2 ∉ N_n` has `k 2 ≥ 2n + 2`, so `y 2` is in `P_m` (`m ≥ n`)
      -- or `N_m` (`m > n`); in `N_m`, `y 2 < -4^{n+1} ≤ y 1` impossible; in `P_m`, `y 2 - y 1 ≥ 2*4^n - (-4^n) = 3*4^n ≥ 3 > d`, impossible!)
      -- OR `y 1 ∉ N_n` (`k 1 ≥ 2n + 2`, same contradiction on `y 1 - y 0 ≥ 3 > d`!).
      have hk0_odd : ∃ n, k ⟨0, by omega⟩ = 2 * n + 1 := by
        have hd0 := hy_dom ⟨0, by omega⟩
        rcases h0 : k ⟨0, by omega⟩ with _ | m
        · rw [h0, staggeredShell_zero, Shell.dom, mem_Ico] at hd0; linarith
        · by_cases hev : m % 2 = 0
          · exact ⟨m / 2, by omega⟩
          · have hm : m = 2 * (m / 2) + 1 := by omega
            rw [h0, hm, staggeredShell_pos (m / 2), Shell.dom, mem_Ico] at hd0
            linarith [one_le_pow₀ (n := (m / 2)) (show (1 : ℝ) ≤ 4 by norm_num)]
      obtain ⟨n, hkn⟩ := hk0_odd
      have hgap : ∀ i : Fin 5, k i = 2 * n + 1 → (hi1 : i.1 + 1 < 5) →
          k ⟨i.1 + 1, hi1⟩ ≠ 2 * n + 1 → False := by
        intro i hi_eq hi1 hne
        have hgt : 2 * n + 1 < k ⟨i.1 + 1, hi1⟩ :=
          lt_of_le_of_ne (hi_eq ▸ hk_mono i ⟨i.1 + 1, hi1⟩ (Nat.le_succ _)) hne.symm
        have hdi := hy_dom i; rw [hi_eq, staggeredShell_neg n, Shell.dom, mem_Ico] at hdi
        have hend : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
        rw [hend] at hdi
        have hdi1 := hy_dom ⟨i.1 + 1, hi1⟩
        have hy_step : y ⟨i.1 + 1, hi1⟩ = y i + d := by simp [y]; ring
        rcases hnext : k ⟨i.1 + 1, hi1⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [hnext, staggeredShell_neg r, Shell.dom, mem_Ico] at hdi1
            have hend' : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend'] at hdi1
            have hnr : n + 1 ≤ r := by omega
            have h4le : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hnr
            linarith
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [hnext, staggeredShell_pos r, Shell.dom, mem_Ico] at hdi1
            have hnr : n ≤ r := by omega
            have h4le : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hnr
            have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            linarith
      by_cases hk1 : k ⟨1, by omega⟩ = 2 * n + 1
      · exact hgap ⟨1, by omega⟩ hk1 (by simp) (by intro h; exact hat2_idx 0 (by omega) (hkn.trans h.symm))
      · exact hgap ⟨0, by omega⟩ hkn (by simp) hk1
    · -- `y 0 ≥ -1`: ALL 5 terms are ≥ -1, so `k i` is either `0` or `2n + 2`!
      -- Since `k 0 < k 2 < k 4`, `k 2 = 2n + 2` for some `n ≥ 0`, with `k 0 < 2n + 2 < k 4`!
      -- Hence `y 0 < 2 * 4^n` and `2 * 4^{n+1} ≤ y 4`, contradicting `hpos_nocross n`!
      push Not at hy0_neg
      have hk_not_odd : ∀ i : Fin 5, ∀ m : ℕ, k i ≠ 2 * m + 1 := by
        intro i m hm
        have hdi := hy_dom i; rw [hm, staggeredShell_neg m, Shell.dom, mem_Ico] at hdi
        have hend : -(4 : ℝ) ^ (m + 1) + 3 * (4 : ℝ) ^ m = -(4 : ℝ) ^ m := by rw [pow_succ]; ring
        rw [hend] at hdi
        have hyi_ge : -1 ≤ y i := by simp [y] at hy0_neg ⊢; nlinarith
        linarith [one_le_pow₀ (n := m) (show (1 : ℝ) ≤ 4 by norm_num)]
      have hk2_pos : ∃ n : ℕ, k ⟨2, by omega⟩ = 2 * n + 2 := by
        rcases h2 : k ⟨2, by omega⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · exfalso; exact hk_not_odd ⟨2, by omega⟩ (m / 2) (by omega)
          · exact ⟨m / 2, by omega⟩
      obtain ⟨n, hkn⟩ := hk2_pos
      have hlo : y ⟨0, by omega⟩ < 2 * (4 : ℝ) ^ n := by
        have hd0 := hy_dom ⟨0, by omega⟩
        rcases h0 : k ⟨0, by omega⟩ with _ | m
        · rw [h0, staggeredShell_zero, Shell.dom, mem_Ico] at hd0
          linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 4 by norm_num)]
        · by_cases hev : m % 2 = 0
          · exfalso; exact hk_not_odd ⟨0, by omega⟩ (m / 2) (by omega)
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h0, staggeredShell_pos r, Shell.dom, mem_Ico] at hd0
            have hend : 2 * (4 : ℝ) ^ r + 6 * (4 : ℝ) ^ r = 2 * (4 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
            rw [hend] at hd0
            have hrn : r + 1 ≤ n := by omega
            have h4le : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hrn
            linarith
      have hhi : 2 * (4 : ℝ) ^ (n + 1) ≤ y ⟨4, by omega⟩ := by
        have hd4 := hy_dom ⟨4, by omega⟩
        rcases h4 : k ⟨4, by omega⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · exfalso; exact hk_not_odd ⟨4, by omega⟩ (m / 2) (by omega)
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h4, staggeredShell_pos r, Shell.dom, mem_Ico] at hd4
            have hnr : n + 1 ≤ r := by omega
            have h4le : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hnr
            linarith
      exact hpos_nocross n (by linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 4 by norm_num)]) ⟨hlo, hhi⟩
  · push Not at hd3
    have hex_q : ∃ m : ℕ, d < 3 * (4 : ℝ) ^ (m + 1) := by
      obtain ⟨m, hm⟩ := exists_four_pow_gt (d / 3)
      refine ⟨m, ?_⟩
      have h1 : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
      linarith
    classical
    set q := Nat.find hex_q with hq_def
    have hd_hi : d < 3 * (4 : ℝ) ^ (q + 1) := Nat.find_spec hex_q
    have hd_lo : 3 * (4 : ℝ) ^ q ≤ d := by
      cases hqc : q with
      | zero => simpa using hd3
      | succ m =>
        have hmin := Nat.find_min hex_q (show m < Nat.find hex_q by omega)
        push Not at hmin
        exact hmin
    -- Claim: `y 4 < 2 * 4^{q+2}` (cannot enter `P_{r+1}` for `r ≥ q + 2`!).
    have hy4_lt : y ⟨4, by omega⟩ < 2 * (4 : ℝ) ^ (q + 2) := by
      by_contra hge; push Not at hge
      -- Either `y 0 < 2 * 4^{q+1}` (then crosses `P_{q+2}`: `hpos_nocross (q+1)`!)
      -- OR `y 0 ≥ 2 * 4^{q+1}` (then `k 2 = 2r + 2` with `r ≥ q + 1`, so crosses `P_{r+1}`: `hpos_nocross r`!).
      by_cases hy0_lt : y ⟨0, by omega⟩ < 2 * (4 : ℝ) ^ (q + 1)
      · exact hpos_nocross (q + 1) hd_hi ⟨hy0_lt, hge⟩
      · push Not at hy0_lt
        have hk_pos : ∀ i : Fin 5, ∃ r : ℕ, k i = 2 * r + 2 ∧ q + 1 ≤ r := by
          intro i
          have hdi := hy_dom i
          have hyi_ge : 2 * (4 : ℝ) ^ (q + 1) ≤ y i := by simp [y] at hy0_lt ⊢; nlinarith
          rcases hi : k i with _ | m
          · rw [hi, staggeredShell_zero, Shell.dom, mem_Ico] at hdi
            have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at this; linarith
          · by_cases hev : m % 2 = 0
            · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
              rw [hi, staggeredShell_neg r, Shell.dom, mem_Ico] at hdi
              have hend : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
              rw [hend] at hdi
              linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num),
                one_le_pow₀ (n := (q + 1)) (show (1 : ℝ) ≤ 4 by norm_num)]
            · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
              rw [hi, staggeredShell_pos r, Shell.dom, mem_Ico] at hdi
              have hend : 2 * (4 : ℝ) ^ r + 6 * (4 : ℝ) ^ r = 2 * (4 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
              rw [hend] at hdi
              have hrq : q + 1 ≤ r := by
                by_contra hlt; push Not at hlt
                have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
                linarith
              exact ⟨r, rfl, hrq⟩
        obtain ⟨r0, hr0, _⟩ := hk_pos ⟨0, by omega⟩
        obtain ⟨r2, hr2, hr2_ge⟩ := hk_pos ⟨2, by omega⟩
        obtain ⟨r4, hr4, _⟩ := hk_pos ⟨4, by omega⟩
        have hr02 : r0 + 1 ≤ r2 := by omega
        have hr24 : r2 + 1 ≤ r4 := by omega
        have hd0 := hy_dom ⟨0, by omega⟩; rw [hr0, staggeredShell_pos r0, Shell.dom, mem_Ico] at hd0
        have hend0 : 2 * (4 : ℝ) ^ r0 + 6 * (4 : ℝ) ^ r0 = 2 * (4 : ℝ) ^ (r0 + 1) := by rw [pow_succ]; ring
        rw [hend0] at hd0
        have hd4 := hy_dom ⟨4, by omega⟩; rw [hr4, staggeredShell_pos r4, Shell.dom, mem_Ico] at hd4
        have hlo : y ⟨0, by omega⟩ < 2 * (4 : ℝ) ^ r2 :=
          lt_of_lt_of_le hd0.2 (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hr02; linarith)
        have hhi : 2 * (4 : ℝ) ^ (r2 + 1) ≤ y ⟨4, by omega⟩ :=
          le_trans (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hr24; linarith) hd4.1
        have hdr2 : d < 3 * (4 : ℝ) ^ r2 :=
          lt_of_lt_of_le hd_hi (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hr2_ge; linarith)
        exact hpos_nocross r2 hdr2 ⟨hlo, hhi⟩
    -- Now `y 4 < 2 * 4^{q+2}`!
    -- `P_{q+2}` (`[2*4^{q+1}, 2*4^{q+2})`) holds ≤ 2 terms, so `y 2 < 2 * 4^{q+1}`!
    have hy2_lt : y ⟨2, by omega⟩ < 2 * (4 : ℝ) ^ (q + 1) := by
      by_contra hge; push Not at hge
      have hend : 2 * (4 : ℝ) ^ (q + 1) + 6 * (4 : ℝ) ^ (q + 1) = 2 * (4 : ℝ) ^ (q + 2) := by rw [pow_succ]; ring
      refine hat2 (2 * (q + 1) + 2) 2 (by omega) ⟨?_, ?_⟩
      · rw [staggeredShell_pos (q + 1), Shell.dom, mem_Ico, hend]
        exact ⟨hge, by simp [y] at hy4_lt ⊢; nlinarith⟩
      · rw [staggeredShell_pos (q + 1), Shell.dom, mem_Ico, hend]
        exact ⟨by simp [y] at hge ⊢; nlinarith, hy4_lt⟩
    -- `P_{q+1}` (`[2*4^q, 2*4^{q+1})`) has half-length `3 * 4^q ≤ d`, so holds ≤ 1 term!
    -- Hence `y 1 < 2 * 4^q`!
    have hy1_lt : y ⟨1, by omega⟩ < 2 * (4 : ℝ) ^ q := by
      by_contra hge; push Not at hge
      have hend : 2 * (4 : ℝ) ^ q + 6 * (4 : ℝ) ^ q = 2 * (4 : ℝ) ^ (q + 1) := by rw [pow_succ]; ring
      refine hpos_half q 1 (by omega) hd_lo ⟨?_, ?_⟩
      · rw [staggeredShell_pos q, Shell.dom, mem_Ico, hend]
        exact ⟨hge, by simp [y] at hy2_lt ⊢; nlinarith⟩
      · rw [staggeredShell_pos q, Shell.dom, mem_Ico, hend]
        exact ⟨by simp [y] at hge ⊢; nlinarith, hy2_lt⟩
    -- Now BOTH `y 0 < y 1 < 2 * 4^q`!
    by_cases hy0_ge : -1 ≤ y ⟨0, by omega⟩
    · -- `y 0, y 1 ∈ [-1, 2 * 4^q)` of length `2 * 4^q + 1 ≤ 3 * 4^q ≤ d`, contradiction!
      have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      have e01 : y ⟨1, by omega⟩ - y ⟨0, by omega⟩ = d := by simp [y]
      linarith
    · -- `y 0 < -1`, so `y 0 ∈ N_{n+1}` (`k 0 = 2n + 1`).
      push Not at hy0_ge
      have hk0_odd : ∃ n, k ⟨0, by omega⟩ = 2 * n + 1 := by
        have hd0 := hy_dom ⟨0, by omega⟩
        rcases h0 : k ⟨0, by omega⟩ with _ | m
        · rw [h0, staggeredShell_zero, Shell.dom, mem_Ico] at hd0; linarith
        · by_cases hev : m % 2 = 0
          · exact ⟨m / 2, by omega⟩
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h0, staggeredShell_pos r, Shell.dom, mem_Ico] at hd0
            linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num)]
      obtain ⟨n, hkn⟩ := hk0_odd
      have hd0 := hy_dom ⟨0, by omega⟩
      rw [hkn, staggeredShell_neg n, Shell.dom, mem_Ico] at hd0
      have hend0 : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
      rw [hend0] at hd0
      -- Check whether `y 1 ∈ N_{n+1}` or `k 1 > 2n + 1`!
      by_cases hk1 : k ⟨1, by omega⟩ = 2 * n + 1
      · -- `y 0, y 1 ∈ N_{n+1}`, so `d < len(N_{n+1}) = 3 * 4^n`, and `k 2 > 2n + 1`!
        have hd1 := hy_dom ⟨1, by omega⟩
        rw [hk1, staggeredShell_neg n, Shell.dom, mem_Ico, hend0] at hd1
        have e01 : y ⟨1, by omega⟩ - y ⟨0, by omega⟩ = d := by simp [y]
        have hd_lt_n : d < 3 * (4 : ℝ) ^ n := by rw [pow_succ] at hd0; linarith
        have hk2_gt : 2 * n + 1 < k ⟨2, by omega⟩ := by omega
        have hd2 := hy_dom ⟨2, by omega⟩
        have e12 : y ⟨2, by omega⟩ - y ⟨1, by omega⟩ = d := by simp [y]; ring
        rcases h2 : k ⟨2, by omega⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h2, staggeredShell_neg r, Shell.dom, mem_Ico] at hd2
            have hend' : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend'] at hd2
            have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h2, staggeredShell_pos r, Shell.dom, mem_Ico] at hd2
            have : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
      · -- `k 1 > 2n + 1`: so `y 1 ∈ P_{r+1}` with `r ≥ n`!
        have hk1_gt : 2 * n + 1 < k ⟨1, by omega⟩ :=
          lt_of_le_of_ne (hkn ▸ hk_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)) (Ne.symm hk1)
        have hd1 := hy_dom ⟨1, by omega⟩
        have e01 : y ⟨1, by omega⟩ - y ⟨0, by omega⟩ = d := by simp [y]
        rcases h1 : k ⟨1, by omega⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h1, staggeredShell_neg r, Shell.dom, mem_Ico] at hd1
            have hend' : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend'] at hd1
            have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h1, staggeredShell_pos r, Shell.dom, mem_Ico] at hd1
            -- Since `2 * 4^r ≤ y 1 < 2 * 4^q`, we have `r < q`, so `n + 1 ≤ r + 1 ≤ q`!
            have hrq : r < q := by
              by_contra hge; push Not at hge
              have : (4 : ℝ) ^ q ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hge
              linarith
            have hnq : n + 1 ≤ q := by omega
            have h4le : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hnq
            linarith

private theorem staggered_decreasing_no_5ap {x₀ d : ℝ} (hd : 0 < d)
    (hmem : ∀ i : Fin 5, x₀ + (i.1 : ℝ) * d ∈ Set.univ \ dyadicRationals)
    (hdec : ∀ i j : Fin 5, i < j →
      staggeredShellMap (x₀ + (j.1 : ℝ) * d) < staggeredShellMap (x₀ + (i.1 : ℝ) * d)) : False := by
  let y : Fin 5 → ℝ := fun i => x₀ + (i.1 : ℝ) * d
  let k : Fin 5 → ℕ := fun i => staggeredShellIdx (y i)
  have hy_dom : ∀ i : Fin 5, y i ∈ (staggeredShell (k i)).dom := fun i => mem_staggeredShell_dom_idx (y i)
  have hy_exc : ∀ (m : ℕ) (i : Fin 5), y i ∈ (staggeredShell m).dom → y i ∉ (staggeredShell m).excDom :=
    fun m i _ => by rw [staggeredShell_excDom]; exact (hmem i).2
  have hy_img : ∀ i : Fin 5, staggeredShellMap (y i) ∈ (staggeredShell (k i)).img := fun i =>
    ((staggeredShell (k i)).apply_mem_img (hy_dom i) (hy_exc (k i) i (hy_dom i))).1
  have hat2 : ∀ (m : ℕ) (i : ℕ) (hi : i + 2 < 5),
      ¬ (y ⟨i, by omega⟩ ∈ (staggeredShell m).dom ∧ y ⟨i + 2, hi⟩ ∈ (staggeredShell m).dom) := by
    intro m i hi
    exact shellFamily_at_most_two_terms
      (S := staggeredShell) (F := staggeredShellMap) (D := Set.univ \ dyadicRationals)
      (fun _ _ hx => staggeredShellMap_eq_of_mem hx)
      (fun _ _ hx _ => by rw [staggeredShell_excDom]; exact hx.2)
      le_rfl hd hmem (Or.inr hdec) m hi
  have hat2_idx : ∀ (i : ℕ) (hi : i + 2 < 5), k ⟨i, by omega⟩ ≠ k ⟨i + 2, hi⟩ := by
    intro i hi heq
    exact hat2 (k ⟨i, by omega⟩) i hi ⟨hy_dom _, by rw [heq]; exact hy_dom _⟩
  have hno_cross : ∀ (m : ℕ), (staggeredShell m).flip = false → 2 * d < (staggeredShell m).len →
      ¬ (y ⟨0, by omega⟩ < (staggeredShell m).domA ∧
         (staggeredShell m).domA + (staggeredShell m).len ≤ y ⟨4, by omega⟩) := by
    intro m hfl hlen ⟨hlo, hhi⟩
    refine shellFamily_no_cross
      (S := staggeredShell) (F := staggeredShellMap) (D := Set.univ \ dyadicRationals)
      (fun _ _ hx => staggeredShellMap_eq_of_mem hx)
      (fun _ _ hx _ => by rw [staggeredShell_excDom]; exact hx.2)
      le_rfl hd hmem (Or.inr hdec) m (fun hf => by rw [hfl] at hf; cases hf) (fun _ => hdec) hlen ⟨?_, ?_⟩
    · simpa [y] using hlo
    · simpa [y] using hhi
  have hk_anti : ∀ i j : Fin 5, i ≤ j → k j ≤ k i := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_contra hgt; push Not at hgt
      have h1 := staggeredShell_img_lt_of_idx_lt hgt (hy_img i) (hy_img j)
      have h2 := hdec i j hlt
      linarith
  have hk42 : k ⟨4, by omega⟩ < k ⟨2, by omega⟩ :=
    lt_of_le_of_ne (hk_anti _ _ (by simp)) (hat2_idx 2 (by omega)).symm
  have hk20 : k ⟨2, by omega⟩ < k ⟨0, by omega⟩ :=
    lt_of_le_of_ne (hk_anti _ _ (by simp)) (hat2_idx 0 (by omega)).symm
  have hzero_half : (3 / 2 : ℝ) ≤ d → ∀ (i : ℕ) (hi : i + 1 < 5),
      ¬ (y ⟨i, by omega⟩ ∈ (staggeredShell 0).dom ∧ y ⟨i + 1, hi⟩ ∈ (staggeredShell 0).dom) := by
    rintro hd_ge i hi ⟨ha, hb⟩
    have e1 : y ⟨i, by omega⟩ + d = y ⟨i + 1, hi⟩ := by simp [y]; ring
    have hlt := (sharp_half_length_wall (s := staggeredShell 0)
      (x₀ := y ⟨i, by omega⟩) (d := d) ha (hy_exc _ _ ha) (e1 ▸ hb) (e1 ▸ hy_exc _ _ hb)).2
      (by rw [staggeredShell_zero])
    have hlt_app : (staggeredShell 0).apply (y ⟨i, by omega⟩ + d) <
        (staggeredShell 0).apply (y ⟨i, by omega⟩) := by
      rw [e1, ← staggeredShellMap_eq_of_mem ha, ← staggeredShellMap_eq_of_mem hb]
      exact hdec ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp)
    have hres := hlt hlt_app
    rw [staggeredShell_zero] at hres; dsimp only at hres
    linarith
  have hneg_half : ∀ (n : ℕ) (i : ℕ) (hi : i + 1 < 5),
      (3 / 2 : ℝ) * (4 : ℝ) ^ n ≤ d →
      ¬ (y ⟨i, by omega⟩ ∈ (staggeredShell (2 * n + 1)).dom ∧
         y ⟨i + 1, hi⟩ ∈ (staggeredShell (2 * n + 1)).dom) := by
    rintro n i hi hd_ge ⟨ha, hb⟩
    have e1 : y ⟨i, by omega⟩ + d = y ⟨i + 1, hi⟩ := by simp [y]; ring
    have hlt := (sharp_half_length_wall (s := staggeredShell (2 * n + 1))
      (x₀ := y ⟨i, by omega⟩) (d := d) ha (hy_exc _ _ ha) (e1 ▸ hb) (e1 ▸ hy_exc _ _ hb)).2
      (by rw [staggeredShell_neg n])
    have hlt_app : (staggeredShell (2 * n + 1)).apply (y ⟨i, by omega⟩ + d) <
        (staggeredShell (2 * n + 1)).apply (y ⟨i, by omega⟩) := by
      rw [e1, ← staggeredShellMap_eq_of_mem ha, ← staggeredShellMap_eq_of_mem hb]
      exact hdec ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp)
    have hres := hlt hlt_app
    rw [staggeredShell_neg n] at hres; dsimp only at hres
    linarith
  have hneg_nocross : ∀ n : ℕ, d < (3 / 2 : ℝ) * (4 : ℝ) ^ n →
      ¬ (y ⟨0, by omega⟩ < -(4 : ℝ) ^ (n + 1) ∧ -(4 : ℝ) ^ n ≤ y ⟨4, by omega⟩) := by
    intro n hdn ⟨hlo, hhi⟩
    have hnc := hno_cross (2 * n + 1) (by rw [staggeredShell_neg n])
      (by rw [staggeredShell_neg n]; dsimp only; linarith)
    apply hnc
    rw [staggeredShell_neg n]; dsimp only
    refine ⟨hlo, ?_⟩
    have : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
    linarith
  by_cases hd32 : d < 3 / 2
  · -- `d < 3 / 2`: cannot jump from `N_n` to `P_m` (gap ≥ 3 > d), and cannot stay in `P_m`
    -- (monotone increasing `y` can't decrease `k` among `P_m`s!), so `y 4 < 2`, hence all 5 terms
    -- lie in `{..., N_2, N_1, I_0}`, forcing some `N_{n+1}` to be crossed!
    have hy4_lt2 : y ⟨4, by omega⟩ < 2 := by
      by_contra hge; push Not at hge
      -- `y 4 ∈ P_{r+1}` (`k 4 = 2r + 2`), so ALL `k i ≥ 2r + 2`!
      have hk4_pos : ∃ r : ℕ, k ⟨4, by omega⟩ = 2 * r + 2 := by
        have hd4 := hy_dom ⟨4, by omega⟩
        rcases h4 : k ⟨4, by omega⟩ with _ | m
        · rw [h4, staggeredShell_zero, Shell.dom, mem_Ico] at hd4; linarith
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h4, staggeredShell_neg r, Shell.dom, mem_Ico] at hd4
            have hend : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend] at hd4
            linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num)]
          · exact ⟨m / 2, by omega⟩
      obtain ⟨r, hkr⟩ := hk4_pos
      -- Every `i` with `k i ≥ 2r + 2` has EITHER `y i ≥ 2 * 4^r` OR `y i < -4^{r+1}`.
      -- Since `d < 3/2 < 2 * 4^r + 4^{r+1}`, NO adjacent step can cross `[-4^{r+1}, 2 * 4^r)`!
      -- So ALL `y i ≥ 2 * 4^r`, meaning every `k i` is even `2 s_i + 2` with `s_i` non-increasing
      -- while `y i` increases — hence all `s_i` are EQUAL (`k 0 = k 2`), contradicting `hk20`!
      have hno_jump : ∀ i : Fin 5, 2 * (4 : ℝ) ^ r ≤ y i := by
        have hall_ge : ∀ i : Fin 5, y i < -(4 : ℝ) ^ (r + 1) ∨ 2 * (4 : ℝ) ^ r ≤ y i := by
          intro i
          have hki : 2 * r + 2 ≤ k i := hkr ▸ hk_anti i ⟨4, by omega⟩ (Fin.le_last i)
          have hdi := hy_dom i
          rcases hi : k i with _ | m
          · omega
          · by_cases hev : m % 2 = 0
            · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
              rw [hi, staggeredShell_neg s, Shell.dom, mem_Ico] at hdi
              have hend : -(4 : ℝ) ^ (s + 1) + 3 * (4 : ℝ) ^ s = -(4 : ℝ) ^ s := by rw [pow_succ]; ring
              rw [hend] at hdi
              have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
              left; linarith
            · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
              rw [hi, staggeredShell_pos s, Shell.dom, mem_Ico] at hdi
              have : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
              right; linarith
        -- Backward induction from `i = 4`!
        have h4 : 2 * (4 : ℝ) ^ r ≤ y ⟨4, by omega⟩ := by
          have hd4 := hy_dom ⟨4, by omega⟩
          rw [hkr, staggeredShell_pos r, Shell.dom, mem_Ico] at hd4; exact hd4.1
        have hstep : ∀ (a : ℕ) (ha : a + 1 < 5), 2 * (4 : ℝ) ^ r ≤ y ⟨a + 1, ha⟩ →
            2 * (4 : ℝ) ^ r ≤ y ⟨a, by omega⟩ := by
          intro a ha hge1
          rcases hall_ge ⟨a, by omega⟩ with hlt | hge0
          · have e1 : y ⟨a + 1, ha⟩ - y ⟨a, by omega⟩ = d := by simp [y]; ring
            linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num),
              one_le_pow₀ (n := (r + 1)) (show (1 : ℝ) ≤ 4 by norm_num)]
          · exact hge0
        intro i
        have h3 := hstep 3 (by omega) h4
        have h2 := hstep 2 (by omega) h3
        have h1 := hstep 1 (by omega) h2
        have h0 := hstep 0 (by omega) h1
        fin_cases i <;> assumption
      -- Since `y 0 ≥ 2 * 4^r` and `y 4 ∈ P_{r+1}`, `y 0 ∈ P_{r+1}` too!
      have hd4 := hy_dom ⟨4, by omega⟩; rw [hkr, staggeredShell_pos r, Shell.dom, mem_Ico] at hd4
      have hy0_in : y ⟨0, by omega⟩ ∈ (staggeredShell (2 * r + 2)).dom := by
        rw [staggeredShell_pos r, Shell.dom, mem_Ico]
        exact ⟨hno_jump ⟨0, by omega⟩, by simp [y] at hd4 ⊢; nlinarith⟩
      have hk0_eq : k ⟨0, by omega⟩ = 2 * r + 2 := staggeredShellIdx_eq_of_mem hy0_in
      omega
    -- Now `y 4 < 2`, so every `y i < 2` (`k i = 0` or `k i = 2n + 1`).
    -- Since `k 4 < k 2 < k 0`, `k 2 = 2n + 1` for some `n`, with `k 0 ≥ 2(n+1) + 1` and `k 4 < 2n + 1`,
    -- forcing `y 0 < -4^{n+1}` and `-4^n ≤ y 4`, contradicting `hneg_nocross n`!
    have hk_not_pos : ∀ i : Fin 5, ∀ m : ℕ, k i ≠ 2 * m + 2 := by
      intro i m hm
      have hdi := hy_dom i; rw [hm, staggeredShell_pos m, Shell.dom, mem_Ico] at hdi
      have hyi_lt : y i < 2 := by
        simp [y] at hy4_lt2 ⊢
        have : (i.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i.2
        nlinarith
      linarith [one_le_pow₀ (n := m) (show (1 : ℝ) ≤ 4 by norm_num)]
    have hk2_odd : ∃ n : ℕ, k ⟨2, by omega⟩ = 2 * n + 1 := by
      rcases h2 : k ⟨2, by omega⟩ with _ | m
      · omega
      · by_cases hev : m % 2 = 0
        · exact ⟨m / 2, by omega⟩
        · exfalso; exact hk_not_pos ⟨2, by omega⟩ (m / 2) (by omega)
    obtain ⟨n, hkn⟩ := hk2_odd
    have hlo : y ⟨0, by omega⟩ < -(4 : ℝ) ^ (n + 1) := by
      have hd0 := hy_dom ⟨0, by omega⟩
      rcases h0 : k ⟨0, by omega⟩ with _ | m
      · omega
      · by_cases hev : m % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
          rw [h0, staggeredShell_neg r, Shell.dom, mem_Ico] at hd0
          have hend : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
          rw [hend] at hd0
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        · exfalso; exact hk_not_pos ⟨0, by omega⟩ (m / 2) (by omega)
    have hhi : -(4 : ℝ) ^ n ≤ y ⟨4, by omega⟩ := by
      have hd4 := hy_dom ⟨4, by omega⟩
      rcases h4 : k ⟨4, by omega⟩ with _ | m
      · rw [h4, staggeredShell_zero, Shell.dom, mem_Ico] at hd4
        linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 4 by norm_num)]
      · by_cases hev : m % 2 = 0
        · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
          rw [h4, staggeredShell_neg r, Shell.dom, mem_Ico] at hd4
          have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        · exfalso; exact hk_not_pos ⟨4, by omega⟩ (m / 2) (by omega)
    exact hneg_nocross n (by linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 4 by norm_num)]) ⟨hlo, hhi⟩
  · push Not at hd32
    have hex_q : ∃ m : ℕ, d < (3 / 2 : ℝ) * (4 : ℝ) ^ (m + 1) := by
      obtain ⟨m, hm⟩ := exists_four_pow_gt (2 * d / 3)
      refine ⟨m, ?_⟩
      have h1 : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
      linarith
    classical
    set q := Nat.find hex_q with hq_def
    have hd_hi : d < (3 / 2 : ℝ) * (4 : ℝ) ^ (q + 1) := Nat.find_spec hex_q
    have hd_lo : (3 / 2 : ℝ) * (4 : ℝ) ^ q ≤ d := by
      cases hqc : q with
      | zero => simpa using hd32
      | succ m =>
        have hmin := Nat.find_min hex_q (show m < Nat.find hex_q by omega)
        push Not at hmin
        exact hmin
    -- Step A: `-(4 : ℝ) ^ (q + 2) ≤ y 0` (cannot start in `N_{r+1}` for `r ≥ q + 2`!).
    have hy0_ge : -(4 : ℝ) ^ (q + 2) ≤ y ⟨0, by omega⟩ := by
      by_contra hlt; push Not at hlt
      by_cases hy4_ge : -(4 : ℝ) ^ (q + 1) ≤ y ⟨4, by omega⟩
      · exact hneg_nocross (q + 1) hd_hi ⟨hlt, hy4_ge⟩
      · push Not at hy4_ge
        -- All 5 terms `< -4^{q+1}`, so every `k i = 2 r_i + 1` with `r_i ≥ q + 1`.
        -- Since `k 4 < k 2 < k 0`, `y` crosses `N_{r_2 + 1}` with `r_2 ≥ q + 1`, contradicting `hneg_nocross r_2`!
        have hk_neg : ∀ i : Fin 5, ∃ r : ℕ, k i = 2 * r + 1 ∧ q + 1 ≤ r := by
          intro i
          have hdi := hy_dom i
          have hyi_lt : y i < -(4 : ℝ) ^ (q + 1) := by
            simp [y] at hy4_ge ⊢
            have : (i.1 : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ i.2
            nlinarith
          rcases hi : k i with _ | m
          · rw [hi, staggeredShell_zero, Shell.dom, mem_Ico] at hdi
            have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at this; linarith
          · by_cases hev : m % 2 = 0
            · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
              rw [hi, staggeredShell_neg r, Shell.dom, mem_Ico] at hdi
              have hrq : q + 1 ≤ r := by
                by_contra hlt'; push Not at hlt'
                have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
                linarith
              exact ⟨r, rfl, hrq⟩
            · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
              rw [hi, staggeredShell_pos r, Shell.dom, mem_Ico] at hdi
              linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num),
                one_le_pow₀ (n := (q + 1)) (show (1 : ℝ) ≤ 4 by norm_num)]
        obtain ⟨r0, hr0, _⟩ := hk_neg ⟨0, by omega⟩
        obtain ⟨r2, hr2, hr2_ge⟩ := hk_neg ⟨2, by omega⟩
        obtain ⟨r4, hr4, _⟩ := hk_neg ⟨4, by omega⟩
        have hr42 : r4 + 1 ≤ r2 := by omega
        have hr20 : r2 + 1 ≤ r0 := by omega
        have hd0 := hy_dom ⟨0, by omega⟩; rw [hr0, staggeredShell_neg r0, Shell.dom, mem_Ico] at hd0
        have hend0 : -(4 : ℝ) ^ (r0 + 1) + 3 * (4 : ℝ) ^ r0 = -(4 : ℝ) ^ r0 := by rw [pow_succ]; ring
        rw [hend0] at hd0
        have hd4 := hy_dom ⟨4, by omega⟩; rw [hr4, staggeredShell_neg r4, Shell.dom, mem_Ico] at hd4
        have hlo : y ⟨0, by omega⟩ < -(4 : ℝ) ^ (r2 + 1) :=
          lt_of_lt_of_le hd0.2 (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hr20; linarith)
        have hhi : -(4 : ℝ) ^ r2 ≤ y ⟨4, by omega⟩ :=
          le_trans (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hr42; linarith) hd4.1
        have hdr2 : d < (3 / 2 : ℝ) * (4 : ℝ) ^ r2 :=
          lt_of_lt_of_le hd_hi (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hr2_ge; linarith)
        exact hneg_nocross r2 hdr2 ⟨hlo, hhi⟩
    -- Step B: `N_{q+2}` (`[-4^{q+2}, -4^{q+1})`) holds ≤ 2 terms, so `-(4 : ℝ) ^ (q + 1) ≤ y 2`!
    have hy2_ge : -(4 : ℝ) ^ (q + 1) ≤ y ⟨2, by omega⟩ := by
      by_contra hlt; push Not at hlt
      have hend : -(4 : ℝ) ^ (q + 2) + 3 * (4 : ℝ) ^ (q + 1) = -(4 : ℝ) ^ (q + 1) := by rw [pow_succ]; ring
      refine hat2 (2 * (q + 1) + 1) 0 (by omega) ⟨?_, ?_⟩
      · rw [staggeredShell_neg (q + 1), Shell.dom, mem_Ico, hend]
        exact ⟨hy0_ge, by simp [y] at hlt ⊢; nlinarith⟩
      · rw [staggeredShell_neg (q + 1), Shell.dom, mem_Ico, hend]
        exact ⟨by simp [y] at hy0_ge ⊢; nlinarith, hlt⟩
    -- Step C: `N_{q+1}` (`[-4^{q+1}, -4^q)`) has `H = (3/2) * 4^q ≤ d`, so holds ≤ 1 term!
    -- Hence `-(4 : ℝ) ^ q ≤ y 3`!
    have hy3_ge : -(4 : ℝ) ^ q ≤ y ⟨3, by omega⟩ := by
      by_contra hlt; push Not at hlt
      have hend : -(4 : ℝ) ^ (q + 1) + 3 * (4 : ℝ) ^ q = -(4 : ℝ) ^ q := by rw [pow_succ]; ring
      refine hneg_half q 2 (by omega) hd_lo ⟨?_, ?_⟩
      · rw [staggeredShell_neg q, Shell.dom, mem_Ico, hend]
        exact ⟨hy2_ge, by simp [y] at hlt ⊢; nlinarith⟩
      · rw [staggeredShell_neg q, Shell.dom, mem_Ico, hend]
        exact ⟨by simp [y] at hy2_ge ⊢; nlinarith, hlt⟩
    -- Step D: `y 4 < 2 * 4^q` (cannot visit `P_{r+1}` for any `r ≥ q`!).
    have hy4_lt : y ⟨4, by omega⟩ < 2 * (4 : ℝ) ^ q := by
      by_contra hge; push Not at hge
      -- Then `y 4 ∈ P_{r+1}` with `r ≥ q`, so `k 4 = 2r + 2 ≥ 2q + 2`, hence ALL `k i ≥ 2r + 2`!
      -- Therefore every `y i` is EITHER `< -4^{r+1}` OR `≥ 2 * 4^r`.
      -- Yet gap `2 * 4^r - (-4^{r+1}) = 6 * 4^r = (3/2) * 4^{r+1} ≥ (3/2) * 4^{q+1} > d`!
      -- So NO step crosses `[-4^{r+1}, 2 * 4^r)`, forcing ALL 5 terms into `P_{r+1}` (`≥ 2*4^r`),
      -- contradicting `hat2_idx 0`!
      have hk4_pos : ∃ r : ℕ, k ⟨4, by omega⟩ = 2 * r + 2 ∧ q ≤ r := by
        have hd4 := hy_dom ⟨4, by omega⟩
        rcases h4 : k ⟨4, by omega⟩ with _ | m
        · rw [h4, staggeredShell_zero, Shell.dom, mem_Ico] at hd4
          linarith [one_le_pow₀ (n := q) (show (1 : ℝ) ≤ 4 by norm_num)]
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h4, staggeredShell_neg r, Shell.dom, mem_Ico] at hd4
            have hend : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend] at hd4
            linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num),
              one_le_pow₀ (n := q) (show (1 : ℝ) ≤ 4 by norm_num)]
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h4, staggeredShell_pos r, Shell.dom, mem_Ico] at hd4
            have hend : 2 * (4 : ℝ) ^ r + 6 * (4 : ℝ) ^ r = 2 * (4 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
            rw [hend] at hd4
            have hqr : q ≤ r := by
              by_contra hlt'; push Not at hlt'
              have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            exact ⟨r, rfl, hqr⟩
      obtain ⟨r, hkr, hqr⟩ := hk4_pos
      have hall_ge : ∀ i : Fin 5, y i < -(4 : ℝ) ^ (r + 1) ∨ 2 * (4 : ℝ) ^ r ≤ y i := by
        intro i
        have hki : 2 * r + 2 ≤ k i := hkr ▸ hk_anti i ⟨4, by omega⟩ (Fin.le_last i)
        have hdi := hy_dom i
        rcases hi : k i with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
            rw [hi, staggeredShell_neg s, Shell.dom, mem_Ico] at hdi
            have hend : -(4 : ℝ) ^ (s + 1) + 3 * (4 : ℝ) ^ s = -(4 : ℝ) ^ s := by rw [pow_succ]; ring
            rw [hend] at hdi
            have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
            left; linarith
          · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
            rw [hi, staggeredShell_pos s, Shell.dom, mem_Ico] at hdi
            have : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
            right; linarith
      have hgap : d < 2 * (4 : ℝ) ^ r + (4 : ℝ) ^ (r + 1) := by
        have h4le : (4 : ℝ) ^ (q + 1) ≤ (4 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hrew : 2 * (4 : ℝ) ^ r + (4 : ℝ) ^ (r + 1) = (3 / 2 : ℝ) * (4 : ℝ) ^ (r + 1) := by
          rw [pow_succ]; ring
        linarith
      have h4 : 2 * (4 : ℝ) ^ r ≤ y ⟨4, by omega⟩ := by
        have hd4 := hy_dom ⟨4, by omega⟩
        rw [hkr, staggeredShell_pos r, Shell.dom, mem_Ico] at hd4; exact hd4.1
      have hstep : ∀ (a : ℕ) (ha : a + 1 < 5), 2 * (4 : ℝ) ^ r ≤ y ⟨a + 1, ha⟩ →
          2 * (4 : ℝ) ^ r ≤ y ⟨a, by omega⟩ := by
        intro a ha hge1
        rcases hall_ge ⟨a, by omega⟩ with hlt | hge0
        · have e1 : y ⟨a + 1, ha⟩ - y ⟨a, by omega⟩ = d := by simp [y]; ring
          linarith
        · exact hge0
      have h0 := hstep 0 (by omega) (hstep 1 (by omega) (hstep 2 (by omega) (hstep 3 (by omega) h4)))
      have hd4 := hy_dom ⟨4, by omega⟩; rw [hkr, staggeredShell_pos r, Shell.dom, mem_Ico] at hd4
      have hy0_in : y ⟨0, by omega⟩ ∈ (staggeredShell (2 * r + 2)).dom := by
        rw [staggeredShell_pos r, Shell.dom, mem_Ico]
        exact ⟨h0, by simp [y] at hd4 ⊢; nlinarith⟩
      have hk0_eq : k ⟨0, by omega⟩ = 2 * r + 2 := staggeredShellIdx_eq_of_mem hy0_in
      omega
    -- Step E: BOTH `y 3, y 4 ∈ [-4^q, 2 * 4^q)`!
    rcases hqc : q with _ | q'
    · -- `q = 0`: `[-1, 2) = I₀` with `H(I₀) = 3/2 ≤ d`, killed by `hzero_half`!
      rw [hqc] at hy3_ge hy4_lt hd_lo
      simp only [pow_zero, mul_one] at hy3_ge hy4_lt hd_lo
      refine hzero_half hd_lo 3 (by omega) ⟨?_, ?_⟩
      · rw [staggeredShell_zero, Shell.dom, mem_Ico]
        exact ⟨hy3_ge, by simp [y] at hy4_lt ⊢; linarith⟩
      · rw [staggeredShell_zero, Shell.dom, mem_Ico]
        exact ⟨by simp [y] at hy3_ge ⊢; linarith, by simp [y] at hy4_lt ⊢; linarith⟩
    · -- `q = q' + 1`: split `[-4^{q'+1}, 2 * 4^{q'+1}) = [-4^{q'+1}, 2 * 4^{q'}) ∪ P_{q'+1}`!
      rw [hqc] at hy3_ge hy4_lt hd_lo
      -- Each piece has length `(3/2) * 4^{q'+1} ≤ d`, and `y 3 < 2 * 4^{q'} ≤ y 4` would force
      -- `k 3 < 2 q' + 2 = k 4`, contradicting `k 4 ≤ k 3`!
      have e34 : y ⟨4, by omega⟩ - y ⟨3, by omega⟩ = d := by simp [y]; ring
      by_cases hy4_split : y ⟨4, by omega⟩ < 2 * (4 : ℝ) ^ q'
      · -- Both `y 3, y 4 ∈ [-4^{q'+1}, 2 * 4^{q'})` of length `(3/2) * 4^{q'+1} ≤ d`!
        have hlen : 2 * (4 : ℝ) ^ q' - -(4 : ℝ) ^ (q' + 1) = (3 / 2 : ℝ) * (4 : ℝ) ^ (q' + 1) := by
          rw [pow_succ]; ring
        linarith
      · push Not at hy4_split
        by_cases hy3_split : 2 * (4 : ℝ) ^ q' ≤ y ⟨3, by omega⟩
        · -- Both `y 3, y 4 ∈ [2 * 4^{q'}, 2 * 4^{q'+1})` of length `6 * 4^{q'} = (3/2) * 4^{q'+1} ≤ d`!
          have hlen : 2 * (4 : ℝ) ^ (q' + 1) - 2 * (4 : ℝ) ^ q' = (3 / 2 : ℝ) * (4 : ℝ) ^ (q' + 1) := by
            rw [pow_succ]; ring
          linarith
        · -- `y 3 ∈ [-4^{q'+1}, 2 * 4^{q'})` and `y 4 ∈ P_{q'+1}` (`k 4 = 2q' + 2`),
          -- forcing `k 3 < 2q' + 2 = k 4`, contradicting `k 4 ≤ k 3`!
          push Not at hy3_split
          have hend_p : 2 * (4 : ℝ) ^ q' + 6 * (4 : ℝ) ^ q' = 2 * (4 : ℝ) ^ (q' + 1) := by
            rw [pow_succ]; ring
          have hk4_eq : k ⟨4, by omega⟩ = 2 * q' + 2 :=
            staggeredShellIdx_eq_of_mem (by rw [staggeredShell_pos q', Shell.dom, mem_Ico, hend_p]; exact ⟨hy4_split, hy4_lt⟩)
          have hk3_lt : k ⟨3, by omega⟩ < 2 * q' + 2 := by
            have hd3 := hy_dom ⟨3, by omega⟩
            rcases h3 : k ⟨3, by omega⟩ with _ | m
            · omega
            · by_cases hev : m % 2 = 0
              · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
                rw [h3, staggeredShell_neg r, Shell.dom, mem_Ico] at hd3
                have hend : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
                rw [hend] at hd3
                have hr : r ≤ q' := by
                  by_contra hgt; push Not at hgt
                  have : (4 : ℝ) ^ (q' + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
                  linarith
                omega
              · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
                rw [h3, staggeredShell_pos r, Shell.dom, mem_Ico] at hd3
                have hr : r < q' := by
                  by_contra hge; push Not at hge
                  have : (4 : ℝ) ^ q' ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hge
                  linarith
                omega
          have h43 := hk_anti ⟨3, by omega⟩ ⟨4, by omega⟩ (by simp)
          omega

/-- **LANDMARK WAVE 3 THEOREM (`continuous_staggered_shells_five_ap_free`, #224)**:
The exact continuous counterpart of Adenwalla (2022): the Lebesgue-measure-preserving bijection
`staggeredShellMap : ℝ \ ℤ[1/2] ≃ [0, ∞) \ ℤ[1/2]` (`R = 4, s = 2`) contains **ZERO monotone
5-APs** (`k_cont^{a.e.} ≤ 4`)! -/
theorem continuous_staggered_shells_five_ap_free :
    ¬ MonotoneContAP staggeredShellMap (Set.univ \ dyadicRationals) 5 := by
  rintro ⟨x₀, d, hd, hmem, hinc | hdec⟩
  · exact staggered_increasing_no_5ap hd hmem hinc
  · exact staggered_decreasing_no_5ap hd hmem hdec

/-! ## Section 7: Symmetric `R = 4` Polarity-Matched Shells `p*` (`k_cont^{a.e.} ≤ 5`) -/

/-- Wave 2 Symmetric `R = 4` Polarity-Matched Shell Family `p*`:
- `k = 0`: `I₀ = [-1, 1)` → `[0, 2)` (len `2`, `1 - h`)
- `k = 2n + 1` (`n ≥ 0`): `P_{n+1} = [4^n, 4^{n+1})` → `[2·4^n, 5·4^n)` (len `3·4^n`, `1 - h`)
- `k = 2n + 2` (`n ≥ 0`): `N_{n+1} = [-4^{n+1}, -4^n)` → `[5·4^n, 8·4^n)` (len `3·4^n`, `h`). -/
noncomputable def polarityShell (k : ℕ) : Shell :=
  match k with
  | 0 => ⟨-1, 0, 2, by norm_num, true⟩
  | k + 1 =>
    if k % 2 = 0 then
      let n := k / 2
      ⟨(4 : ℝ) ^ n, 2 * (4 : ℝ) ^ n, 3 * (4 : ℝ) ^ n, by positivity, true⟩
    else
      let n := k / 2
      ⟨-(4 : ℝ) ^ (n + 1), 5 * (4 : ℝ) ^ n, 3 * (4 : ℝ) ^ n, by positivity, false⟩

private theorem polarityShell_zero :
    polarityShell 0 = ⟨-1, 0, 2, by norm_num, true⟩ := rfl

private theorem polarityShell_pos (n : ℕ) :
    polarityShell (2 * n + 1) =
      ⟨(4 : ℝ) ^ n, 2 * (4 : ℝ) ^ n, 3 * (4 : ℝ) ^ n, by positivity, true⟩ := by
  unfold polarityShell
  simp [show (2 * n) % 2 = 0 by omega, show (2 * n) / 2 = n by omega]

private theorem polarityShell_neg (n : ℕ) :
    polarityShell (2 * n + 2) =
      ⟨-(4 : ℝ) ^ (n + 1), 5 * (4 : ℝ) ^ n, 3 * (4 : ℝ) ^ n, by positivity, false⟩ := by
  unfold polarityShell
  simp [show (2 * n + 1) / 2 = n by omega]

theorem polarityShell_dom_cover : (⋃ k : ℕ, (polarityShell k).dom) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases h0 : -1 ≤ x ∧ x < 1
  · refine ⟨0, ?_⟩
    rw [polarityShell_zero, Shell.dom, mem_Ico]
    exact ⟨h0.1, by linarith [h0.2]⟩
  · push Not at h0
    by_cases hneg : x < -1
    · have hex : ∃ n : ℕ, -(4 : ℝ) ^ (n + 1) ≤ x := by
        obtain ⟨n, hn⟩ := exists_four_pow_gt (-x)
        refine ⟨n, ?_⟩
        have h1 : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        linarith
      classical
      set n := Nat.find hex with hn_def
      refine ⟨2 * n + 2, ?_⟩
      rw [polarityShell_neg n, Shell.dom, mem_Ico]
      have hend : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
      rw [hend]
      refine ⟨Nat.find_spec hex, ?_⟩
      cases hnc : n with
      | zero => simpa using hneg
      | succ m =>
        have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
        push Not at hmin
        exact hmin
    · push Not at hneg
      have hge1 : 1 ≤ x := h0 hneg
      have hex : ∃ n : ℕ, x < (4 : ℝ) ^ (n + 1) := by
        obtain ⟨n, hn⟩ := exists_four_pow_gt x
        refine ⟨n, ?_⟩
        have h1 : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
        linarith
      classical
      set n := Nat.find hex with hn_def
      refine ⟨2 * n + 1, ?_⟩
      rw [polarityShell_pos n, Shell.dom, mem_Ico]
      have hend : (4 : ℝ) ^ n + 3 * (4 : ℝ) ^ n = (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      rw [hend]
      refine ⟨?_, Nat.find_spec hex⟩
      cases hnc : n with
      | zero => simpa using hge1
      | succ m =>
        have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
        push Not at hmin
        exact hmin

theorem polarityShell_dom_disjoint :
    Pairwise (fun i j => Disjoint (polarityShell i).dom (polarityShell j).dom) := by
  have hmem : ∀ {k : ℕ} {x : ℝ}, x ∈ (polarityShell k).dom →
      (k = 0 ∧ -1 ≤ x ∧ x < 1) ∨
      (∃ n, k = 2 * n + 1 ∧ (4 : ℝ) ^ n ≤ x ∧ x < (4 : ℝ) ^ (n + 1)) ∨
      (∃ n, k = 2 * n + 2 ∧ -(4 : ℝ) ^ (n + 1) ≤ x ∧ x < -(4 : ℝ) ^ n) := by
    intro k x hx
    rcases k with _ | k
    · rw [polarityShell_zero, Shell.dom, mem_Ico] at hx
      exact Or.inl ⟨rfl, hx.1, by linarith [hx.2]⟩
    · by_cases hev : k % 2 = 0
      · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
        rw [polarityShell_pos n, Shell.dom, mem_Ico] at hx
        have hend : (4 : ℝ) ^ n + 3 * (4 : ℝ) ^ n = (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
        rw [hend] at hx
        exact Or.inr (Or.inl ⟨n, rfl, hx⟩)
      · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 1 := ⟨k / 2, by omega⟩
        rw [polarityShell_neg n, Shell.dom, mem_Ico] at hx
        have hend : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
        rw [hend] at hx
        exact Or.inr (Or.inr ⟨n, rfl, hx⟩)
  have hpow_ge : ∀ n : ℕ, (1 : ℝ) ≤ (4 : ℝ) ^ n := fun n => one_le_pow₀ (by norm_num)
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases hmem hxi with ⟨rfl, hi1, hi2⟩ | ⟨n, rfl, hi1, hi2⟩ | ⟨n, rfl, hi1, hi2⟩ <;>
    rcases hmem hxj with ⟨rfl, hj1, hj2⟩ | ⟨m, rfl, hj1, hj2⟩ | ⟨m, rfl, hj1, hj2⟩
  · exact hij rfl
  · linarith [hpow_ge m]
  · linarith [hpow_ge m]
  · linarith [hpow_ge n]
  · have hnm : n ≠ m := fun h => hij (by omega)
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  · linarith [hpow_ge n, hpow_ge m]
  · linarith [hpow_ge n]
  · linarith [hpow_ge n, hpow_ge m]
  · have hnm : n ≠ m := fun h => hij (by omega)
    rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith

theorem polarityShell_img_step (k : ℕ) :
    (polarityShell k).imgA + (polarityShell k).len = (polarityShell (k + 1)).imgA := by
  rcases k with _ | k
  · simp [polarityShell_zero, polarityShell_pos 0]
  · by_cases hev : k % 2 = 0
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
      rw [polarityShell_pos n, polarityShell_neg n]; dsimp only; ring
    · obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n + 1 := ⟨k / 2, by omega⟩
      rw [polarityShell_neg n, show 2 * n + 1 + 1 + 1 = 2 * (n + 1) + 1 by omega,
        polarityShell_pos (n + 1)]
      dsimp only; rw [pow_succ]; ring

theorem polarityShell_imgA_mono : StrictMono (fun k => (polarityShell k).imgA) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [← polarityShell_img_step k]
  linarith [(polarityShell k).hlen]

theorem polarityShell_img_lt_of_idx_lt {i j : ℕ} (hij : i < j) {u v : ℝ}
    (hu : u ∈ (polarityShell i).img) (hv : v ∈ (polarityShell j).img) : u < v := by
  have hle : (polarityShell (i + 1)).imgA ≤ (polarityShell j).imgA :=
    polarityShell_imgA_mono.monotone (Nat.succ_le_of_lt hij)
  rw [← polarityShell_img_step i] at hle
  linarith [hu.2, hv.1]

theorem polarityShell_img_disjoint :
    Pairwise (fun i j => Disjoint (polarityShell i).img (polarityShell j).img) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro y hyi hyj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact lt_irrefl y (polarityShell_img_lt_of_idx_lt hlt hyi hyj)
  · exact lt_irrefl y (polarityShell_img_lt_of_idx_lt hgt hyj hyi)

theorem polarityShell_img_cover : (⋃ k : ℕ, (polarityShell k).img) = Set.Ici (0 : ℝ) := by
  ext y
  simp only [mem_iUnion, mem_Ici]
  constructor
  · rintro ⟨k, hy⟩
    have hle : (polarityShell 0).imgA ≤ (polarityShell k).imgA :=
      polarityShell_imgA_mono.monotone (Nat.zero_le k)
    change (0 : ℝ) ≤ (polarityShell k).imgA at hle
    linarith [hy.1]
  · intro hy0
    have hex : ∃ k : ℕ, y < (polarityShell (k + 1)).imgA := by
      obtain ⟨n, hn⟩ := exists_four_pow_gt (y / 2)
      refine ⟨2 * n, ?_⟩
      rw [polarityShell_pos n]; dsimp only; linarith
    classical
    set k := Nat.find hex with hk_def
    refine ⟨k, ?_, ?_⟩
    · cases hkc : k with
      | zero => simpa [polarityShell_zero] using hy0
      | succ m =>
        have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
        push Not at hmin
        exact hmin
    · rw [polarityShell_img_step k]
      exact Nat.find_spec hex

noncomputable def polarityShellIdx (x : ℝ) : ℕ :=
  Classical.choose (mem_iUnion.mp (polarityShell_dom_cover.symm ▸ mem_univ x))

theorem mem_polarityShell_dom_idx (x : ℝ) : x ∈ (polarityShell (polarityShellIdx x)).dom :=
  Classical.choose_spec (mem_iUnion.mp (polarityShell_dom_cover.symm ▸ mem_univ x))

theorem polarityShellIdx_eq_of_mem {k : ℕ} {x : ℝ} (hx : x ∈ (polarityShell k).dom) :
    polarityShellIdx x = k := by
  by_contra hne
  exact Set.disjoint_left.mp (polarityShell_dom_disjoint hne) (mem_polarityShell_dom_idx x) hx

/-- The Wave 2 Symmetric `R = 4` Polarity-Matched Shell bijection `p* : ℝ → [0, ∞)`. -/
noncomputable def polarityShellMap (x : ℝ) : ℝ :=
  (polarityShell (polarityShellIdx x)).apply x

theorem polarityShellMap_eq_of_mem {k : ℕ} {x : ℝ} (hx : x ∈ (polarityShell k).dom) :
    polarityShellMap x = (polarityShell k).apply x := by
  unfold polarityShellMap
  rw [polarityShellIdx_eq_of_mem hx]

/-- Exact countable exception set in `ℝ` for `polarityShellMap` (`I₀` uses `⅓ℤ[1/2]`, outer shells
use `ℤ[1/2]`). -/
def polarityShellExc : Set ℝ :=
  ⋃ k : ℕ, (polarityShell k).dom ∩ (polarityShell k).excDom

/-- Exact countable exception set in `[0, ∞)` for `polarityShellMap`. -/
def polarityShellImgExc : Set ℝ :=
  ⋃ k : ℕ, (polarityShell k).img ∩ (polarityShell k).excImg

theorem polarityShellExc_countable : polarityShellExc.Countable := by
  refine countable_iUnion fun k => ?_
  have hsub : (polarityShell k).dom ∩ (polarityShell k).excDom ⊆
      (fun u => (polarityShell k).domA + (polarityShell k).len * u) '' triadicDyadics := by
    intro x ⟨_, hx⟩
    refine ⟨(x - (polarityShell k).domA) / (polarityShell k).len, hx, ?_⟩
    field_simp [(polarityShell k).hlen.ne']; ring
  exact (triadicDyadics_countable.image _).mono hsub

theorem polarityShellImgExc_countable : polarityShellImgExc.Countable := by
  refine countable_iUnion fun k => ?_
  have hsub : (polarityShell k).img ∩ (polarityShell k).excImg ⊆
      (fun u => (polarityShell k).imgA + (polarityShell k).len * u) '' triadicDyadics := by
    intro y ⟨_, hy⟩
    refine ⟨(y - (polarityShell k).imgA) / (polarityShell k).len, hy, ?_⟩
    field_simp [(polarityShell k).hlen.ne']; ring
  exact (triadicDyadics_countable.image _).mono hsub

theorem polarityShellExc_volume_zero : volume polarityShellExc = 0 :=
  polarityShellExc_countable.measure_zero volume

theorem polarityShellImgExc_volume_zero : volume polarityShellImgExc = 0 :=
  polarityShellImgExc_countable.measure_zero volume

theorem polarityShellMap_bijOn :
    Set.BijOn polarityShellMap (Set.univ \ polarityShellExc)
      (Set.Ici (0 : ℝ) \ polarityShellImgExc) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨_, hxc⟩
    have hdom := mem_polarityShell_dom_idx x
    have hxc' : x ∉ (polarityShell (polarityShellIdx x)).excDom := fun h =>
      hxc (mem_iUnion.mpr ⟨polarityShellIdx x, hdom, h⟩)
    obtain ⟨himg, hnotexc⟩ := (polarityShell (polarityShellIdx x)).apply_mem_img hdom hxc'
    refine ⟨by rw [← polarityShell_img_cover]; exact mem_iUnion.mpr ⟨polarityShellIdx x, himg⟩, ?_⟩
    intro hmem
    obtain ⟨m, hm_img, hm_exc⟩ := mem_iUnion.mp hmem
    have hmeq : m = polarityShellIdx x := by
      by_contra hne
      exact Set.disjoint_left.mp (polarityShell_img_disjoint hne) hm_img himg
    unfold polarityShellMap at hm_exc
    rw [hmeq] at hm_exc
    exact hnotexc hm_exc
  · rintro x ⟨_, hxc⟩ y ⟨_, hyc⟩ hxy
    have hxdom := mem_polarityShell_dom_idx x
    have hydom := mem_polarityShell_dom_idx y
    have hxc' : x ∉ (polarityShell (polarityShellIdx x)).excDom := fun h =>
      hxc (mem_iUnion.mpr ⟨polarityShellIdx x, hxdom, h⟩)
    have hyc' : y ∉ (polarityShell (polarityShellIdx y)).excDom := fun h =>
      hyc (mem_iUnion.mpr ⟨polarityShellIdx y, hydom, h⟩)
    have hxim := ((polarityShell (polarityShellIdx x)).apply_mem_img hxdom hxc').1
    have hyim := ((polarityShell (polarityShellIdx y)).apply_mem_img hydom hyc').1
    have hidx : polarityShellIdx x = polarityShellIdx y := by
      by_contra hne
      unfold polarityShellMap at hxy
      exact Set.disjoint_left.mp (polarityShell_img_disjoint hne) hxim (hxy ▸ hyim)
    unfold polarityShellMap at hxy
    rw [hidx] at hxy hxdom hxc'
    have h1 := (polarityShell (polarityShellIdx y)).inv_apply hxdom hxc'
    have h2 := (polarityShell (polarityShellIdx y)).inv_apply hydom hyc'
    rw [← h1, hxy, h2]
  · rintro y ⟨hy0, hyc⟩
    have hmem : y ∈ ⋃ k : ℕ, (polarityShell k).img := by rwa [polarityShell_img_cover]
    obtain ⟨k, hyk⟩ := mem_iUnion.mp hmem
    have hyc' : y ∉ (polarityShell k).excImg := fun h => hyc (mem_iUnion.mpr ⟨k, hyk, h⟩)
    obtain ⟨hxdom, hxexc⟩ := (polarityShell k).inv_mem_dom hyk hyc'
    refine ⟨(polarityShell k).inv y, ⟨mem_univ _, ?_⟩, ?_⟩
    · intro hm
      obtain ⟨m, hmdom, hmexc⟩ := mem_iUnion.mp hm
      have hmeq : m = k := by
        by_contra hne
        exact Set.disjoint_left.mp (polarityShell_dom_disjoint hne) hmdom hxdom
      exact hxexc (hmeq ▸ hmexc)
    · rw [polarityShellMap_eq_of_mem hxdom, (polarityShell k).apply_inv hyk hyc']

theorem polarityShellMap_measurePreserving :
    MeasurePreserving polarityShellMap volume (volume.restrict (Set.Ici (0 : ℝ))) :=
  piecewise_shell_measurePreserving polarityShell polarityShellMap
    polarityShell_dom_disjoint polarityShell_dom_cover
    polarityShell_img_disjoint polarityShell_img_cover
    (fun _ _ hx => polarityShellMap_eq_of_mem hx)

private theorem polarity_increasing_no_6ap {x₀ d : ℝ} (hd : 0 < d)
    (hmem : ∀ i : Fin 6, x₀ + (i.1 : ℝ) * d ∈ Set.univ \ polarityShellExc)
    (hinc : ∀ i j : Fin 6, i < j →
      polarityShellMap (x₀ + (i.1 : ℝ) * d) < polarityShellMap (x₀ + (j.1 : ℝ) * d)) : False := by
  let y : Fin 6 → ℝ := fun i => x₀ + (i.1 : ℝ) * d
  let k : Fin 6 → ℕ := fun i => polarityShellIdx (y i)
  have hy_dom : ∀ i : Fin 6, y i ∈ (polarityShell (k i)).dom := fun i => mem_polarityShell_dom_idx (y i)
  have hy_exc : ∀ (m : ℕ) (i : Fin 6), y i ∈ (polarityShell m).dom → y i ∉ (polarityShell m).excDom :=
    fun m i hdom hexc => (hmem i).2 (mem_iUnion.mpr ⟨m, hdom, hexc⟩)
  have hy_img : ∀ i : Fin 6, polarityShellMap (y i) ∈ (polarityShell (k i)).img := fun i =>
    ((polarityShell (k i)).apply_mem_img (hy_dom i) (hy_exc (k i) i (hy_dom i))).1
  have hat2 : ∀ (m : ℕ) (i : ℕ) (hi : i + 2 < 6),
      ¬ (y ⟨i, by omega⟩ ∈ (polarityShell m).dom ∧ y ⟨i + 2, hi⟩ ∈ (polarityShell m).dom) := by
    intro m i hi
    exact shellFamily_at_most_two_terms
      (S := polarityShell) (F := polarityShellMap) (D := Set.univ \ polarityShellExc)
      (fun _ _ hx => polarityShellMap_eq_of_mem hx)
      (fun r _ hx hdom hexc => hx.2 (mem_iUnion.mpr ⟨r, hdom, hexc⟩))
      (by omega) hd hmem (Or.inl hinc) m hi
  have hat2_idx : ∀ (i : ℕ) (hi : i + 2 < 6), k ⟨i, by omega⟩ ≠ k ⟨i + 2, hi⟩ := by
    intro i hi heq
    exact hat2 (k ⟨i, by omega⟩) i hi ⟨hy_dom _, by rw [heq]; exact hy_dom _⟩
  have hno_cross : ∀ (m : ℕ), (polarityShell m).flip = true → 2 * d < (polarityShell m).len →
      ¬ (y ⟨0, by omega⟩ < (polarityShell m).domA ∧
         (polarityShell m).domA + (polarityShell m).len ≤ y ⟨5, by omega⟩) := by
    intro m hfl hlen ⟨hlo, hhi⟩
    refine shellFamily_no_cross
      (S := polarityShell) (F := polarityShellMap) (D := Set.univ \ polarityShellExc)
      (fun _ _ hx => polarityShellMap_eq_of_mem hx)
      (fun r _ hx hdom hexc => hx.2 (mem_iUnion.mpr ⟨r, hdom, hexc⟩))
      (by omega) hd hmem (Or.inl hinc) m (fun _ => hinc) (fun hf => by rw [hfl] at hf; cases hf) hlen ⟨?_, ?_⟩
    · simpa [y] using hlo
    · simpa [y] using hhi
  have hk_mono : ∀ i j : Fin 6, i ≤ j → k i ≤ k j := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_contra hgt; push Not at hgt
      linarith [polarityShell_img_lt_of_idx_lt hgt (hy_img j) (hy_img i), hinc i j hlt]
  have hk02 : k ⟨0, by omega⟩ < k ⟨2, by omega⟩ :=
    lt_of_le_of_ne (hk_mono _ _ (by simp)) (hat2_idx 0 (by omega))
  have hk24 : k ⟨2, by omega⟩ < k ⟨4, by omega⟩ :=
    lt_of_le_of_ne (hk_mono _ _ (by simp)) (hat2_idx 2 (by omega))
  have hzero_half : (1 : ℝ) ≤ d → ∀ (i : ℕ) (hi : i + 1 < 6),
      ¬ (y ⟨i, by omega⟩ ∈ (polarityShell 0).dom ∧ y ⟨i + 1, hi⟩ ∈ (polarityShell 0).dom) := by
    rintro hd_ge i hi ⟨ha, hb⟩
    have e1 : y ⟨i, by omega⟩ + d = y ⟨i + 1, hi⟩ := by simp [y]; ring
    have hlt := (sharp_half_length_wall (s := polarityShell 0)
      (x₀ := y ⟨i, by omega⟩) (d := d) ha (hy_exc _ _ ha) (e1 ▸ hb) (e1 ▸ hy_exc _ _ hb)).1
      (by rw [polarityShell_zero])
    have hlt_app : (polarityShell 0).apply (y ⟨i, by omega⟩) <
        (polarityShell 0).apply (y ⟨i, by omega⟩ + d) := by
      rw [e1, ← polarityShellMap_eq_of_mem ha, ← polarityShellMap_eq_of_mem hb]
      exact hinc ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp)
    have hres := hlt hlt_app
    rw [polarityShell_zero] at hres; dsimp only at hres; linarith
  have hpos_nocross : ∀ n : ℕ, d < (3 / 2 : ℝ) * (4 : ℝ) ^ n →
      ¬ (y ⟨0, by omega⟩ < (4 : ℝ) ^ n ∧ (4 : ℝ) ^ (n + 1) ≤ y ⟨5, by omega⟩) := by
    intro n hdn ⟨hlo, hhi⟩
    have hnc := hno_cross (2 * n + 1) (by rw [polarityShell_pos n])
      (by rw [polarityShell_pos n]; dsimp only; linarith)
    apply hnc
    rw [polarityShell_pos n]; dsimp only
    refine ⟨hlo, ?_⟩
    have : (4 : ℝ) ^ n + 3 * (4 : ℝ) ^ n = (4 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    linarith
  by_cases hd1 : d < 1
  · -- `d < 1`: cannot cross ANY `P_{n+1}` (`H ≥ 3/2 > 1 > d`), and cannot jump `N_n → P_m` (`gap ≥ 5 > 1`).
    by_cases hy0_neg : y ⟨0, by omega⟩ < -1
    · have hk0_even : ∃ n, k ⟨0, by omega⟩ = 2 * n + 2 := by
        have hd0 := hy_dom ⟨0, by omega⟩
        rcases h0 : k ⟨0, by omega⟩ with _ | m
        · rw [h0, polarityShell_zero, Shell.dom, mem_Ico] at hd0; linarith
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h0, polarityShell_pos r, Shell.dom, mem_Ico] at hd0
            linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num)]
          · exact ⟨m / 2, by omega⟩
      obtain ⟨n, hkn⟩ := hk0_even
      have hgap : ∀ i : Fin 6, k i = 2 * n + 2 → (hi1 : i.1 + 1 < 6) →
          k ⟨i.1 + 1, hi1⟩ ≠ 2 * n + 2 → False := by
        intro i hi_eq hi1 hne
        have hgt : 2 * n + 2 < k ⟨i.1 + 1, hi1⟩ :=
          lt_of_le_of_ne (hi_eq ▸ hk_mono i ⟨i.1 + 1, hi1⟩ (Nat.le_succ _)) hne.symm
        have hdi := hy_dom i; rw [hi_eq, polarityShell_neg n, Shell.dom, mem_Ico] at hdi
        have hend : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
        rw [hend] at hdi
        have hdi1 := hy_dom ⟨i.1 + 1, hi1⟩
        have hy_step : y ⟨i.1 + 1, hi1⟩ = y i + d := by simp [y]; ring
        rcases hnext : k ⟨i.1 + 1, hi1⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [hnext, polarityShell_pos r, Shell.dom, mem_Ico] at hdi1
            have : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            have : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
            linarith
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [hnext, polarityShell_neg r, Shell.dom, mem_Ico] at hdi1
            have hend' : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend'] at hdi1
            have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
      by_cases hk1 : k ⟨1, by omega⟩ = 2 * n + 2
      · exact hgap ⟨1, by omega⟩ hk1 (by simp) (by intro h; exact hat2_idx 0 (by omega) (hkn.trans h.symm))
      · exact hgap ⟨0, by omega⟩ hkn (by simp) hk1
    · push Not at hy0_neg
      have hk_not_neg : ∀ i : Fin 6, ∀ m : ℕ, k i ≠ 2 * m + 2 := by
        intro i m hm
        have hdi := hy_dom i; rw [hm, polarityShell_neg m, Shell.dom, mem_Ico] at hdi
        have hend : -(4 : ℝ) ^ (m + 1) + 3 * (4 : ℝ) ^ m = -(4 : ℝ) ^ m := by rw [pow_succ]; ring
        rw [hend] at hdi
        have hyi_ge : -1 ≤ y i := by simp [y] at hy0_neg ⊢; nlinarith
        linarith [one_le_pow₀ (n := m) (show (1 : ℝ) ≤ 4 by norm_num)]
      have hk2_pos : ∃ n : ℕ, k ⟨2, by omega⟩ = 2 * n + 1 := by
        rcases h2 : k ⟨2, by omega⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · exact ⟨m / 2, by omega⟩
          · exfalso; exact hk_not_neg ⟨2, by omega⟩ (m / 2) (by omega)
      obtain ⟨n, hkn⟩ := hk2_pos
      have hlo : y ⟨0, by omega⟩ < (4 : ℝ) ^ n := by
        have hd0 := hy_dom ⟨0, by omega⟩
        rcases h0 : k ⟨0, by omega⟩ with _ | m
        · rw [h0, polarityShell_zero, Shell.dom, mem_Ico] at hd0
          linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 4 by norm_num)]
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h0, polarityShell_pos r, Shell.dom, mem_Ico] at hd0
            have hend : (4 : ℝ) ^ r + 3 * (4 : ℝ) ^ r = (4 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
            rw [hend] at hd0
            have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          · exfalso; exact hk_not_neg ⟨0, by omega⟩ (m / 2) (by omega)
      have hhi : (4 : ℝ) ^ (n + 1) ≤ y ⟨5, by omega⟩ := by
        have hd5 := hy_dom ⟨5, by omega⟩
        have hk5_gt : 2 * n + 1 < k ⟨5, by omega⟩ := lt_of_lt_of_le (hkn ▸ hk24) (hk_mono _ _ (by simp))
        rcases h5 : k ⟨5, by omega⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h5, polarityShell_pos r, Shell.dom, mem_Ico] at hd5
            have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          · exfalso; exact hk_not_neg ⟨5, by omega⟩ (m / 2) (by omega)
      exact hpos_nocross n (by linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 4 by norm_num)]) ⟨hlo, hhi⟩
  · push Not at hd1
    have hex_q : ∃ m : ℕ, d < (4 : ℝ) ^ (m + 1) := by
      obtain ⟨m, hm⟩ := exists_four_pow_gt d
      exact ⟨m, lt_of_lt_of_le hm (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))⟩
    classical
    set q := Nat.find hex_q with hq_def
    have hd_hi : d < (4 : ℝ) ^ (q + 1) := Nat.find_spec hex_q
    have hd_lo : (4 : ℝ) ^ q ≤ d := by
      cases hqc : q with
      | zero => simpa using hd1
      | succ m =>
        have hmin := Nat.find_min hex_q (show m < Nat.find hex_q by omega)
        push Not at hmin; exact hmin
    -- `H(P_{q+2}) = (3/2) * 4^{q+1} > 4^{q+1} > d`, so `y 5 < 4^{q+2}`!
    have hy5_lt : y ⟨5, by omega⟩ < (4 : ℝ) ^ (q + 2) := by
      by_contra hge; push Not at hge
      by_cases hy0_lt : y ⟨0, by omega⟩ < (4 : ℝ) ^ (q + 1)
      · exact hpos_nocross (q + 1) (by linarith [one_le_pow₀ (n := (q + 1)) (show (1 : ℝ) ≤ 4 by norm_num)]) ⟨hy0_lt, hge⟩
      · push Not at hy0_lt
        have hk_pos : ∀ i : Fin 6, ∃ r : ℕ, k i = 2 * r + 1 ∧ q + 1 ≤ r := by
          intro i
          have hdi := hy_dom i
          have hyi_ge : (4 : ℝ) ^ (q + 1) ≤ y i := by simp [y] at hy0_lt ⊢; nlinarith
          rcases hi : k i with _ | m
          · rw [hi, polarityShell_zero, Shell.dom, mem_Ico] at hdi
            have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at this; linarith
          · by_cases hev : m % 2 = 0
            · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
              rw [hi, polarityShell_pos r, Shell.dom, mem_Ico] at hdi
              have hend : (4 : ℝ) ^ r + 3 * (4 : ℝ) ^ r = (4 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
              rw [hend] at hdi
              have hrq : q + 1 ≤ r := by
                by_contra hlt'; push Not at hlt'
                have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
                linarith
              exact ⟨r, rfl, hrq⟩
            · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
              rw [hi, polarityShell_neg r, Shell.dom, mem_Ico] at hdi
              have hend : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
              rw [hend] at hdi
              linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num),
                one_le_pow₀ (n := (q + 1)) (show (1 : ℝ) ≤ 4 by norm_num)]
        obtain ⟨r0, hr0, _⟩ := hk_pos ⟨0, by omega⟩
        obtain ⟨r2, hr2, hr2_ge⟩ := hk_pos ⟨2, by omega⟩
        obtain ⟨r5, hr5, _⟩ := hk_pos ⟨5, by omega⟩
        have hr02 : r0 + 1 ≤ r2 := by omega
        have hr25 : r2 + 1 ≤ r5 := by
          have := lt_of_lt_of_le hk24 (hk_mono ⟨4, by omega⟩ ⟨5, by omega⟩ (by simp))
          omega
        have hd0 := hy_dom ⟨0, by omega⟩; rw [hr0, polarityShell_pos r0, Shell.dom, mem_Ico] at hd0
        have hend0 : (4 : ℝ) ^ r0 + 3 * (4 : ℝ) ^ r0 = (4 : ℝ) ^ (r0 + 1) := by rw [pow_succ]; ring
        rw [hend0] at hd0
        have hd5 := hy_dom ⟨5, by omega⟩; rw [hr5, polarityShell_pos r5, Shell.dom, mem_Ico] at hd5
        have hlo : y ⟨0, by omega⟩ < (4 : ℝ) ^ r2 :=
          lt_of_lt_of_le hd0.2 (pow_le_pow_right₀ (by norm_num) hr02)
        have hhi : (4 : ℝ) ^ (r2 + 1) ≤ y ⟨5, by omega⟩ :=
          le_trans (pow_le_pow_right₀ (by norm_num) hr25) hd5.1
        have hdr2 : d < (3 / 2 : ℝ) * (4 : ℝ) ^ r2 := by
          have : (4 : ℝ) ^ (q + 1) ≤ (4 : ℝ) ^ r2 := pow_le_pow_right₀ (by norm_num) hr2_ge
          linarith [one_le_pow₀ (n := r2) (show (1 : ℝ) ≤ 4 by norm_num)]
        exact hpos_nocross r2 hdr2 ⟨hlo, hhi⟩
    -- `P_{q+2}` (`[4^{q+1}, 4^{q+2})`) holds ≤ 2 terms → `y 3 < 4^{q+1}`!
    have hy3_lt : y ⟨3, by omega⟩ < (4 : ℝ) ^ (q + 1) := by
      by_contra hge; push Not at hge
      have hend : (4 : ℝ) ^ (q + 1) + 3 * (4 : ℝ) ^ (q + 1) = (4 : ℝ) ^ (q + 2) := by rw [pow_succ]; ring
      refine hat2 (2 * (q + 1) + 1) 3 (by omega) ⟨?_, ?_⟩
      · rw [polarityShell_pos (q + 1), Shell.dom, mem_Ico, hend]
        exact ⟨hge, by simp [y] at hy5_lt ⊢; nlinarith⟩
      · rw [polarityShell_pos (q + 1), Shell.dom, mem_Ico, hend]
        exact ⟨by simp [y] at hge ⊢; nlinarith, hy5_lt⟩
    -- Check `y 2 < 4^q`!
    -- Either `y 2 < 4^q` OR `y 2, y 3 ∈ P_{q+1}` (then `y 2, y 3` are in `P_{q+1}` and `y 4` must be
    -- `≥ 4^{q+1}` since `P_{q+1}` holds ≤ 2 terms, so `P_{q+1}` is CROSSED if `y 1 < 4^q`, killed by
    -- `shell_crossed_at_most_one`! And if `y 1 ≥ 4^q`, `y 1, y 2, y 3 ∈ P_{q+1}`, killed by `hat2`!).
    have hy2_lt : y ⟨2, by omega⟩ < (4 : ℝ) ^ q := by
      by_contra hge; push Not at hge
      have hend : (4 : ℝ) ^ q + 3 * (4 : ℝ) ^ q = (4 : ℝ) ^ (q + 1) := by rw [pow_succ]; ring
      have hy2_in : y ⟨2, by omega⟩ ∈ (polarityShell (2 * q + 1)).dom := by
        rw [polarityShell_pos q, Shell.dom, mem_Ico, hend]
        exact ⟨hge, by simp [y] at hy3_lt ⊢; linarith⟩
      have hy3_in : y ⟨3, by omega⟩ ∈ (polarityShell (2 * q + 1)).dom := by
        rw [polarityShell_pos q, Shell.dom, mem_Ico, hend]
        exact ⟨by simp [y] at hge ⊢; linarith, hy3_lt⟩
      have hy1_lt : y ⟨1, by omega⟩ < (4 : ℝ) ^ q := by
        by_contra h1ge; push Not at h1ge
        exact hat2 (2 * q + 1) 1 (by omega)
          ⟨by rw [polarityShell_pos q, Shell.dom, mem_Ico, hend]; exact ⟨h1ge, by simp [y] at hy3_lt ⊢; nlinarith⟩,
           hy3_in⟩
      have hy4_ge : (4 : ℝ) ^ (q + 1) ≤ y ⟨4, by omega⟩ := by
        by_contra h4lt; push Not at h4lt
        exact hat2 (2 * q + 1) 2 (by omega) ⟨hy2_in,
          by rw [polarityShell_pos q, Shell.dom, mem_Ico, hend]; exact ⟨by simp [y] at hge ⊢; nlinarith, h4lt⟩⟩
      have e23 : y ⟨2, by omega⟩ + d = y ⟨3, by omega⟩ := by simp [y]; ring
      have hcr := (shell_crossed_at_most_one (s := polarityShell (2 * q + 1)) (x₀ := y ⟨2, by omega⟩) (d := d)
        hd hy2_in (hy_exc _ _ hy2_in) (e23 ▸ hy3_in) (e23 ▸ hy_exc _ _ hy3_in)
        (by rw [polarityShell_pos q]; dsimp only; simp [y] at hy1_lt ⊢; linarith)
        (by rw [polarityShell_pos q]; dsimp only; rw [hend]; simp [y] at hy4_ge ⊢; linarith)).1
        (by rw [polarityShell_pos q])
      apply hcr
      rw [e23, ← polarityShellMap_eq_of_mem hy2_in, ← polarityShellMap_eq_of_mem hy3_in]
      exact hinc ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp)
    -- Now `y 0 < y 1 < y 2 < 4^q` (THREE terms `< 4^q`!)!
    by_cases hy0_ge : -1 ≤ y ⟨0, by omega⟩
    · -- `y 0, y 1, y 2 ∈ [-1, 4^q)`:
      rcases hqc : q with _ | q'
      · -- `[-1, 1) = I₀` holds ≤ 1 term since `d ≥ 1` (`hzero_half`)!
        rw [hqc] at hy2_lt hd_lo
        simp only [pow_zero] at hy2_lt hd_lo
        refine hzero_half hd_lo 0 (by omega) ⟨?_, ?_⟩
        · rw [polarityShell_zero, Shell.dom, mem_Ico]; exact ⟨hy0_ge, by simp [y] at hy2_lt ⊢; linarith⟩
        · rw [polarityShell_zero, Shell.dom, mem_Ico]; exact ⟨by simp [y] at hy0_ge ⊢; linarith, by simp [y] at hy2_lt ⊢; linarith⟩
      · -- `len([-1, 4^{q'+1})) = 4^{q'+1} + 1 < 2 * 4^{q'+1} ≤ 2 * d` (since `4^{q'+1} ≥ 4 > 1`),
        rw [hqc] at hy2_lt hd_lo
        -- contradicting `y 2 - y 0 = 2 * d`!
        have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ (q' + 1) := by
          have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) (show 1 ≤ q' + 1 by omega)
          norm_num at this; exact this
        have e02 : y ⟨2, by omega⟩ - y ⟨0, by omega⟩ = 2 * d := by simp [y]
        linarith
    · -- `y 0 < -1` (`y 0 ∈ N_{n+1}`, `k 0 = 2n + 2`):
      -- Then `y 1` cannot be in `N_{n+1}` unless `d < 3 * 4^n` (then `y 2 ∈ P_r` with `r ≥ n + 1`
      -- gives `d = y 2 - y 1 ≥ 4^{n+1} + 4^n = 5 * 4^n > 3 * 4^n > d`, contradiction!).
      -- So `y 1 ∈ P_{r+1}` (`r ≥ n + 1`), forcing `y 1 ≥ 4^{n+1}` and `y 2 < 4^q`, so `y 1, y 2 ∈ [4^{n+1}, 4^q)`
      -- of length `< 4^q ≤ d`, contradiction!
      push Not at hy0_ge
      have hk0_neg : ∃ n, k ⟨0, by omega⟩ = 2 * n + 2 := by
        have hd0 := hy_dom ⟨0, by omega⟩
        rcases h0 : k ⟨0, by omega⟩ with _ | m
        · rw [h0, polarityShell_zero, Shell.dom, mem_Ico] at hd0; linarith
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h0, polarityShell_pos r, Shell.dom, mem_Ico] at hd0
            linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num)]
          · exact ⟨m / 2, by omega⟩
      obtain ⟨n, hkn⟩ := hk0_neg
      have hd0 := hy_dom ⟨0, by omega⟩; rw [hkn, polarityShell_neg n, Shell.dom, mem_Ico] at hd0
      have hend0 : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
      rw [hend0] at hd0
      by_cases hk1 : k ⟨1, by omega⟩ = 2 * n + 2
      · have hd1 := hy_dom ⟨1, by omega⟩; rw [hk1, polarityShell_neg n, Shell.dom, mem_Ico, hend0] at hd1
        have e01 : y ⟨1, by omega⟩ - y ⟨0, by omega⟩ = d := by simp [y]
        have e12 : y ⟨2, by omega⟩ - y ⟨1, by omega⟩ = d := by simp [y]; ring
        have hd_lt_n : d < 3 * (4 : ℝ) ^ n := by rw [pow_succ] at hd0; linarith
        have hk2_gt : 2 * n + 2 < k ⟨2, by omega⟩ := by
          have := hk_mono ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
          have := hat2_idx 0 (by omega)
          omega
        have hd2 := hy_dom ⟨2, by omega⟩
        rcases h2 : k ⟨2, by omega⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h2, polarityShell_pos r, Shell.dom, mem_Ico] at hd2
            have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
            rw [pow_succ] at this; linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 4 by norm_num)]
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h2, polarityShell_neg r, Shell.dom, mem_Ico] at hd2
            have hend' : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend'] at hd2
            have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
      · have hk1_gt : 2 * n + 2 < k ⟨1, by omega⟩ :=
          lt_of_le_of_ne (hkn ▸ hk_mono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)) (Ne.symm hk1)
        have hd1 := hy_dom ⟨1, by omega⟩
        have e01 : y ⟨1, by omega⟩ - y ⟨0, by omega⟩ = d := by simp [y]
        have e12 : y ⟨2, by omega⟩ - y ⟨1, by omega⟩ = d := by simp [y]; ring
        rcases h1 : k ⟨1, by omega⟩ with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h1, polarityShell_pos r, Shell.dom, mem_Ico] at hd1
            -- `y 1 ≥ 4^r > 0` and `y 2 < 4^q`, so `d = y 2 - y 1 < 4^q ≤ d`, contradiction!
            linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num)]
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h1, polarityShell_neg r, Shell.dom, mem_Ico] at hd1
            have hend' : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend'] at hd1
            have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith

private theorem polarity_decreasing_no_6ap {x₀ d : ℝ} (hd : 0 < d)
    (hmem : ∀ i : Fin 6, x₀ + (i.1 : ℝ) * d ∈ Set.univ \ polarityShellExc)
    (hdec : ∀ i j : Fin 6, i < j →
      polarityShellMap (x₀ + (j.1 : ℝ) * d) < polarityShellMap (x₀ + (i.1 : ℝ) * d)) : False := by
  let y : Fin 6 → ℝ := fun i => x₀ + (i.1 : ℝ) * d
  let k : Fin 6 → ℕ := fun i => polarityShellIdx (y i)
  have hy_dom : ∀ i : Fin 6, y i ∈ (polarityShell (k i)).dom := fun i => mem_polarityShell_dom_idx (y i)
  have hy_exc : ∀ (m : ℕ) (i : Fin 6), y i ∈ (polarityShell m).dom → y i ∉ (polarityShell m).excDom :=
    fun m i hdom hexc => (hmem i).2 (mem_iUnion.mpr ⟨m, hdom, hexc⟩)
  have hy_img : ∀ i : Fin 6, polarityShellMap (y i) ∈ (polarityShell (k i)).img := fun i =>
    ((polarityShell (k i)).apply_mem_img (hy_dom i) (hy_exc (k i) i (hy_dom i))).1
  have hat2 : ∀ (m : ℕ) (i : ℕ) (hi : i + 2 < 6),
      ¬ (y ⟨i, by omega⟩ ∈ (polarityShell m).dom ∧ y ⟨i + 2, hi⟩ ∈ (polarityShell m).dom) := by
    intro m i hi
    exact shellFamily_at_most_two_terms
      (S := polarityShell) (F := polarityShellMap) (D := Set.univ \ polarityShellExc)
      (fun _ _ hx => polarityShellMap_eq_of_mem hx)
      (fun r _ hx hdom hexc => hx.2 (mem_iUnion.mpr ⟨r, hdom, hexc⟩))
      (by omega) hd hmem (Or.inr hdec) m hi
  have hat2_idx : ∀ (i : ℕ) (hi : i + 2 < 6), k ⟨i, by omega⟩ ≠ k ⟨i + 2, hi⟩ := by
    intro i hi heq
    exact hat2 (k ⟨i, by omega⟩) i hi ⟨hy_dom _, by rw [heq]; exact hy_dom _⟩
  have hno_cross : ∀ (m : ℕ), (polarityShell m).flip = false → 2 * d < (polarityShell m).len →
      ¬ (y ⟨0, by omega⟩ < (polarityShell m).domA ∧
         (polarityShell m).domA + (polarityShell m).len ≤ y ⟨5, by omega⟩) := by
    intro m hfl hlen ⟨hlo, hhi⟩
    refine shellFamily_no_cross
      (S := polarityShell) (F := polarityShellMap) (D := Set.univ \ polarityShellExc)
      (fun _ _ hx => polarityShellMap_eq_of_mem hx)
      (fun r _ hx hdom hexc => hx.2 (mem_iUnion.mpr ⟨r, hdom, hexc⟩))
      (by omega) hd hmem (Or.inr hdec) m (fun hf => by rw [hfl] at hf; cases hf) (fun _ => hdec) hlen ⟨?_, ?_⟩
    · simpa [y] using hlo
    · simpa [y] using hhi
  have hk_anti : ∀ i j : Fin 6, i ≤ j → k j ≤ k i := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_contra hgt; push Not at hgt
      linarith [polarityShell_img_lt_of_idx_lt hgt (hy_img i) (hy_img j), hdec i j hlt]
  have hk53 : k ⟨5, by omega⟩ < k ⟨3, by omega⟩ :=
    lt_of_le_of_ne (hk_anti _ _ (by simp)) (hat2_idx 3 (by omega)).symm
  have hk31 : k ⟨3, by omega⟩ < k ⟨1, by omega⟩ :=
    lt_of_le_of_ne (hk_anti _ _ (by simp)) (hat2_idx 1 (by omega)).symm
  have hneg_nocross : ∀ n : ℕ, d < (3 / 2 : ℝ) * (4 : ℝ) ^ n →
      ¬ (y ⟨0, by omega⟩ < -(4 : ℝ) ^ (n + 1) ∧ -(4 : ℝ) ^ n ≤ y ⟨5, by omega⟩) := by
    intro n hdn ⟨hlo, hhi⟩
    have hnc := hno_cross (2 * n + 2) (by rw [polarityShell_neg n])
      (by rw [polarityShell_neg n]; dsimp only; linarith)
    apply hnc
    rw [polarityShell_neg n]; dsimp only
    refine ⟨hlo, ?_⟩
    have : -(4 : ℝ) ^ (n + 1) + 3 * (4 : ℝ) ^ n = -(4 : ℝ) ^ n := by rw [pow_succ]; ring
    linarith
  by_cases hd1 : d < 1
  · -- `d < 1`: cannot jump from `N_n` to `P_m` (`gap ≥ 2 > 1`), so `y 5 < 1`, hence all 6 terms
    -- lie in `{..., N_2, N_1, I_0}`, forcing `N_{n+1}` to be crossed!
    have hy5_lt1 : y ⟨5, by omega⟩ < 1 := by
      by_contra hge; push Not at hge
      have hk5_pos : ∃ r : ℕ, k ⟨5, by omega⟩ = 2 * r + 1 := by
        have hd5 := hy_dom ⟨5, by omega⟩
        rcases h5 : k ⟨5, by omega⟩ with _ | m
        · rw [h5, polarityShell_zero, Shell.dom, mem_Ico] at hd5; linarith
        · by_cases hev : m % 2 = 0
          · exact ⟨m / 2, by omega⟩
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h5, polarityShell_neg r, Shell.dom, mem_Ico] at hd5
            have hend : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend] at hd5
            linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num)]
      obtain ⟨r, hkr⟩ := hk5_pos
      have hall_ge : ∀ i : Fin 6, y i < -(4 : ℝ) ^ r ∨ (4 : ℝ) ^ r ≤ y i := by
        intro i
        have hki : 2 * r + 1 ≤ k i := hkr ▸ hk_anti i ⟨5, by omega⟩ (Fin.le_last i)
        have hdi := hy_dom i
        rcases hi : k i with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
            rw [hi, polarityShell_pos s, Shell.dom, mem_Ico] at hdi
            have : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
            right; linarith
          · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
            rw [hi, polarityShell_neg s, Shell.dom, mem_Ico] at hdi
            have hend : -(4 : ℝ) ^ (s + 1) + 3 * (4 : ℝ) ^ s = -(4 : ℝ) ^ s := by rw [pow_succ]; ring
            rw [hend] at hdi
            have : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
            left; linarith
      have h5 : (4 : ℝ) ^ r ≤ y ⟨5, by omega⟩ := by
        have hd5 := hy_dom ⟨5, by omega⟩; rw [hkr, polarityShell_pos r, Shell.dom, mem_Ico] at hd5; exact hd5.1
      have hstep : ∀ (a : ℕ) (ha : a + 1 < 6), (4 : ℝ) ^ r ≤ y ⟨a + 1, ha⟩ →
          (4 : ℝ) ^ r ≤ y ⟨a, by omega⟩ := by
        intro a ha hge1
        rcases hall_ge ⟨a, by omega⟩ with hlt | hge0
        · have e1 : y ⟨a + 1, ha⟩ - y ⟨a, by omega⟩ = d := by simp [y]; ring
          linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num)]
        · exact hge0
      have h0 := hstep 0 (by omega) (hstep 1 (by omega) (hstep 2 (by omega)
        (hstep 3 (by omega) (hstep 4 (by omega) h5))))
      have hd5 := hy_dom ⟨5, by omega⟩; rw [hkr, polarityShell_pos r, Shell.dom, mem_Ico] at hd5
      have hy0_in : y ⟨0, by omega⟩ ∈ (polarityShell (2 * r + 1)).dom := by
        rw [polarityShell_pos r, Shell.dom, mem_Ico]
        exact ⟨h0, by simp [y] at hd5 ⊢; nlinarith⟩
      have hk0_eq : k ⟨0, by omega⟩ = 2 * r + 1 := polarityShellIdx_eq_of_mem hy0_in
      have := hk_anti ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp)
      omega
    have hk_not_pos : ∀ i : Fin 6, ∀ m : ℕ, k i ≠ 2 * m + 1 := by
      intro i m hm
      have hdi := hy_dom i; rw [hm, polarityShell_pos m, Shell.dom, mem_Ico] at hdi
      have hyi_lt : y i < 1 := by
        simp [y] at hy5_lt1 ⊢
        have : (i.1 : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ i.2
        nlinarith
      linarith [one_le_pow₀ (n := m) (show (1 : ℝ) ≤ 4 by norm_num)]
    have hk3_neg : ∃ n : ℕ, k ⟨3, by omega⟩ = 2 * n + 2 := by
      rcases h3 : k ⟨3, by omega⟩ with _ | m
      · omega
      · by_cases hev : m % 2 = 0
        · exfalso; exact hk_not_pos ⟨3, by omega⟩ (m / 2) (by omega)
        · exact ⟨m / 2, by omega⟩
    obtain ⟨n, hkn⟩ := hk3_neg
    have hlo : y ⟨0, by omega⟩ < -(4 : ℝ) ^ (n + 1) := by
      have hd0 := hy_dom ⟨0, by omega⟩
      have hk0_gt : 2 * n + 2 < k ⟨0, by omega⟩ := lt_of_lt_of_le (hkn ▸ hk31) (hk_anti _ _ (by simp))
      rcases h0 : k ⟨0, by omega⟩ with _ | m
      · omega
      · by_cases hev : m % 2 = 0
        · exfalso; exact hk_not_pos ⟨0, by omega⟩ (m / 2) (by omega)
        · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
          rw [h0, polarityShell_neg r, Shell.dom, mem_Ico] at hd0
          have hend : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
          rw [hend] at hd0
          have : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
    have hhi : -(4 : ℝ) ^ n ≤ y ⟨5, by omega⟩ := by
      have hd5 := hy_dom ⟨5, by omega⟩
      rcases h5 : k ⟨5, by omega⟩ with _ | m
      · rw [h5, polarityShell_zero, Shell.dom, mem_Ico] at hd5
        linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 4 by norm_num)]
      · by_cases hev : m % 2 = 0
        · exfalso; exact hk_not_pos ⟨5, by omega⟩ (m / 2) (by omega)
        · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
          rw [h5, polarityShell_neg r, Shell.dom, mem_Ico] at hd5
          have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
    exact hneg_nocross n (by linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 4 by norm_num)]) ⟨hlo, hhi⟩
  · push Not at hd1
    have hex_q : ∃ m : ℕ, d < (4 : ℝ) ^ (m + 1) := by
      obtain ⟨m, hm⟩ := exists_four_pow_gt d
      exact ⟨m, lt_of_lt_of_le hm (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))⟩
    classical
    set q := Nat.find hex_q with hq_def
    have hd_hi : d < (4 : ℝ) ^ (q + 1) := Nat.find_spec hex_q
    have hd_lo : (4 : ℝ) ^ q ≤ d := by
      cases hqc : q with
      | zero => simpa using hd1
      | succ m =>
        have hmin := Nat.find_min hex_q (show m < Nat.find hex_q by omega)
        push Not at hmin; exact hmin
    -- Step A: `-(4 : ℝ) ^ (q + 2) ≤ y 0` (cannot start in `N_{r+1}` for `r ≥ q + 2`).
    have hy0_ge : -(4 : ℝ) ^ (q + 2) ≤ y ⟨0, by omega⟩ := by
      by_contra hlt; push Not at hlt
      by_cases hy5_ge : -(4 : ℝ) ^ (q + 1) ≤ y ⟨5, by omega⟩
      · exact hneg_nocross (q + 1) (by linarith [one_le_pow₀ (n := (q + 1)) (show (1 : ℝ) ≤ 4 by norm_num)]) ⟨hlt, hy5_ge⟩
      · push Not at hy5_ge
        have hk_neg : ∀ i : Fin 6, ∃ r : ℕ, k i = 2 * r + 2 ∧ q + 1 ≤ r := by
          intro i
          have hdi := hy_dom i
          have hyi_lt : y i < -(4 : ℝ) ^ (q + 1) := by
            simp [y] at hy5_ge ⊢
            have : (i.1 : ℝ) ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ i.2
            nlinarith
          rcases hi : k i with _ | m
          · rw [hi, polarityShell_zero, Shell.dom, mem_Ico] at hdi
            have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at this; linarith
          · by_cases hev : m % 2 = 0
            · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
              rw [hi, polarityShell_pos r, Shell.dom, mem_Ico] at hdi
              linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num),
                one_le_pow₀ (n := (q + 1)) (show (1 : ℝ) ≤ 4 by norm_num)]
            · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
              rw [hi, polarityShell_neg r, Shell.dom, mem_Ico] at hdi
              have hrq : q + 1 ≤ r := by
                by_contra hlt'; push Not at hlt'
                have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
                linarith
              exact ⟨r, rfl, hrq⟩
        obtain ⟨r0, hr0, _⟩ := hk_neg ⟨0, by omega⟩
        obtain ⟨r3, hr3, hr3_ge⟩ := hk_neg ⟨3, by omega⟩
        obtain ⟨r5, hr5, _⟩ := hk_neg ⟨5, by omega⟩
        have hr53 : r5 + 1 ≤ r3 := by omega
        have hr30 : r3 + 1 ≤ r0 := by
          have := lt_of_lt_of_le hk31 (hk_anti ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp))
          omega
        have hd0 := hy_dom ⟨0, by omega⟩; rw [hr0, polarityShell_neg r0, Shell.dom, mem_Ico] at hd0
        have hend0 : -(4 : ℝ) ^ (r0 + 1) + 3 * (4 : ℝ) ^ r0 = -(4 : ℝ) ^ r0 := by rw [pow_succ]; ring
        rw [hend0] at hd0
        have hd5 := hy_dom ⟨5, by omega⟩; rw [hr5, polarityShell_neg r5, Shell.dom, mem_Ico] at hd5
        have hlo : y ⟨0, by omega⟩ < -(4 : ℝ) ^ (r3 + 1) :=
          lt_of_lt_of_le hd0.2 (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hr30; linarith)
        have hhi : -(4 : ℝ) ^ r3 ≤ y ⟨5, by omega⟩ :=
          le_trans (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hr53; linarith) hd5.1
        have hdr3 : d < (3 / 2 : ℝ) * (4 : ℝ) ^ r3 := by
          have : (4 : ℝ) ^ (q + 1) ≤ (4 : ℝ) ^ r3 := pow_le_pow_right₀ (by norm_num) hr3_ge
          linarith [one_le_pow₀ (n := r3) (show (1 : ℝ) ≤ 4 by norm_num)]
        exact hneg_nocross r3 hdr3 ⟨hlo, hhi⟩
    -- Step B: `N_{q+2}` holds ≤ 2 terms → `-(4 : ℝ) ^ (q + 1) ≤ y 2`!
    have hy2_ge : -(4 : ℝ) ^ (q + 1) ≤ y ⟨2, by omega⟩ := by
      by_contra hlt; push Not at hlt
      have hend : -(4 : ℝ) ^ (q + 2) + 3 * (4 : ℝ) ^ (q + 1) = -(4 : ℝ) ^ (q + 1) := by rw [pow_succ]; ring
      refine hat2 (2 * (q + 1) + 2) 0 (by omega) ⟨?_, ?_⟩
      · rw [polarityShell_neg (q + 1), Shell.dom, mem_Ico, hend]
        exact ⟨hy0_ge, by simp [y] at hlt ⊢; nlinarith⟩
      · rw [polarityShell_neg (q + 1), Shell.dom, mem_Ico, hend]
        exact ⟨by simp [y] at hy0_ge ⊢; nlinarith, hlt⟩
    -- Step C: `N_{q+1}` is crossed if it holds `y 2, y 3`, so `-(4 : ℝ) ^ q ≤ y 3`!
    have hy3_ge : -(4 : ℝ) ^ q ≤ y ⟨3, by omega⟩ := by
      by_contra hlt; push Not at hlt
      have hend : -(4 : ℝ) ^ (q + 1) + 3 * (4 : ℝ) ^ q = -(4 : ℝ) ^ q := by rw [pow_succ]; ring
      have hy2_in : y ⟨2, by omega⟩ ∈ (polarityShell (2 * q + 2)).dom := by
        rw [polarityShell_neg q, Shell.dom, mem_Ico, hend]
        exact ⟨hy2_ge, by simp [y] at hlt ⊢; linarith⟩
      have hy3_in : y ⟨3, by omega⟩ ∈ (polarityShell (2 * q + 2)).dom := by
        rw [polarityShell_neg q, Shell.dom, mem_Ico, hend]
        exact ⟨by simp [y] at hy2_ge ⊢; linarith, hlt⟩
      have hy1_lt : y ⟨1, by omega⟩ < -(4 : ℝ) ^ (q + 1) := by
        by_contra h1ge; push Not at h1ge
        exact hat2 (2 * q + 2) 1 (by omega)
          ⟨by rw [polarityShell_neg q, Shell.dom, mem_Ico, hend]; exact ⟨h1ge, by simp [y] at hlt ⊢; nlinarith⟩,
           hy3_in⟩
      have hy4_ge : -(4 : ℝ) ^ q ≤ y ⟨4, by omega⟩ := by
        by_contra h4lt; push Not at h4lt
        exact hat2 (2 * q + 2) 2 (by omega) ⟨hy2_in,
          by rw [polarityShell_neg q, Shell.dom, mem_Ico, hend]; exact ⟨by simp [y] at hy2_ge ⊢; nlinarith, h4lt⟩⟩
      have e23 : y ⟨2, by omega⟩ + d = y ⟨3, by omega⟩ := by simp [y]; ring
      have hcr := (shell_crossed_at_most_one (s := polarityShell (2 * q + 2)) (x₀ := y ⟨2, by omega⟩) (d := d)
        hd hy2_in (hy_exc _ _ hy2_in) (e23 ▸ hy3_in) (e23 ▸ hy_exc _ _ hy3_in)
        (by rw [polarityShell_neg q]; dsimp only; simp [y] at hy1_lt ⊢; linarith)
        (by rw [polarityShell_neg q]; dsimp only; rw [hend]; simp [y] at hy4_ge ⊢; linarith)).2
        (by rw [polarityShell_neg q])
      apply hcr
      rw [e23, ← polarityShellMap_eq_of_mem hy2_in, ← polarityShellMap_eq_of_mem hy3_in]
      exact hdec ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp)
    -- Step D: Now `y 3 < y 4 < y 5` are all `≥ -4^q`!
    -- If `y 5 < 4^q`: all 3 lie in `[-4^q, 4^q)` of length `2 * 4^q ≤ 2 * d`, contradicting `y 5 - y 3 = 2d`!
    -- If `y 5 ≥ 4^q`: then `y 5 ∈ P_{r+1}` (`r ≥ q`), so `k 5 = 2r + 1`, hence NO term lies in `[-4^r, 4^r)`!
    -- Thus `d ≥ 2 * 4^r` (if `y 0 < -4^r`, else all 6 terms in `P_{r+1}`, impossible!), forcing `r = q`!
    -- Then `y 3, y 4, y 5` must all be `≥ 4^q` (since `y 3 ≥ -4^q` and none in `[-4^q, 4^q)`!),
    -- yet `y 5 - y 3 = 2 * d ≥ 4 * 4^q > 3 * 4^q = len(P_{q+1})`, so `y 5 ≥ 4^{q+1}` (strictly above `P_{q+1}`),
    -- contradicting `y 5 ∈ P_{q+1}`!
    by_cases hy5_lt : y ⟨5, by omega⟩ < (4 : ℝ) ^ q
    · have e35 : y ⟨5, by omega⟩ - y ⟨3, by omega⟩ = 2 * d := by simp [y]; ring
      linarith
    · push Not at hy5_lt
      have hk5_pos : ∃ r : ℕ, k ⟨5, by omega⟩ = 2 * r + 1 ∧ q ≤ r := by
        have hd5 := hy_dom ⟨5, by omega⟩
        rcases h5 : k ⟨5, by omega⟩ with _ | m
        · rw [h5, polarityShell_zero, Shell.dom, mem_Ico] at hd5
          linarith [one_le_pow₀ (n := q) (show (1 : ℝ) ≤ 4 by norm_num)]
        · by_cases hev : m % 2 = 0
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r := ⟨m / 2, by omega⟩
            rw [h5, polarityShell_pos r, Shell.dom, mem_Ico] at hd5
            have hend : (4 : ℝ) ^ r + 3 * (4 : ℝ) ^ r = (4 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
            rw [hend] at hd5
            have hqr : q ≤ r := by
              by_contra hlt'; push Not at hlt'
              have : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
              linarith
            exact ⟨r, rfl, hqr⟩
          · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
            rw [h5, polarityShell_neg r, Shell.dom, mem_Ico] at hd5
            have hend : -(4 : ℝ) ^ (r + 1) + 3 * (4 : ℝ) ^ r = -(4 : ℝ) ^ r := by rw [pow_succ]; ring
            rw [hend] at hd5
            linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num),
              one_le_pow₀ (n := q) (show (1 : ℝ) ≤ 4 by norm_num)]
      obtain ⟨r, hkr, hqr⟩ := hk5_pos
      have hall_out : ∀ i : Fin 6, y i < -(4 : ℝ) ^ r ∨ (4 : ℝ) ^ r ≤ y i := by
        intro i
        have hki : 2 * r + 1 ≤ k i := hkr ▸ hk_anti i ⟨5, by omega⟩ (Fin.le_last i)
        have hdi := hy_dom i
        rcases hi : k i with _ | m
        · omega
        · by_cases hev : m % 2 = 0
          · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s := ⟨m / 2, by omega⟩
            rw [hi, polarityShell_pos s, Shell.dom, mem_Ico] at hdi
            have : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
            right; linarith
          · obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 1 := ⟨m / 2, by omega⟩
            rw [hi, polarityShell_neg s, Shell.dom, mem_Ico] at hdi
            have hend : -(4 : ℝ) ^ (s + 1) + 3 * (4 : ℝ) ^ s = -(4 : ℝ) ^ s := by rw [pow_succ]; ring
            rw [hend] at hdi
            have : (4 : ℝ) ^ r ≤ (4 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
            left; linarith
      have h5 : (4 : ℝ) ^ r ≤ y ⟨5, by omega⟩ := by
        have hd5 := hy_dom ⟨5, by omega⟩; rw [hkr, polarityShell_pos r, Shell.dom, mem_Ico] at hd5; exact hd5.1
      have hd_ge_2r : 2 * (4 : ℝ) ^ r ≤ d := by
        by_contra hlt; push Not at hlt
        have hstep : ∀ (a : ℕ) (ha : a + 1 < 6), (4 : ℝ) ^ r ≤ y ⟨a + 1, ha⟩ →
            (4 : ℝ) ^ r ≤ y ⟨a, by omega⟩ := by
          intro a ha hge1
          rcases hall_out ⟨a, by omega⟩ with hlt' | hge0
          · have e1 : y ⟨a + 1, ha⟩ - y ⟨a, by omega⟩ = d := by simp [y]; ring
            linarith
          · exact hge0
        have h0 := hstep 0 (by omega) (hstep 1 (by omega) (hstep 2 (by omega)
          (hstep 3 (by omega) (hstep 4 (by omega) h5))))
        have hd5 := hy_dom ⟨5, by omega⟩; rw [hkr, polarityShell_pos r, Shell.dom, mem_Ico] at hd5
        have hy0_in : y ⟨0, by omega⟩ ∈ (polarityShell (2 * r + 1)).dom := by
          rw [polarityShell_pos r, Shell.dom, mem_Ico]
          exact ⟨h0, by simp [y] at hd5 ⊢; nlinarith⟩
        have hk0_eq : k ⟨0, by omega⟩ = 2 * r + 1 := polarityShellIdx_eq_of_mem hy0_in
        have := hk_anti ⟨0, by omega⟩ ⟨3, by omega⟩ (by simp)
        omega
      -- Since `2 * 4^r ≤ d < 4^{q+1}` and `q ≤ r`, we MUST have `r = q`!
      have hr_eq : r = q := by
        by_contra hne
        have h1 : q + 1 ≤ r := by omega
        have : (4 : ℝ) ^ (q + 1) ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) h1
        linarith [one_le_pow₀ (n := r) (show (1 : ℝ) ≤ 4 by norm_num)]
      subst hr_eq
      -- Now `y 3 ≥ -4^q` and `hall_out 3` forces `y 3 ≥ 4^q`!
      have hy3_pos : (4 : ℝ) ^ q ≤ y ⟨3, by omega⟩ := by
        rcases hall_out ⟨3, by omega⟩ with hlt | hge
        · linarith
        · exact hge
      have hd5 := hy_dom ⟨5, by omega⟩; rw [hkr, polarityShell_pos q, Shell.dom, mem_Ico] at hd5
      have hend : (4 : ℝ) ^ q + 3 * (4 : ℝ) ^ q = (4 : ℝ) ^ (q + 1) := by rw [pow_succ]; ring
      rw [hend] at hd5
      have e35 : y ⟨5, by omega⟩ - y ⟨3, by omega⟩ = 2 * d := by simp [y]; ring
      rw [pow_succ] at hd5
      linarith

/-- **Wave 2 Theorem (`continuous_polarity_shells_six_ap_free`)**:
The symmetric `R = 4` polarity-matched shell bijection `polarityShellMap` contains **ZERO
monotone 6-APs** on `ℝ \ polarityShellExc` (`k_cont^{a.e.} ≤ 5`, completely refuting
`k_cont = ∞` in Lean 4!). -/
theorem continuous_polarity_shells_six_ap_free :
    ¬ MonotoneContAP polarityShellMap (Set.univ \ polarityShellExc) 6 := by
  rintro ⟨x₀, d, hd, hmem, hinc | hdec⟩
  · exact polarity_increasing_no_6ap hd hmem hinc
  · exact polarity_decreasing_no_6ap hd hmem hdec

end Erdos195
