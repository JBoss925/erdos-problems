module

public import Erdos195.Continuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Continuous Erdős Problem #195 — Universal Mixed-Radix Digit-Permutation 4-AP Theorem

This module formalizes the Universal Mixed-Radix Digit-Permutation 4-AP Theorem (`#231`,
KG node `geom-continuous-universal-mixed-radix-and-tree-4ap-theorem`).

For ANY sequence of radices `B k ≥ 2` and ANY sequence of digit permutations
`π k : Equiv.Perm (Fin (B k))`, the mixed-radix digit-permutation map
`mixedRadixMap B hB π : x = ∑ d_k / (B_0 ⋯ B_k) ↦ ∑ π_k(d_k) / (B_0 ⋯ B_k)` on `[0, 1)`
contains monotone 4-term arithmetic progressions; in fact one fixed step `d > 0` works for a
positive-Lebesgue-measure set of starting points:

- `universal_mixedRadix_four_ap_pos_measure`: positive-measure form.
- `universal_mixedRadix_four_ap`: `MonotoneContAP (mixedRadixMap B hB π) (Set.Ico 0 1) 4`.

Combined with `continuous_bitflip_five_ap_free` from `Erdos195.Continuous` (the base-2 map
`h(x) = x ⊕ 1/3`, which is itself a mixed-radix digit map, has ZERO monotone 5-APs), this pins
down `k_cont^{mixed-radix}([0, 1)) = 4` exactly.

**Proof outline.**
- *Case 1 (some level `k` has a non-monotone `π k`):* pick adjacent ascents `u → u + 1` and
  descents `v → v + 1` in `π k`, let `r = ⌈B_{k+1}/2⌉`, and use step
  `d = (B_{k+1}/2) / (B_0 ⋯ B_{k+1})`. Depending on the sign of `π_{k+1}(r) - π_{k+1}(0)`, the four
  cells `(u,0), (u,r), (u+1,0), (u+1,r)` (resp. with `v`) give a strictly increasing
  (resp. decreasing) 4-AP, for all tails outside a countable "all-maximal-digit" set.
- *Case 2 (every `π k` is `id` or `rev`):* four consecutive level-2 or level-3 cells give a
  full-cell monotone 4-AP, by a case split on the monotonicity pattern of `π 0, π 1, π 2`.
-/

@[expose] public section

namespace Erdos195

open MeasureTheory Set Filter
open scoped Topology BigOperators

/-! ## Universal Mixed-Radix Digit-Permutation 4-AP Theorem (`#231`) -/

/-- Cumulative mixed-radix product `radixProd B k = B 0 * B 1 * ⋯ * B (k - 1)`. -/
def radixProd (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => radixProd B k * B k

/-- Tail mixed-radix product `tailProd B L m = B L * B (L + 1) * ⋯ * B (L + m - 1)`. -/
def tailProd (B : ℕ → ℕ) (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => tailProd B L m * B (L + m)

theorem radixProd_pos {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k) : ∀ k, 0 < radixProd B k
  | 0 => by simp [radixProd]
  | k + 1 => Nat.mul_pos (radixProd_pos hB k) (by have := hB k; omega)

theorem tailProd_pos {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k) (L : ℕ) : ∀ m, 0 < tailProd B L m
  | 0 => by simp [tailProd]
  | m + 1 => Nat.mul_pos (tailProd_pos hB L m) (by have := hB (L + m); omega)

theorem two_pow_le_radixProd {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k) : ∀ k, 2 ^ k ≤ radixProd B k
  | 0 => by simp [radixProd]
  | k + 1 => by
    calc 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
      _ ≤ radixProd B k * B k := Nat.mul_le_mul (two_pow_le_radixProd hB k) (hB k)
      _ = radixProd B (k + 1) := rfl

theorem two_pow_le_tailProd {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k) (L : ℕ) :
    ∀ m, 2 ^ m ≤ tailProd B L m
  | 0 => by simp [tailProd]
  | m + 1 => by
    calc 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
      _ ≤ tailProd B L m * B (L + m) := Nat.mul_le_mul (two_pow_le_tailProd hB L m) (hB (L + m))
      _ = tailProd B L (m + 1) := rfl

theorem radixProd_add (B : ℕ → ℕ) (L : ℕ) :
    ∀ m, radixProd B (L + m) = radixProd B L * tailProd B L m
  | 0 => by simp [tailProd]
  | m + 1 => by
    rw [show L + (m + 1) = (L + m) + 1 by omega, radixProd, radixProd_add B L m, tailProd,
      mul_assoc]

/-- The `k`-th mixed-radix digit of `x ∈ [0, 1)` in base sequence `B`. -/
noncomputable def mixedDigit (B : ℕ → ℕ) (k : ℕ) (x : ℝ) : ℕ :=
  Nat.floor ((radixProd B (k + 1) : ℝ) * x) % B k

/-- The `k`-th summand of the mixed-radix digit-permutation map `mixedRadixMap B hB π`. -/
noncomputable def mixedRadixTerm (B : ℕ → ℕ) (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (x : ℝ) (k : ℕ) : ℝ :=
  ((π k ⟨mixedDigit B k x, Nat.mod_lt _ (by have := hB k; omega)⟩).1 : ℝ) /
    (radixProd B (k + 1) : ℝ)

/-- The mixed-radix digit-permutation map on `[0, 1)`:
`x = ∑ d_k / (B_0 ⋯ B_k) ↦ ∑ π_k(d_k) / (B_0 ⋯ B_k)`. -/
noncomputable def mixedRadixMap (B : ℕ → ℕ) (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (x : ℝ) : ℝ :=
  ∑' k : ℕ, mixedRadixTerm B hB π x k

/-- Exact integer numerator of the first `L` permuted mixed-radix digits of `x`. -/
noncomputable def mixedPrefixNat (B : ℕ → ℕ) (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | L + 1 =>
    mixedPrefixNat B hB π x L * B L +
      (π L ⟨mixedDigit B L x, Nat.mod_lt _ (by have := hB L; omega)⟩).1

private lemma natFloor_natCast_add (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Nat.floor ((n : ℝ) + y) = n + Nat.floor y := by
  have h1 : ((n + Nat.floor y : ℕ) : ℝ) ≤ (n : ℝ) + y := by
    push_cast; linarith [Nat.floor_le hy]
  have h2 : (n : ℝ) + y < ((n + Nat.floor y + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.lt_floor_add_one y]
  have hlo : n + Nat.floor y ≤ Nat.floor ((n : ℝ) + y) := Nat.le_floor h1
  have hhi : Nat.floor ((n : ℝ) + y) < n + Nat.floor y + 1 := (Nat.floor_lt (by positivity)).mpr h2
  omega

private lemma strictMono_fin4 {g : ℝ → ℝ} {x₀ d : ℝ}
    (h01 : g (x₀ + ((0 : ℕ) : ℝ) * d) < g (x₀ + ((1 : ℕ) : ℝ) * d))
    (h12 : g (x₀ + ((1 : ℕ) : ℝ) * d) < g (x₀ + ((2 : ℕ) : ℝ) * d))
    (h23 : g (x₀ + ((2 : ℕ) : ℝ) * d) < g (x₀ + ((3 : ℕ) : ℝ) * d)) :
    ∀ i j : Fin 4, i < j → g (x₀ + (i.1 : ℝ) * d) < g (x₀ + (j.1 : ℝ) * d) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hlt : i < j := hij
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
    first | omega | linarith

private lemma strictAnti_fin4 {g : ℝ → ℝ} {x₀ d : ℝ}
    (h32 : g (x₀ + ((3 : ℕ) : ℝ) * d) < g (x₀ + ((2 : ℕ) : ℝ) * d))
    (h21 : g (x₀ + ((2 : ℕ) : ℝ) * d) < g (x₀ + ((1 : ℕ) : ℝ) * d))
    (h10 : g (x₀ + ((1 : ℕ) : ℝ) * d) < g (x₀ + ((0 : ℕ) : ℝ) * d)) :
    ∀ i j : Fin 4, i < j → g (x₀ + (j.1 : ℝ) * d) < g (x₀ + (i.1 : ℝ) * d) := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hlt : i < j := hij
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl <;>
    first | omega | linarith

private lemma mem_fin4 {P : ℝ → Prop} {x₀ d : ℝ}
    (h0 : P (x₀ + ((0 : ℕ) : ℝ) * d)) (h1 : P (x₀ + ((1 : ℕ) : ℝ) * d))
    (h2 : P (x₀ + ((2 : ℕ) : ℝ) * d)) (h3 : P (x₀ + ((3 : ℕ) : ℝ) * d)) :
    ∀ i : Fin 4, P (x₀ + (i.1 : ℝ) * d) := by
  rintro ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma hasSum_mixedRadix_telescope {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k) (L : ℕ) :
    HasSum (fun j : ℕ =>
        (1 : ℝ) / (radixProd B (j + L) : ℝ) - (1 : ℝ) / (radixProd B (j + L + 1) : ℝ))
      ((1 : ℝ) / (radixProd B L : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ N : ℕ,
        (∑ j ∈ Finset.range N,
          ((1 : ℝ) / (radixProd B (j + L) : ℝ) - (1 : ℝ) / (radixProd B (j + L + 1) : ℝ))) =
        (1 : ℝ) / (radixProd B L : ℝ) - (1 : ℝ) / (radixProd B (N + L) : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show n + 1 + L = n + L + 1 by omega]
        ring
    simp_rw [hsum]
    have hzero : Tendsto (fun N : ℕ => (1 : ℝ) / (radixProd B (N + L) : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun N : ℕ => (2 : ℝ)⁻¹ ^ N) (fun N => by positivity) (fun N => ?_) ?_
      · have hle : (2 : ℝ) ^ N ≤ (radixProd B (N + L) : ℝ) := by
          have h1 : 2 ^ N ≤ 2 ^ (N + L) := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast le_trans h1 (two_pow_le_radixProd hB (N + L))
        have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        rw [inv_pow, one_div]
        exact inv_anti₀ hpos hle
      · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.sub hzero
  · intro j
    have hPpos : (0 : ℝ) < (radixProd B (j + L) : ℝ) := by exact_mod_cast radixProd_pos hB (j + L)
    have hPle : (radixProd B (j + L) : ℝ) ≤ (radixProd B (j + L + 1) : ℝ) := by
      rw [radixProd]
      have hB1 : 0 < B (j + L) := by have := hB (j + L); omega
      exact_mod_cast Nat.le_mul_of_pos_right (radixProd B (j + L)) hB1
    have hinv : (1 : ℝ) / (radixProd B (j + L + 1) : ℝ) ≤ (1 : ℝ) / (radixProd B (j + L) : ℝ) := by
      simpa [one_div] using inv_anti₀ hPpos hPle
    linarith

private lemma mixedRadixTerm_le_telescope {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (x : ℝ) (k : ℕ) :
    mixedRadixTerm B hB π x k ≤
      (1 : ℝ) / (radixProd B k : ℝ) - (1 : ℝ) / (radixProd B (k + 1) : ℝ) := by
  have hPpos : (0 : ℝ) < (radixProd B k : ℝ) := by exact_mod_cast radixProd_pos hB k
  have hBpos : (0 : ℝ) < (B k : ℝ) := by exact_mod_cast (show 0 < B k by have := hB k; omega)
  have hd_le : ((π k ⟨mixedDigit B k x, Nat.mod_lt _ (by have := hB k; omega)⟩).1 : ℝ) ≤
      (B k : ℝ) - 1 := by
    have hnat : (π k ⟨mixedDigit B k x, Nat.mod_lt _ (by have := hB k; omega)⟩).1 + 1 ≤ B k :=
      (π k ⟨mixedDigit B k x, Nat.mod_lt _ (by have := hB k; omega)⟩).2
    have hreal : ((π k ⟨mixedDigit B k x, Nat.mod_lt _ (by have := hB k; omega)⟩).1 : ℝ) + 1 ≤
        (B k : ℝ) := by exact_mod_cast hnat
    linarith
  have htele :
      ((B k : ℝ) - 1) / (radixProd B (k + 1) : ℝ) =
      (1 : ℝ) / (radixProd B k : ℝ) - (1 : ℝ) / (radixProd B (k + 1) : ℝ) := by
    rw [radixProd, Nat.cast_mul]
    field_simp [ne_of_gt hPpos, ne_of_gt hBpos]
  rw [← htele, mixedRadixTerm]
  exact div_le_div_of_nonneg_right hd_le (by positivity)

private lemma summable_mixedRadixTerm {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (x : ℝ) :
    Summable (mixedRadixTerm B hB π x) := by
  refine Summable.of_nonneg_of_le (fun k => by unfold mixedRadixTerm; positivity)
    (fun k => mixedRadixTerm_le_telescope hB π x k) ?_
  simpa using (hasSum_mixedRadix_telescope hB 0).summable

private lemma sum_mixedRadixTerm_eq_prefix {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (x : ℝ) :
    ∀ L, (∑ k ∈ Finset.range L, mixedRadixTerm B hB π x k) =
      (mixedPrefixNat B hB π x L : ℝ) / (radixProd B L : ℝ)
  | 0 => by simp [mixedPrefixNat, radixProd]
  | L + 1 => by
    rw [Finset.sum_range_succ, sum_mixedRadixTerm_eq_prefix hB π x L, mixedPrefixNat,
      mixedRadixTerm, radixProd]
    have hPpos : (0 : ℝ) < (radixProd B L : ℝ) := by exact_mod_cast radixProd_pos hB L
    have hBpos : (0 : ℝ) < (B L : ℝ) := by exact_mod_cast (show 0 < B L by have := hB L; omega)
    push_cast
    field_simp [ne_of_gt hPpos, ne_of_gt hBpos]

private lemma mixedRadixMap_split {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (x : ℝ) (L : ℕ) :
    mixedRadixMap B hB π x =
      (mixedPrefixNat B hB π x L : ℝ) / (radixProd B L : ℝ) +
        ∑' j : ℕ, mixedRadixTerm B hB π x (j + L) := by
  rw [mixedRadixMap, ← (summable_mixedRadixTerm hB π x).sum_add_tsum_nat_add L,
    sum_mixedRadixTerm_eq_prefix]

private lemma mixedRadix_tail_lt_of_exists_lt {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (x : ℝ) (L : ℕ)
    (hstrict : ∃ j : ℕ,
      (π (j + L) ⟨mixedDigit B (j + L) x, Nat.mod_lt _ (by have := hB (j + L); omega)⟩).1 + 1 <
        B (j + L)) :
    (∑' j : ℕ, mixedRadixTerm B hB π x (j + L)) < (1 : ℝ) / (radixProd B L : ℝ) := by
  obtain ⟨j₀, hj₀⟩ := hstrict
  have hsum_term : Summable (fun j : ℕ => mixedRadixTerm B hB π x (j + L)) :=
    (summable_mixedRadixTerm hB π x).comp_injective (add_left_injective L)
  have hhas_tele := hasSum_mixedRadix_telescope hB L
  rw [← hhas_tele.tsum_eq]
  refine hsum_term.tsum_lt_tsum (i := j₀)
    (fun j => mixedRadixTerm_le_telescope hB π x (j + L)) ?_ hhas_tele.summable
  have hPpos : (0 : ℝ) < (radixProd B (j₀ + L) : ℝ) := by
    exact_mod_cast radixProd_pos hB (j₀ + L)
  have hBpos : (0 : ℝ) < (B (j₀ + L) : ℝ) := by
    exact_mod_cast (show 0 < B (j₀ + L) by have := hB (j₀ + L); omega)
  have htele :
      ((B (j₀ + L) : ℝ) - 1) / (radixProd B (j₀ + L + 1) : ℝ) =
      (1 : ℝ) / (radixProd B (j₀ + L) : ℝ) - (1 : ℝ) / (radixProd B (j₀ + L + 1) : ℝ) := by
    rw [radixProd, Nat.cast_mul]
    field_simp [ne_of_gt hPpos, ne_of_gt hBpos]
  rw [← htele, mixedRadixTerm]
  have hd_lt :
      ((π (j₀ + L) ⟨mixedDigit B (j₀ + L) x, Nat.mod_lt _ (by have := hB (j₀ + L); omega)⟩).1 : ℝ) <
      (B (j₀ + L) : ℝ) - 1 := by
    have hreal :
        ((π (j₀ + L) ⟨mixedDigit B (j₀ + L) x, Nat.mod_lt _ (by have := hB (j₀ + L); omega)⟩).1 : ℝ) +
          1 < (B (j₀ + L) : ℝ) := by exact_mod_cast hj₀
    linarith
  exact div_lt_div_of_pos_right hd_lt (by exact_mod_cast radixProd_pos hB (j₀ + L + 1))

private lemma mixedRadixMap_lt_of_prefix_lt {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) {x y : ℝ} {L : ℕ}
    (hpref : mixedPrefixNat B hB π x L < mixedPrefixNat B hB π y L)
    (hstrict : ∃ j : ℕ,
      (π (j + L) ⟨mixedDigit B (j + L) x, Nat.mod_lt _ (by have := hB (j + L); omega)⟩).1 + 1 <
        B (j + L)) :
    mixedRadixMap B hB π x < mixedRadixMap B hB π y := by
  rw [mixedRadixMap_split hB π x L, mixedRadixMap_split hB π y L]
  have htail_x := mixedRadix_tail_lt_of_exists_lt hB π x L hstrict
  have htail_y : 0 ≤ ∑' j : ℕ, mixedRadixTerm B hB π y (j + L) :=
    tsum_nonneg fun j => by unfold mixedRadixTerm; positivity
  have hPpos : (0 : ℝ) < (radixProd B L : ℝ) := by exact_mod_cast radixProd_pos hB L
  have hstep : ((mixedPrefixNat B hB π x L : ℝ) + 1) / (radixProd B L : ℝ) ≤
      (mixedPrefixNat B hB π y L : ℝ) / (radixProd B L : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hPpos)
    have hnat : mixedPrefixNat B hB π x L + 1 ≤ mixedPrefixNat B hB π y L := hpref
    exact_mod_cast hnat
  have hadd : (mixedPrefixNat B hB π x L : ℝ) / (radixProd B L : ℝ) +
      1 / (radixProd B L : ℝ) = ((mixedPrefixNat B hB π x L : ℝ) + 1) / (radixProd B L : ℝ) := by
    ring
  linarith

private lemma mixedDigit_tail_eq {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k) (L c m : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) :
    mixedDigit B (m + L) (((c : ℝ) + t) / (radixProd B L : ℝ)) =
      Nat.floor ((tailProd B L (m + 1) : ℝ) * t) % B (m + L) := by
  have hPpos : (0 : ℝ) < (radixProd B L : ℝ) := by exact_mod_cast radixProd_pos hB L
  have hprod : radixProd B (m + L + 1) = radixProd B L * tailProd B L (m + 1) := by
    rw [show m + L + 1 = L + (m + 1) by omega, radixProd_add]
  unfold mixedDigit
  rw [hprod, Nat.cast_mul]
  have hmul :
      (radixProd B L : ℝ) * (tailProd B L (m + 1) : ℝ) * (((c : ℝ) + t) / (radixProd B L : ℝ)) =
      ((c * tailProd B L (m + 1) : ℕ) : ℝ) + (tailProd B L (m + 1) : ℝ) * t := by
    push_cast
    field_simp [ne_of_gt hPpos]
  rw [hmul, natFloor_natCast_add _ (by positivity)]
  have hdvd : B (m + L) ∣ c * tailProd B L (m + 1) := by
    rw [tailProd, show L + m = m + L by omega]
    exact ⟨c * tailProd B L m, by ring⟩
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.mul_add_mod]

private lemma natFloor_mul_div_eq {y : ℝ} (hy : 0 ≤ y) {b : ℕ} (hb : 0 < b) :
    Nat.floor ((b : ℝ) * y) / b = Nat.floor y := by
  set n := Nat.floor y
  have hlo : (n : ℝ) ≤ y := Nat.floor_le hy
  have hhi : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 : ((b * n : ℕ) : ℝ) ≤ (b : ℝ) * y := by push_cast; nlinarith
  have h2 : (b : ℝ) * y < ((b * n + b : ℕ) : ℝ) := by push_cast; nlinarith
  have hfl_lo : b * n ≤ Nat.floor ((b : ℝ) * y) := Nat.le_floor h1
  have hfl_hi : Nat.floor ((b : ℝ) * y) < b * n + b :=
    (Nat.floor_lt (by positivity)).mpr h2
  apply Nat.div_eq_of_lt_le
  · simpa [mul_comm] using hfl_lo
  · have : (n + 1) * b = b * n + b := by ring
    omega

private lemma at_most_one_max_tail {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (L : ℕ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁1 : t₁ < 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ < 1)
    (h1 : ∀ m : ℕ,
      (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * t₁) % B (m + L),
        Nat.mod_lt _ (by have := hB (m + L); omega)⟩).1 + 1 = B (m + L))
    (h2 : ∀ m : ℕ,
      (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * t₂) % B (m + L),
        Nat.mod_lt _ (by have := hB (m + L); omega)⟩).1 + 1 = B (m + L)) :
    t₁ = t₂ := by
  have hfl : ∀ m : ℕ,
      Nat.floor ((tailProd B L m : ℝ) * t₁) = Nat.floor ((tailProd B L m : ℝ) * t₂) := by
    intro m
    induction m with
    | zero =>
      simp only [tailProd, Nat.cast_one, one_mul]
      rw [Nat.floor_eq_zero.mpr ht₁1, Nat.floor_eq_zero.mpr ht₂1]
    | succ m ih =>
      have hmod :
          Nat.floor ((tailProd B L (m + 1) : ℝ) * t₁) % B (m + L) =
          Nat.floor ((tailProd B L (m + 1) : ℝ) * t₂) % B (m + L) := by
        have hfin :
            π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * t₁) % B (m + L),
              Nat.mod_lt _ (by have := hB (m + L); omega)⟩ =
            π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * t₂) % B (m + L),
              Nat.mod_lt _ (by have := hB (m + L); omega)⟩ := by
          ext; have e1 := h1 m; have e2 := h2 m; omega
        exact congrArg Fin.val ((π (m + L)).injective hfin)
      have hdiv :
          Nat.floor ((tailProd B L (m + 1) : ℝ) * t₁) / B (m + L) =
          Nat.floor ((tailProd B L (m + 1) : ℝ) * t₂) / B (m + L) := by
        have hbpos : 0 < B (m + L) := by have := hB (m + L); omega
        have hLcomm : L + m = m + L := by omega
        have e1 : (tailProd B L (m + 1) : ℝ) * t₁ =
            (B (m + L) : ℝ) * ((tailProd B L m : ℝ) * t₁) := by
          rw [tailProd, hLcomm, Nat.cast_mul]; ring
        have e2 : (tailProd B L (m + 1) : ℝ) * t₂ =
            (B (m + L) : ℝ) * ((tailProd B L m : ℝ) * t₂) := by
          rw [tailProd, hLcomm, Nat.cast_mul]; ring
        rw [e1, e2, natFloor_mul_div_eq (by positivity) hbpos,
          natFloor_mul_div_eq (by positivity) hbpos, ih]
      calc Nat.floor ((tailProd B L (m + 1) : ℝ) * t₁)
          = B (m + L) * (Nat.floor ((tailProd B L (m + 1) : ℝ) * t₁) / B (m + L)) +
              Nat.floor ((tailProd B L (m + 1) : ℝ) * t₁) % B (m + L) :=
            (Nat.div_add_mod _ _).symm
        _ = B (m + L) * (Nat.floor ((tailProd B L (m + 1) : ℝ) * t₂) / B (m + L)) +
              Nat.floor ((tailProd B L (m + 1) : ℝ) * t₂) % B (m + L) := by rw [hdiv, hmod]
        _ = Nat.floor ((tailProd B L (m + 1) : ℝ) * t₂) := Nat.div_add_mod _ _
  by_contra hne
  have hpos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hQ_ge : (2 : ℝ) ^ m ≤ (tailProd B L m : ℝ) := by
    exact_mod_cast two_pow_le_tailProd hB L m
  have hQ_pos : (0 : ℝ) < (tailProd B L m : ℝ) := by exact_mod_cast tailProd_pos hB L m
  have h1lo : (Nat.floor ((tailProd B L m : ℝ) * t₁) : ℝ) ≤ (tailProd B L m : ℝ) * t₁ :=
    Nat.floor_le (by positivity)
  have h1hi : (tailProd B L m : ℝ) * t₁ < (Nat.floor ((tailProd B L m : ℝ) * t₁) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2lo : (Nat.floor ((tailProd B L m : ℝ) * t₁) : ℝ) ≤ (tailProd B L m : ℝ) * t₂ := by
    rw [hfl m]; exact Nat.floor_le (by positivity)
  have h2hi : (tailProd B L m : ℝ) * t₂ < (Nat.floor ((tailProd B L m : ℝ) * t₁) : ℝ) + 1 := by
    rw [hfl m]; exact Nat.lt_floor_add_one _
  have hdiff : (tailProd B L m : ℝ) * |t₁ - t₂| < 1 := by
    rw [← abs_of_pos hQ_pos, ← abs_mul, abs_lt]
    constructor <;> linarith
  have hinv : (2 : ℝ) ^ m * |t₁ - t₂| > 1 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [inv_pow] at hm
    have := (inv_lt_iff_one_lt_mul₀ h2pos).mp hm
    linarith
  nlinarith

private lemma good_tail_affine_pos_volume {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (L c : ℕ) {a₀ : ℝ} (ha0 : 0 ≤ a₀) (ha1 : a₀ < 1) :
    let Good : Set ℝ :=
      {t : ℝ | t ∈ Set.Ioo a₀ 1 ∧
        (∃ m : ℕ, (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * t) % B (m + L),
          Nat.mod_lt _ (by have := hB (m + L); omega)⟩).1 + 1 < B (m + L)) ∧
        (∃ m : ℕ, (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * (t - a₀)) % B (m + L),
          Nat.mod_lt _ (by have := hB (m + L); omega)⟩).1 + 1 < B (m + L))}
    0 < volume ((fun t : ℝ => ((c : ℝ) + t) / (radixProd B L : ℝ)) '' Good) := by
  dsimp only
  set f : ℝ → ℝ := fun t => ((c : ℝ) + t) / (radixProd B L : ℝ)
  have hPpos : (0 : ℝ) < (radixProd B L : ℝ) := by exact_mod_cast radixProd_pos hB L
  set Bad₁ : Set ℝ := {t : ℝ | t ∈ Set.Ioo a₀ 1 ∧
    ∀ m : ℕ, (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * t) % B (m + L),
      Nat.mod_lt _ (by have := hB (m + L); omega)⟩).1 + 1 = B (m + L)}
  set Bad₂ : Set ℝ := {t : ℝ | t ∈ Set.Ioo a₀ 1 ∧
    ∀ m : ℕ, (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * (t - a₀)) % B (m + L),
      Nat.mod_lt _ (by have := hB (m + L); omega)⟩).1 + 1 = B (m + L)}
  have hsub1 : Bad₁.Subsingleton := by
    intro t₁ ht₁ t₂ ht₂
    exact at_most_one_max_tail hB π L (by linarith [ht₁.1.1]) ht₁.1.2
      (by linarith [ht₂.1.1]) ht₂.1.2 ht₁.2 ht₂.2
  have hsub2 : Bad₂.Subsingleton := by
    intro t₁ ht₁ t₂ ht₂
    have heq := at_most_one_max_tail hB π L (by linarith [ht₁.1.1]) (by linarith [ht₁.1.2])
      (by linarith [ht₂.1.1]) (by linarith [ht₂.1.2]) ht₁.2 ht₂.2
    linarith
  have hBad_cnt : (Bad₁ ∪ Bad₂).Countable := hsub1.countable.union hsub2.countable
  have hsub : Set.Ioo (((c : ℝ) + a₀) / (radixProd B L : ℝ)) (((c : ℝ) + 1) / (radixProd B L : ℝ)) \
      (f '' (Bad₁ ∪ Bad₂)) ⊆
      f '' {t : ℝ | t ∈ Set.Ioo a₀ 1 ∧
        (∃ m : ℕ, (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * t) % B (m + L),
          Nat.mod_lt _ (by have := hB (m + L); omega)⟩).1 + 1 < B (m + L)) ∧
        (∃ m : ℕ, (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * (t - a₀)) % B (m + L),
          Nat.mod_lt _ (by have := hB (m + L); omega)⟩).1 + 1 < B (m + L))} := by
    rintro y ⟨⟨hylo, hyhi⟩, hny⟩
    set t : ℝ := (radixProd B L : ℝ) * y - (c : ℝ)
    have ht_eq : f t = y := by dsimp only [f, t]; field_simp [ne_of_gt hPpos]; ring
    have hta : a₀ < t := by dsimp only [t]; linarith [(div_lt_iff₀ hPpos).mp hylo]
    have ht1 : t < 1 := by dsimp only [t]; linarith [(lt_div_iff₀ hPpos).mp hyhi]
    have ht_nb : t ∉ Bad₁ ∪ Bad₂ := fun h => hny ⟨t, h, ht_eq⟩
    refine ⟨t, ⟨⟨hta, ht1⟩, ?_, ?_⟩, ht_eq⟩
    · by_contra hno; push Not at hno
      apply ht_nb; left
      refine ⟨⟨hta, ht1⟩, fun m => ?_⟩
      have hlt := (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * t) % B (m + L),
        Nat.mod_lt _ (by have := hB (m + L); omega)⟩).2
      have hge := hno m
      omega
    · by_contra hno; push Not at hno
      apply ht_nb; right
      refine ⟨⟨hta, ht1⟩, fun m => ?_⟩
      have hlt := (π (m + L) ⟨Nat.floor ((tailProd B L (m + 1) : ℝ) * (t - a₀)) % B (m + L),
        Nat.mod_lt _ (by have := hB (m + L); omega)⟩).2
      have hge := hno m
      omega
  have hvol_lo :
      volume (Set.Ioo (((c : ℝ) + a₀) / (radixProd B L : ℝ))
        (((c : ℝ) + 1) / (radixProd B L : ℝ)) \ (f '' (Bad₁ ∪ Bad₂))) =
      ENNReal.ofReal ((1 - a₀) / (radixProd B L : ℝ)) := by
    rw [measure_sdiff_null ((hBad_cnt.image f).measure_zero volume), Real.volume_Ioo]
    congr 1; ring
  have hpos : 0 < ENNReal.ofReal ((1 - a₀) / (radixProd B L : ℝ)) :=
    ENNReal.ofReal_pos.mpr (div_pos (by linarith) hPpos)
  exact lt_of_lt_of_le hpos (hvol_lo ▸ measure_mono hsub)

private lemma perm_monotone_trichotomy {b : ℕ} (hb : 2 ≤ b) (σ : Equiv.Perm (Fin b)) :
    (∃ u v : ℕ, ∃ hu : u + 1 < b, ∃ hv : v + 1 < b,
      (σ ⟨u, by omega⟩).1 < (σ ⟨u + 1, hu⟩).1 ∧
      (σ ⟨v + 1, hv⟩).1 < (σ ⟨v, by omega⟩).1) ∨
    (∀ i : Fin b, (σ i).1 = i.1) ∨
    (∀ i : Fin b, (σ i).1 = b - 1 - i.1) := by
  by_cases hinc : ∀ u : ℕ, ∀ hu : u + 1 < b, (σ ⟨u, by omega⟩).1 < (σ ⟨u + 1, hu⟩).1
  · right; left
    have hge : ∀ i : ℕ, (hi : i < b) → i ≤ (σ ⟨i, hi⟩).1 := by
      intro i
      induction i with
      | zero => intro _; omega
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hinc i hi
        omega
    have hle : ∀ i : ℕ, (hi : i < b) → (σ ⟨i, hi⟩).1 ≤ i := by
      intro i hi
      by_contra hgt
      push Not at hgt
      have hlast : ∀ k : ℕ, ∀ hk : i + k < b, i + 1 + k ≤ (σ ⟨i + k, hk⟩).1 := by
        intro k
        induction k with
        | zero =>
          intro hk
          have heq : (⟨i + 0, hk⟩ : Fin b) = ⟨i, hi⟩ := Fin.ext (show i + 0 = i by omega)
          rw [heq]; omega
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have h2 := hinc (i + k) (by omega)
          have heq : (⟨i + (k + 1), hk⟩ : Fin b) = ⟨i + k + 1, by omega⟩ :=
            Fin.ext (show i + (k + 1) = i + k + 1 by omega)
          rw [heq]; omega
      have hb_lt := (σ ⟨b - 1, by omega⟩).2
      have hk := hlast (b - 1 - i) (by omega)
      have heq : (⟨i + (b - 1 - i), by omega⟩ : Fin b) = ⟨b - 1, by omega⟩ :=
        Fin.ext (show i + (b - 1 - i) = b - 1 by omega)
      rw [heq] at hk
      omega
    intro ⟨i, hi⟩
    have := hge i hi
    have := hle i hi
    dsimp only
    omega
  · by_cases hdec : ∀ v : ℕ, ∀ hv : v + 1 < b, (σ ⟨v + 1, hv⟩).1 < (σ ⟨v, by omega⟩).1
    · right; right
      have hle : ∀ i : ℕ, (hi : i < b) → (σ ⟨i, hi⟩).1 ≤ b - 1 - i := by
        intro i
        induction i with
        | zero =>
          intro hi
          have := (σ ⟨0, hi⟩).2
          omega
        | succ i ih =>
          intro hi
          have h1 := ih (by omega)
          have h2 := hdec i hi
          omega
      have hge : ∀ i : ℕ, (hi : i < b) → b - 1 - i ≤ (σ ⟨i, hi⟩).1 := by
        intro i hi
        by_contra hlt
        push Not at hlt
        have hlast : ∀ k : ℕ, ∀ hk : i + k < b, (σ ⟨i + k, hk⟩).1 + 1 + k ≤ b - 1 - i := by
          intro k
          induction k with
          | zero =>
            intro hk
            have heq : (⟨i + 0, hk⟩ : Fin b) = ⟨i, hi⟩ := Fin.ext (show i + 0 = i by omega)
            rw [heq]; omega
          | succ k ih =>
            intro hk
            have h1 := ih (by omega)
            have h2 := hdec (i + k) (by omega)
            have heq : (⟨i + (k + 1), hk⟩ : Fin b) = ⟨i + k + 1, by omega⟩ :=
              Fin.ext (show i + (k + 1) = i + k + 1 by omega)
            rw [heq]; omega
        have hk := hlast (b - 1 - i) (by omega)
        omega
      intro ⟨i, hi⟩
      have := hle i hi
      have := hge i hi
      dsimp only
      omega
    · left
      push Not at hinc hdec
      obtain ⟨v, hv, hle_v⟩ := hinc
      obtain ⟨u, hu, hle_u⟩ := hdec
      have hne_v : (σ ⟨v, by omega⟩).1 ≠ (σ ⟨v + 1, hv⟩).1 := by
        intro h
        have hfin : (⟨v, by omega⟩ : Fin b) = ⟨v + 1, hv⟩ := σ.injective (Fin.ext h)
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        omega
      have hne_u : (σ ⟨u, by omega⟩).1 ≠ (σ ⟨u + 1, hu⟩).1 := by
        intro h
        have hfin : (⟨u, by omega⟩ : Fin b) = ⟨u + 1, hu⟩ := σ.injective (Fin.ext h)
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        omega
      exact ⟨u, v, hu, hv, by omega, by omega⟩

private lemma mixedDigit_of_cell_zero_prefix {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (k c₀ c₁ : ℕ) (hc₀ : c₀ < B k) (hc₁ : c₁ < B (k + 1)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    let x := (((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + u) / (radixProd B (k + 2) : ℝ)
    (∀ j < k, mixedDigit B j x = 0) ∧
    mixedDigit B k x = c₀ ∧
    mixedDigit B (k + 1) x = c₁ := by
  dsimp only
  set x := (((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + u) / (radixProd B (k + 2) : ℝ)
  have hPk_pos : (0 : ℝ) < (radixProd B k : ℝ) := by exact_mod_cast radixProd_pos hB k
  have hBk_pos : (0 : ℝ) < (B k : ℝ) := by exact_mod_cast (show 0 < B k by have := hB k; omega)
  have hBk1_pos : (0 : ℝ) < (B (k + 1) : ℝ) := by
    exact_mod_cast (show 0 < B (k + 1) by have := hB (k + 1); omega)
  have hPk2 : (radixProd B (k + 2) : ℝ) =
      (radixProd B k : ℝ) * (B k : ℝ) * (B (k + 1) : ℝ) := by
    simp only [radixProd, Nat.cast_mul]
  have hnum_lt : (((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + u) < (B k : ℝ) * (B (k + 1) : ℝ) := by
    have hnat : c₀ * B (k + 1) + c₁ + 1 ≤ B k * B (k + 1) := by
      have h1 : (c₀ + 1) * B (k + 1) ≤ B k * B (k + 1) := Nat.mul_le_mul_right _ hc₀
      nlinarith
    have hreal : ((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + 1 ≤ (B k : ℝ) * (B (k + 1) : ℝ) := by
      exact_mod_cast hnat
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    unfold mixedDigit
    have hle : radixProd B (j + 1) ≤ radixProd B k := by
      have h1 : radixProd B (j + 1) ≤ radixProd B (j + 1) * tailProd B (j + 1) (k - (j + 1)) :=
        Nat.le_mul_of_pos_right _ (tailProd_pos hB (j + 1) _)
      rwa [← radixProd_add, show j + 1 + (k - (j + 1)) = k by omega] at h1
    have hleR : (radixProd B (j + 1) : ℝ) ≤ (radixProd B k : ℝ) := by exact_mod_cast hle
    have hlt1 : (radixProd B (j + 1) : ℝ) * x < 1 := by
      rw [show x = (((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + u) /
          ((radixProd B k : ℝ) * (B k : ℝ) * (B (k + 1) : ℝ)) by rw [← hPk2]]
      have hden : (0 : ℝ) < (radixProd B k : ℝ) * (B k : ℝ) * (B (k + 1) : ℝ) := by positivity
      rw [mul_div_assoc', div_lt_one hden]
      nlinarith [show (0 : ℝ) ≤ (((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + u) by positivity]
    rw [Nat.floor_eq_zero.mpr hlt1, Nat.zero_mod]
  · unfold mixedDigit
    have hmul : (radixProd B (k + 1) : ℝ) * x =
        (c₀ : ℝ) + ((c₁ : ℝ) + u) / (B (k + 1) : ℝ) := by
      rw [show x = (((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + u) / (radixProd B (k + 2) : ℝ) from rfl,
        show radixProd B (k + 2) = radixProd B (k + 1) * B (k + 1) from rfl]
      have hPk1_pos : (0 : ℝ) < (radixProd B (k + 1) : ℝ) := by
        exact_mod_cast radixProd_pos hB (k + 1)
      push_cast
      field_simp [ne_of_gt hPk1_pos, ne_of_gt hBk1_pos]
      ring
    have hfrac_nn : 0 ≤ ((c₁ : ℝ) + u) / (B (k + 1) : ℝ) := by positivity
    have hfrac_lt : ((c₁ : ℝ) + u) / (B (k + 1) : ℝ) < 1 := by
      rw [div_lt_one hBk1_pos]
      have h1 : (c₁ : ℝ) + 1 ≤ (B (k + 1) : ℝ) := by exact_mod_cast hc₁
      linarith
    rw [hmul, natFloor_natCast_add c₀ hfrac_nn, Nat.floor_eq_zero.mpr hfrac_lt, add_zero,
      Nat.mod_eq_of_lt hc₀]
  · unfold mixedDigit
    have hmul : (radixProd B (k + 2) : ℝ) * x = ((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + u := by
      have hPpos : (0 : ℝ) < (radixProd B (k + 2) : ℝ) := by
        exact_mod_cast radixProd_pos hB (k + 2)
      dsimp only [x]
      field_simp [ne_of_gt hPpos]
    rw [hmul, natFloor_natCast_add _ hu0, Nat.floor_eq_zero.mpr hu1, add_zero,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc₁]

private lemma mixedDigit_three_level {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (d₀ d₁ d₂ : ℕ) (hd₀ : d₀ < B 0) (hd₁ : d₁ < B 1) (hd₂ : d₂ < B 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let c := (d₀ * B 1 + d₁) * B 2 + d₂
    let x := ((c : ℝ) + t) / (radixProd B 3 : ℝ)
    mixedDigit B 0 x = d₀ ∧ mixedDigit B 1 x = d₁ ∧ mixedDigit B 2 x = d₂ := by
  dsimp only
  set c := (d₀ * B 1 + d₁) * B 2 + d₂
  set x := ((c : ℝ) + t) / (radixProd B 3 : ℝ)
  have hB0 : (0 : ℝ) < (B 0 : ℝ) := by exact_mod_cast (show 0 < B 0 by have := hB 0; omega)
  have hB1 : (0 : ℝ) < (B 1 : ℝ) := by exact_mod_cast (show 0 < B 1 by have := hB 1; omega)
  have hB2 : (0 : ℝ) < (B 2 : ℝ) := by exact_mod_cast (show 0 < B 2 by have := hB 2; omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold mixedDigit
    have hmul : (radixProd B 1 : ℝ) * x =
        (d₀ : ℝ) + (((d₁ * B 2 + d₂ : ℕ) : ℝ) + t) / ((B 1 : ℝ) * (B 2 : ℝ)) := by
      simp only [x, c, radixProd, Nat.cast_mul, Nat.cast_add, one_mul]
      field_simp [ne_of_gt hB0, ne_of_gt hB1, ne_of_gt hB2]
      ring
    have hnn : 0 ≤ (((d₁ * B 2 + d₂ : ℕ) : ℝ) + t) / ((B 1 : ℝ) * (B 2 : ℝ)) := by positivity
    have hlt : (((d₁ * B 2 + d₂ : ℕ) : ℝ) + t) / ((B 1 : ℝ) * (B 2 : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have hnat : d₁ * B 2 + d₂ + 1 ≤ B 1 * B 2 := by
        have h1 : (d₁ + 1) * B 2 ≤ B 1 * B 2 := Nat.mul_le_mul_right _ hd₁
        nlinarith
      have hreal : ((d₁ * B 2 + d₂ : ℕ) : ℝ) + 1 ≤ (B 1 : ℝ) * (B 2 : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hmul, natFloor_natCast_add d₀ hnn, Nat.floor_eq_zero.mpr hlt, add_zero, Nat.mod_eq_of_lt hd₀]
  · unfold mixedDigit
    have hmul : (radixProd B 2 : ℝ) * x =
        ((d₀ * B 1 + d₁ : ℕ) : ℝ) + ((d₂ : ℝ) + t) / (B 2 : ℝ) := by
      simp only [x, c, radixProd, Nat.cast_mul, Nat.cast_add, one_mul]
      field_simp [ne_of_gt hB0, ne_of_gt hB1, ne_of_gt hB2]
      ring
    have hnn : 0 ≤ ((d₂ : ℝ) + t) / (B 2 : ℝ) := by positivity
    have hlt : ((d₂ : ℝ) + t) / (B 2 : ℝ) < 1 := by
      rw [div_lt_one hB2]
      have h1 : (d₂ : ℝ) + 1 ≤ (B 2 : ℝ) := by exact_mod_cast hd₂
      linarith
    rw [hmul, natFloor_natCast_add _ hnn, Nat.floor_eq_zero.mpr hlt, add_zero,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd₁]
  · unfold mixedDigit
    have hmul : (radixProd B 3 : ℝ) * x = (c : ℝ) + t := by
      have hP3pos : (0 : ℝ) < (radixProd B 3 : ℝ) := by exact_mod_cast radixProd_pos hB 3
      dsimp only [x]
      field_simp [ne_of_gt hP3pos]
    rw [hmul, natFloor_natCast_add c ht0, Nat.floor_eq_zero.mpr ht1, add_zero,
      show c = (d₀ * B 1 + d₁) * B 2 + d₂ from rfl,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd₂]

private lemma mixedPrefixNat_congr {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) {x y : ℝ} :
    ∀ L, (∀ j < L, mixedDigit B j x = mixedDigit B j y) →
      mixedPrefixNat B hB π x L = mixedPrefixNat B hB π y L
  | 0, _ => rfl
  | L + 1, h => by
    simp only [mixedPrefixNat]
    rw [mixedPrefixNat_congr hB π L (fun j hj => h j (by omega)),
      show (⟨mixedDigit B L x, Nat.mod_lt _ (by have := hB L; omega)⟩ : Fin (B L)) =
        ⟨mixedDigit B L y, Nat.mod_lt _ (by have := hB L; omega)⟩ from Fin.ext (h L (by omega))]

private lemma mixedPrefixNat_zero_prefix_eval {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (k c₀ c₁ : ℕ) (hc₀ : c₀ < B k) (hc₁ : c₁ < B (k + 1))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    let x := (((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + u) / (radixProd B (k + 2) : ℝ)
    mixedPrefixNat B hB π x (k + 2) =
      (mixedPrefixNat B hB π 0 k * B k + (π k ⟨c₀, hc₀⟩).1) * B (k + 1) +
        (π (k + 1) ⟨c₁, hc₁⟩).1 := by
  dsimp only
  set x := (((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + u) / (radixProd B (k + 2) : ℝ)
  have hds := mixedDigit_of_cell_zero_prefix hB k c₀ c₁ hc₀ hc₁ hu0 hu1
  have hzero_dig : ∀ j < k, mixedDigit B j x = mixedDigit B j 0 := by
    intro j hj
    rw [hds.1 j hj]
    simp [mixedDigit]
  have hp : mixedPrefixNat B hB π x k = mixedPrefixNat B hB π 0 k :=
    mixedPrefixNat_congr hB π k hzero_dig
  simp only [mixedPrefixNat, hp]
  rw [show (⟨mixedDigit B k x, Nat.mod_lt _ (by have := hB k; omega)⟩ : Fin (B k)) =
        ⟨c₀, hc₀⟩ from Fin.ext hds.2.1,
      show (⟨mixedDigit B (k + 1) x, Nat.mod_lt _ (by have := hB (k + 1); omega)⟩ : Fin (B (k + 1))) =
        ⟨c₁, hc₁⟩ from Fin.ext hds.2.2]

private lemma mixedRadixMap_same_tail_lt {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (L c₁ c₂ : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (hpref : mixedPrefixNat B hB π (((c₁ : ℝ) + t) / (radixProd B L : ℝ)) L <
      mixedPrefixNat B hB π (((c₂ : ℝ) + t) / (radixProd B L : ℝ)) L) :
    mixedRadixMap B hB π (((c₁ : ℝ) + t) / (radixProd B L : ℝ)) <
      mixedRadixMap B hB π (((c₂ : ℝ) + t) / (radixProd B L : ℝ)) := by
  rw [mixedRadixMap_split hB π _ L, mixedRadixMap_split hB π _ L]
  have htail_eq :
      (∑' j : ℕ, mixedRadixTerm B hB π (((c₁ : ℝ) + t) / (radixProd B L : ℝ)) (j + L)) =
      (∑' j : ℕ, mixedRadixTerm B hB π (((c₂ : ℝ) + t) / (radixProd B L : ℝ)) (j + L)) := by
    congr 1
    funext j
    unfold mixedRadixTerm
    have hd : mixedDigit B (j + L) (((c₁ : ℝ) + t) / (radixProd B L : ℝ)) =
        mixedDigit B (j + L) (((c₂ : ℝ) + t) / (radixProd B L : ℝ)) := by
      rw [mixedDigit_tail_eq hB L c₁ j ht0, mixedDigit_tail_eq hB L c₂ j ht0]
    rw [show (⟨mixedDigit B (j + L) (((c₁ : ℝ) + t) / (radixProd B L : ℝ)),
          Nat.mod_lt _ (by have := hB (j + L); omega)⟩ : Fin (B (j + L))) =
        ⟨mixedDigit B (j + L) (((c₂ : ℝ) + t) / (radixProd B L : ℝ)),
          Nat.mod_lt _ (by have := hB (j + L); omega)⟩ from Fin.ext hd]
  rw [htail_eq]
  have hPpos : (0 : ℝ) < (radixProd B L : ℝ) := by exact_mod_cast radixProd_pos hB L
  have hltR : (mixedPrefixNat B hB π (((c₁ : ℝ) + t) / (radixProd B L : ℝ)) L : ℝ) <
      (mixedPrefixNat B hB π (((c₂ : ℝ) + t) / (radixProd B L : ℝ)) L : ℝ) := by
    exact_mod_cast hpref
  linarith [div_lt_div_of_pos_right hltR hPpos]

private lemma mixedRadix_case1_pos_measure {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) {k u v : ℕ} (hu : u + 1 < B k) (hv : v + 1 < B k)
    (hinc_k : (π k ⟨u, by omega⟩).1 < (π k ⟨u + 1, hu⟩).1)
    (hdec_k : (π k ⟨v + 1, hv⟩).1 < (π k ⟨v, by omega⟩).1) :
    ∃ d : ℝ, 0 < d ∧ ∃ S : Set ℝ, 0 < volume S ∧
      ∀ x₀ ∈ S,
        (∀ i : Fin 4, x₀ + (i.1 : ℝ) * d ∈ Set.Ico (0 : ℝ) 1) ∧
        ((∀ i j : Fin 4, i < j →
            mixedRadixMap B hB π (x₀ + (i.1 : ℝ) * d) <
              mixedRadixMap B hB π (x₀ + (j.1 : ℝ) * d)) ∨
         (∀ i j : Fin 4, i < j →
            mixedRadixMap B hB π (x₀ + (j.1 : ℝ) * d) <
              mixedRadixMap B hB π (x₀ + (i.1 : ℝ) * d))) := by
  have hb2 : 2 ≤ B (k + 1) := hB (k + 1)
  set r := (B (k + 1) + 1) / 2
  have hr_pos : 1 ≤ r := by omega
  have hr_lt : r < B (k + 1) := by omega
  set a₀ : ℝ := (r : ℝ) - (B (k + 1) : ℝ) / 2
  have ha0 : 0 ≤ a₀ := by
    have : B (k + 1) ≤ 2 * r := by omega
    have : (B (k + 1) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast this
    dsimp only [a₀]; linarith
  have ha1 : a₀ < 1 := by
    have : 2 * r ≤ B (k + 1) + 1 := by omega
    have : 2 * (r : ℝ) ≤ (B (k + 1) : ℝ) + 1 := by exact_mod_cast this
    dsimp only [a₀]; linarith
  have hPpos : (0 : ℝ) < (radixProd B (k + 2) : ℝ) := by exact_mod_cast radixProd_pos hB (k + 2)
  set d : ℝ := ((B (k + 1) : ℝ) / 2) / (radixProd B (k + 2) : ℝ)
  have hd_pos : 0 < d := by
    have hbR : (0 : ℝ) < (B (k + 1) : ℝ) := by exact_mod_cast (show 0 < B (k + 1) by omega)
    exact div_pos (by linarith) hPpos
  set Good : Set ℝ :=
    {t : ℝ | t ∈ Set.Ioo a₀ 1 ∧
      (∃ m : ℕ, (π (m + (k + 2))
          ⟨Nat.floor ((tailProd B (k + 2) (m + 1) : ℝ) * t) % B (m + (k + 2)),
          Nat.mod_lt _ (by have := hB (m + (k + 2)); omega)⟩).1 + 1 < B (m + (k + 2))) ∧
      (∃ m : ℕ, (π (m + (k + 2))
          ⟨Nat.floor ((tailProd B (k + 2) (m + 1) : ℝ) * (t - a₀)) % B (m + (k + 2)),
          Nat.mod_lt _ (by have := hB (m + (k + 2)); omega)⟩).1 + 1 < B (m + (k + 2)))}
  have hbound : ∀ c₀ c₁ : ℕ, c₀ < B k → c₁ < B (k + 1) → ∀ w : ℝ, 0 ≤ w → w < 1 →
      (((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + w) / (radixProd B (k + 2) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    intro c₀ c₁ hc₀ hc₁ w hw0 hw1
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hPpos]
    have hnat : c₀ * B (k + 1) + c₁ + 1 ≤ radixProd B (k + 2) := by
      have h1 : (c₀ + 1) * B (k + 1) ≤ B k * B (k + 1) := Nat.mul_le_mul_right _ hc₀
      have h2 : B k * B (k + 1) ≤ radixProd B (k + 2) := by
        rw [radixProd, radixProd]
        have hPk : 1 ≤ radixProd B k := radixProd_pos hB k
        have : 1 * B k * B (k + 1) ≤ radixProd B k * B k * B (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hPk)
        simpa using this
      nlinarith
    have hreal : ((c₀ * B (k + 1) + c₁ : ℕ) : ℝ) + 1 ≤ (radixProd B (k + 2) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hgood_tail : ∀ (c : ℕ) {w : ℝ}, 0 ≤ w →
      (∃ m : ℕ, (π (m + (k + 2))
          ⟨Nat.floor ((tailProd B (k + 2) (m + 1) : ℝ) * w) % B (m + (k + 2)),
          Nat.mod_lt _ (by have := hB (m + (k + 2)); omega)⟩).1 + 1 < B (m + (k + 2))) →
      ∃ j : ℕ, (π (j + (k + 2))
          ⟨mixedDigit B (j + (k + 2)) (((c : ℝ) + w) / (radixProd B (k + 2) : ℝ)),
          Nat.mod_lt _ (by have := hB (j + (k + 2)); omega)⟩).1 + 1 < B (j + (k + 2)) := by
    rintro c w hw0 ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hdig := mixedDigit_tail_eq hB (k + 2) c m hw0
    rw [show (⟨mixedDigit B (m + (k + 2)) (((c : ℝ) + w) / (radixProd B (k + 2) : ℝ)),
          Nat.mod_lt _ (by have := hB (m + (k + 2)); omega)⟩ : Fin (B (m + (k + 2)))) =
        ⟨Nat.floor ((tailProd B (k + 2) (m + 1) : ℝ) * w) % B (m + (k + 2)),
          Nat.mod_lt _ (by have := hB (m + (k + 2)); omega)⟩ from Fin.ext hdig]
    exact hm
  have hne0r : (π (k + 1) ⟨0, by omega⟩).1 ≠ (π (k + 1) ⟨r, hr_lt⟩).1 := by
    intro heq
    have hfin : (⟨0, by omega⟩ : Fin (B (k + 1))) = ⟨r, hr_lt⟩ :=
      (π (k + 1)).injective (Fin.ext heq)
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    omega
  rcases lt_or_gt_of_ne hne0r with h0r_lt | hr0_lt
  · -- Subcase 1a: `π (k + 1) 0 < π (k + 1) r`, use `u` (increasing!).
    refine ⟨d, hd_pos,
      (fun t : ℝ => (((u * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ)) '' Good,
      good_tail_affine_pos_volume hB π (k + 2) (u * B (k + 1)) ha0 ha1, ?_⟩
    rintro x₀ ⟨t, ⟨⟨hta, ht1⟩, hgood_t, hgood_s⟩, rfl⟩
    set s : ℝ := t - a₀
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have hs1 : s < 1 := by dsimp only [s]; linarith
    have ht0 : 0 ≤ t := by linarith
    set y0 : ℝ := (((u * B (k + 1) + 0 : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ)
    set y1 : ℝ := (((u * B (k + 1) + r : ℕ) : ℝ) + s) / (radixProd B (k + 2) : ℝ)
    set y2 : ℝ := ((((u + 1) * B (k + 1) + 0 : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ)
    set y3 : ℝ := ((((u + 1) * B (k + 1) + r : ℕ) : ℝ) + s) / (radixProd B (k + 2) : ℝ)
    have heq0 : (((u * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ) + ((0 : ℕ) : ℝ) * d = y0 := by
      dsimp only [y0]; push_cast; ring
    have heq1 : (((u * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ) + ((1 : ℕ) : ℝ) * d = y1 := by
      dsimp only [y1, d, s, a₀]; push_cast; ring
    have heq2 : (((u * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ) + ((2 : ℕ) : ℝ) * d = y2 := by
      dsimp only [y2, d]; push_cast; ring
    have heq3 : (((u * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ) + ((3 : ℕ) : ℝ) * d = y3 := by
      dsimp only [y3, d, s, a₀]; push_cast; ring
    have hmem := mem_fin4 (P := fun z => z ∈ Set.Ico (0 : ℝ) 1)
      (by rw [heq0]; exact hbound u 0 (by omega) (by omega) t ht0 ht1)
      (by rw [heq1]; exact hbound u r (by omega) hr_lt s hs0 hs1)
      (by rw [heq2]; exact hbound (u + 1) 0 hu (by omega) t ht0 ht1)
      (by rw [heq3]; exact hbound (u + 1) r hu hr_lt s hs0 hs1)
    have p0 := mixedPrefixNat_zero_prefix_eval hB π k u 0 (by omega) (by omega) ht0 ht1
    have p1 := mixedPrefixNat_zero_prefix_eval hB π k u r (by omega) hr_lt hs0 hs1
    have p2 := mixedPrefixNat_zero_prefix_eval hB π k (u + 1) 0 hu (by omega) ht0 ht1
    have p3 := mixedPrefixNat_zero_prefix_eval hB π k (u + 1) r hu hr_lt hs0 hs1
    have hN01 : mixedPrefixNat B hB π y0 (k + 2) < mixedPrefixNat B hB π y1 (k + 2) := by
      rw [p0, p1]; omega
    have hN12 : mixedPrefixNat B hB π y1 (k + 2) < mixedPrefixNat B hB π y2 (k + 2) := by
      rw [p1, p2]
      have hlt_r := (π (k + 1) ⟨r, hr_lt⟩).2
      nlinarith [hinc_k]
    have hN23 : mixedPrefixNat B hB π y2 (k + 2) < mixedPrefixNat B hB π y3 (k + 2) := by
      rw [p2, p3]; omega
    have hm01 : mixedRadixMap B hB π y0 < mixedRadixMap B hB π y1 :=
      mixedRadixMap_lt_of_prefix_lt hB π hN01 (hgood_tail (u * B (k + 1) + 0) ht0 hgood_t)
    have hm12 : mixedRadixMap B hB π y1 < mixedRadixMap B hB π y2 :=
      mixedRadixMap_lt_of_prefix_lt hB π hN12 (hgood_tail (u * B (k + 1) + r) hs0 hgood_s)
    have hm23 : mixedRadixMap B hB π y2 < mixedRadixMap B hB π y3 :=
      mixedRadixMap_lt_of_prefix_lt hB π hN23 (hgood_tail ((u + 1) * B (k + 1) + 0) ht0 hgood_t)
    refine ⟨hmem, Or.inl (strictMono_fin4 ?_ ?_ ?_)⟩
    · rwa [heq0, heq1]
    · rwa [heq1, heq2]
    · rwa [heq2, heq3]
  · -- Subcase 1b: `π (k + 1) r < π (k + 1) 0`, use `v` (decreasing!).
    refine ⟨d, hd_pos,
      (fun t : ℝ => (((v * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ)) '' Good,
      good_tail_affine_pos_volume hB π (k + 2) (v * B (k + 1)) ha0 ha1, ?_⟩
    rintro x₀ ⟨t, ⟨⟨hta, ht1⟩, hgood_t, hgood_s⟩, rfl⟩
    set s : ℝ := t - a₀
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have hs1 : s < 1 := by dsimp only [s]; linarith
    have ht0 : 0 ≤ t := by linarith
    set y0 : ℝ := (((v * B (k + 1) + 0 : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ)
    set y1 : ℝ := (((v * B (k + 1) + r : ℕ) : ℝ) + s) / (radixProd B (k + 2) : ℝ)
    set y2 : ℝ := ((((v + 1) * B (k + 1) + 0 : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ)
    set y3 : ℝ := ((((v + 1) * B (k + 1) + r : ℕ) : ℝ) + s) / (radixProd B (k + 2) : ℝ)
    have heq0 : (((v * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ) + ((0 : ℕ) : ℝ) * d = y0 := by
      dsimp only [y0]; push_cast; ring
    have heq1 : (((v * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ) + ((1 : ℕ) : ℝ) * d = y1 := by
      dsimp only [y1, d, s, a₀]; push_cast; ring
    have heq2 : (((v * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ) + ((2 : ℕ) : ℝ) * d = y2 := by
      dsimp only [y2, d]; push_cast; ring
    have heq3 : (((v * B (k + 1) : ℕ) : ℝ) + t) / (radixProd B (k + 2) : ℝ) + ((3 : ℕ) : ℝ) * d = y3 := by
      dsimp only [y3, d, s, a₀]; push_cast; ring
    have hmem := mem_fin4 (P := fun z => z ∈ Set.Ico (0 : ℝ) 1)
      (by rw [heq0]; exact hbound v 0 (by omega) (by omega) t ht0 ht1)
      (by rw [heq1]; exact hbound v r (by omega) hr_lt s hs0 hs1)
      (by rw [heq2]; exact hbound (v + 1) 0 hv (by omega) t ht0 ht1)
      (by rw [heq3]; exact hbound (v + 1) r hv hr_lt s hs0 hs1)
    have p0 := mixedPrefixNat_zero_prefix_eval hB π k v 0 (by omega) (by omega) ht0 ht1
    have p1 := mixedPrefixNat_zero_prefix_eval hB π k v r (by omega) hr_lt hs0 hs1
    have p2 := mixedPrefixNat_zero_prefix_eval hB π k (v + 1) 0 hv (by omega) ht0 ht1
    have p3 := mixedPrefixNat_zero_prefix_eval hB π k (v + 1) r hv hr_lt hs0 hs1
    have hN32 : mixedPrefixNat B hB π y3 (k + 2) < mixedPrefixNat B hB π y2 (k + 2) := by
      rw [p2, p3]; omega
    have hN21 : mixedPrefixNat B hB π y2 (k + 2) < mixedPrefixNat B hB π y1 (k + 2) := by
      rw [p1, p2]
      have hlt_0 := (π (k + 1) ⟨0, by omega⟩).2
      nlinarith [hdec_k]
    have hN10 : mixedPrefixNat B hB π y1 (k + 2) < mixedPrefixNat B hB π y0 (k + 2) := by
      rw [p0, p1]; omega
    have hm32 : mixedRadixMap B hB π y3 < mixedRadixMap B hB π y2 :=
      mixedRadixMap_lt_of_prefix_lt hB π hN32 (hgood_tail ((v + 1) * B (k + 1) + r) hs0 hgood_s)
    have hm21 : mixedRadixMap B hB π y2 < mixedRadixMap B hB π y1 :=
      mixedRadixMap_lt_of_prefix_lt hB π hN21 (hgood_tail ((v + 1) * B (k + 1) + 0) ht0 hgood_t)
    have hm10 : mixedRadixMap B hB π y1 < mixedRadixMap B hB π y0 :=
      mixedRadixMap_lt_of_prefix_lt hB π hN10 (hgood_tail (v * B (k + 1) + r) hs0 hgood_s)
    refine ⟨hmem, Or.inr (strictAnti_fin4 ?_ ?_ ?_)⟩
    · rwa [heq3, heq2]
    · rwa [heq2, heq1]
    · rwa [heq1, heq0]

private lemma mixedRadix_consec_pos_measure {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (L c : ℕ) (hc : c + 3 < radixProd B L)
    (hord : ∀ t : ℝ, 0 ≤ t → t < 1 →
      (mixedPrefixNat B hB π (((c : ℝ) + t) / (radixProd B L : ℝ)) L <
         mixedPrefixNat B hB π ((((c + 1 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L ∧
       mixedPrefixNat B hB π ((((c + 1 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L <
         mixedPrefixNat B hB π ((((c + 2 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L ∧
       mixedPrefixNat B hB π ((((c + 2 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L <
         mixedPrefixNat B hB π ((((c + 3 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L) ∨
      (mixedPrefixNat B hB π ((((c + 3 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L <
         mixedPrefixNat B hB π ((((c + 2 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L ∧
       mixedPrefixNat B hB π ((((c + 2 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L <
         mixedPrefixNat B hB π ((((c + 1 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L ∧
       mixedPrefixNat B hB π ((((c + 1 : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) L <
         mixedPrefixNat B hB π (((c : ℝ) + t) / (radixProd B L : ℝ)) L)) :
    ∃ d : ℝ, 0 < d ∧ ∃ S : Set ℝ, 0 < volume S ∧
      ∀ x₀ ∈ S,
        (∀ i : Fin 4, x₀ + (i.1 : ℝ) * d ∈ Set.Ico (0 : ℝ) 1) ∧
        ((∀ i j : Fin 4, i < j →
            mixedRadixMap B hB π (x₀ + (i.1 : ℝ) * d) <
              mixedRadixMap B hB π (x₀ + (j.1 : ℝ) * d)) ∨
         (∀ i j : Fin 4, i < j →
            mixedRadixMap B hB π (x₀ + (j.1 : ℝ) * d) <
              mixedRadixMap B hB π (x₀ + (i.1 : ℝ) * d))) := by
  have hPLpos : (0 : ℝ) < (radixProd B L : ℝ) := by exact_mod_cast radixProd_pos hB L
  refine ⟨1 / (radixProd B L : ℝ), div_pos one_pos hPLpos,
    Set.Ico ((c : ℝ) / (radixProd B L : ℝ)) (((c : ℝ) + 1) / (radixProd B L : ℝ)), ?_, ?_⟩
  · rw [Real.volume_Ico]
    apply ENNReal.ofReal_pos.mpr
    have : ((c : ℝ) + 1) / (radixProd B L : ℝ) - (c : ℝ) / (radixProd B L : ℝ) =
        1 / (radixProd B L : ℝ) := by ring
    rw [this]; exact div_pos one_pos hPLpos
  · rintro x₀ ⟨hx0_lo, hx0_hi⟩
    set t : ℝ := (radixProd B L : ℝ) * x₀ - (c : ℝ)
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [(div_le_iff₀ hPLpos).mp hx0_lo]
    have ht1 : t < 1 := by dsimp only [t]; linarith [(lt_div_iff₀ hPLpos).mp hx0_hi]
    have hx_eq : ∀ i : ℕ,
        x₀ + (i : ℝ) * (1 / (radixProd B L : ℝ)) =
        ((((c + i : ℕ) : ℝ) + t) / (radixProd B L : ℝ)) := by
      intro i; dsimp only [t]; push_cast; field_simp [ne_of_gt hPLpos]; ring
    have hmem : ∀ i : Fin 4,
        x₀ + (i.1 : ℝ) * (1 / (radixProd B L : ℝ)) ∈ Set.Ico (0 : ℝ) 1 := by
      intro i; rw [hx_eq i.1]; refine ⟨by positivity, ?_⟩
      rw [div_lt_one hPLpos]
      have hnat : c + i.1 + 1 ≤ radixProd B L := by omega
      have hreal : ((c + i.1 : ℕ) : ℝ) + 1 ≤ (radixProd B L : ℝ) := by exact_mod_cast hnat
      linarith
    refine ⟨hmem, ?_⟩
    rcases hord t ht0 ht1 with ⟨h01, h12, h23⟩ | ⟨h32, h21, h10⟩
    · left
      refine strictMono_fin4 ?_ ?_ ?_
      · rw [hx_eq 0, hx_eq 1]; exact mixedRadixMap_same_tail_lt hB π L c (c + 1) ht0 h01
      · rw [hx_eq 1, hx_eq 2]; exact mixedRadixMap_same_tail_lt hB π L (c + 1) (c + 2) ht0 h12
      · rw [hx_eq 2, hx_eq 3]; exact mixedRadixMap_same_tail_lt hB π L (c + 2) (c + 3) ht0 h23
    · right
      refine strictAnti_fin4 ?_ ?_ ?_
      · rw [hx_eq 3, hx_eq 2]; exact mixedRadixMap_same_tail_lt hB π L (c + 3) (c + 2) ht0 h32
      · rw [hx_eq 2, hx_eq 1]; exact mixedRadixMap_same_tail_lt hB π L (c + 2) (c + 1) ht0 h21
      · rw [hx_eq 1, hx_eq 0]; exact mixedRadixMap_same_tail_lt hB π L (c + 1) c ht0 h10

private lemma mixedPrefixNat_level2_eval {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (d₀ d₁ : ℕ) (hd₀ : d₀ < B 0) (hd₁ : d₁ < B 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    mixedPrefixNat B hB π ((((d₀ * B 1 + d₁ : ℕ) : ℝ) + t) / (radixProd B 2 : ℝ)) 2 =
      (π 0 ⟨d₀, hd₀⟩).1 * B 1 + (π 1 ⟨d₁, hd₁⟩).1 := by
  have h := mixedPrefixNat_zero_prefix_eval hB π 0 d₀ d₁ hd₀ hd₁ ht0 ht1
  simpa [mixedPrefixNat] using h

private lemma perm_mixedDigit_congr {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (k : ℕ) (x : ℝ) {d : ℕ} (hd : d < B k)
    (h : mixedDigit B k x = d) :
    (π k ⟨mixedDigit B k x, Nat.mod_lt _ (by have := hB k; omega)⟩).1 = (π k ⟨d, hd⟩).1 := by
  subst h
  rfl

private lemma mixedPrefixNat_level3_eval {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) (d₀ d₁ d₂ : ℕ)
    (hd₀ : d₀ < B 0) (hd₁ : d₁ < B 1) (hd₂ : d₂ < B 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    mixedPrefixNat B hB π
      (((((d₀ * B 1 + d₁) * B 2 + d₂ : ℕ) : ℝ) + t) / (radixProd B 3 : ℝ)) 3 =
    ((π 0 ⟨d₀, hd₀⟩).1 * B 1 + (π 1 ⟨d₁, hd₁⟩).1) * B 2 + (π 2 ⟨d₂, hd₂⟩).1 := by
  have hds := mixedDigit_three_level hB d₀ d₁ d₂ hd₀ hd₁ hd₂ ht0 ht1
  simp only [mixedPrefixNat, zero_mul, zero_add]
  rw [perm_mixedDigit_congr hB π 0 _ hd₀ hds.1,
      perm_mixedDigit_congr hB π 1 _ hd₁ hds.2.1,
      perm_mixedDigit_congr hB π 2 _ hd₂ hds.2.2]

private lemma mixedRadix_case2_pos_measure {B : ℕ → ℕ} (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k)))
    (hall_mono : ∀ k : ℕ,
      (∀ i : Fin (B k), (π k i).1 = i.1) ∨ (∀ i : Fin (B k), (π k i).1 = B k - 1 - i.1)) :
    ∃ d : ℝ, 0 < d ∧ ∃ S : Set ℝ, 0 < volume S ∧
      ∀ x₀ ∈ S,
        (∀ i : Fin 4, x₀ + (i.1 : ℝ) * d ∈ Set.Ico (0 : ℝ) 1) ∧
        ((∀ i j : Fin 4, i < j →
            mixedRadixMap B hB π (x₀ + (i.1 : ℝ) * d) <
              mixedRadixMap B hB π (x₀ + (j.1 : ℝ) * d)) ∨
         (∀ i j : Fin 4, i < j →
            mixedRadixMap B hB π (x₀ + (j.1 : ℝ) * d) <
              mixedRadixMap B hB π (x₀ + (i.1 : ℝ) * d))) := by
  have hB0 : 2 ≤ B 0 := hB 0
  have hB1 : 2 ≤ B 1 := hB 1
  have hB2 : 2 ≤ B 2 := hB 2
  have hP3_ge_4B2 : 4 * B 2 ≤ radixProd B 3 := by
    simp only [radixProd, one_mul]
    exact Nat.mul_le_mul_right (B 2) (Nat.mul_le_mul hB0 hB1)
  have hP3_ge_2B12 : 2 * (B 1 * B 2) ≤ radixProd B 3 := by
    simp only [radixProd, one_mul]
    rw [mul_assoc]
    exact Nat.mul_le_mul_right (B 1 * B 2) hB0
  have hP2_ge_2B1 : 2 * B 1 ≤ radixProd B 2 := by
    simp only [radixProd, one_mul]
    exact Nat.mul_le_mul_right (B 1) hB0
  have hB12_ge : 4 ≤ B 1 * B 2 := Nat.mul_le_mul hB1 hB2
  have hB1sub : (B 1 - 1) * B 2 + B 2 = B 1 * B 2 := by
    calc (B 1 - 1) * B 2 + B 2 = ((B 1 - 1) + 1) * B 2 := by ring
      _ = B 1 * B 2 := by rw [Nat.sub_add_cancel (by omega)]
  have hstep_mul : ∀ {x y b r₁ r₂ : ℕ}, x < y → r₁ < b → x * b + r₁ < y * b + r₂ := by
    intro x y b r₁ r₂ hxy hr₁
    have hmul : (x + 1) * b ≤ y * b := Nat.mul_le_mul_right b hxy
    have hexp : (x + 1) * b = x * b + b := by ring
    omega
  rcases hall_mono 1 with h1_id | h1_rev <;> rcases hall_mono 2 with h2_id | h2_rev
  · -- `π 1 = id, π 2 = id`
    set c := B 2 - 2
    refine mixedRadix_consec_pos_measure hB π 3 c (by omega) fun t ht0 ht1 => Or.inl ?_
    have e0 : c = (0 * B 1 + 0) * B 2 + (B 2 - 2) := by omega
    have e1 : c + 1 = (0 * B 1 + 0) * B 2 + (B 2 - 1) := by omega
    have e2 : c + 2 = (0 * B 1 + 1) * B 2 + 0 := by simp; omega
    have e3 : c + 3 = (0 * B 1 + 1) * B 2 + 1 := by simp; omega
    have p0 := e0 ▸ mixedPrefixNat_level3_eval hB π 0 0 (B 2 - 2) (by omega) (by omega) (by omega) ht0 ht1
    have p1 := e1 ▸ mixedPrefixNat_level3_eval hB π 0 0 (B 2 - 1) (by omega) (by omega) (by omega) ht0 ht1
    have p2 := e2 ▸ mixedPrefixNat_level3_eval hB π 0 1 0 (by omega) (by omega) (by omega) ht0 ht1
    have p3 := e3 ▸ mixedPrefixNat_level3_eval hB π 0 1 1 (by omega) (by omega) (by omega) ht0 ht1
    rw [p0, p1, p2, p3, h1_id, h1_id, h2_id, h2_id, h2_id, h2_id]
    dsimp only
    exact ⟨by omega, hstep_mul (by omega) (by omega), by omega⟩
  · rcases hall_mono 0 with h0_id | h0_rev
    · -- `π 0 = id, π 1 = id, π 2 = rev` -> level 2
      set c := B 1 - 2
      refine mixedRadix_consec_pos_measure hB π 2 c (by omega) fun t ht0 ht1 => Or.inl ?_
      have e0 : c = 0 * B 1 + (B 1 - 2) := by omega
      have e1 : c + 1 = 0 * B 1 + (B 1 - 1) := by omega
      have e2 : c + 2 = 1 * B 1 + 0 := by omega
      have e3 : c + 3 = 1 * B 1 + 1 := by omega
      have p0 := e0 ▸ mixedPrefixNat_level2_eval hB π 0 (B 1 - 2) (by omega) (by omega) ht0 ht1
      have p1 := e1 ▸ mixedPrefixNat_level2_eval hB π 0 (B 1 - 1) (by omega) (by omega) ht0 ht1
      have p2 := e2 ▸ mixedPrefixNat_level2_eval hB π 1 0 (by omega) (by omega) ht0 ht1
      have p3 := e3 ▸ mixedPrefixNat_level2_eval hB π 1 1 (by omega) (by omega) ht0 ht1
      rw [p0, p1, p2, p3, h0_id, h0_id, h1_id, h1_id, h1_id, h1_id]
      dsimp only
      exact ⟨by omega, hstep_mul (by omega) (by omega), by omega⟩
    · -- `π 0 = rev, π 1 = id, π 2 = rev` -> strictly alternating!
      set c := B 1 * B 2 - 2
      refine mixedRadix_consec_pos_measure hB π 3 c (by omega) fun t ht0 ht1 => Or.inr ?_
      have e0 : c = (0 * B 1 + (B 1 - 1)) * B 2 + (B 2 - 2) := by simp only [zero_mul, zero_add]; omega
      have e1 : c + 1 = (0 * B 1 + (B 1 - 1)) * B 2 + (B 2 - 1) := by simp only [zero_mul, zero_add]; omega
      have e2 : c + 2 = (1 * B 1 + 0) * B 2 + 0 := by simp only [one_mul, add_zero]; omega
      have e3 : c + 3 = (1 * B 1 + 0) * B 2 + 1 := by simp only [one_mul, add_zero]; omega
      have p0 := e0 ▸ mixedPrefixNat_level3_eval hB π 0 (B 1 - 1) (B 2 - 2) (by omega) (by omega) (by omega) ht0 ht1
      have p1 := e1 ▸ mixedPrefixNat_level3_eval hB π 0 (B 1 - 1) (B 2 - 1) (by omega) (by omega) (by omega) ht0 ht1
      have p2 := e2 ▸ mixedPrefixNat_level3_eval hB π 1 0 0 (by omega) (by omega) (by omega) ht0 ht1
      have p3 := e3 ▸ mixedPrefixNat_level3_eval hB π 1 0 1 (by omega) (by omega) (by omega) ht0 ht1
      rw [p0, p1, p2, p3, h0_rev, h0_rev, h1_id, h1_id, h2_rev, h2_rev, h2_rev, h2_rev]
      dsimp only
      exact ⟨by omega, hstep_mul (hstep_mul (by omega) (by omega)) (by omega), by omega⟩
  · rcases hall_mono 0 with h0_id | h0_rev
    · -- `π 0 = id, π 1 = rev, π 2 = id` -> strictly alternating!
      set c := B 1 * B 2 - 2
      refine mixedRadix_consec_pos_measure hB π 3 c (by omega) fun t ht0 ht1 => Or.inl ?_
      have e0 : c = (0 * B 1 + (B 1 - 1)) * B 2 + (B 2 - 2) := by simp only [zero_mul, zero_add]; omega
      have e1 : c + 1 = (0 * B 1 + (B 1 - 1)) * B 2 + (B 2 - 1) := by simp only [zero_mul, zero_add]; omega
      have e2 : c + 2 = (1 * B 1 + 0) * B 2 + 0 := by simp only [one_mul, add_zero]; omega
      have e3 : c + 3 = (1 * B 1 + 0) * B 2 + 1 := by simp only [one_mul, add_zero]; omega
      have p0 := e0 ▸ mixedPrefixNat_level3_eval hB π 0 (B 1 - 1) (B 2 - 2) (by omega) (by omega) (by omega) ht0 ht1
      have p1 := e1 ▸ mixedPrefixNat_level3_eval hB π 0 (B 1 - 1) (B 2 - 1) (by omega) (by omega) (by omega) ht0 ht1
      have p2 := e2 ▸ mixedPrefixNat_level3_eval hB π 1 0 0 (by omega) (by omega) (by omega) ht0 ht1
      have p3 := e3 ▸ mixedPrefixNat_level3_eval hB π 1 0 1 (by omega) (by omega) (by omega) ht0 ht1
      rw [p0, p1, p2, p3, h0_id, h0_id, h1_rev, h1_rev, h2_id, h2_id, h2_id, h2_id]
      dsimp only
      exact ⟨by omega, hstep_mul (hstep_mul (by omega) (by omega)) (by omega), by omega⟩
    · -- `π 0 = rev, π 1 = rev, π 2 = id` -> level 2
      set c := B 1 - 2
      refine mixedRadix_consec_pos_measure hB π 2 c (by omega) fun t ht0 ht1 => Or.inr ?_
      have e0 : c = 0 * B 1 + (B 1 - 2) := by omega
      have e1 : c + 1 = 0 * B 1 + (B 1 - 1) := by omega
      have e2 : c + 2 = 1 * B 1 + 0 := by omega
      have e3 : c + 3 = 1 * B 1 + 1 := by omega
      have p0 := e0 ▸ mixedPrefixNat_level2_eval hB π 0 (B 1 - 2) (by omega) (by omega) ht0 ht1
      have p1 := e1 ▸ mixedPrefixNat_level2_eval hB π 0 (B 1 - 1) (by omega) (by omega) ht0 ht1
      have p2 := e2 ▸ mixedPrefixNat_level2_eval hB π 1 0 (by omega) (by omega) ht0 ht1
      have p3 := e3 ▸ mixedPrefixNat_level2_eval hB π 1 1 (by omega) (by omega) ht0 ht1
      rw [p0, p1, p2, p3, h0_rev, h0_rev, h1_rev, h1_rev, h1_rev, h1_rev]
      dsimp only
      exact ⟨by omega, hstep_mul (by omega) (by omega), by omega⟩
  · -- `π 1 = rev, π 2 = rev`
    set c := B 2 - 2
    refine mixedRadix_consec_pos_measure hB π 3 c (by omega) fun t ht0 ht1 => Or.inr ?_
    have e0 : c = (0 * B 1 + 0) * B 2 + (B 2 - 2) := by omega
    have e1 : c + 1 = (0 * B 1 + 0) * B 2 + (B 2 - 1) := by omega
    have e2 : c + 2 = (0 * B 1 + 1) * B 2 + 0 := by simp; omega
    have e3 : c + 3 = (0 * B 1 + 1) * B 2 + 1 := by simp; omega
    have p0 := e0 ▸ mixedPrefixNat_level3_eval hB π 0 0 (B 2 - 2) (by omega) (by omega) (by omega) ht0 ht1
    have p1 := e1 ▸ mixedPrefixNat_level3_eval hB π 0 0 (B 2 - 1) (by omega) (by omega) (by omega) ht0 ht1
    have p2 := e2 ▸ mixedPrefixNat_level3_eval hB π 0 1 0 (by omega) (by omega) (by omega) ht0 ht1
    have p3 := e3 ▸ mixedPrefixNat_level3_eval hB π 0 1 1 (by omega) (by omega) (by omega) ht0 ht1
    rw [p0, p1, p2, p3, h1_rev, h1_rev, h2_rev, h2_rev, h2_rev, h2_rev]
    dsimp only
    exact ⟨by omega, hstep_mul (by omega) (by omega), by omega⟩

/-- **Universal Mixed-Radix Digit-Permutation 4-AP Theorem (`#231`, Positive-Measure Form)**:
For EVERY sequence of integer radices `B k ≥ 2` and EVERY sequence of digit permutations
`π k : Equiv.Perm (Fin (B k))`, there exists a fixed step `d > 0` and a positive-Lebesgue-measure
set of starting points `S ⊆ [0, 1)` such that EVERY `x₀ ∈ S` generates a monotone 4-AP
`x₀, x₀ + d, x₀ + 2d, x₀ + 3d ∈ [0, 1)` under `mixedRadixMap B hB π`! -/
theorem universal_mixedRadix_four_ap_pos_measure (B : ℕ → ℕ) (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) :
    ∃ d : ℝ, 0 < d ∧ ∃ S : Set ℝ, 0 < volume S ∧
      ∀ x₀ ∈ S,
        (∀ i : Fin 4, x₀ + (i.1 : ℝ) * d ∈ Set.Ico (0 : ℝ) 1) ∧
        ((∀ i j : Fin 4, i < j →
            mixedRadixMap B hB π (x₀ + (i.1 : ℝ) * d) <
              mixedRadixMap B hB π (x₀ + (j.1 : ℝ) * d)) ∨
         (∀ i j : Fin 4, i < j →
            mixedRadixMap B hB π (x₀ + (j.1 : ℝ) * d) <
              mixedRadixMap B hB π (x₀ + (i.1 : ℝ) * d))) := by
  by_cases hnonmono :
      ∃ k : ℕ, ∃ u v : ℕ, ∃ hu : u + 1 < B k, ∃ hv : v + 1 < B k,
        (π k ⟨u, by omega⟩).1 < (π k ⟨u + 1, hu⟩).1 ∧
        (π k ⟨v + 1, hv⟩).1 < (π k ⟨v, by omega⟩).1
  · obtain ⟨k, u, v, hu, hv, hinc_k, hdec_k⟩ := hnonmono
    exact mixedRadix_case1_pos_measure hB π hu hv hinc_k hdec_k
  · refine mixedRadix_case2_pos_measure hB π fun k => ?_
    rcases perm_monotone_trichotomy (hB k) (π k) with hnm | hid | hrev
    · exfalso; exact hnonmono ⟨k, hnm⟩
    · exact Or.inl hid
    · exact Or.inr hrev

/-- **Universal Mixed-Radix Digit-Permutation 4-AP Corollary (`#231`)**:
Every mixed-radix digit-permutation map `mixedRadixMap B hB π` contains a monotone 4-AP
on `[0, 1)` — pairing with `continuous_bitflip_five_ap_free` to prove
`k_cont^{mixed-radix}([0, 1)) = 4` EXACTLY! -/
theorem universal_mixedRadix_four_ap (B : ℕ → ℕ) (hB : ∀ k, 2 ≤ B k)
    (π : ∀ k, Equiv.Perm (Fin (B k))) :
    MonotoneContAP (mixedRadixMap B hB π) (Set.Ico (0 : ℝ) 1) 4 := by
  obtain ⟨d, hd, S, hSvol, hS⟩ := universal_mixedRadix_four_ap_pos_measure B hB π
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty] at hSvol
    exact lt_irrefl 0 hSvol
  obtain ⟨x₀, hx₀⟩ := hSne
  exact ⟨x₀, d, hd, hS x₀ hx₀⟩

end Erdos195
