module

public import Erdos195.Basic
public import Erdos195.ForcedDigraph
public import Erdos195.LanglandsBridges
public import Erdos195.BoundedRatioAndBase3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — Branch-Free `C < 15/7` Bounded-Ratio Proof & Joint `(2, 3)`-Scale Rigidity

This module formalizes the Wave 2 jewel theorems from `track-padic-automata` (#228):

1. **Branch-Free 7-Line Bounded-Ratio Refutation (`C < 15 / 7` for ALL `K : ℝ` on `ℤ`)**:
   - `boundedRatio_lt_fifteen_sevenths_int_impossible`: Zero-branching, zero-`decide` 7-line proof
     on the 10-element set `{-1, 0, 1, 3, 4, 5, 7, 10, 11, 15}` ruling out `BoundedRatio f C 0`
     for all `C < 15 / 7` (strictly beating Roma-Shem Theorem C `λ = 2`!).
   - `boundedRatio_lt_fifteen_sevenths_with_slack`: Eliminates ANY additive slack `K : ℝ` via
     rational approximation + `boundedRatio_homogeneous_reduction`, ruling out `BoundedRatio f C K`
     for ALL real `C < 15 / 7` and ALL real `K`.

2. **Joint `(2, 3)`-Scale-Invariant Rigidity & `2/3`-Contraction**:
   - `joint23_scaleInvariant_lt_neg_four_mul`: Every Joint `(2, 3)`-scale-invariant 4-AP-free
     bijection `f : ℕ ≃ ℤ` obeys `f.symm x < f.symm (-4 * x)` for all `x ≠ 0`.
   - `joint23_two_thirds_contraction`: From finite predecessor radius `M` of `±2`
     (`|y| > M → ±2 ≺ y`), induction via `3z ≺ 2z` gives `±2 ≺ 2^j * w` whenever
     `3^j * |w| > M`, and `±1 ≺ 2^(k-1) * w` for ALL `w ≠ 0` once `3^k > M`.
-/

@[expose] public section

namespace Erdos195

/-! ## Section 1: Branch-Free 7-Line Proof of `C < 15 / 7` Bounded-Ratio Impossibility on `ℤ` -/

/-- **Branch-Free 7-Line Refutation of `C < 15 / 7` on `ℤ` (`track-padic-automata` #228)**:
Using ONLY the 10 integers `{-1, 0, 1, 3, 4, 5, 7, 10, 11, 15}` with ZERO case splits and
ZERO `decide`, NO monotone-4-AP-free bijection `f : ℕ ≃ ℤ` satisfies `BoundedRatio f C 0`
for any `C < 15 / 7` (strictly beating Roma-Shem Theorem C `λ = 2`). -/
theorem boundedRatio_lt_fifteen_sevenths_int_impossible {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 15 / 7) (hbr : BoundedRatio f C 0) : False := by
  -- 9 forced edges from |y| > C * |x| (all ratios ≥ 15/7):
  have hm1_3 : f.symm (-1) < f.symm 3 := hbr (-1) 3 (by norm_num; linarith)
  have h0_5  : f.symm 0 < f.symm 5    := hbr 0 5 (by norm_num)
  have h1_3  : f.symm 1 < f.symm 3    := hbr 1 3 (by norm_num; linarith)
  have h1_4  : f.symm 1 < f.symm 4    := hbr 1 4 (by norm_num; linarith)
  have h3_7  : f.symm 3 < f.symm 7    := hbr 3 7 (by norm_num; linarith)
  have h3_10 : f.symm 3 < f.symm 10   := hbr 3 10 (by norm_num; linarith)
  have h4_11 : f.symm 4 < f.symm 11   := hbr 4 11 (by norm_num; linarith)
  have h5_11 : f.symm 5 < f.symm 11   := hbr 5 11 (by norm_num; linarith)
  have h7_15 : f.symm 7 < f.symm 15   := hbr 7 15 (by norm_num; linarith)
  -- Step 1: (-1, 3, 7, 11) with -1 ≺ 3 ≺ 7 forces 11 ≺ 7.
  have h11_7 : f.symm 11 < f.symm 7 := by
    simpa using closed_three_ap_law hno hm1_3 h3_7 (by norm_num)
  -- Step 2: 4 ≺ 11 ≺ 7 gives 4 ≺ 7.
  have h4_7 : f.symm 4 < f.symm 7 := lt_trans h4_11 h11_7
  -- Step 3: (1, 4, 7, 10) with 1 ≺ 4 ≺ 7 forces 10 ≺ 7.
  have h10_7 : f.symm 10 < f.symm 7 := by
    simpa using closed_three_ap_law hno h1_4 h4_7 (by norm_num)
  -- Step 4: 10 ≺ 7 ≺ 15 gives 10 ≺ 15.
  have h10_15 : f.symm 10 < f.symm 15 := lt_trans h10_7 h7_15
  -- Step 5: (0, 5, 10, 15) with 0 ≺ 5 and 10 ≺ 15 forces 10 ≺ 5.
  have h10_5 : f.symm 10 < f.symm 5 := by
    by_contra hle
    push Not at hle
    have hne : f.symm 5 ≠ f.symm 10 := fun h => by
      have := f.symm.injective h; omega
    have h5_10 : f.symm 5 < f.symm 10 := by omega
    apply hno
    rw [hasMonotoneAP_four_iff]
    exact ⟨0, 5, by omega, by simpa using h0_5, by simpa using h5_10, by simpa using h10_15⟩
  -- Step 6: 3 ≺ 10 ≺ 5 gives 3 ≺ 5, and 5 ≺ 11 ≺ 7 gives 5 ≺ 7.
  have h3_5 : f.symm 3 < f.symm 5 := lt_trans h3_10 h10_5
  have h5_7 : f.symm 5 < f.symm 7 := lt_trans h5_11 h11_7
  -- Step 7: 1 ≺ 3 ≺ 5 ≺ 7 is a monotone 4-AP!
  apply hno
  rw [hasMonotoneAP_four_iff]
  exact ⟨1, 2, by omega, by simpa using h1_3, by simpa using h3_5, by simpa using h5_7⟩

/-- **Full Slack-Free Corollary (`C < 15 / 7` with arbitrary additive slack `K : ℝ`)**:
For EVERY real `C < 15 / 7` and EVERY real `K : ℝ`, NO monotone-4-AP-free bijection
`f : ℕ ≃ ℤ` satisfies `BoundedRatio f C K`. -/
theorem boundedRatio_lt_fifteen_sevenths_with_slack {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C K : ℝ} (hC : C < 15 / 7) (hbr : BoundedRatio f C K) : False := by
  let C' : ℝ := max C 0
  have hC'_lt : C' < 15 / 7 := max_lt hC (by norm_num)
  have hgap : 0 < 15 / 7 - C' := by linarith
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / (15 / 7 - C'))
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0
    have h1 : (0 : ℝ) < 1 / (15 / 7 - C') := by positivity
    simp only [Nat.cast_zero] at hq
    linarith
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  -- Pick p = ⌊15 * q / 7⌋ or simply use q' = 7 * q, p = 15 * q - 1!
  let p : ℕ := 15 * q - 1
  let q' : ℕ := 7 * q
  have hq'_pos : 0 < q' := by omega
  have hC_le_pq : C ≤ (p : ℝ) / (q' : ℝ) := by
    have hp_cast : (p : ℝ) = 15 * (q : ℝ) - 1 := by
      have : 1 ≤ 15 * q := by omega
      simp only [p]
      rw [Nat.cast_sub this]
      push_cast; ring
    have hq'_cast : (q' : ℝ) = 7 * (q : ℝ) := by simp [q']
    have h1 : 1 < (15 / 7 - C') * (q : ℝ) := by
      have := mul_lt_mul_of_pos_left hq hgap
      rwa [mul_one_div_cancel (ne_of_gt hgap)] at this
    have h2 : C' * (7 * (q : ℝ)) < 15 * (q : ℝ) - 1 := by linarith
    have hC_le_C' : C ≤ C' := le_max_left C 0
    have h3 : C * (7 * (q : ℝ)) ≤ 15 * (q : ℝ) - 1 := by nlinarith
    rw [hp_cast, hq'_cast, le_div_iff₀ (by positivity)]
    exact h3
  have hpq_lt : (p : ℝ) / (q' : ℝ) < 15 / 7 := by
    have hp_cast : (p : ℝ) = 15 * (q : ℝ) - 1 := by
      have : 1 ≤ 15 * q := by omega
      simp only [p]
      rw [Nat.cast_sub this]
      push_cast; ring
    have hq'_cast : (q' : ℝ) = 7 * (q : ℝ) := by simp [q']
    rw [hp_cast, hq'_cast, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hbr' : BoundedRatio f ((p : ℝ) / (q' : ℝ)) (max K 0) := by
    intro x y hxy
    apply hbr x y
    have hK_le : K ≤ max K 0 := le_max_left K 0
    have habs_nn : (0 : ℝ) ≤ |(x : ℝ)| := abs_nonneg _
    nlinarith
  obtain ⟨g, hg_no, hg_br⟩ :=
    boundedRatio_homogeneous_reduction hno hq'_pos (le_max_right K 0) hbr'
  exact boundedRatio_lt_fifteen_sevenths_int_impossible hg_no hpq_lt hg_br

/-! ## Section 2: Joint `(2, 3)`-Scale-Invariant Rigidity & `2/3`-Contraction -/

/-- **Joint `(2, 3)`-Scale Rigidity (`x ≺ -4x`, `track-padic-automata` #228)**:
In EVERY Joint `(2, 3)`-scale-invariant monotone-4-AP-free bijection `f : ℕ ≃ ℤ`,
for every `x ≠ 0`, we have `f.symm x < f.symm (-4 * x)`. -/
theorem joint23_scaleInvariant_lt_neg_four_mul {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (h2 : ScaleInvariant f 2) (h3 : ScaleInvariant f 3) :
    ∀ x : ℤ, x ≠ 0 → f.symm x < f.symm (-4 * x) := by
  intro x hx
  have hm9_m6 : f.symm (-9 * x) < f.symm (-6 * x) := by
    have h := (scaleInvariant_two_three_lt_two hno h2 (-3 * x) (by omega)).2.2
    have e1 : 3 * (-3 * x) = -9 * x := by ring
    have e2 : 2 * (-3 * x) = -6 * x := by ring
    rwa [e1, e2] at h
  have hm6_m4 : f.symm (-6 * x) < f.symm (-4 * x) := by
    have h := (scaleInvariant_two_three_lt_two hno h2 (-2 * x) (by omega)).2.2
    have e1 : 3 * (-2 * x) = -6 * x := by ring
    have e2 : 2 * (-2 * x) = -4 * x := by ring
    rwa [e1, e2] at h
  have hm9_m4 : f.symm (-9 * x) < f.symm (-4 * x) := lt_trans hm9_m6 hm6_m4
  have hx_3x : f.symm x < f.symm (3 * x) :=
    scaleInvariant_orbit_strictMono (m := 3) (by decide) h3 x hx
  have h3x_6x : f.symm (3 * x) < f.symm (6 * x) := by
    have h := scaleInvariant_orbit_strictMono (m := 2) (by decide) h2 (3 * x) (by omega)
    have e1 : 2 * (3 * x) = 6 * x := by ring
    rwa [e1] at h
  have hx_6x : f.symm x < f.symm (6 * x) := lt_trans hx_3x h3x_6x
  by_contra hle
  push Not at hle
  have hne : f.symm (-4 * x) ≠ f.symm x := fun h => by
    have := f.symm.injective h; omega
  have hm4_x : f.symm (-4 * x) < f.symm x := by omega
  apply hno
  rw [hasMonotoneAP_four_iff]
  refine ⟨-9 * x, 5 * x, by omega, ?_, ?_, ?_⟩
  · rw [show -9 * x + 5 * x = -4 * x by ring]; exact hm9_m4
  · rw [show -9 * x + 5 * x = -4 * x by ring, show -9 * x + 2 * (5 * x) = x by ring]; exact hm4_x
  · rw [show -9 * x + 2 * (5 * x) = x by ring, show -9 * x + 3 * (5 * x) = 6 * x by ring]; exact hx_6x

/-- **Joint `(2, 3)`-Scale `2/3`-Contraction Lemma (`track-padic-automata` #228)**:
If `±2` precede all integers `y` with `|y| > M`, then iterating `3z ≺ 2z` yields
`f.symm 2 < f.symm (2^j * w)` and `f.symm (-2) < f.symm (2^j * w)` for ALL `j : ℕ` and
ALL `w : ℤ` with `3^j * |w| > M`. -/
theorem joint23_two_thirds_contraction {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (h2 : ScaleInvariant f 2) {M : ℕ}
    (hM : ∀ y : ℤ, (M : ℤ) < |y| → f.symm 2 < f.symm y ∧ f.symm (-2) < f.symm y) :
    ∀ j : ℕ, ∀ w : ℤ, (M : ℤ) < (3 : ℤ) ^ j * |w| →
      f.symm 2 < f.symm ((2 : ℤ) ^ j * w) ∧ f.symm (-2) < f.symm ((2 : ℤ) ^ j * w) := by
  intro j
  induction j with
  | zero =>
    intro w hw
    simpa using hM w (by simpa using hw)
  | succ m ih =>
    intro w hw
    have hw_ne : w ≠ 0 := by
      rintro rfl
      simp at hw
      omega
    have h3w_gt : (M : ℤ) < (3 : ℤ) ^ m * |3 * w| := by
      have habs : |3 * w| = 3 * |w| := by rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 3)]
      rw [habs]
      have hpow : (3 : ℤ) ^ (m + 1) = (3 : ℤ) ^ m * 3 := pow_succ _ _
      rw [hpow] at hw
      linarith
    obtain ⟨h1, h2'⟩ := ih (3 * w) h3w_gt
    have hz_ne : (2 : ℤ) ^ m * w ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) hw_ne
    have h32 := (scaleInvariant_two_three_lt_two hno h2 ((2 : ℤ) ^ m * w) hz_ne).2.2
    have eL : 3 * ((2 : ℤ) ^ m * w) = (2 : ℤ) ^ m * (3 * w) := by ring
    have eR : 2 * ((2 : ℤ) ^ m * w) = (2 : ℤ) ^ (m + 1) * w := by rw [pow_succ]; ring
    rw [eL, eR] at h32
    exact ⟨lt_trans h1 h32, lt_trans h2' h32⟩

/-- **Universal Power-of-2 Dominance Corollary**: Once `3^k > M` (`k ≥ 1`), `±1` precede
`2^(k - 1) * w` for EVERY nonzero integer `w : ℤ`! -/
theorem joint23_eventually_pow_two_dominates {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (h2 : ScaleInvariant f 2) {M k : ℕ} (hk : 1 ≤ k) (h3k : (M : ℤ) < (3 : ℤ) ^ k)
    (hM : ∀ y : ℤ, (M : ℤ) < |y| → f.symm 2 < f.symm y ∧ f.symm (-2) < f.symm y) :
    ∀ w : ℤ, w ≠ 0 →
      f.symm 1 < f.symm ((2 : ℤ) ^ (k - 1) * w) ∧ f.symm (-1) < f.symm ((2 : ℤ) ^ (k - 1) * w) := by
  intro w hw
  have habs_ge1 : 1 ≤ |w| := Int.one_le_abs hw
  have hgt : (M : ℤ) < (3 : ℤ) ^ k * |w| := by
    have hpos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
    nlinarith
  obtain ⟨hp, hn⟩ := joint23_two_thirds_contraction hno h2 hM k w hgt
  have hpow : (2 : ℤ) ^ k * w = 2 * ((2 : ℤ) ^ (k - 1) * w) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', pow_succ]
    ring
  rw [hpow] at hp hn
  exact ⟨(h2 1 ((2 : ℤ) ^ (k - 1) * w)).mpr (by simpa using hp),
         (h2 (-1) ((2 : ℤ) ^ (k - 1) * w)).mpr (by simpa using hn)⟩

/-- **2-Scale-Invariant Polynomial Halo-Reach Lower Bound (`track-padic-automata` #232)**:
In every 2-scale-invariant monotone-4-AP-free bijection `f : ℕ ≃ ℤ`, for every `n ≥ 1` and
`x ≠ 0` with `|2^n * x| ≤ R`, the dilated integer `3^n * x` MUST already belong to the covering
prefix `P(f, R)` (`f.symm (3^n * x) ≤ rankGrowth f R`). In particular, for `2^n ≤ R`,
`3^n ∈ P(f, R)`, forcing halo radius `≥ 3^(⌊log₂ R⌋) = Θ(R^(log₂ 3))`! -/
theorem two_scaleInvariant_halo_reach {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (h2 : ScaleInvariant f 2) {R n : ℕ} (hn : 1 ≤ n) {x : ℤ} (hx : x ≠ 0)
    (hbd : -(R : ℤ) ≤ (2 : ℤ) ^ n * x ∧ (2 : ℤ) ^ n * x ≤ (R : ℤ)) :
    (3 : ℤ) ^ n * x ∈ coverPrefix f R := by
  rw [mem_coverPrefix_iff]
  exact le_trans (le_of_lt (scaleInvariant_two_pow_chain hno h2 hx n hn))
    (le_rankGrowth_of_mem_Icc f hbd)

end Erdos195
