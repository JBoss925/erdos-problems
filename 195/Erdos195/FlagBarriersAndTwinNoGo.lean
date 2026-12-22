module

public import Erdos195.Basic
public import Erdos195.TwoRay
public import Erdos195.LanglandsBridges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — Prefix Flag-Algebra Barriers, Sign-Pincer 6-AP, Atom Annihilation & 3-Band Twin-Ray No-Go

This module formalizes the exact structural theorems from `track-flag-sdp` (#238) and
`track-sat-tworay` (#236):

1. **Single-Cut 2-Adic Escape Barrier (`flag-single-cut-2adic-escape-and-szemeredi-atomless`, #238)**:
   - `lt2IntDual` ($\triangleright_2$) and `lt2IntColex` ($\triangleleft_2$) on all of `ℤ`:
     proved 3-AP-free strict orders satisfying the 4-AP comparison reversal identity.
   - `precEscape R`: Total order placing `([-R, R], ◁₂)` strictly before `(ℤ \ [-R, R], ▷₂)`
     (prefix `[-R, R]` of exact size `2R + 1`).
   - `single_cut_two_adic_escape_fourFree`: `precEscape R` contains ZERO monotone 4-APs on ALL
     of `ℤ` (proving every single-cut prefix flag-algebra LP/SDP has exact ceiling `2.0`).

2. **Outward Sign-Pincer 6-AP Theorem (`flag-sign-pincer-fork3-exact-rational-34708`, #238)**:
   - `outward_sign_pincer_6ap`: On `((-3a-2b)t+j, (-2a-b)t+j, -at+j, bt+j, (a+2b)t+j, (2a+3b)t+j)`,
     antisymmetry of `f.symm (-at+j)` vs `f.symm (bt+j)` forbids both outer 3-chains simultaneously.
   - `sign_pincer_indicator_sum_le_three` & `sign_pincer_finset_average_le`: Exact pointwise and
     finite-average `3/2` density inequality (`a = b = 1`).

3. **Finitary Szemerédi Atom-Annihilation Lemma (`flag-single-cut-2adic-escape-and-szemeredi-atomless`, #238)**:
   - `finitary_atom_annihilation_4AP_free` & `finitary_atom_annihilation_4AP_free_neg`: Whenever
     `(K - 1) * u < K * ℓ` (`0 < ℓ ≤ u`, `C > 0`, `t > 0`), the sets of positive (resp. negative)
     multiples `m ∈ {1, ..., K}` with `f.symm (±m * t) ∈ (ℓ * C * m * t, u * C * m * t]` are
     strictly increasing in `f.symm` and hence 4-AP-free (forcing `ν((ℓ, u]) ≤ r₄(K)/K → 0` and
     `ν({c}) = 0` for every `c ∈ (0, 1]`).

4. **Zero-SAT 5-Line Twin-Ray 3-Band Obstruction (`sat-wave3-interleaved-twin-nogo-and-minimax-limsup`, #236)**:
   - `twinRay_threeBand_obstruction` & `noCross_self_contiguous_three_band_nogo`: No ray
     `A : Ray` satisfying `NoCross A A` (not even needing `Clean A` or injectivity!) can satisfy
     `∀ u ∈ {0, 1, 2}, v ∈ {3, 5, 6}, w ∈ {8, 10}, A u < A v ∧ A v < A w`.
-/

@[expose] public section

namespace Erdos195

/-! ## Section 1: Single-Cut 2-Adic Escape Barrier (`precEscape R`) -/

/-- The 2-adic lexicographic strict order `lt2IntDual` ($\triangleright_2$, bit `0 < 1` at the
least differing bit `k = padicValInt 2 (y - x)`) on ALL of `ℤ`. -/
def lt2IntDual (x y : ℤ) : Prop :=
  x ≠ y ∧
    (x / (2 : ℤ) ^ padicValInt 2 (y - x)) % 2 <
    (y / (2 : ℤ) ^ padicValInt 2 (y - x)) % 2

/-- Ho's reverse 2-adic lexicographic order `lt2IntColex` ($\triangleleft_2$, bit `1 < 0` at
`k = padicValInt 2 (y - x)`) on ALL of `ℤ`. -/
def lt2IntColex (x y : ℤ) : Prop := lt2IntDual y x

private theorem lt2IntDual_bit_flip_step {a d : ℤ} (hd : d ≠ 0) :
    let k := padicValInt 2 d
    ((a + d) / (2 : ℤ) ^ k) % 2 ≠ (a / (2 : ℤ) ^ k) % 2 ∧
    ((a + 2 * d) / (2 : ℤ) ^ k) % 2 = (a / (2 : ℤ) ^ k) % 2 ∧
    ((a + 3 * d) / (2 : ℤ) ^ k) % 2 = ((a + d) / (2 : ℤ) ^ k) % 2 := by
  dsimp only
  set k : ℕ := padicValInt 2 d
  have hdvd : ((2 : ℤ) ^ k) ∣ d := pow_padicValInt_dvd 2 d
  have hndvd : ¬ ((2 : ℤ) ^ (k + 1)) ∣ d := not_pow_succ_padicValInt_dvd (p := 2) (by omega) hd
  obtain ⟨u, hu⟩ := hdvd
  have hu_odd : u % 2 ≠ 0 := by
    intro hev
    apply hndvd
    refine ⟨u / 2, ?_⟩
    have hu2 : u = 2 * (u / 2) := by omega
    calc d = (2 : ℤ) ^ k * u := hu
      _ = (2 : ℤ) ^ k * (2 * (u / 2)) := congrArg ((2 : ℤ) ^ k * ·) hu2
      _ = (2 : ℤ) ^ (k + 1) * (u / 2) := by rw [pow_succ]; ring
  have h2k_pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  have hq1 : (a + d) / (2 : ℤ) ^ k = a / (2 : ℤ) ^ k + u := by
    rw [hu, Int.add_mul_ediv_left _ _ (ne_of_gt h2k_pos)]
  have hq2 : (a + 2 * d) / (2 : ℤ) ^ k = a / (2 : ℤ) ^ k + 2 * u := by
    have : a + 2 * d = a + (2 : ℤ) ^ k * (2 * u) := by rw [hu]; ring
    rw [this, Int.add_mul_ediv_left _ _ (ne_of_gt h2k_pos)]
  have hq3 : (a + 3 * d) / (2 : ℤ) ^ k = a / (2 : ℤ) ^ k + 3 * u := by
    have : a + 3 * d = a + (2 : ℤ) ^ k * (3 * u) := by rw [hu]; ring
    rw [this, Int.add_mul_ediv_left _ _ (ne_of_gt h2k_pos)]
  rw [hq1, hq2, hq3]
  omega

/-- `lt2IntDual` ($\triangleright_2$) avoids all monotone 3-APs on `ℤ`. -/
theorem lt2IntDual_no_3AP (a d : ℤ) (hd : d ≠ 0) :
    ¬ (lt2IntDual a (a + d) ∧ lt2IntDual (a + d) (a + 2 * d)) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  have hsub1 : (a + d) - a = d := by ring
  have hsub2 : (a + 2 * d) - (a + d) = d := by ring
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hflip := lt2IntDual_bit_flip_step (a := a) hd
  omega

/-- `lt2IntColex` ($\triangleleft_2$) avoids all monotone 3-APs on `ℤ`. -/
theorem lt2IntColex_no_3AP (a d : ℤ) (hd : d ≠ 0) :
    ¬ (lt2IntColex a (a + d) ∧ lt2IntColex (a + d) (a + 2 * d)) := by
  rintro ⟨h1, h2⟩
  have e1 : (a + 2 * d) + (-d) = a + d := by ring
  have e2 : (a + 2 * d) + 2 * (-d) = a := by ring
  exact lt2IntDual_no_3AP (a + 2 * d) (-d) (by omega) ⟨e1.symm ▸ h2, by rw [e1, e2]; exact h1⟩

/-- Exact 4-AP comparison reversal on `ℤ`: `lt2IntColex a (a + d)` and
`lt2IntDual (a + 2d) (a + 3d)` are mutually exclusive! -/
theorem lt2IntColex_not_and_dual_4AP (a d : ℤ) (hd : d ≠ 0) :
    ¬ (lt2IntColex a (a + d) ∧ lt2IntDual (a + 2 * d) (a + 3 * d)) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  have hsub1 : a - (a + d) = -d := by ring
  have hsub2 : (a + 3 * d) - (a + 2 * d) = d := by ring
  have hv_neg : padicValInt 2 (-d) = padicValInt 2 d := by simp [padicValInt]
  rw [hsub1, hv_neg] at h1
  rw [hsub2] at h2
  have hflip := lt2IntDual_bit_flip_step (a := a) hd
  omega

/-- The single-cut 2-adic escape order `precEscape R = ([-R, R], ◁₂) ≺ (ℤ \ [-R, R], ▷₂)`. -/
def precEscape (R : ℤ) (x y : ℤ) : Prop :=
  if |x| ≤ R then
    if |y| ≤ R then lt2IntColex x y else True
  else
    if |y| ≤ R then False else lt2IntDual x y

/-- **Single-Cut 2-Adic Escape Barrier (`track-flag-sdp` #238)**:
For EVERY radius `R : ℕ`, `precEscape R` places the prefix `[-R, R]` (of exact size `2 * R + 1`)
strictly before `ℤ \ [-R, R]` and contains **ZERO monotone 4-APs** anywhere on `ℤ`!
(In particular, every single-cut prefix flag-algebra LP/SDP has exact optimum ceiling `2.0`.) -/
theorem single_cut_two_adic_escape_fourFree (R : ℕ) :
    (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 ∧
    (∀ x y : ℤ, |x| ≤ (R : ℤ) → (R : ℤ) < |y| → precEscape (R : ℤ) x y) ∧
    (∀ a d : ℤ, d ≠ 0 →
      ¬ (precEscape (R : ℤ) a (a + d) ∧
         precEscape (R : ℤ) (a + d) (a + 2 * d) ∧
         precEscape (R : ℤ) (a + 2 * d) (a + 3 * d))) := by
  refine ⟨by simp only [Int.card_Icc]; omega, ?_, ?_⟩
  · intro x y hx hy
    have hny : ¬ (|y| ≤ (R : ℤ)) := by omega
    simp [precEscape, hx, hny]
  · intro a d hd ⟨h01, h12, h23⟩
    by_cases h0 : |a| ≤ (R : ℤ) <;> by_cases h1 : |a + d| ≤ (R : ℤ) <;>
      by_cases h2 : |a + 2 * d| ≤ (R : ℤ) <;> by_cases h3 : |a + 3 * d| ≤ (R : ℤ)
    · simp only [precEscape, h0, h1, h2, ↓reduceIte] at h01 h12
      exact lt2IntColex_no_3AP a d hd ⟨h01, h12⟩
    · simp only [precEscape, h0, h1, h2, ↓reduceIte] at h01 h12
      exact lt2IntColex_no_3AP a d hd ⟨h01, h12⟩
    · simp only [precEscape, h2, h3, ↓reduceIte] at h23
    · simp only [precEscape, h0, h1, h2, h3, ↓reduceIte] at h01 h23
      exact lt2IntColex_not_and_dual_4AP a d hd ⟨h01, h23⟩
    · simp only [precEscape, h1, h2, ↓reduceIte] at h12
    · simp only [precEscape, h1, h2, ↓reduceIte] at h12
    · simp only [precEscape, h2, h3, ↓reduceIte] at h23
    · simp only [precEscape, h1, h2, h3, ↓reduceIte] at h12 h23
      have e1 : (a + d) + d = a + 2 * d := by ring
      have e2 : (a + d) + 2 * d = a + 3 * d := by ring
      exact lt2IntDual_no_3AP (a + d) d hd ⟨e1.symm ▸ h12, by rw [e1, e2]; exact h23⟩
    · simp only [precEscape, h0, h1, ↓reduceIte] at h01
    · simp only [precEscape, h0, h1, ↓reduceIte] at h01
    · simp only [precEscape, h0, h1, ↓reduceIte] at h01
    · simp only [precEscape, h0, h1, ↓reduceIte] at h01
    · simp only [precEscape, h1, h2, ↓reduceIte] at h12
    · simp only [precEscape, h1, h2, ↓reduceIte] at h12
    · simp only [precEscape, h2, h3, ↓reduceIte] at h23
    · simp only [precEscape, h0, h1, h2, ↓reduceIte] at h01 h12
      exact lt2IntDual_no_3AP a d hd ⟨h01, h12⟩

/-! ## Section 2: Outward Sign-Pincer 6-AP Theorem (`track-flag-sdp` #238) -/

/-- **Outward Sign-Pincer 6-AP Theorem**: On the 6-AP
`((-3a-2b)t+j, (-2a-b)t+j, -at+j, bt+j, (a+2b)t+j, (2a+3b)t+j)` with `(a + b) * t ≠ 0`,
no 4-AP-free bijection `f : ℕ ≃ ℤ` can have BOTH outer 3-chains strictly increasing in rank! -/
theorem outward_sign_pincer_6ap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {a b t : ℤ} (hab : a + b ≠ 0) (ht : t ≠ 0) (j : ℤ) :
    ¬ ((f.symm (-a * t + j) < f.symm ((-2 * a - b) * t + j) ∧
        f.symm ((-2 * a - b) * t + j) < f.symm ((-3 * a - 2 * b) * t + j)) ∧
       (f.symm (b * t + j) < f.symm ((a + 2 * b) * t + j) ∧
        f.symm ((a + 2 * b) * t + j) < f.symm ((2 * a + 3 * b) * t + j))) := by
  rintro ⟨⟨hn1, hn2⟩, ⟨hp1, hp2⟩⟩
  have hd_ne : (a + b) * t ≠ 0 := mul_ne_zero hab ht
  have hmid_ne : -a * t + j ≠ b * t + j := by
    intro h
    have : (a + b) * t = 0 := by linarith
    exact hd_ne this
  have hrank_ne : f.symm (-a * t + j) ≠ f.symm (b * t + j) :=
    fun h => hmid_ne (f.symm.injective h)
  apply hno
  rw [hasMonotoneAP_four_iff]
  rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
  · refine ⟨-a * t + j, (a + b) * t, hd_ne, ?_, ?_, ?_⟩
    · rw [show -a * t + j + (a + b) * t = b * t + j by ring]; exact hlt
    · rw [show -a * t + j + (a + b) * t = b * t + j by ring,
          show -a * t + j + 2 * ((a + b) * t) = (a + 2 * b) * t + j by ring]; exact hp1
    · rw [show -a * t + j + 2 * ((a + b) * t) = (a + 2 * b) * t + j by ring,
          show -a * t + j + 3 * ((a + b) * t) = (2 * a + 3 * b) * t + j by ring]; exact hp2
  · refine ⟨b * t + j, -((a + b) * t), neg_ne_zero.mpr hd_ne, ?_, ?_, ?_⟩
    · rw [show b * t + j + -((a + b) * t) = -a * t + j by ring]; exact hgt
    · rw [show b * t + j + -((a + b) * t) = -a * t + j by ring,
          show b * t + j + 2 * -((a + b) * t) = (-2 * a - b) * t + j by ring]; exact hn1
    · rw [show b * t + j + 2 * -((a + b) * t) = (-2 * a - b) * t + j by ring,
          show b * t + j + 3 * -((a + b) * t) = (-3 * a - 2 * b) * t + j by ring]; exact hn2

/-- **Pointwise Sign-Pincer `3/2` Threshold Inequality (`a = b = 1`)**:
Whenever both `±t + j` have rank `≤ K₁`, at most 3 of the 4 outer threshold events
(`-3t+j ∈ (K₁, K₃]`, `-5t+j > K₃`, `3t+j ∈ (K₁, K₃]`, `5t+j > K₃`) can hold simultaneously. -/
theorem sign_pincer_indicator_sum_le_three {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {t : ℤ} (ht : t ≠ 0) (j : ℤ) {K₁ K₃ : ℕ}
    (hm1 : f.symm (-t + j) ≤ K₁) (hp1 : f.symm (t + j) ≤ K₁) :
    (if K₁ < f.symm (-3 * t + j) ∧ f.symm (-3 * t + j) ≤ K₃ then (1 : ℕ) else 0) +
    (if K₃ < f.symm (-5 * t + j) then 1 else 0) +
    (if K₁ < f.symm (3 * t + j) ∧ f.symm (3 * t + j) ≤ K₃ then 1 else 0) +
    (if K₃ < f.symm (5 * t + j) then 1 else 0) ≤ 3 := by
  split_ifs with h1 h2 h3 h4 <;> try omega
  exfalso
  have hsp := outward_sign_pincer_6ap hno (a := 1) (b := 1) (by omega) ht j
  have e1 : (-1 : ℤ) * t + j = -t + j := by ring
  have e2 : (-2 * (1 : ℤ) - 1) * t + j = -3 * t + j := by ring
  have e3 : (-3 * (1 : ℤ) - 2 * 1) * t + j = -5 * t + j := by ring
  have e4 : (1 : ℤ) * t + j = t + j := by ring
  have e5 : ((1 : ℤ) + 2 * 1) * t + j = 3 * t + j := by ring
  have e6 : (2 * (1 : ℤ) + 3 * 1) * t + j = 5 * t + j := by ring
  rw [e1, e2, e3, e4, e5, e6] at hsp
  exact hsp ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- **Finite-Average Sign-Pincer `3/2` Density Inequality (`a = b = 1`)**:
Averaging `sign_pincer_indicator_sum_le_three` over any nonempty `Finset ℤ` of shifts `J`
where `f.symm (±t + j) ≤ K₁` yields the exact `≤ 3 / 2` symmetric two-sided density bound
(giving `ν(x > 1/3) + ν(x > 3/5) ≤ 3/2` in Martini's harmonic limit!). -/
theorem sign_pincer_finset_average_le {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {t : ℤ} (ht : t ≠ 0) (J : Finset ℤ) {K₁ K₃ : ℕ}
    (hJ : ∀ j ∈ J, f.symm (-t + j) ≤ K₁ ∧ f.symm (t + j) ≤ K₁) :
    ((J.filter (fun j => K₁ < f.symm (-3 * t + j) ∧ f.symm (-3 * t + j) ≤ K₃)).card +
     (J.filter (fun j => K₁ < f.symm (3 * t + j) ∧ f.symm (3 * t + j) ≤ K₃)).card +
     (J.filter (fun j => K₃ < f.symm (-5 * t + j))).card +
     (J.filter (fun j => K₃ < f.symm (5 * t + j))).card : ℝ) ≤
      (3 / 2 : ℝ) * (2 * (J.card : ℝ)) := by
  have hnat :
      (J.filter (fun j => K₁ < f.symm (-3 * t + j) ∧ f.symm (-3 * t + j) ≤ K₃)).card +
      (J.filter (fun j => K₁ < f.symm (3 * t + j) ∧ f.symm (3 * t + j) ≤ K₃)).card +
      (J.filter (fun j => K₃ < f.symm (-5 * t + j))).card +
      (J.filter (fun j => K₃ < f.symm (5 * t + j))).card ≤ 3 * J.card := by
    simp only [Finset.card_filter]
    have hsum :
        ∑ j ∈ J,
          ((if K₁ < f.symm (-3 * t + j) ∧ f.symm (-3 * t + j) ≤ K₃ then (1 : ℕ) else 0) +
           (if K₃ < f.symm (-5 * t + j) then 1 else 0) +
           (if K₁ < f.symm (3 * t + j) ∧ f.symm (3 * t + j) ≤ K₃ then 1 else 0) +
           (if K₃ < f.symm (5 * t + j) then 1 else 0)) ≤
        ∑ _j ∈ J, (3 : ℕ) :=
      Finset.sum_le_sum (fun j hj =>
        sign_pincer_indicator_sum_le_three hno ht j (hJ j hj).1 (hJ j hj).2)
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hreal :
      ((J.filter (fun j => K₁ < f.symm (-3 * t + j) ∧ f.symm (-3 * t + j) ≤ K₃)).card +
       (J.filter (fun j => K₁ < f.symm (3 * t + j) ∧ f.symm (3 * t + j) ≤ K₃)).card +
       (J.filter (fun j => K₃ < f.symm (-5 * t + j))).card +
       (J.filter (fun j => K₃ < f.symm (5 * t + j))).card : ℝ) ≤ 3 * (J.card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-! ## Section 3: Finitary Szemerédi Atom-Annihilation Lemma (`track-flag-sdp` #238) -/

/-- **Finitary Szemerédi Atom-Annihilation Lemma (Positive Multiples)**:
Fix any 4-AP-free bijection `f : ℕ ≃ ℤ`, scale `C > 0`, step `t > 0`, and band `(ℓ, u]`
(`0 < ℓ ≤ u`) with `K ≥ 1` satisfying `(K - 1) * u < K * ℓ`.
Then the set of positive multiples `m ∈ {1, ..., K}` whose rank ratio
`f.symm (m * t) / (C * m * t)` lands in `(ℓ, u]` is strictly increasing in `f.symm` — and
therefore contains **NO 4-term arithmetic progression** (`|S| ≤ r₄(K)`). -/
theorem finitary_atom_annihilation_4AP_free {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C ℓ u : ℝ} (hC : 0 < C) (hℓ : 0 < ℓ) {K : ℕ} (hKu : ((K - 1 : ℕ) : ℝ) * u < (K : ℝ) * ℓ)
    {t : ℤ} (ht : 0 < t) :
    let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ m ≤ K ∧
      ℓ * C * (m : ℝ) * (t : ℝ) < (f.symm ((m : ℤ) * t) : ℝ) ∧
      (f.symm ((m : ℤ) * t) : ℝ) ≤ u * C * (m : ℝ) * (t : ℝ)}
    (∀ m₁ m₂ : ℕ, m₁ ∈ S → m₂ ∈ S → m₁ < m₂ → f.symm ((m₁ : ℤ) * t) < f.symm ((m₂ : ℤ) * t)) ∧
    (∀ a d : ℕ, 0 < d → ¬ (a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S ∧ a + 3 * d ∈ S)) := by
  dsimp only
  set S : Set ℕ := {m : ℕ | 1 ≤ m ∧ m ≤ K ∧
    ℓ * C * (m : ℝ) * (t : ℝ) < (f.symm ((m : ℤ) * t) : ℝ) ∧
    (f.symm ((m : ℤ) * t) : ℝ) ≤ u * C * (m : ℝ) * (t : ℝ)}
  have hinc : ∀ m₁ m₂ : ℕ, m₁ ∈ S → m₂ ∈ S → m₁ < m₂ →
      f.symm ((m₁ : ℤ) * t) < f.symm ((m₂ : ℤ) * t) := by
    intro m₁ m₂ hm₁ hm₂ hlt
    have hK1 : 1 ≤ K := by have := hm₁.1; have := hm₁.2.1; omega
    have hrat_nat : m₁ * K ≤ m₂ * (K - 1) := by
      have hm2_le : m₂ ≤ K := hm₂.2.1
      have hstep : 1 ≤ m₂ - m₁ := by omega
      have hmul : K ≤ (m₂ - m₁) * K := by nlinarith
      have hexp1 : (m₂ - m₁) * K + m₁ * K = m₂ * K := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
      have hexp2 : m₂ * (K - 1) + m₂ = m₂ * K := by
        calc m₂ * (K - 1) + m₂ = m₂ * ((K - 1) + 1) := by ring
          _ = m₂ * K := by rw [Nat.sub_add_cancel hK1]
      omega
    have hrat : (m₁ : ℝ) * (K : ℝ) ≤ (m₂ : ℝ) * ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hrat_nat
    have hu_nn : 0 ≤ u := by
      have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hm1R : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (show 0 < m₁ by have := hm₁.1; omega)
      have h1 : 0 < ℓ * C * (m₁ : ℝ) * (t : ℝ) := by positivity
      have h2 : ℓ * C * (m₁ : ℝ) * (t : ℝ) < u * C * (m₁ : ℝ) * (t : ℝ) :=
        lt_of_lt_of_le hm₁.2.2.1 hm₁.2.2.2
      nlinarith
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast (show 0 < m₂ by have := hm₁.1; omega)
    have hmu_lt : u * (m₁ : ℝ) < ℓ * (m₂ : ℝ) := by
      have h1 : (K : ℝ) * (u * (m₁ : ℝ)) ≤ ((K - 1 : ℕ) : ℝ) * u * (m₂ : ℝ) := by nlinarith
      have h2 : ((K - 1 : ℕ) : ℝ) * u * (m₂ : ℝ) < (K : ℝ) * (ℓ * (m₂ : ℝ)) := by nlinarith
      nlinarith
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hCt : 0 < C * (t : ℝ) := mul_pos hC htR
    have hlt_real : (f.symm ((m₁ : ℤ) * t) : ℝ) < (f.symm ((m₂ : ℤ) * t) : ℝ) := by
      have hmid : u * C * (m₁ : ℝ) * (t : ℝ) < ℓ * C * (m₂ : ℝ) * (t : ℝ) := by
        have := mul_lt_mul_of_pos_right hmu_lt hCt
        linarith
      linarith [hm₁.2.2.2, hm₂.2.2.1]
    exact_mod_cast hlt_real
  refine ⟨hinc, fun a d hd ⟨h0, h1, h2, h3⟩ => ?_⟩
  apply hno
  rw [hasMonotoneAP_four_iff]
  refine ⟨(a : ℤ) * t, (d : ℤ) * t, mul_ne_zero (by omega) (by omega), ?_, ?_, ?_⟩
  · have e1 : (a : ℤ) * t + (d : ℤ) * t = ((a + d : ℕ) : ℤ) * t := by push_cast; ring
    rw [e1]
    exact hinc a (a + d) h0 h1 (by omega)
  · have e1 : (a : ℤ) * t + (d : ℤ) * t = ((a + d : ℕ) : ℤ) * t := by push_cast; ring
    have e2 : (a : ℤ) * t + 2 * ((d : ℤ) * t) = ((a + 2 * d : ℕ) : ℤ) * t := by push_cast; ring
    rw [e1, e2]
    exact hinc (a + d) (a + 2 * d) h1 h2 (by omega)
  · have e2 : (a : ℤ) * t + 2 * ((d : ℤ) * t) = ((a + 2 * d : ℕ) : ℤ) * t := by push_cast; ring
    have e3 : (a : ℤ) * t + 3 * ((d : ℤ) * t) = ((a + 3 * d : ℕ) : ℤ) * t := by push_cast; ring
    rw [e2, e3]
    exact hinc (a + 2 * d) (a + 3 * d) h2 h3 (by omega)

/-- **Finitary Szemerédi Atom-Annihilation Lemma (Negative Multiples)**:
By sign-flip symmetry, the negative multiples `{-t, -2t, ..., -Kt}` landing in `(ℓ, u]`
are likewise strictly increasing in `f.symm` and 4-AP-free. -/
theorem finitary_atom_annihilation_4AP_free_neg {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C ℓ u : ℝ} (hC : 0 < C) (hℓ : 0 < ℓ) {K : ℕ} (hKu : ((K - 1 : ℕ) : ℝ) * u < (K : ℝ) * ℓ)
    {t : ℤ} (ht : 0 < t) :
    let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ m ≤ K ∧
      ℓ * C * (m : ℝ) * (t : ℝ) < (f.symm (-((m : ℤ) * t)) : ℝ) ∧
      (f.symm (-((m : ℤ) * t)) : ℝ) ≤ u * C * (m : ℝ) * (t : ℝ)}
    (∀ m₁ m₂ : ℕ, m₁ ∈ S → m₂ ∈ S → m₁ < m₂ →
      f.symm (-((m₁ : ℤ) * t)) < f.symm (-((m₂ : ℤ) * t))) ∧
    (∀ a d : ℕ, 0 < d → ¬ (a ∈ S ∧ a + d ∈ S ∧ a + 2 * d ∈ S ∧ a + 3 * d ∈ S)) := by
  have hno_neg : ¬ HasMonotoneAP (f.trans (Equiv.neg ℤ)) 4 := by
    rwa [hasMonotoneAP_equiv_neg_iff]
  have hres := finitary_atom_annihilation_4AP_free hno_neg hC hℓ hKu ht
  simpa using hres

/-! ## Section 4: Zero-SAT 5-Line Twin-Ray 3-Band Obstruction (`track-sat-tworay` #236) -/

/-- **Zero-SAT 5-Line Twin-Ray 3-Band Obstruction**:
NO ray `A : Ray` satisfying `NoCross A A` (not even needing `Clean A` or injectivity!) can
satisfy `{0, 1, 2} ≺ {3, 5, 6} ≺ {8, 10}` — proved in 4 `Ahead` applications! -/
theorem twinRay_threeBand_obstruction (A : Ray) (hnc : NoCross A A)
    (h13 : A 1 < A 3) (h25 : A 2 < A 5) (h58 : A 5 < A 8)
    (h26 : A 2 < A 6) (h610 : A 6 < A 10) : False := by
  have hleads := (noCross_self_iff A).mp hnc
  have h20 : A 2 < A 0 := hleads 2 0 (Or.inl ⟨h25, h58⟩)
  have h21 : A 2 < A 1 := hleads 2 1 (Or.inl ⟨h26, h610⟩)
  have h10 : A 1 < A 0 := hleads 1 0 (Or.inr (Or.inl ⟨h20, h13⟩))
  exact lt_irrefl _ (hleads 0 0 (Or.inr (Or.inr ⟨h21, h10⟩)))

/-- **Contiguous 3-Band Twin-Ray No-Go Theorem (`#236`)**:
No ray `A : Ray` satisfying `NoCross A A` can place `{0, 1, 2}` before `{3, 5, 6}` and
`{3, 5, 6}` before `{8, 10}`. -/
theorem noCross_self_contiguous_three_band_nogo (A : Ray) (hnc : NoCross A A)
    (hbands : ∀ u ∈ ({0, 1, 2} : Finset ℕ), ∀ v ∈ ({3, 5, 6} : Finset ℕ),
      ∀ w ∈ ({8, 10} : Finset ℕ), A u < A v ∧ A v < A w) : False :=
  twinRay_threeBand_obstruction A hnc
    (hbands 1 (by decide) 3 (by decide) 8 (by decide)).1
    (hbands 2 (by decide) 5 (by decide) 8 (by decide)).1
    (hbands 2 (by decide) 5 (by decide) 8 (by decide)).2
    (hbands 2 (by decide) 6 (by decide) 10 (by decide)).1
    (hbands 2 (by decide) 6 (by decide) 10 (by decide)).2

end Erdos195
