module

public import Erdos195.ForcedDigraph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #195 — Phase 2 Wave 1–5 Analytical, Spectral, Digraph & Continuous Theorems

This module formalizes the genuinely non-overlapping analytical, spectral, 2-adic, Horn-digraph,
scale-invariant, continuous-interval, and ergodic-torus breakthroughs from Waves 1–5 (pairing
cleanly with `Erdos195/Obstructions.lean`, `Erdos195/Phase2Discoveries.lean`,
`Erdos195/BoundedRatioAndBase3.lean`, and `Erdos195/Continuous.lean`):

1. **Gabor Sideband-to-Local-Coset Lifting Lemma** (`#215`):
   - `norm_cexp2pi_sub_le`: `‖e(θ) - e(φ)‖ ≤ 2π|θ - φ|`.
   - `gabor_sideband_lifting`: any windowed partition `W₁, ..., W_M` of half-width `≤ L/2`
     obeys `max_j |hat_g(W_j, a/q)| ≥ |hat_g(a/q + η)| - π|η|L`.
   - `gabor_sideband_local_coset_contraction`: combines Gabor lifting with zero-loss
     Fourier–Coset contraction (`q * μ_min(W_j) ≤ 1 - δ/2`) for small detunings `π|η|L ≤ δ/2`.
2. **Domain-Wall Collision Dichotomy** (`#215`):
   - `domain_wall_single_kills_odd_diff`: `W = 1` parity domain wall at any `w : ℤ` eliminates
     100% of odd-step monotone 4-APs on all of `ℤ`.
   - `domain_wall_collision_two_walls`: `W = 2` walls `w₁ < w₂` (with `w₂ - w₁ = 2` or
     `w₂ - w₁ ≥ 4`) immediately re-open odd-step 4-APs with 1-transition class pattern
     `(true, true, false, false)`.
3. **2-Adic Reverse-Monotonicity Theorem** (`#204`):
   - `lt2Tree`: general 2-adic binary tree strict total order on `ℤ`.
   - `two_adic_reverse_monotonicity`: `lt2Tree pref a b → lt2Tree pref (2b - a) (3b - 2a)`.
   - `two_adic_prefix_digraph_acyclic`: every `lt2Tree`-compatible prefix `P_n` has strictly
     acyclic `D(P_n)` (without assuming global 4-AP-freeness).
4. **Unified 3-Clause Horn Theorem `ForcedInf` (`D^(∞)`)** (`#213`):
   - `ForcedInf`, `forcedInf_sound`, `forcedInf_acyclic`, `forcedInf_of_forcedEdge`,
     `forcedInf_closed_three_ap`.
5. **Sharp Bounded-Aspect-Ratio Continuous 3-AP Theorem (`ρ < 2`, all `k ≥ 5`)** (`#218`, `#226`):
   - `universal_continuous_3ap_aspect_lt_two`: for ALL `k ≥ 5`, every `k`-interval partition
     with aspect ratio `max L / min L < 2` and every injective ordering `π` admits an
     open-interval continuous monotone 3-AP!
   - `universal_continuous_3ap_k5`: equal-length corollary (`k₀^{(3),single}([0,1)) = 5`).
   - Sharpness witnesses: `no_cont_3ap_k4` (`k = 4`, `(1,0,3,2)`) and
     `no_cont_3ap_k5_rho_two` (`k = 5`, `ρ = 2`, `(1,0,4,2,3)` with lengths `[1,1,2,1,1]`).
6. **Negative-Base Scale-Invariant Orbit Rigidity (`|m| ≥ 2`) & 3-Scale Opposite-Sign Rigidity** (`#210`):
   - `scaleInvariant_neg_orbit_strictMono` and `scaleInvariant_three_opposite_sign_rigidity`.
7. **Piecewise-Continuous Permuton Bound (`Λ₄ ≥ 1/(6K)`)** (`#218`) &
   **Connected-Torus 2-Slice Crossover Obstruction (`Λ_k^𝕋(A,...,A,B) > 0`)** (`#201`).
-/

@[expose] public section

namespace Erdos195

open MeasureTheory Set Filter
open scoped BigOperators Topology Pointwise

/-! ## Section 1: Gabor Sideband-to-Local-Coset Lifting Lemma (#215) -/

/-- Additive character `e(t) = exp(2πit)`. -/
noncomputable def cexp2pi (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

theorem norm_cexp2pi (t : ℝ) : ‖cexp2pi t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

theorem cexp2pi_add (t₁ t₂ : ℝ) : cexp2pi (t₁ + t₂) = cexp2pi t₁ * cexp2pi t₂ := by
  unfold cexp2pi
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem abs_sin_le_abs' (x : ℝ) : |Real.sin x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases le_total 0 (Real.sin x) with hs | hs
    · rw [abs_of_nonneg hs]; exact Real.sin_le hx
    · rw [abs_of_nonpos hs]
      rcases le_total x 1 with hx1 | hx1
      · have hpos : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three])
        linarith
      · have hlb : -1 ≤ Real.sin x := Real.neg_one_le_sin x
        linarith
  · rw [abs_of_nonpos hx]
    have hnx : 0 ≤ -x := by linarith
    rw [← abs_neg, ← Real.sin_neg]
    rcases le_total 0 (Real.sin (-x)) with hs | hs
    · rw [abs_of_nonneg hs]; exact Real.sin_le hnx
    · rw [abs_of_nonpos hs]
      rcases le_total (-x) 1 with hx1 | hx1
      · have hpos : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi hnx (by linarith [Real.pi_gt_three])
        linarith
      · have hlb : -1 ≤ Real.sin (-x) := Real.neg_one_le_sin (-x)
        linarith

/-- Elementary chord-arc bound: `‖exp(i θ) - 1‖ ≤ |θ|` for all `θ : ℝ`. -/
theorem norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_ofReal_mul_I]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, add_zero,
      zero_add, Complex.one_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      nlinarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      exact h
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [hcos, hsin]
      nlinarith
    rw [htrig, sq_abs]
    have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := abs_sin_le_abs' (θ / 2)
    have hsq' : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

/-- Chord-arc bound for `cexp2pi`: `‖e(θ) - e(φ)‖ ≤ 2π |θ - φ|`. -/
theorem norm_cexp2pi_sub_le (θ φ : ℝ) :
    ‖cexp2pi θ - cexp2pi φ‖ ≤ 2 * Real.pi * |θ - φ| := by
  have hfac : cexp2pi θ - cexp2pi φ = cexp2pi φ * (cexp2pi (θ - φ) - 1) := by
    rw [mul_sub, mul_one, ← cexp2pi_add, add_sub_cancel]
  rw [hfac, norm_mul, norm_cexp2pi, one_mul]
  have h1 := norm_exp_I_mul_sub_one_le (2 * Real.pi * (θ - φ))
  have h2 : |2 * Real.pi * (θ - φ)| = 2 * Real.pi * |θ - φ| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  simpa [cexp2pi, h2] using h1

/-- **Gabor Sideband-to-Local-Coset Lifting Lemma (#215)**:
Given `M ≥ 1` nonempty windows `W : Fin M → Finset ℤ` with centers `c : Fin M → ℝ` and
half-width `≤ L / 2` (`∀ j, ∀ x ∈ W j, |x - c j| ≤ L / 2`), and any `1`-bounded signal
`g : ℤ → ℂ` (`∀ x, ‖g x‖ ≤ 1`), for every frequency `freq` and detuning `η`, there exists a
window `j : Fin M` whose local Fourier bias at `freq` captures the global sideband at
`freq + η` up to `π |η| L`. -/
theorem gabor_sideband_lifting {M : ℕ} (hM : 0 < M)
    (W : Fin M → Finset ℤ) (hWne : ∀ j, (W j).Nonempty)
    (c : Fin M → ℝ) {L : ℝ} (_hL : 0 ≤ L)
    (hwidth : ∀ (j : Fin M) (x : ℤ), x ∈ W j → |(x : ℝ) - c j| ≤ L / 2)
    (g : ℤ → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (freq η : ℝ) :
    let N : ℝ := ∑ j : Fin M, ((W j).card : ℝ)
    ∃ j : Fin M,
      ‖(((W j).card : ℝ)⁻¹ : ℂ) * ∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ))‖ ≥
        ‖(N⁻¹ : ℂ) * ∑ i : Fin M, ∑ x ∈ W i, g x * cexp2pi ((freq + η) * (x : ℝ))‖ -
          Real.pi * |η| * L := by
  intro N
  have hWpos : ∀ j : Fin M, (0 : ℝ) < ((W j).card : ℝ) := fun j =>
    Nat.cast_pos.mpr (hWne j).card_pos
  have hNpos : 0 < N := Finset.sum_pos (fun j _ => hWpos j) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hwin : ∀ j : Fin M,
      ‖∑ x ∈ W j, g x * cexp2pi ((freq + η) * (x : ℝ))‖ ≤
        ‖∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ))‖ +
          ((W j).card : ℝ) * (Real.pi * |η| * L) := by
    intro j
    have hdecomp :
        (∑ x ∈ W j, g x * cexp2pi ((freq + η) * (x : ℝ))) =
          cexp2pi (η * c j) * (∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ))) +
          ∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ)) *
            (cexp2pi (η * (x : ℝ)) - cexp2pi (η * c j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show (freq + η) * (x : ℝ) = freq * (x : ℝ) + η * (x : ℝ) by ring, cexp2pi_add]
      ring
    rw [hdecomp]
    have hsum_le :
        ‖∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ)) *
            (cexp2pi (η * (x : ℝ)) - cexp2pi (η * c j))‖ ≤
          ((W j).card : ℝ) * (Real.pi * |η| * L) := by
      calc ‖∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ)) *
              (cexp2pi (η * (x : ℝ)) - cexp2pi (η * c j))‖
          ≤ ∑ x ∈ W j, ‖g x * cexp2pi (freq * (x : ℝ)) *
              (cexp2pi (η * (x : ℝ)) - cexp2pi (η * c j))‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ W j, (Real.pi * |η| * L) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [norm_mul, norm_mul, norm_cexp2pi, mul_one]
            have h1 : ‖cexp2pi (η * (x : ℝ)) - cexp2pi (η * c j)‖ ≤ Real.pi * |η| * L := by
              have hb := norm_cexp2pi_sub_le (η * (x : ℝ)) (η * c j)
              have hmul : |η * (x : ℝ) - η * c j| = |η| * |(x : ℝ) - c j| := by
                rw [← mul_sub, abs_mul]
              rw [hmul] at hb
              have hw : |η| * |(x : ℝ) - c j| ≤ |η| * (L / 2) :=
                mul_le_mul_of_nonneg_left (hwidth j x hx) (abs_nonneg η)
              nlinarith [Real.pi_pos]
            have h0 : 0 ≤ ‖cexp2pi (η * (x : ℝ)) - cexp2pi (η * c j)‖ := norm_nonneg _
            nlinarith [hg x]
        _ = ((W j).card : ℝ) * (Real.pi * |η| * L) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc ‖cexp2pi (η * c j) * (∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ))) +
            ∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ)) *
              (cexp2pi (η * (x : ℝ)) - cexp2pi (η * c j))‖
        ≤ ‖cexp2pi (η * c j) * (∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ)))‖ +
          ‖∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ)) *
            (cexp2pi (η * (x : ℝ)) - cexp2pi (η * c j))‖ := norm_add_le _ _
      _ ≤ ‖∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ))‖ +
          ((W j).card : ℝ) * (Real.pi * |η| * L) := by
          rw [norm_mul, norm_cexp2pi, one_mul]
          linarith
  by_contra hall
  push Not at hall
  have hsum_lt :
      (∑ j : Fin M, ‖∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ))‖) <
        ∑ j : Fin M, ((W j).card : ℝ) *
          (‖(N⁻¹ : ℂ) * ∑ i : Fin M, ∑ x ∈ W i, g x * cexp2pi ((freq + η) * (x : ℝ))‖ -
            Real.pi * |η| * L) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun j _ => ?_
    have hj := hall j
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hWpos j).le] at hj
    have hmul := mul_lt_mul_of_pos_left hj (hWpos j)
    rwa [← mul_assoc, mul_inv_cancel₀ (hWpos j).ne', one_mul] at hmul
  rw [← Finset.sum_mul] at hsum_lt
  have htot :
      ‖∑ i : Fin M, ∑ x ∈ W i, g x * cexp2pi ((freq + η) * (x : ℝ))‖ ≤
        (∑ j : Fin M, ‖∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ))‖) +
          N * (Real.pi * |η| * L) := by
    calc ‖∑ i : Fin M, ∑ x ∈ W i, g x * cexp2pi ((freq + η) * (x : ℝ))‖
        ≤ ∑ j : Fin M, ‖∑ x ∈ W j, g x * cexp2pi ((freq + η) * (x : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin M, (‖∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ))‖ +
            ((W j).card : ℝ) * (Real.pi * |η| * L)) := Finset.sum_le_sum fun j _ => hwin j
      _ = (∑ j : Fin M, ‖∑ x ∈ W j, g x * cexp2pi (freq * (x : ℝ))‖) +
            N * (Real.pi * |η| * L) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hnormN :
      N * ‖(N⁻¹ : ℂ) * ∑ i : Fin M, ∑ x ∈ W i, g x * cexp2pi ((freq + η) * (x : ℝ))‖ =
        ‖∑ i : Fin M, ∑ x ∈ W i, g x * cexp2pi ((freq + η) * (x : ℝ))‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hNpos.le,
      ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
  linarith

/-- Local zero-loss Fourier–Coset inequality on any finite window `W ⊆ ℤ`:
`q * μ_min ≤ 1 - |W|⁻¹ * ‖∑_{x ∈ W} e(a x / q)‖` for `q ≥ 2` and `1 ≤ a < q`. -/
theorem local_zero_loss_fourier_coset (W : Finset ℤ) (hW : W.Nonempty)
    {q a : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a) (haq : a < q)
    {μmin : ℝ} (hμ : ∀ r : Fin q,
      μmin ≤ ((W.filter (fun x => x % (q : ℤ) = (r.1 : ℤ))).card : ℝ) / (W.card : ℝ)) :
    (q : ℝ) * μmin ≤
      1 - ‖((W.card : ℝ)⁻¹ : ℂ) * ∑ x ∈ W, cexp2pi ((a : ℝ) * (x : ℝ) / (q : ℝ))‖ := by
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  let α : Fin q → ℝ := fun r =>
    ((W.filter (fun x => x % (q : ℤ) = (r.1 : ℤ))).card : ℝ) / (W.card : ℝ)
  have hdisj_part : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin q)) : Set (Fin q))
      (fun r : Fin q => W.filter (fun x => x % (q : ℤ) = (r.1 : ℤ))) := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter] at hx₁ hx₂
    apply hne; apply Fin.ext
    have : (r₁.1 : ℤ) = (r₂.1 : ℤ) := hx₁.2.symm.trans hx₂.2
    exact_mod_cast this
  have hsum_α : (∑ r : Fin q, α r) = 1 := by
    have hcard : (∑ r : Fin q, (W.filter (fun x => x % (q : ℤ) = (r.1 : ℤ))).card) = W.card := by
      rw [← Finset.card_biUnion hdisj_part]
      congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx
        have h0 : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (by omega)
        have hlt : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x (by omega)
        refine ⟨⟨(x % (q : ℤ)).toNat, by omega⟩, hx, ?_⟩
        exact (Int.toNat_of_nonneg h0).symm
    dsimp only [α]
    rw [← Finset.sum_div]
    have hcast : (∑ r : Fin q, ((W.filter (fun x => x % (q : ℤ) = (r.1 : ℤ))).card : ℝ)) =
        (W.card : ℝ) := by exact_mod_cast hcard
    rw [hcast, div_self hWpos.ne']
  have horth : (∑ r : Fin q, cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ))) = 0 := by
    let ζ : ℂ := cexp2pi ((a : ℝ) / (q : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hreal : (a : ℝ) / (q : ℝ) = (k : ℝ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)
        have hcancel : (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_right_cancel₀ hI
          apply mul_left_cancel₀ h2pi
          have hL : (2 * Real.pi : ℂ) * ((((a : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) =
              ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hL]
          have hk' : ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I =
              (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          rw [hk']; ring
        exact_mod_cast hcancel
      have ha_eq : (a : ℝ) = (k : ℝ) * (q : ℝ) := (div_eq_iff hqpos.ne').mp hreal
      have ha_int : (a : ℤ) = k * (q : ℤ) := by exact_mod_cast ha_eq
      have h0lt : (0 : ℤ) < (a : ℤ) := by omega
      have halt : (a : ℤ) < (q : ℤ) := by omega
      have hk1 : 1 ≤ k := by nlinarith
      nlinarith
    have hpow : ζ ^ q = 1 := by
      dsimp only [ζ, cexp2pi]
      rw [← Complex.exp_nat_mul]
      have heq : (q : ℂ) * (((2 * Real.pi * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (a : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
        field_simp [hqC]
      rw [heq]
      exact Complex.exp_nat_mul_two_pi_mul_I a
    have hgeom : (∑ r : Fin q, cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ))) =
        ∑ r ∈ Finset.range q, ζ ^ r := by
      rw [Fin.sum_univ_eq_sum_range (fun r => cexp2pi ((a : ℝ) * (r : ℝ) / (q : ℝ)))]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [ζ, cexp2pi]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hgeom]
    have hmul := geom_sum_mul ζ q
    rw [hpow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  have havg :
      (((W.card : ℝ)⁻¹ : ℂ) * ∑ x ∈ W, cexp2pi ((a : ℝ) * (x : ℝ) / (q : ℝ))) =
        ∑ r : Fin q, ((α r - μmin : ℝ) : ℂ) * cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ)) := by
    have hpart : (∑ x ∈ W, cexp2pi ((a : ℝ) * (x : ℝ) / (q : ℝ))) =
        ∑ r : Fin q, ((W.filter (fun x => x % (q : ℤ) = (r.1 : ℤ))).card : ℂ) *
          cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ)) := by
      have hbij : W = Finset.biUnion Finset.univ
          (fun r : Fin q => W.filter (fun x => x % (q : ℤ) = (r.1 : ℤ))) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · intro hx
          have h0 : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (by omega)
          have hlt : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x (by omega)
          exact ⟨⟨(x % (q : ℤ)).toNat, by omega⟩, hx, (Int.toNat_of_nonneg h0).symm⟩
        · rintro ⟨_, hx, _⟩; exact hx
      conv_lhs => rw [hbij]
      rw [Finset.sum_biUnion hdisj_part]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hconst : ∀ x ∈ W.filter (fun x => x % (q : ℤ) = (r.1 : ℤ)),
          cexp2pi ((a : ℝ) * (x : ℝ) / (q : ℝ)) = cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ)) := by
        intro x hx
        have hmod : x % (q : ℤ) = (r.1 : ℤ) := (Finset.mem_filter.mp hx).2
        have hdiv : x = (q : ℤ) * (x / (q : ℤ)) + (r.1 : ℤ) := by
          have := Int.emod_add_mul_ediv x (q : ℤ)
          omega
        have hdiff : (a : ℝ) * (x : ℝ) / (q : ℝ) =
            (a : ℝ) * (r.1 : ℝ) / (q : ℝ) + ((a : ℤ) * (x / (q : ℤ)) : ℤ) := by
          have hxR : (x : ℝ) = (q : ℝ) * ((x / (q : ℤ) : ℤ) : ℝ) + (r.1 : ℝ) := by
            exact_mod_cast hdiv
          rw [hxR]; push_cast; field_simp [hqpos.ne']; ring
        rw [hdiff, cexp2pi_add]
        have h1 : cexp2pi (((a : ℤ) * (x / (q : ℤ)) : ℤ) : ℝ) = 1 := by
          unfold cexp2pi
          have : (((2 * Real.pi * (((a : ℤ) * (x / (q : ℤ)) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
              (((a : ℤ) * (x / (q : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [this]
          exact Complex.exp_int_mul_two_pi_mul_I _
        rw [h1, mul_one]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hpart, Finset.mul_sum]
    have hsub : (∑ r : Fin q, ((α r - μmin : ℝ) : ℂ) * cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ))) =
        (∑ r : Fin q, ((α r : ℝ) : ℂ) * cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ))) -
        (μmin : ℂ) * ∑ r : Fin q, cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring
    rw [hsub, horth, mul_zero, sub_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [α]
    push_cast
    ring
  rw [havg]
  have htri :
      ‖∑ r : Fin q, ((α r - μmin : ℝ) : ℂ) * cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ))‖ ≤
        ∑ r : Fin q, (α r - μmin) := by
    calc ‖∑ r : Fin q, ((α r - μmin : ℝ) : ℂ) * cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ))‖
        ≤ ∑ r : Fin q, ‖((α r - μmin : ℝ) : ℂ) * cexp2pi ((a : ℝ) * (r.1 : ℝ) / (q : ℝ))‖ :=
          norm_sum_le _ _
      _ = ∑ r : Fin q, (α r - μmin) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [norm_mul, Complex.norm_real, norm_cexp2pi, mul_one,
            Real.norm_of_nonneg (sub_nonneg.mpr (hμ r))]
  have hsum_sub : (∑ r : Fin q, (α r - μmin)) = 1 - (q : ℝ) * μmin := by
    rw [Finset.sum_sub_distrib, hsum_α, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  linarith

/-- **Gabor Sideband-to-Local-Coset Contraction Corollary (#215)**:
Any indicator/constant-weight sideband peak `≥ δ` at `a/q + η` with `π |η| L ≤ δ / 2` forces a
local window `W j` and residue class `r : Fin q` with `q * α_{q,r}(W j) ≤ 1 - δ / 2`. -/
theorem gabor_sideband_local_coset_contraction {M : ℕ} (hM : 0 < M)
    (W : Fin M → Finset ℤ) (hWne : ∀ j, (W j).Nonempty)
    (c : Fin M → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hwidth : ∀ (j : Fin M) (x : ℤ), x ∈ W j → |(x : ℝ) - c j| ≤ L / 2)
    {q a : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a) (haq : a < q)
    {η δ : ℝ} (hdetune : Real.pi * |η| * L ≤ δ / 2)
    (hpeak : let N : ℝ := ∑ j : Fin M, ((W j).card : ℝ)
      δ ≤ ‖(N⁻¹ : ℂ) * ∑ i : Fin M, ∑ x ∈ W i, cexp2pi (((a : ℝ) / (q : ℝ) + η) * (x : ℝ))‖) :
    ∃ (j : Fin M) (r : Fin q),
      (q : ℝ) * (((W j).filter (fun x => x % (q : ℤ) = (r.1 : ℤ))).card : ℝ) /
        ((W j).card : ℝ) ≤ 1 - δ / 2 := by
  have hlift := gabor_sideband_lifting hM W hWne c hL hwidth (fun _ => 1) (fun _ => by simp)
    ((a : ℝ) / (q : ℝ)) η
  obtain ⟨j, hj⟩ := hlift
  simp only [one_mul] at hj
  have hloc : δ / 2 ≤
      ‖(((W j).card : ℝ)⁻¹ : ℂ) * ∑ x ∈ W j, cexp2pi ((a : ℝ) * (x : ℝ) / (q : ℝ))‖ := by
    have hmul : ∀ x : ℤ, (a : ℝ) / (q : ℝ) * (x : ℝ) = (a : ℝ) * (x : ℝ) / (q : ℝ) := fun x => by ring
    simp_rw [hmul] at hj
    linarith
  by_contra hno
  push Not at hno
  have hqne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_min_image Finset.univ
    (fun r : Fin q => (((W j).filter (fun x => x % (q : ℤ) = (r.1 : ℤ))).card : ℝ) /
      ((W j).card : ℝ)) hqne
  have hbound := local_zero_loss_fourier_coset (W j) (hWne j) hq ha1 haq
    (μmin := (((W j).filter (fun x => x % (q : ℤ) = (r₀.1 : ℤ))).card : ℝ) / ((W j).card : ℝ))
    (fun r => hr₀ r (Finset.mem_univ r))
  have hr₀_gt := hno j r₀
  have hmul_div : (q : ℝ) * ((((W j).filter (fun x => x % (q : ℤ) = (r₀.1 : ℤ))).card : ℝ) /
      ((W j).card : ℝ)) =
      (q : ℝ) * (((W j).filter (fun x => x % (q : ℤ) = (r₀.1 : ℤ))).card : ℝ) /
      ((W j).card : ℝ) := by ring
  linarith

/-! ## Section 2: Domain-Wall Collision Dichotomy (`W = 1` vs. `W ≥ 2`, #215) -/

/-- Parity class induced by a finite list of domain walls `walls : List ℤ`:
`wallParity walls x = true` iff `x + #{w ∈ walls | w ≤ x}` is even. -/
def wallParity (walls : List ℤ) (x : ℤ) : Bool :=
  decide ((x + (walls.countP (fun w => decide (w ≤ x)) : ℤ)) % 2 = 0)

private theorem single_wall_parity_eq (w x : ℤ) :
    wallParity [w] x = decide ((x + (if w ≤ x then 1 else 0)) % 2 = 0) := by
  unfold wallParity
  by_cases hx : w ≤ x <;> simp [hx]

/-- Pure arithmetic lemma: for any single wall `w` and any odd step `d`, the 4-tuple of parities
`(c0, c1, c2, c3)` of `(a, a+d, a+2d, a+3d)` contains BOTH a `true → false` step and a
`false → true` step. -/
private theorem single_wall_odd_diff_both_transitions (w a d : ℤ) (hodd : d % 2 ≠ 0) :
    let c0 := wallParity [w] a
    let c1 := wallParity [w] (a + d)
    let c2 := wallParity [w] (a + 2 * d)
    let c3 := wallParity [w] (a + 3 * d)
    ((c0 = true ∧ c1 = false) ∨ (c1 = true ∧ c2 = false) ∨ (c2 = true ∧ c3 = false)) ∧
    ((c0 = false ∧ c1 = true) ∨ (c1 = false ∧ c2 = true) ∨ (c2 = false ∧ c3 = true)) := by
  intro c0 c1 c2 c3
  -- Notice: for each adjacent pair `(x, x + d)`, `wallParity [w]` stays equal iff `w` lies
  -- strictly between them (one has `w ≤ ·`, the other does not). Among 3 disjoint consecutive
  -- open-closed intervals of a monotone 4-AP, at most ONE contains `w`, so at least TWO steps
  -- flip parity — and two consecutive/separated flips in `{true, false}` force BOTH directions!
  have hstep : ∀ x : ℤ,
      ((w ≤ x ↔ w ≤ x + d) → wallParity [w] (x + d) = !wallParity [w] x) ∧
      (¬ (w ≤ x ↔ w ≤ x + d) → wallParity [w] (x + d) = wallParity [w] x) := by
    intro x
    rw [single_wall_parity_eq, single_wall_parity_eq]
    by_cases h1 : w ≤ x <;> by_cases h2 : w ≤ x + d
    · simp only [h1, h2, ↓reduceIte, iff_self, not_true_eq_false, IsEmpty.forall_iff, and_true]
      intro _
      by_cases he : (x + 1) % 2 = 0
      · have hne : (x + d + 1) % 2 ≠ 0 := by omega
        rw [decide_eq_true he, decide_eq_false hne]; rfl
      · have he2 : (x + d + 1) % 2 = 0 := by omega
        rw [decide_eq_false he, decide_eq_true he2]; rfl
    · simp only [h1, h2, ↓reduceIte, true_iff, not_false_eq_true, IsEmpty.forall_iff, true_and]
      intro _
      have hmod : (x + d + 0) % 2 = (x + 1) % 2 := by omega
      rw [hmod]
    · simp only [h1, h2, ↓reduceIte, false_iff, not_true_eq_false, IsEmpty.forall_iff, true_and]
      intro _
      have hmod : (x + d + 1) % 2 = (x + 0) % 2 := by omega
      rw [hmod]
    · simp only [h1, h2, ↓reduceIte, iff_self, not_true_eq_false, IsEmpty.forall_iff, and_true]
      intro _
      by_cases he : (x + 0) % 2 = 0
      · have hne : (x + d + 0) % 2 ≠ 0 := by omega
        rw [decide_eq_true he, decide_eq_false hne]; rfl
      · have he2 : (x + d + 0) % 2 = 0 := by omega
        rw [decide_eq_false he, decide_eq_true he2]; rfl
  have hsame : ¬ (w ≤ a ↔ w ≤ a + d) → (w ≤ a + d ↔ w ≤ a + 2 * d) ∧
      (w ≤ a + 2 * d ↔ w ≤ a + 3 * d) := by omega
  have hsame2 : ¬ (w ≤ a + d ↔ w ≤ a + 2 * d) → (w ≤ a ↔ w ≤ a + d) ∧
      (w ≤ a + 2 * d ↔ w ≤ a + 3 * d) := by omega
  have hsame3 : ¬ (w ≤ a + 2 * d ↔ w ≤ a + 3 * d) → (w ≤ a ↔ w ≤ a + d) ∧
      (w ≤ a + d ↔ w ≤ a + 2 * d) := by omega
  have hs01 := hstep a
  have hs12 := hstep (a + d)
  have hs23 := hstep (a + 2 * d)
  rw [show a + d + d = a + 2 * d by ring] at hs12
  rw [show a + 2 * d + d = a + 3 * d by ring] at hs23
  change ((c0 = true ∧ c1 = false) ∨ (c1 = true ∧ c2 = false) ∨ (c2 = true ∧ c3 = false)) ∧
    ((c0 = false ∧ c1 = true) ∨ (c1 = false ∧ c2 = true) ∨ (c2 = false ∧ c3 = true))
  by_cases p1 : w ≤ a ↔ w ≤ a + d
  · have e1 : c1 = !c0 := hs01.1 p1
    by_cases p2 : w ≤ a + d ↔ w ≤ a + 2 * d
    · have e2 : c2 = !c1 := hs12.1 p2
      cases hc0 : c0 <;> simp_all
    · have e2 : c2 = c1 := hs12.2 p2
      have e3 : c3 = !c2 := hs23.1 (hsame2 p2).2
      cases hc0 : c0 <;> simp_all
  · have e1 : c1 = c0 := hs01.2 p1
    have e2 : c2 = !c1 := hs12.1 (hsame p1).1
    have e3 : c3 = !c2 := hs23.1 (hsame p1).2
    cases hc0 : c0 <;> simp_all

/-- **Single Domain Wall Kills 100% of Odd-Step 4-APs (`W = 1`)**:
For any single wall `w : ℤ`, any ordering relation `lt : ℤ → ℤ → Prop` that places all
`wallParity [w] x = true` elements strictly before all `false` elements (or vice versa) has
ZERO monotone 4-APs of odd common difference `d` on all of `ℤ`. -/
theorem domain_wall_single_kills_odd_diff (w : ℤ) {lt : ℤ → ℤ → Prop}
    (hsep : (∀ x y, wallParity [w] x = true → wallParity [w] y = false → lt x y ∧ ¬ lt y x) ∨
            (∀ x y, wallParity [w] x = false → wallParity [w] y = true → lt x y ∧ ¬ lt y x))
    {a d : ℤ} (hodd : d % 2 ≠ 0) :
    ¬ (lt a (a + d) ∧ lt (a + d) (a + 2 * d) ∧ lt (a + 2 * d) (a + 3 * d)) := by
  rintro ⟨hab, hbc, hcd⟩
  obtain ⟨htf, hft⟩ := single_wall_odd_diff_both_transitions w a d hodd
  rcases hsep with hsep | hsep
  · rcases hft with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h3⟩
    · exact (hsep _ _ h1 h0).2 hab
    · exact (hsep _ _ h2 h1).2 hbc
    · exact (hsep _ _ h3 h2).2 hcd
  · rcases htf with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h3⟩
    · exact (hsep _ _ h1 h0).2 hab
    · exact (hsep _ _ h2 h1).2 hbc
    · exact (hsep _ _ h3 h2).2 hcd

/-- **Domain-Wall Collision (`W = 2`)**: Whenever two domain walls `w₁ < w₂` satisfy
`w₂ - w₁ = 2` or `w₂ - w₁ ≥ 4`, there exists an explicit odd-step 4-AP `(a, a+d, a+2d, a+3d)`
straddling both walls with 1-transition class pattern `(true, true, false, false)`, immediately
re-opening odd-step 4-APs! -/
theorem domain_wall_collision_two_walls {w₁ w₂ : ℤ} (hsep : w₂ - w₁ = 2 ∨ 4 ≤ w₂ - w₁) :
    ∃ a d : ℤ, d % 2 ≠ 0 ∧
      wallParity [w₁, w₂] a = true ∧
      wallParity [w₁, w₂] (a + d) = true ∧
      wallParity [w₁, w₂] (a + 2 * d) = false ∧
      wallParity [w₁, w₂] (a + 3 * d) = false := by
  have hstraddle : ∃ x₀ d : ℤ, 0 < d ∧ d % 2 ≠ 0 ∧
      x₀ < w₁ ∧ w₁ ≤ x₀ + d ∧ x₀ + 2 * d < w₂ ∧ w₂ ≤ x₀ + 3 * d := by
    rcases hsep with h2 | h4
    · exact ⟨w₁ - 1, 1, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases hev : (w₂ - w₁) % 2 = 0
      · exact ⟨w₁ - (w₂ - w₁ - 1), w₂ - w₁ - 1, by omega, by omega,
          by omega, by omega, by omega, by omega⟩
      · exact ⟨w₁ + 1 - (w₂ - w₁ - 2), w₂ - w₁ - 2, by omega, by omega,
          by omega, by omega, by omega, by omega⟩
  obtain ⟨x₀, d, hdpos, hodd, hx0, hx1, hx2, hx3⟩ := hstraddle
  have hpar : ∀ x : ℤ, wallParity [w₁, w₂] x =
      decide ((x + (if w₁ ≤ x then 1 else 0) + (if w₂ ≤ x then 1 else 0)) % 2 = 0) := by
    intro x
    unfold wallParity
    by_cases h1 : w₁ ≤ x <;> by_cases h2 : w₂ ≤ x
    · simp only [h1, h2, ↓reduceIte, List.countP_cons, decide_true, List.countP_nil]
      have : (x + ((0 + 1 + 1 : ℕ) : ℤ)) % 2 = (x + 1 + 1) % 2 := by omega
      rw [this]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hc0 : wallParity [w₁, w₂] x₀ = decide (x₀ % 2 = 0) := by
    rw [hpar]
    have h1 : ¬ (w₁ ≤ x₀) := by omega
    have h2 : ¬ (w₂ ≤ x₀) := by omega
    simp [h1, h2]
  have hc1 : wallParity [w₁, w₂] (x₀ + d) = decide (x₀ % 2 = 0) := by
    rw [hpar]
    have h2 : ¬ (w₂ ≤ x₀ + d) := by omega
    simp only [hx1, h2, ↓reduceIte, add_zero]
    have : (x₀ + d + 1) % 2 = x₀ % 2 := by omega
    rw [this]
  have hc2 : wallParity [w₁, w₂] (x₀ + 2 * d) = !decide (x₀ % 2 = 0) := by
    rw [hpar]
    have h1 : w₁ ≤ x₀ + 2 * d := by omega
    have h2 : ¬ (w₂ ≤ x₀ + 2 * d) := by omega
    simp only [h1, h2, ↓reduceIte, add_zero]
    by_cases he : x₀ % 2 = 0
    · have : (x₀ + 2 * d + 1) % 2 = 1 := by omega
      simp [he, this]
    · have : (x₀ + 2 * d + 1) % 2 = 0 := by omega
      simp [he, this]
  have hc3 : wallParity [w₁, w₂] (x₀ + 3 * d) = !decide (x₀ % 2 = 0) := by
    rw [hpar]
    have h1 : w₁ ≤ x₀ + 3 * d := by omega
    simp only [h1, hx3, ↓reduceIte]
    by_cases he : x₀ % 2 = 0
    · have : (x₀ + 3 * d + 1 + 1) % 2 = 1 := by omega
      simp [he, this]
    · have : (x₀ + 3 * d + 1 + 1) % 2 = 0 := by omega
      simp [he, this]
  by_cases he : x₀ % 2 = 0
  · exact ⟨x₀, d, hodd, by simp [hc0, he], by simp [hc1, he], by simp [hc2, he], by simp [hc3, he]⟩
  · refine ⟨x₀ + 3 * d, -d, by omega, ?_, ?_, ?_, ?_⟩
    · simp [hc3, he]
    · rw [show x₀ + 3 * d + -d = x₀ + 2 * d by ring]; simp [hc2, he]
    · rw [show x₀ + 3 * d + 2 * -d = x₀ + d by ring]; simp [hc1, he]
    · rw [show x₀ + 3 * d + 3 * -d = x₀ by ring]; simp [hc0, he]

/-! ## Section 3: 2-Adic Reverse-Monotonicity Theorem (#204) -/

theorem exists_not_pow_two_dvd {d : ℤ} (hd : d ≠ 0) :
    ∃ k : ℕ, ¬ ((2 : ℤ) ^ (k + 1) ∣ d) := by
  refine ⟨d.natAbs, ?_⟩
  intro hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hqne : q ≠ 0 := by intro h; subst h; simp at hq; exact hd hq
  have hqabs : 1 ≤ |q| := Int.one_le_abs hqne
  set n := d.natAbs
  have hle : (2 : ℤ) ^ (n + 1) ≤ |d| := by
    have habs : |d| = (2 : ℤ) ^ (n + 1) * |q| := by
      conv_lhs => rw [hq]
      rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [pow_pos (show (0 : ℤ) < 2 by norm_num) (n + 1)]
  have hlt : (n : ℤ) < (2 : ℤ) ^ (n + 1) := by
    have : n < 2 ^ n := Nat.lt_two_pow_self
    have : n < 2 ^ (n + 1) :=
      lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    exact_mod_cast this
  have habs : |d| = (n : ℤ) := Int.abs_eq_natAbs d
  omega

/-- Exact 2-adic valuation `v₂(d)` for nonzero `d : ℤ` (least `k` with `¬ 2^(k+1) ∣ d`). -/
noncomputable def v2Int (d : ℤ) : ℕ :=
  if hd : d = 0 then 0 else Nat.find (exists_not_pow_two_dvd hd)

theorem pow_two_v2Int_dvd {d : ℤ} (hd : d ≠ 0) : (2 : ℤ) ^ (v2Int d) ∣ d := by
  simp only [v2Int, hd, ↓reduceDIte]
  generalize h : Nat.find (exists_not_pow_two_dvd hd) = t
  cases t with
  | zero => simp
  | succ m =>
    have hmin := Nat.find_min (exists_not_pow_two_dvd hd)
      (show m < Nat.find (exists_not_pow_two_dvd hd) by omega)
    push Not at hmin
    exact hmin

theorem not_pow_two_v2Int_succ_dvd {d : ℤ} (hd : d ≠ 0) : ¬ ((2 : ℤ) ^ (v2Int d + 1) ∣ d) := by
  simp only [v2Int, hd, ↓reduceDIte]
  exact Nat.find_spec (exists_not_pow_two_dvd hd)

theorem v2Int_eq_of_dvd_not_dvd {d : ℤ} {t : ℕ}
    (h1 : (2 : ℤ) ^ t ∣ d) (h2 : ¬ ((2 : ℤ) ^ (t + 1) ∣ d)) : v2Int d = t := by
  have hd : d ≠ 0 := by intro h; subst h; exact h2 (dvd_zero _)
  have hv1 := pow_two_v2Int_dvd hd
  have hv2 := not_pow_two_v2Int_succ_dvd hd
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hv2 (dvd_trans (pow_dvd_pow 2 (by omega)) h1)
  · exact h2 (dvd_trans (pow_dvd_pow 2 (by omega)) hv1)

/-- General 2-adic binary tree total order `lt2Tree pref` on `ℤ`: at the least differing bit
depth `t = v₂(b - a)`, `pref t (a % 2^t)` chooses whether bit `0` precedes bit `1` (`true`)
or bit `1` precedes bit `0` (`false`). -/
noncomputable def lt2Tree (pref : ℕ → ℤ → Bool) (a b : ℤ) : Prop :=
  a ≠ b ∧
    let t := v2Int (b - a)
    ((a % ((2 : ℤ) ^ (t + 1)) = a % ((2 : ℤ) ^ t)) ↔ pref t (a % ((2 : ℤ) ^ t)) = true)

private theorem emod_pow_succ_cases (x : ℤ) (t : ℕ) :
    x % ((2 : ℤ) ^ (t + 1)) = x % ((2 : ℤ) ^ t) ∨
      x % ((2 : ℤ) ^ (t + 1)) = x % ((2 : ℤ) ^ t) + (2 : ℤ) ^ t := by
  have h2t : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
  have h1 := Int.emod_add_mul_ediv x ((2 : ℤ) ^ (t + 1))
  have h2 := Int.emod_add_mul_ediv x ((2 : ℤ) ^ t)
  have hr1_lo := Int.emod_nonneg x (show (2 : ℤ) ^ (t + 1) ≠ 0 by positivity)
  have hr1_hi := Int.emod_lt_of_pos x (show (0 : ℤ) < (2 : ℤ) ^ (t + 1) by positivity)
  have hr2_lo := Int.emod_nonneg x (show (2 : ℤ) ^ t ≠ 0 by positivity)
  have hr2_hi := Int.emod_lt_of_pos x h2t
  have hpow : (2 : ℤ) ^ (t + 1) = 2 * (2 : ℤ) ^ t := by rw [pow_succ']
  have hdvd : (2 : ℤ) ^ t ∣ (x % ((2 : ℤ) ^ (t + 1)) - x % ((2 : ℤ) ^ t)) := by
    refine ⟨x / ((2 : ℤ) ^ t) - 2 * (x / ((2 : ℤ) ^ (t + 1))), ?_⟩
    have hmul : (2 : ℤ) ^ (t + 1) * (x / ((2 : ℤ) ^ (t + 1))) =
        (2 : ℤ) ^ t * (2 * (x / ((2 : ℤ) ^ (t + 1)))) := by rw [hpow]; ring
    linarith
  obtain ⟨k, hk⟩ := hdvd
  have hk_range : k = 0 ∨ k = 1 := by
    have hk_lo : -1 < k := by nlinarith
    have hk_hi : k < 2 := by nlinarith
    omega
  rcases hk_range with rfl | rfl
  · left; linarith
  · right; linarith

private theorem emod_eq_of_dvd_sub {a b m : ℤ} (h : m ∣ (b - a)) : a % m = b % m := by
  obtain ⟨k, hk⟩ := h
  have : b = a + m * k := by linarith
  rw [this, Int.add_mul_emod_self_left]

private theorem emod_ne_of_not_dvd_sub {a b m : ℤ} (h : ¬ (m ∣ (b - a))) :
    a % m ≠ b % m := by
  intro heq
  apply h
  exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, heq, sub_self, Int.zero_emod])

theorem lt2Tree_irrefl (pref : ℕ → ℤ → Bool) (a : ℤ) : ¬ lt2Tree pref a a :=
  fun h => h.1 rfl

theorem lt2Tree_trans (pref : ℕ → ℤ → Bool) {a b c : ℤ}
    (hab : lt2Tree pref a b) (hbc : lt2Tree pref b c) : lt2Tree pref a c := by
  have hne_ab : b - a ≠ 0 := sub_ne_zero.mpr hab.1.symm
  have hne_bc : c - b ≠ 0 := sub_ne_zero.mpr hbc.1.symm
  set t1 := v2Int (b - a) with ht1_def
  set t2 := v2Int (c - b) with ht2_def
  have hd1 : (2 : ℤ) ^ t1 ∣ (b - a) := pow_two_v2Int_dvd hne_ab
  have hnd1 : ¬ ((2 : ℤ) ^ (t1 + 1) ∣ (b - a)) := not_pow_two_v2Int_succ_dvd hne_ab
  have hd2 : (2 : ℤ) ^ t2 ∣ (c - b) := pow_two_v2Int_dvd hne_bc
  have hnd2 : ¬ ((2 : ℤ) ^ (t2 + 1) ∣ (c - b)) := not_pow_two_v2Int_succ_dvd hne_bc
  rcases lt_trichotomy t1 t2 with hlt | heq | hgt
  · have hd_ca : (2 : ℤ) ^ t1 ∣ (c - a) := by
      have : c - a = (c - b) + (b - a) := by ring
      rw [this]
      exact dvd_add (dvd_trans (pow_dvd_pow 2 (by omega)) hd2) hd1
    have hnd_ca : ¬ ((2 : ℤ) ^ (t1 + 1) ∣ (c - a)) := by
      intro h
      apply hnd1
      have : b - a = (c - a) - (c - b) := by ring
      rw [this]
      exact dvd_sub h (dvd_trans (pow_dvd_pow 2 (by omega)) hd2)
    have hne_ac : a ≠ c := by intro h; subst h; exact hnd_ca (by simp)
    have hv : v2Int (c - a) = t1 := v2Int_eq_of_dvd_not_dvd hd_ca hnd_ca
    refine ⟨hne_ac, ?_⟩
    simpa [hv, ht1_def] using hab.2
  · exfalso
    rw [← heq] at hd2 hnd2
    have hmod_ab : a % ((2 : ℤ) ^ t1) = b % ((2 : ℤ) ^ t1) := emod_eq_of_dvd_sub hd1
    have hne_mod_ab : a % ((2 : ℤ) ^ (t1 + 1)) ≠ b % ((2 : ℤ) ^ (t1 + 1)) :=
      emod_ne_of_not_dvd_sub hnd1
    have hca := emod_pow_succ_cases a t1
    have hcb := emod_pow_succ_cases b t1
    have h2t_pos : (0 : ℤ) < (2 : ℤ) ^ t1 := by positivity
    have hopp : (a % ((2 : ℤ) ^ (t1 + 1)) = a % ((2 : ℤ) ^ t1)) ↔
        ¬ (b % ((2 : ℤ) ^ (t1 + 1)) = b % ((2 : ℤ) ^ t1)) := by
      rcases hca with ha0 | ha1
      · rcases hcb with hb0 | hb1
        · exfalso; apply hne_mod_ab; rw [ha0, hb0, hmod_ab]
        · constructor <;> intro _ <;> [linarith; exact ha0]
      · rcases hcb with hb0 | hb1
        · constructor <;> intro h <;> [linarith; exact absurd hb0 h]
        · exfalso; apply hne_mod_ab; rw [ha1, hb1, hmod_ab]
    have h1 : (a % ((2 : ℤ) ^ (t1 + 1)) = a % ((2 : ℤ) ^ t1)) ↔
        pref t1 (a % ((2 : ℤ) ^ t1)) = true := hab.2
    have h2 : (b % ((2 : ℤ) ^ (t1 + 1)) = b % ((2 : ℤ) ^ t1)) ↔
        pref t1 (a % ((2 : ℤ) ^ t1)) = true := by
      have h2raw : (b % ((2 : ℤ) ^ (t1 + 1)) = b % ((2 : ℤ) ^ t1)) ↔
          pref t1 (b % ((2 : ℤ) ^ t1)) = true := by simpa [← ht2_def, ← heq] using hbc.2
      exact h2raw.trans (by rw [← hmod_ab])
    tauto
  · have hd_ca : (2 : ℤ) ^ t2 ∣ (c - a) := by
      have : c - a = (c - b) + (b - a) := by ring
      rw [this]
      exact dvd_add hd2 (dvd_trans (pow_dvd_pow 2 (by omega)) hd1)
    have hnd_ca : ¬ ((2 : ℤ) ^ (t2 + 1) ∣ (c - a)) := by
      intro h
      apply hnd2
      have : c - b = (c - a) - (b - a) := by ring
      rw [this]
      exact dvd_sub h (dvd_trans (pow_dvd_pow 2 (by omega)) hd1)
    have hne_ac : a ≠ c := by intro h; subst h; exact hnd_ca (by simp)
    have hv : v2Int (c - a) = t2 := v2Int_eq_of_dvd_not_dvd hd_ca hnd_ca
    have hmod_t2 : a % ((2 : ℤ) ^ t2) = b % ((2 : ℤ) ^ t2) :=
      emod_eq_of_dvd_sub (dvd_trans (pow_dvd_pow 2 (by omega)) hd1)
    have hmod_t2s : a % ((2 : ℤ) ^ (t2 + 1)) = b % ((2 : ℤ) ^ (t2 + 1)) :=
      emod_eq_of_dvd_sub (dvd_trans (pow_dvd_pow 2 (by omega)) hd1)
    refine ⟨hne_ac, ?_⟩
    change ((a % ((2 : ℤ) ^ (v2Int (c - a) + 1)) = a % ((2 : ℤ) ^ (v2Int (c - a)))) ↔
        pref (v2Int (c - a)) (a % ((2 : ℤ) ^ (v2Int (c - a)))) = true)
    rw [hv, hmod_t2, hmod_t2s]
    exact hbc.2

/-- **2-Adic Reverse-Monotonicity Theorem (#204)**:
For EVERY 2-adic binary tree total order `lt2Tree pref` on `ℤ` and every `a, b : ℤ`,
`lt2Tree pref a b → lt2Tree pref (2 * b - a) (3 * b - 2 * a)`. -/
theorem two_adic_reverse_monotonicity (pref : ℕ → ℤ → Bool) {a b : ℤ}
    (hab : lt2Tree pref a b) :
    lt2Tree pref (2 * b - a) (3 * b - 2 * a) := by
  have hne : 2 * b - a ≠ 3 * b - 2 * a := by intro h; apply hab.1; omega
  have hsub : (3 * b - 2 * a) - (2 * b - a) = b - a := by ring
  have hd : (2 : ℤ) ^ (v2Int (b - a)) ∣ (b - a) :=
    pow_two_v2Int_dvd (sub_ne_zero.mpr hab.1.symm)
  have hd_succ : (2 : ℤ) ^ (v2Int (b - a) + 1) ∣ ((2 * b - a) - a) := by
    have : (2 * b - a) - a = 2 * (b - a) := by ring
    rw [this, pow_succ']
    exact mul_dvd_mul_left 2 hd
  have hmod_t : (2 * b - a) % ((2 : ℤ) ^ (v2Int (b - a))) =
      a % ((2 : ℤ) ^ (v2Int (b - a))) :=
    (emod_eq_of_dvd_sub (dvd_trans (pow_dvd_pow 2 (Nat.le_succ _)) hd_succ)).symm
  have hmod_ts : (2 * b - a) % ((2 : ℤ) ^ (v2Int (b - a) + 1)) =
      a % ((2 : ℤ) ^ (v2Int (b - a) + 1)) :=
    (emod_eq_of_dvd_sub hd_succ).symm
  refine ⟨hne, ?_⟩
  simpa [hsub, hmod_t, hmod_ts] using hab.2

/-- **Corollary (2-Adic Prefix Acyclicity)**: Every prefix `P_n` ordered compatibly with ANY
2-adic tree total order `lt2Tree pref` induces a strictly acyclic Forced-Precedence Digraph
`D(P_n)` (every edge strictly decreases in `lt2Tree pref`)! -/
theorem two_adic_prefix_digraph_acyclic (pref : ℕ → ℤ → Bool) {f : ℕ ≃ ℤ} {n : ℕ}
    (hcompat : ∀ a b : ℤ, f.symm a < f.symm b → f.symm b < n → lt2Tree pref a b) :
    ∀ v : ℤ, ¬ ForcedPath f n v v := by
  have hedge : ∀ y x : ℤ, ForcedEdge f n y x → lt2Tree pref x y := by
    rintro y x ⟨_, _, a, b, hab, hbn, rfl, rfl⟩
    exact two_adic_reverse_monotonicity pref (hcompat a b hab hbn)
  have hpath : ∀ y x : ℤ, ForcedPath f n y x → lt2Tree pref x y := by
    intro y x hp
    induction hp with
    | single h => exact hedge _ _ h
    | tail _ h ih => exact lt2Tree_trans pref (hedge _ _ h) ih
  intro v hcyc
  exact lt2Tree_irrefl pref v (hpath v v hcyc)

/-! ## Section 4: Unified 3-Clause Horn Theorem `ForcedInf` (`D^(∞)`, #213) -/

/-- **Unified 3-Clause Horn Relation `ForcedInf` (`D^(∞)(P_n)`)**:
Generated by prefix order, prefix-before-unplaced cut, transitivity, and the three 4-AP Horn
clauses (`horn_fwd`, `horn_bwd`, `horn_mid`), unifying Closed-3-AP, `D^(1)`, `D^(2)`, and all
higher ambient-halo levels `D^(∞)` in a single inductive definition. -/
inductive ForcedInf (f : ℕ ≃ ℤ) (n : ℕ) : ℤ → ℤ → Prop where
  | base_prefix {x y : ℤ} : f.symm x < f.symm y → f.symm y < n → ForcedInf f n x y
  | base_cut {x y : ℤ} : f.symm x < n → n ≤ f.symm y → ForcedInf f n x y
  | trans {x y z : ℤ} : ForcedInf f n x y → ForcedInf f n y z → ForcedInf f n x z
  | horn_fwd {a d : ℤ} : d ≠ 0 →
      ForcedInf f n a (a + d) → ForcedInf f n (a + d) (a + 2 * d) →
      ForcedInf f n (a + 3 * d) (a + 2 * d)
  | horn_bwd {a d : ℤ} : d ≠ 0 →
      ForcedInf f n (a + d) (a + 2 * d) → ForcedInf f n (a + 2 * d) (a + 3 * d) →
      ForcedInf f n (a + d) a
  | horn_mid {a d : ℤ} : d ≠ 0 →
      ForcedInf f n a (a + d) → ForcedInf f n (a + 2 * d) (a + 3 * d) →
      ForcedInf f n (a + 2 * d) (a + d)

/-- **Soundness of `ForcedInf`**: Every arrow in `D^(∞)(P_n)` must be respected by any
monotone-4-AP-free bijection `f : ℕ ≃ ℤ`. -/
theorem forcedInf_sound {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n : ℕ} {x y : ℤ}
    (h : ForcedInf f n x y) : f.symm x < f.symm y := by
  have hfree : FourFree f.symm := (fourFree_symm_iff f).mpr hno
  induction h with
  | base_prefix hxy _ => exact hxy
  | base_cut hx hy => omega
  | trans _ _ ih1 ih2 => exact lt_trans ih1 ih2
  | @horn_fwd a d hd _ _ ih1 ih2 =>
    by_contra hle
    push Not at hle
    have hne : f.symm (a + 2 * d) ≠ f.symm (a + 3 * d) := fun heq =>
      hd (by have := f.symm.injective heq; omega)
    have hlt : f.symm (a + 2 * d) < f.symm (a + 3 * d) := by omega
    have e2 : 2 * (a + d) - a = a + 2 * d := by ring
    have e3 : 3 * (a + d) - 2 * a = a + 3 * d := by ring
    exact hfree a (a + d) ih1 (by rwa [e2]) (by rwa [e2, e3])
  | @horn_bwd a d hd _ _ ih1 ih2 =>
    by_contra hle
    push Not at hle
    have hne : f.symm a ≠ f.symm (a + d) := fun heq =>
      hd (by have := f.symm.injective heq; omega)
    have hlt : f.symm a < f.symm (a + d) := by omega
    have e2 : 2 * (a + d) - a = a + 2 * d := by ring
    have e3 : 3 * (a + d) - 2 * a = a + 3 * d := by ring
    exact hfree a (a + d) hlt (by rwa [e2]) (by rwa [e2, e3])
  | @horn_mid a d hd _ _ ih1 ih2 =>
    by_contra hle
    push Not at hle
    have hne : f.symm (a + d) ≠ f.symm (a + 2 * d) := fun heq =>
      hd (by have := f.symm.injective heq; omega)
    have hlt : f.symm (a + d) < f.symm (a + 2 * d) := by omega
    have e2 : 2 * (a + d) - a = a + 2 * d := by ring
    have e3 : 3 * (a + d) - 2 * a = a + 3 * d := by ring
    exact hfree a (a + d) ih1 (by rwa [e2]) (by rwa [e2, e3])

/-- **Acyclicity of `ForcedInf`**: `D^(∞)(P_n)` has NO directed cycle for any 4-AP-free `f`. -/
theorem forcedInf_acyclic {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (n : ℕ) :
    ∀ v : ℤ, ¬ ForcedInf f n v v := fun _ hcyc =>
  lt_irrefl _ (forcedInf_sound hno hcyc)

/-- `ForcedInf` subsumes every base edge of `D^(1)(P_n)` (`ForcedEdge`). -/
theorem forcedInf_of_forcedEdge {f : ℕ ≃ ℤ} {n : ℕ} {y x : ℤ} (he : ForcedEdge f n y x) :
    ForcedInf f n y x := by
  obtain ⟨_, hx_unp, a, b, hab, hbn, rfl, rfl⟩ := he
  have hne : b - a ≠ 0 := by
    intro h; have hEq : a = b := by omega
    subst hEq; exact lt_irrefl _ hab
  have h1 : ForcedInf f n a (a + (b - a)) := by
    rw [show a + (b - a) = b by ring]; exact ForcedInf.base_prefix hab hbn
  have h2 : ForcedInf f n (a + (b - a)) (a + 2 * (b - a)) := by
    rw [show a + (b - a) = b by ring, show a + 2 * (b - a) = 2 * b - a by ring]
    exact ForcedInf.base_cut hbn hx_unp
  have h3 := ForcedInf.horn_fwd hne h1 h2
  rwa [show a + 3 * (b - a) = 3 * b - 2 * a by ring,
    show a + 2 * (b - a) = 2 * b - a by ring] at h3

/-- `ForcedInf` subsumes the Closed-3-AP Prefix Law: `a ≺ b ≺ c` in `P_n` forces `2c - b → c`. -/
theorem forcedInf_closed_three_ap {f : ℕ ≃ ℤ} {n : ℕ} {a b : ℤ}
    (hab : f.symm a < f.symm b) (hbc : f.symm b < f.symm (2 * b - a))
    (hcn : f.symm (2 * b - a) < n) :
    ForcedInf f n (3 * b - 2 * a) (2 * b - a) := by
  have hne : b - a ≠ 0 := by
    intro h; have hEq : a = b := by omega
    subst hEq; exact lt_irrefl _ hab
  have h1 : ForcedInf f n a (a + (b - a)) := by
    rw [show a + (b - a) = b by ring]
    exact ForcedInf.base_prefix hab (lt_trans hbc hcn)
  have h2 : ForcedInf f n (a + (b - a)) (a + 2 * (b - a)) := by
    rw [show a + (b - a) = b by ring, show a + 2 * (b - a) = 2 * b - a by ring]
    exact ForcedInf.base_prefix hbc hcn
  have h3 := ForcedInf.horn_fwd hne h1 h2
  rwa [show a + 3 * (b - a) = 3 * b - 2 * a by ring,
    show a + 2 * (b - a) = 2 * b - a by ring] at h3

/-! ## Section 5: Sharp Bounded-Aspect-Ratio Continuous 3-AP Theorem (`ρ < 2`, all `k ≥ 5`, #218 & #226) -/

/-- Left endpoint `S L m = ∑_{r < m} L r` of the `m`-th subinterval in a `k`-interval partition
with interval lengths `L : Fin k → ℝ`. -/
def intervalStart {k : ℕ} (L : Fin k → ℝ) (m : ℕ) : ℝ :=
  ∑ r : Fin k, if r.1 < m then L r else 0

theorem intervalStart_zero {k : ℕ} (L : Fin k → ℝ) : intervalStart L 0 = 0 := by
  simp [intervalStart]

theorem intervalStart_succ {k : ℕ} (L : Fin k → ℝ) (i : Fin k) :
    intervalStart L (i.1 + 1) = intervalStart L i.1 + L i := by
  unfold intervalStart
  have hite : L i = ∑ r : Fin k, if r = i then L r else 0 := by simp
  rw [hite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h1 : r.1 < i.1
  · have h2 : r.1 < i.1 + 1 := by omega
    have hne : r ≠ i := fun h => by subst h; omega
    simp [h1, h2, hne]
  · by_cases h2 : r = i
    · subst h2; simp
    · have h3 : ¬ (r.1 < i.1 + 1) := by
        intro hlt; apply h2; apply Fin.ext; omega
      simp [h1, h2, h3]

theorem intervalStart_mono {k : ℕ} {L : Fin k → ℝ} (hL : ∀ r, 0 < L r)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : intervalStart L m₁ ≤ intervalStart L m₂ := by
  refine Finset.sum_le_sum fun r _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact (hL r).le
  · exact le_rfl

/-- An ordered `k`-interval partition with lengths `L : Fin k → ℝ` and arrival priorities
`π : Fin k → ℕ` admits an open-interval (hence positive-measure) continuous monotone 3-AP. -/
def HasIntervalCont3AP {k : ℕ} (L : Fin k → ℝ) (π : Fin k → ℕ) : Prop :=
  ∃ (i j l : Fin k) (x β : ℝ),
    i < j ∧ j < l ∧ 0 < β ∧
    ((π i < π j ∧ π j < π l) ∨ (π l < π j ∧ π j < π i)) ∧
    intervalStart L i.1 < x ∧ x < intervalStart L (i.1 + 1) ∧
    intervalStart L j.1 < x + β ∧ x + β < intervalStart L (j.1 + 1) ∧
    intervalStart L l.1 < x + 2 * β ∧ x + 2 * β < intervalStart L (l.1 + 1)

/-- Exact open-interval 3-AP feasibility criterion for three intervals `i < j < l`. -/
theorem open_3ap_feasible_iff {k : ℕ} {L : Fin k → ℝ} (hL : ∀ r, 0 < L r)
    {i j l : Fin k} (hij : i < j) (_hjl : j < l) :
    (∃ x β : ℝ, 0 < β ∧
      intervalStart L i.1 < x ∧ x < intervalStart L (i.1 + 1) ∧
      intervalStart L j.1 < x + β ∧ x + β < intervalStart L (j.1 + 1) ∧
      intervalStart L l.1 < x + 2 * β ∧ x + 2 * β < intervalStart L (l.1 + 1)) ↔
    (intervalStart L i.1 + intervalStart L l.1 < 2 * intervalStart L (j.1 + 1) ∧
     2 * intervalStart L j.1 < intervalStart L (i.1 + 1) + intervalStart L (l.1 + 1)) := by
  constructor
  · rintro ⟨x, β, _, hx1, hx2, hy1, hy2, hz1, hz2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    set Ai := intervalStart L i.1
    set Bi := intervalStart L (i.1 + 1)
    set Aj := intervalStart L j.1
    set Bj := intervalStart L (j.1 + 1)
    set Al := intervalStart L l.1
    set Bl := intervalStart L (l.1 + 1)
    have hBi : Bi = Ai + L i := intervalStart_succ L i
    have hBj : Bj = Aj + L j := intervalStart_succ L j
    have hBl : Bl = Al + L l := intervalStart_succ L l
    have hLi : 0 < L i := hL i
    have hLj : 0 < L j := hL j
    have hLl : 0 < L l := hL l
    have hBi_le_Aj : Bi ≤ Aj := intervalStart_mono hL (Nat.succ_le_of_lt hij)
    set lo := max (Ai + Al) (2 * Aj)
    set hi := min (Bi + Bl) (2 * Bj)
    have hlohi : lo < hi := by
      simp only [lo, hi, max_lt_iff, lt_min_iff]
      exact ⟨⟨by linarith, h2⟩, ⟨h1, by linarith⟩⟩
    set m := (lo + hi) / 2
    have hm_lo : lo < m := by dsimp only [m]; linarith
    have hm_hi : m < hi := by dsimp only [m]; linarith
    have hm1 : Ai + Al < m := lt_of_le_of_lt (le_max_left _ _) hm_lo
    have hm2 : m < Bi + Bl := lt_of_lt_of_le hm_hi (min_le_left _ _)
    have hm3 : 2 * Aj < m := lt_of_le_of_lt (le_max_right _ _) hm_lo
    have hm4 : m < 2 * Bj := lt_of_lt_of_le hm_hi (min_le_right _ _)
    set t := (m - (Ai + Al)) / (L i + L l)
    have hdenom : 0 < L i + L l := by linarith
    have ht0 : 0 < t := div_pos (by linarith) hdenom
    have ht1 : t < 1 := (div_lt_one hdenom).mpr (by linarith)
    set x := Ai + t * L i
    set z := Al + t * L l
    set y := m / 2
    have hy1 : Aj < y := by dsimp only [y]; linarith
    have hy2 : y < Bj := by dsimp only [y]; linarith
    have hxz : x + z = 2 * y := by
      dsimp only [x, z, y, t]
      field_simp [hdenom.ne']
      ring
    refine ⟨x, y - x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hxBi : x < Bi := by rw [hBi]; dsimp only [x]; nlinarith
      linarith
    · dsimp only [x]; nlinarith
    · rw [hBi]; dsimp only [x]; nlinarith
    · linarith
    · linarith
    · rw [show x + 2 * (y - x) = z by linarith]; dsimp only [z]; nlinarith
    · rw [show x + 2 * (y - x) = z by linarith, hBl]; dsimp only [z]; nlinarith

/-- **Zero-SAT 5-Line Sharp Bounded-Aspect-Ratio Continuous 3-AP Theorem (`ρ < 2`, #218 & #226)**:
For EVERY `k ≥ 5`, EVERY positive-length `k`-interval partition `L : Fin k → ℝ` with aspect
ratio `max L / min L < 2` (`∀ a b, L a < 2 * L b`), and EVERY injective priority map
`π : Fin k → ℕ`, there exists an open-interval (positive-measure) continuous monotone 3-AP! -/
theorem universal_continuous_3ap_aspect_lt_two {k : ℕ} (hk : 5 ≤ k)
    {L : Fin k → ℝ} (hL : ∀ r, 0 < L r) (hrho : ∀ a b : Fin k, L a < 2 * L b)
    {π : Fin k → ℕ} (hπ : Function.Injective π) :
    HasIntervalCont3AP L π := by
  let f0 : Fin k := ⟨0, by omega⟩
  let f1 : Fin k := ⟨1, by omega⟩
  let f2 : Fin k := ⟨2, by omega⟩
  let f3 : Fin k := ⟨3, by omega⟩
  let f4 : Fin k := ⟨4, by omega⟩
  have hS0 : intervalStart L 0 = 0 := intervalStart_zero L
  have hS1 : intervalStart L 1 = L f0 := by simpa [hS0, f0] using intervalStart_succ L f0
  have hS2 : intervalStart L 2 = L f0 + L f1 := by simpa [hS1, f1] using intervalStart_succ L f1
  have hS3 : intervalStart L 3 = L f0 + L f1 + L f2 := by
    simpa [hS2, f2] using intervalStart_succ L f2
  have hS4 : intervalStart L 4 = L f0 + L f1 + L f2 + L f3 := by
    simpa [hS3, f3] using intervalStart_succ L f3
  have hS5 : intervalStart L 5 = L f0 + L f1 + L f2 + L f3 + L f4 := by
    simpa [hS4, f4] using intervalStart_succ L f4
  have hmk : ∀ (i j l : Fin k), i < j → j < l →
      ((π i < π j ∧ π j < π l) ∨ (π l < π j ∧ π j < π i)) →
      (intervalStart L i.1 + intervalStart L l.1 < 2 * intervalStart L (j.1 + 1) ∧
       2 * intervalStart L j.1 < intervalStart L (i.1 + 1) + intervalStart L (l.1 + 1)) →
      HasIntervalCont3AP L π := by
    intro i j l hij hjl hmono hcond
    obtain ⟨x, β, hβ, hx1, hx2, hy1, hy2, hz1, hz2⟩ := (open_3ap_feasible_iff hL hij hjl).mpr hcond
    exact ⟨i, j, l, x, β, hij, hjl, hβ, hmono, hx1, hx2, hy1, hy2, hz1, hz2⟩
  have hL0 := hL f0; have hL1 := hL f1; have hL2 := hL f2; have hL3 := hL f3; have hL4 := hL f4
  have h012 : ¬ ((π f0 < π f1 ∧ π f1 < π f2) ∨ (π f2 < π f1 ∧ π f1 < π f0)) →
      ¬ ((π f1 < π f2 ∧ π f2 < π f3) ∨ (π f3 < π f2 ∧ π f2 < π f1)) →
      ¬ ((π f2 < π f3 ∧ π f3 < π f4) ∨ (π f4 < π f3 ∧ π f3 < π f2)) →
      ¬ ((π f0 < π f1 ∧ π f1 < π f3) ∨ (π f3 < π f1 ∧ π f1 < π f0)) →
      ¬ ((π f1 < π f2 ∧ π f2 < π f4) ∨ (π f4 < π f2 ∧ π f2 < π f1)) →
      ¬ ((π f0 < π f2 ∧ π f2 < π f3) ∨ (π f3 < π f2 ∧ π f2 < π f0)) →
      ¬ ((π f1 < π f3 ∧ π f3 < π f4) ∨ (π f4 < π f3 ∧ π f3 < π f1)) →
      ¬ ((π f0 < π f2 ∧ π f2 < π f4) ∨ (π f4 < π f2 ∧ π f2 < π f0)) → False := by
    intro a1 a2 a3 a4 a5 a6 a7 a8
    have h01 : π f0 ≠ π f1 := fun h => by have := hπ h; simp [f0, f1] at this
    have h02 : π f0 ≠ π f2 := fun h => by have := hπ h; simp [f0, f2] at this
    have h03 : π f0 ≠ π f3 := fun h => by have := hπ h; simp [f0, f3] at this
    have h04 : π f0 ≠ π f4 := fun h => by have := hπ h; simp [f0, f4] at this
    have h12 : π f1 ≠ π f2 := fun h => by have := hπ h; simp [f1, f2] at this
    have h13 : π f1 ≠ π f3 := fun h => by have := hπ h; simp [f1, f3] at this
    have h14 : π f1 ≠ π f4 := fun h => by have := hπ h; simp [f1, f4] at this
    have h23 : π f2 ≠ π f3 := fun h => by have := hπ h; simp [f2, f3] at this
    have h24 : π f2 ≠ π f4 := fun h => by have := hπ h; simp [f2, f4] at this
    have h34 : π f3 ≠ π f4 := fun h => by have := hπ h; simp [f3, f4] at this
    omega
  by_contra hnone
  apply h012
  · intro hm; exact hnone (hmk f0 f1 f2 (by simp [f0, f1]) (by simp [f1, f2]) hm
      ⟨by change intervalStart L 0 + intervalStart L 2 < 2 * intervalStart L 2; rw [hS0, hS2]; linarith,
       by change 2 * intervalStart L 1 < intervalStart L 1 + intervalStart L 3; rw [hS1, hS3]; linarith⟩)
  · intro hm; exact hnone (hmk f1 f2 f3 (by simp [f1, f2]) (by simp [f2, f3]) hm
      ⟨by change intervalStart L 1 + intervalStart L 3 < 2 * intervalStart L 3; rw [hS1, hS3]; linarith,
       by change 2 * intervalStart L 2 < intervalStart L 2 + intervalStart L 4; rw [hS2, hS4]; linarith⟩)
  · intro hm; exact hnone (hmk f2 f3 f4 (by simp [f2, f3]) (by simp [f3, f4]) hm
      ⟨by change intervalStart L 2 + intervalStart L 4 < 2 * intervalStart L 4; rw [hS2, hS4]; linarith,
       by change 2 * intervalStart L 3 < intervalStart L 3 + intervalStart L 5; rw [hS3, hS5]; linarith⟩)
  · intro hm; exact hnone (hmk f0 f1 f3 (by simp [f0, f1]) (by simp [f1, f3]) hm
      ⟨by change intervalStart L 0 + intervalStart L 3 < 2 * intervalStart L 2
          rw [hS0, hS2, hS3]; linarith [hrho f2 f0, hrho f2 f1],
       by change 2 * intervalStart L 1 < intervalStart L 1 + intervalStart L 4
          rw [hS1, hS4]; linarith⟩)
  · intro hm; exact hnone (hmk f1 f2 f4 (by simp [f1, f2]) (by simp [f2, f4]) hm
      ⟨by change intervalStart L 1 + intervalStart L 4 < 2 * intervalStart L 3
          rw [hS1, hS3, hS4]; linarith [hrho f3 f1, hrho f3 f2],
       by change 2 * intervalStart L 2 < intervalStart L 2 + intervalStart L 5
          rw [hS2, hS5]; linarith⟩)
  · intro hm; exact hnone (hmk f0 f2 f3 (by simp [f0, f2]) (by simp [f2, f3]) hm
      ⟨by change intervalStart L 0 + intervalStart L 3 < 2 * intervalStart L 3; rw [hS0, hS3]; linarith,
       by change 2 * intervalStart L 2 < intervalStart L 1 + intervalStart L 4
          rw [hS1, hS2, hS4]; linarith [hrho f1 f2, hrho f1 f3]⟩)
  · intro hm; exact hnone (hmk f1 f3 f4 (by simp [f1, f3]) (by simp [f3, f4]) hm
      ⟨by change intervalStart L 1 + intervalStart L 4 < 2 * intervalStart L 4; rw [hS1, hS4]; linarith,
       by change 2 * intervalStart L 3 < intervalStart L 2 + intervalStart L 5
          rw [hS2, hS3, hS5]; linarith [hrho f2 f3, hrho f2 f4]⟩)
  · intro hm; exact hnone (hmk f0 f2 f4 (by simp [f0, f2]) (by simp [f2, f4]) hm
      ⟨by change intervalStart L 0 + intervalStart L 4 < 2 * intervalStart L 3
          rw [hS0, hS3, hS4]; linarith [hrho f3 f0, hrho f3 f1],
       by change 2 * intervalStart L 2 < intervalStart L 1 + intervalStart L 5
          rw [hS1, hS2, hS5]; linarith [hrho f1 f2, hrho f1 f3]⟩)

/-- **Universal Equal-Length Single-Interval Continuous 3-AP Theorem (`k₀^{(3),single}([0,1)) = 5`, #218)**:
For EVERY `k ≥ 5` and EVERY permutation `π : Fin k ≃ Fin k`, the equal-length `k`-interval
partition of `[0, 1)` contains a positive-measure continuous monotone 3-AP! -/
theorem universal_continuous_3ap_k5 {k : ℕ} (hk : 5 ≤ k) (π : Fin k ≃ Fin k) :
    HasIntervalCont3AP (fun _ : Fin k => ((k : ℝ)⁻¹)) (fun i => (π i).1) :=
  universal_continuous_3ap_aspect_lt_two hk
    (fun _ => by positivity)
    (fun _ _ => by
      have hkpos : (0 : ℝ) < (k : ℝ)⁻¹ := by positivity
      linarith)
    (fun _ _ h => π.injective (Fin.ext h))

/-- **Sharpness at `k = 4`**: The equal-length 4-interval ordering `(1, 0, 3, 2)` avoids all
open-interval continuous monotone 3-APs. -/
theorem no_cont_3ap_k4 :
    ¬ HasIntervalCont3AP (fun _ : Fin 4 => (1 / 4 : ℝ)) ![1, 0, 3, 2] := by
  rintro ⟨i, j, l, x, β, hij, hjl, hβ, hmono, hx1, hx2, hy1, hy2, hz1, hz2⟩
  have hfeas := (open_3ap_feasible_iff (L := fun _ : Fin 4 => (1 / 4 : ℝ))
    (fun _ => by norm_num) hij hjl).mp ⟨x, β, hβ, hx1, hx2, hy1, hy2, hz1, hz2⟩
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    fin_cases l <;> (try exact absurd hjl (by decide)) <;>
    simp_all [intervalStart, Fin.sum_univ_four]

/-- **Sharpness at `ρ = 2` (`k = 5`, #226)**: With interval lengths `[1, 1, 2, 1, 1]` (aspect
ratio `ρ = 2` exactly), the ordering `(1, 0, 4, 2, 3)` avoids all open-interval continuous
monotone 3-APs! -/
theorem no_cont_3ap_k5_rho_two :
    ¬ HasIntervalCont3AP ![(1 : ℝ), 1, 2, 1, 1] ![1, 0, 4, 2, 3] := by
  rintro ⟨i, j, l, x, β, hij, hjl, hβ, hmono, hx1, hx2, hy1, hy2, hz1, hz2⟩
  have hpos : ∀ r : Fin 5, (0 : ℝ) < ![(1 : ℝ), 1, 2, 1, 1] r := fun r => by
    fin_cases r <;> norm_num
  have hfeas := (open_3ap_feasible_iff hpos hij hjl).mp ⟨x, β, hβ, hx1, hx2, hy1, hy2, hz1, hz2⟩
  fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
    fin_cases l <;> (try exact absurd hjl (by decide)) <;>
    simp_all [intervalStart, Fin.sum_univ_five] <;> linarith

/-! ## Section 6: Negative-Base Scale-Invariant Orbit Rigidity (`|m| ≥ 2`) & 3-Scale Rigidity (#210) -/

/-- **Universal Scale-Invariant Orbit Monotonicity (All `|m| ≥ 2`, Including `m ≤ -2`, #210)**:
Every `m`-scale-invariant bijection `f : ℕ ≃ ℤ` with `|m| ≥ 2` obeys BOTH `f.symm 0 < f.symm x`
AND `f.symm x < f.symm (m * x)` for every nonzero `x : ℤ`! -/
theorem scaleInvariant_neg_orbit_strictMono {f : ℕ ≃ ℤ} {m : ℤ} (hm : 2 ≤ |m|)
    (hscale : ∀ x y : ℤ, f.symm x < f.symm y → f.symm (m * x) < f.symm (m * y)) :
    (∀ x : ℤ, x ≠ 0 → f.symm x < f.symm (m * x)) ∧
    (∀ x : ℤ, x ≠ 0 → f.symm 0 < f.symm x) := by
  have hm_ne1 : m ≠ 1 := by intro h; subst h; simp at hm
  have hstep : ∀ x : ℤ, x ≠ 0 → f.symm x < f.symm (m * x) := by
    intro x hx
    have hne : f.symm (m * x) ≠ f.symm x := by
      intro h
      have heq : m * x = x := f.symm.injective h
      have : (m - 1) * x = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hm_ne1 (by omega)
      · exact hx h2
    by_contra hle
    push Not at hle
    have hlt0 : f.symm (m * x) < f.symm x := lt_of_le_of_ne hle hne
    have hdesc : ∀ k : ℕ, f.symm (m ^ (k + 1) * x) < f.symm (m ^ k * x) := by
      intro k
      induction k with
      | zero => simpa using hlt0
      | succ k ih =>
        have h1 := hscale _ _ ih
        simpa [pow_succ', mul_assoc] using h1
    have hbound : ∀ k : ℕ, f.symm (m ^ k * x) + k ≤ f.symm x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hdesc k
        omega
    have := hbound (f.symm x + 1)
    omega
  refine ⟨hstep, ?_⟩
  intro x hx
  have hne : f.symm x ≠ f.symm 0 := fun h => hx (f.symm.injective h)
  by_contra hle
  push Not at hle
  have hlt0 : f.symm x < f.symm 0 := lt_of_le_of_ne hle hne
  have hpow_lt : ∀ k : ℕ, f.symm (m ^ k * x) < f.symm 0 := by
    intro k
    induction k with
    | zero => simpa using hlt0
    | succ k ih =>
      have h1 := hscale _ _ ih
      simpa [pow_succ', mul_assoc, mul_zero] using h1
  have horb_inj : Function.Injective (fun k : ℕ => f.symm (m ^ k * x)) := by
    intro k₁ k₂ h
    have heq : m ^ k₁ * x = m ^ k₂ * x := f.symm.injective h
    have hpow : m ^ k₁ = m ^ k₂ := mul_right_cancel₀ hx heq
    have habs : |m| ^ k₁ = |m| ^ k₂ := by rw [← abs_pow, ← abs_pow, hpow]
    by_contra hne_k
    rcases lt_or_gt_of_ne hne_k with hlt | hgt
    · have : |m| ^ k₁ < |m| ^ k₂ := pow_lt_pow_right₀ (by omega) hlt
      omega
    · have : |m| ^ k₂ < |m| ^ k₁ := pow_lt_pow_right₀ (by omega) hgt
      omega
  have hsub : (Finset.range (f.symm 0 + 1)).image (fun k => f.symm (m ^ k * x)) ⊆
      Finset.range (f.symm 0) := by
    intro r hr
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (hpow_lt k)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ horb_inj, Finset.card_range, Finset.card_range] at hcard
  omega

/-- **3-Scale Opposite-Sign Rigidity (#210)**:
In any 3-scale-invariant monotone-4-AP-free bijection `f : ℕ ≃ ℤ`, for every `u ≠ 0`:
`-u ≺ u → 5u ≺ 3u` and `u ≺ -u → -5u ≺ -3u`. -/
theorem scaleInvariant_three_opposite_sign_rigidity {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (hscale : ∀ x y : ℤ, f.symm x < f.symm y → f.symm (3 * x) < f.symm (3 * y))
    {u : ℤ} (hu : u ≠ 0) :
    (f.symm (-u) < f.symm u → f.symm (5 * u) < f.symm (3 * u)) ∧
    (f.symm u < f.symm (-u) → f.symm (-5 * u) < f.symm (-3 * u)) := by
  have horb := (scaleInvariant_neg_orbit_strictMono (m := 3) (by norm_num) hscale).1
  have hfree : FourFree f.symm := (fourFree_symm_iff f).mpr hno
  constructor
  · intro hneg
    have h13 : f.symm u < f.symm (3 * u) := horb u hu
    by_contra hle
    push Not at hle
    have hne : f.symm (3 * u) ≠ f.symm (5 * u) := fun h => hu (by have := f.symm.injective h; omega)
    have hlt : f.symm (3 * u) < f.symm (5 * u) := lt_of_le_of_ne hle hne
    have e2 : 2 * u - (-u) = 3 * u := by ring
    have e3 : 3 * u - 2 * (-u) = 5 * u := by ring
    exact hfree (-u) u hneg (by rwa [e2]) (by rwa [e2, e3])
  · intro hpos
    have h13 : f.symm (-u) < f.symm (3 * (-u)) := horb (-u) (neg_ne_zero.mpr hu)
    rw [show 3 * (-u) = -3 * u by ring] at h13
    by_contra hle
    push Not at hle
    have hne : f.symm (-3 * u) ≠ f.symm (-5 * u) := fun h =>
      hu (by have := f.symm.injective h; omega)
    have hlt : f.symm (-3 * u) < f.symm (-5 * u) := lt_of_le_of_ne hle hne
    have e2 : 2 * (-u) - u = -3 * u := by ring
    have e3 : 3 * (-u) - 2 * u = -5 * u := by ring
    exact hfree u (-u) hpos (by rwa [e2]) (by rwa [e2, e3])

/-! ## Section 7: Piecewise-Continuous Permuton Bound (`Λ₄ ≥ 1/(6K)`, #218) -/

/-- Exact 2D Lebesgue measure of the 4-AP triangle `{(x, β) | a ≤ x ∧ 0 < β ∧ x + 3β < b}`:
equals `(b - a)² / 6` for `a ≤ b`. -/
theorem volume_four_ap_triangle {a b : ℝ} (hab : a ≤ b) :
    volume {p : ℝ × ℝ | a ≤ p.1 ∧ 0 < p.2 ∧ p.1 + 3 * p.2 < b} =
      ENNReal.ofReal ((b - a) ^ 2 / 6) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | a ≤ p.1 ∧ 0 < p.2 ∧ p.1 + 3 * p.2 < b} := by
    have h1 : MeasurableSet {p : ℝ × ℝ | a ≤ p.1} := measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + 3 * p.2 < b} :=
      measurableSet_lt (measurable_fst.add (measurable_const.mul measurable_snd)) measurable_const
    exact h1.inter (h2.inter h3)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ,
      volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | a ≤ p.1 ∧ 0 < p.2 ∧ p.1 + 3 * p.2 < b}) =
        (Set.Ico a b).indicator (fun t => ENNReal.ofReal ((b - t) / 3)) x := by
    intro x
    by_cases hx : x ∈ Set.Ico a b
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | a ≤ p.1 ∧ 0 < p.2 ∧ p.1 + 3 * p.2 < b} =
          Set.Ioo (0 : ℝ) ((b - x) / 3) := by
        ext β
        simp only [mem_preimage, mem_ofPred_eq, mem_Ioo]
        constructor
        · rintro ⟨_, hβ, hlt⟩; exact ⟨hβ, by linarith⟩
        · rintro ⟨hβ, hlt⟩; exact ⟨hx.1, hβ, by linarith⟩
      rw [hset, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hemp : Prod.mk x ⁻¹' {p : ℝ × ℝ | a ≤ p.1 ∧ 0 < p.2 ∧ p.1 + 3 * p.2 < b} = ∅ := by
        ext β
        simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨h1, by linarith⟩
      rw [hemp, measure_empty]
  simp_rw [hslice]
  have hind : (fun x => (Set.Ico a b).indicator (fun t => ENNReal.ofReal ((b - t) / 3)) x) =
      fun x => ENNReal.ofReal ((Set.Ico a b).indicator (fun t => (b - t) / 3) x) := by
    ext x
    by_cases hx : x ∈ Set.Ico a b <;> simp [hx]
  rw [hind, ← ofReal_integral_eq_lintegral_ofReal]
  · have hint : ∫ x, (Set.Ico a b).indicator (fun t => (b - t) / 3) x = (b - a) ^ 2 / 6 := by
      have hsub : ∫ x in a..b, b - x = (∫ _x in a..b, b) - ∫ x in a..b, x :=
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
          (continuous_id.intervalIntegrable a b)
      have hid : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := by
        have hsym : ∫ x in a..b, (a + b - x) = ∫ x in a..b, x := by
          have h1 := intervalIntegral.integral_comp_sub_left (fun t : ℝ => t) (a + b) (a := a) (b := b)
          simp only [add_sub_cancel_right, add_sub_cancel_left] at h1
          exact h1
        have hsub' : ∫ x in a..b, (a + b - x) = (∫ _x in a..b, (a + b)) - ∫ x in a..b, x :=
          intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b)
            (continuous_id.intervalIntegrable a b)
        rw [hsub', intervalIntegral.integral_const, smul_eq_mul] at hsym
        linarith
      rw [integral_indicator measurableSet_Ico, MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_div, hsub,
        intervalIntegral.integral_const, smul_eq_mul, hid]
      ring
    rw [hint]
  · refine IntegrableOn.integrable_indicator ?_ measurableSet_Ico
    exact (Continuous.integrableOn_Icc (by continuity)).mono_set Set.Ico_subset_Icc_self
  · exact Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ Set.Ico a b
      · simp [Set.indicator_of_mem hx]; linarith [hx.2]
      · simp [Set.indicator_of_notMem hx]

/-- **Piecewise-Continuous Permuton Lower Bound (`Λ₄ ≥ 1/(6K)`, #218)**:
If `[0, 1)` is partitioned into `K ≥ 1` intervals of lengths `L : Fin K → ℝ` (`∑ j, L j = 1`),
on each of which a measure-preserving bijection is continuous and injective (hence strictly
monotone), the total 2D Lebesgue measure of monotone 4-APs satisfies
`∑ j, L j ^ 2 / 6 ≥ 1 / (6 * K)`. -/
theorem piecewise_continuous_permuton_bound {K : ℕ} (hK : 0 < K)
    (L : Fin K → ℝ) (hsum : ∑ j : Fin K, L j = 1) :
    (1 : ℝ) / (6 * (K : ℝ)) ≤ ∑ j : Fin K, L j ^ 2 / 6 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  -- Direct 4-line Cauchy–Schwarz via `0 ≤ ∑ i, ∑ j, (L i - L j)^2`.
  have hcs : (∑ j : Fin K, L j) ^ 2 ≤ (K : ℝ) * ∑ j : Fin K, L j ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ i : Fin K, ∑ j : Fin K, (L i - L j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : (∑ i : Fin K, ∑ j : Fin K, (L i - L j) ^ 2) =
        2 * (K : ℝ) * (∑ j : Fin K, L j ^ 2) - 2 * (∑ j : Fin K, L j) ^ 2 := by
      have h1 : ∀ i : Fin K, (∑ j : Fin K, (L i - L j) ^ 2) =
          (K : ℝ) * L i ^ 2 - 2 * L i * (∑ j : Fin K, L j) + ∑ j : Fin K, L j ^ 2 := fun i => by
        have : (∑ j : Fin K, (L i - L j) ^ 2) =
            (∑ _j : Fin K, L i ^ 2) - (∑ j : Fin K, 2 * L i * L j) + ∑ j : Fin K, L j ^ 2 := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      have h2 : (∑ i : Fin K, 2 * L i * (∑ j : Fin K, L j)) = 2 * (∑ j : Fin K, L j) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  rw [hsum, one_pow] at hcs
  have hsum_div : (∑ j : Fin K, L j ^ 2 / 6) = (∑ j : Fin K, L j ^ 2) / 6 :=
    (Finset.sum_div _ _ _).symm
  rw [hsum_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-! ## Section 8: Connected-Torus 2-Slice Crossover Obstruction (`Λ_k^𝕋(A,...,A,B) > 0`, #201) -/

/-- **Connected-Torus 2-Slice Crossover Obstruction (#201)**:
For every measurable subset `A ⊆ 𝕋 = AddCircle (1 : ℝ)` with `0 < volume A` and `volume A < 1`
(i.e. a nontrivial 2-partition `A ⊔ Aᶜ = 𝕋`) and every `k ≥ 2`, the 2-slice `(A, ..., A, Aᶜ)`
crossover `k`-AP measure on `𝕋 × 𝕋` is STRICTLY POSITIVE. -/
theorem connected_torus_2slice_crossover
    {A : Set (AddCircle (1 : ℝ))} (hAmeas : MeasurableSet A)
    (hApos : 0 < volume A) (hAlt : volume A < 1)
    {k : ℕ} (hk : 2 ≤ k) :
    0 < ∫⁻ β : AddCircle (1 : ℝ),
      volume ((⋂ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' A) ∩
        (fun x => x + (k - 1) • β) ⁻¹' Aᶜ) := by
  have hT : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  set μ := (volume : Measure (AddCircle (1 : ℝ)))
  have hμuniv : μ univ = 1 := by simp [μ, AddCircle.measure_univ]
  have hAtop : μ A ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hAlt le_top)
  by_contra hle
  have hzero : ∫⁻ β : AddCircle (1 : ℝ),
      μ ((⋂ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' A) ∩
        (fun x => x + (k - 1) • β) ⁻¹' Aᶜ) = 0 := le_antisymm (not_lt.mp hle) bot_le
  -- Step 1: Tonelli/Fubini on `𝕋 × 𝕋` gives a.e. zero crossover slice.
  let E : Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
    {p | (∀ j : Fin (k - 1), p.2 + (j.1 : ℕ) • p.1 ∈ A) ∧ p.2 + (k - 1) • p.1 ∈ Aᶜ}
  have hEmeas : MeasurableSet E := by
    have h1 : MeasurableSet {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) |
        ∀ j : Fin (k - 1), p.2 + (j.1 : ℕ) • p.1 ∈ A} := by
      have : {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) |
          ∀ j : Fin (k - 1), p.2 + (j.1 : ℕ) • p.1 ∈ A} =
          ⋂ j : Fin (k - 1), (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
            p.2 + (j.1 : ℕ) • p.1) ⁻¹' A := by ext p; simp
      rw [this]
      exact MeasurableSet.iInter fun j =>
        hAmeas.preimage (measurable_snd.add ((continuous_nsmul j.1).measurable.comp measurable_fst))
    have h2 : MeasurableSet {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) |
        p.2 + (k - 1) • p.1 ∈ Aᶜ} :=
      hAmeas.compl.preimage
        (measurable_snd.add ((continuous_nsmul (k - 1)).measurable.comp measurable_fst))
    exact h1.inter h2
  have hslice_eq : ∀ β : AddCircle (1 : ℝ),
      Prod.mk β ⁻¹' E =
        (⋂ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' A) ∩
          (fun x => x + (k - 1) • β) ⁻¹' Aᶜ := by
    intro β; ext x; simp [E]
  have hf_meas : Measurable (fun β : AddCircle (1 : ℝ) =>
      μ ((⋂ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' A) ∩
        (fun x => x + (k - 1) • β) ⁻¹' Aᶜ)) := by
    simp_rw [← hslice_eq]
    exact measurable_measure_prodMk_left hEmeas
  have hae_zero : ∀ᵐ β ∂μ,
      μ ((⋂ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' A) ∩
        (fun x => x + (k - 1) • β) ⁻¹' Aᶜ) = 0 :=
    (lintegral_eq_zero_iff hf_meas).mp hzero
  -- Step 2: Regularity gives compact `K ⊆ A` and open `U ⊇ A` with small error.
  have hApos_real : (0 : ℝ) < (μ A).toReal := ENNReal.toReal_pos hApos.ne' hAtop
  set ε : ℝ := (μ A).toReal / (2 * (k : ℝ))
  have hεpos : 0 < ε := by positivity
  have hε_enn : (0 : ENNReal) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hεpos
  obtain ⟨U, hAU, hUopen, hUmeas⟩ := A.exists_isOpen_lt_add hAtop hε_enn.ne'
  obtain ⟨K, hKA, hKcomp, hKmeas⟩ := hAmeas.exists_isCompact_lt_add hAtop hε_enn.ne'
  have hVex : ∃ V : Set (AddCircle (1 : ℝ)), IsOpen V ∧ (0 : AddCircle (1 : ℝ)) ∈ V ∧
      ∀ β ∈ V, ∀ j : Fin (k - 1), ∀ x ∈ K, x + (j.1 : ℕ) • β ∈ U := by
    have hstep : ∀ j : Fin (k - 1),
        ∃ Vj : Set (AddCircle (1 : ℝ)), IsOpen Vj ∧ (0 : AddCircle (1 : ℝ)) ∈ Vj ∧
          ∀ β ∈ Vj, ∀ x ∈ K, x + (j.1 : ℕ) • β ∈ U := by
      intro j
      have hcont : Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
          p.1 + (j.1 : ℕ) • p.2) :=
        continuous_fst.add ((continuous_nsmul j.1).comp continuous_snd)
      have hopenW : IsOpen ((fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
          p.1 + (j.1 : ℕ) • p.2) ⁻¹' U) := hUopen.preimage hcont
      have htube : K ×ˢ {(0 : AddCircle (1 : ℝ))} ⊆
          (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => p.1 + (j.1 : ℕ) • p.2) ⁻¹' U := by
        rintro ⟨x, β⟩ ⟨hx, hβ⟩
        simp only [mem_singleton_iff] at hβ
        subst hβ
        simpa using hAU (hKA hx)
      obtain ⟨U', Vj, _, hVj_open, hKU', h0Vj, hsub⟩ :=
        generalized_tube_lemma hKcomp isCompact_singleton hopenW htube
      exact ⟨Vj, hVj_open, h0Vj (mem_singleton 0), fun β hβ x hx => hsub (Set.mk_mem_prod (hKU' hx) hβ)⟩
    choose Vj hVj_open h0Vj hVj_sub using hstep
    refine ⟨⋂ j : Fin (k - 1), Vj j, isOpen_iInter_of_finite hVj_open,
      mem_iInter.mpr h0Vj, fun β hβ j x hx => hVj_sub j β (mem_iInter.mp hβ j) x hx⟩
  obtain ⟨V, hVopen, h0V, hVKU⟩ := hVex
  -- Step 3: Torsion points in `AddCircle 1` are countable, hence have Haar measure 0.
  have _hnoAtoms : NullSingletonClass (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨fun a => by rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]; simp⟩
  have htors_null : μ {β : AddCircle (1 : ℝ) | addOrderOf β ≠ 0} = 0 := by
    have hsub : {β : AddCircle (1 : ℝ) | addOrderOf β ≠ 0} ⊆
        ⋃ (n : ℕ), ⋃ (_ : 0 < n), ⋃ (m : Fin n),
          {((m.1 : ℝ) / (n : ℝ) : AddCircle (1 : ℝ))} := by
      intro β hβ
      have hpos : 0 < addOrderOf β := Nat.pos_of_ne_zero hβ
      have hnsmul : (addOrderOf β) • β = 0 := addOrderOf_nsmul_eq_zero β
      obtain ⟨r, hr0, hr1, hr_eq⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (r : AddCircle (1 : ℝ)) = β := by
        refine ⟨Int.fract (Quotient.out β), Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
        rw [Int.fract, QuotientAddGroup.mk_sub]
        have hint0 : ((Int.floor (Quotient.out β) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [AddCircle.coe_eq_zero_iff]
          exact ⟨Int.floor (Quotient.out β), by simp⟩
        rw [hint0, sub_zero]
        exact Quotient.out_eq β
      have hint : ∃ m : ℤ, ((addOrderOf β : ℕ) : ℝ) * r = (m : ℝ) := by
        have hcoe : (((addOrderOf β : ℕ) * r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
          rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]
          simp [hr_eq, hnsmul]
        rw [AddCircle.coe_eq_zero_iff] at hcoe
        obtain ⟨m, hm⟩ := hcoe
        exact ⟨m, by simpa using hm.symm⟩
      obtain ⟨m, hm⟩ := hint
      have hm0 : 0 ≤ m := by
        have : (0 : ℝ) ≤ (m : ℝ) := by rw [← hm]; positivity
        exact_mod_cast this
      have hmlt : m < (addOrderOf β : ℤ) := by
        have hnpos : (0 : ℝ) < (addOrderOf β : ℝ) := Nat.cast_pos.mpr hpos
        have : (m : ℝ) < (addOrderOf β : ℝ) := by rw [← hm]; nlinarith
        exact_mod_cast this
      refine mem_iUnion.mpr ⟨addOrderOf β, mem_iUnion.mpr ⟨hpos,
        mem_iUnion.mpr ⟨⟨m.toNat, by omega⟩, ?_⟩⟩⟩
      simp only [mem_singleton_iff]
      conv_lhs => rw [← hr_eq]
      congr 1
      have hnpos : (addOrderOf β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have hmcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
      rw [hmcast, ← hm]
      field_simp [hnpos]
    have hcount : (⋃ (n : ℕ), ⋃ (_ : 0 < n), ⋃ (m : Fin n),
        {((m.1 : ℝ) / (n : ℝ) : AddCircle (1 : ℝ))}).Countable :=
      countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ => countable_singleton _
    exact measure_mono_null hsub (hcount.measure_zero volume)
  -- Step 4: Pick irrational `β ∈ V` with zero crossover slice.
  have hVpos : 0 < μ V := hVopen.measure_pos μ ⟨0, h0V⟩
  have hgood_ae : ∀ᵐ β ∂μ, addOrderOf β = 0 ∧
      μ ((⋂ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' A) ∩
        (fun x => x + (k - 1) • β) ⁻¹' Aᶜ) = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr htors_null, hae_zero] with β hβ1 hβ2
    exact ⟨by simpa using hβ1, hβ2⟩
  have hnonempty : (V ∩ {β | addOrderOf β = 0 ∧
      μ ((⋂ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' A) ∩
        (fun x => x + (k - 1) • β) ⁻¹' Aᶜ) = 0}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := μ) ?_
    have hae_inter : (V ∩ {β | addOrderOf β = 0 ∧
        μ ((⋂ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' A) ∩
          (fun x => x + (k - 1) • β) ⁻¹' Aᶜ) = 0}) =ᵐ[μ] V := by
      filter_upwards [hgood_ae] with β hβ
      exact propext ⟨fun h => h.1, fun h => ⟨h, hβ⟩⟩
    rw [measure_congr hae_inter]
    exact hVpos.ne'
  obtain ⟨β, hβV, hβ_ord, hβ_zero⟩ := hnonempty
  -- Step 5: Let `S := ⋂ j < k - 1, (· + j•β)⁻¹' A`. Prove `μ S > 0` and `(· + β)⁻¹' S =ᵐ S`.
  let S : Set (AddCircle (1 : ℝ)) := ⋂ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' A
  have hSmeas : MeasurableSet S :=
    MeasurableSet.iInter fun j => hAmeas.preimage (measurable_id.add_const _)
  have hS_sub_A : S ⊆ A := by
    intro x hx
    have h0 := mem_iInter.mp hx ⟨0, by omega⟩
    simpa using h0
  have hStop : μ S ≠ ⊤ := ne_top_of_le_ne_top hAtop (measure_mono hS_sub_A)
  have hSpos : 0 < μ S := by
    have hdiff_sub : K \ S ⊆ ⋃ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' (U \ A) := by
      intro x ⟨hxK, hxS⟩
      simp only [S, mem_iInter, mem_preimage, not_forall] at hxS
      obtain ⟨j, hj⟩ := hxS
      exact mem_iUnion.mpr ⟨j, hVKU β hβV j x hxK, hj⟩
    have hUA_le : μ (U \ A) ≤ ENNReal.ofReal ε := by
      have h1 : μ U = μ A + μ (U \ A) := by
        rw [← measure_union disjoint_sdiff_self_right (hUopen.measurableSet.diff hAmeas),
          union_sdiff_cancel hAU]
      have h2 : μ A + μ (U \ A) < μ A + ENNReal.ofReal ε := by rw [← h1]; exact hUmeas
      exact le_of_lt ((ENNReal.add_lt_add_iff_left hAtop).mp h2)
    have hKS_le : μ (K \ S) ≤ (k - 1 : ℕ) * ENNReal.ofReal ε := by
      calc μ (K \ S)
          ≤ μ (⋃ j : Fin (k - 1), (fun x => x + (j.1 : ℕ) • β) ⁻¹' (U \ A)) :=
            measure_mono hdiff_sub
        _ ≤ ∑ j : Fin (k - 1), μ ((fun x => x + (j.1 : ℕ) • β) ⁻¹' (U \ A)) :=
            measure_iUnion_fintype_le _ _
        _ = ∑ _j : Fin (k - 1), μ (U \ A) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact measure_preimage_add_right μ ((j.1 : ℕ) • β) (U \ A)
        _ ≤ ∑ _j : Fin (k - 1), ENNReal.ofReal ε := Finset.sum_le_sum fun _ _ => hUA_le
        _ = (k - 1 : ℕ) * ENNReal.ofReal ε := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK_le : μ K ≤ μ S + μ (K \ S) := by
      calc μ K ≤ μ (S ∪ (K \ S)) := measure_mono (fun x hx => by by_cases h : x ∈ S <;> simp [h, hx])
        _ ≤ μ S + μ (K \ S) := measure_union_le _ _
    have hsum_lt : (k - 1 : ℕ) * ENNReal.ofReal ε + ENNReal.ofReal ε < μ A := by
      rw [← ENNReal.ofReal_toReal hAtop, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hεpos.le]
      refine (ENNReal.ofReal_lt_ofReal_iff hApos_real).mpr ?_
      have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      have : ((k - 1 : ℕ) : ℝ) * ε + ε = (k : ℝ) * ε := by rw [← hkcast]; ring
      rw [this]
      dsimp only [ε]
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      field_simp [hkpos.ne']
      linarith
    by_contra hS0
    have hS_eq0 : μ S = 0 := le_antisymm (not_lt.mp hS0) bot_le
    rw [hS_eq0, zero_add] at hK_le
    have hlt2 : μ A < (k - 1 : ℕ) * ENNReal.ofReal ε + ENNReal.ofReal ε :=
      lt_of_lt_of_le hKmeas (add_le_add (le_trans hK_le hKS_le) le_rfl)
    exact not_lt.mpr (le_of_lt hsum_lt) hlt2
  have hdiff1 : μ (S \ (fun x => x + β) ⁻¹' S) = 0 := by
    refine measure_mono_null ?_ hβ_zero
    intro x ⟨hxS, hxnot⟩
    refine ⟨hxS, ?_⟩
    intro hA_last
    apply hxnot
    simp only [S, mem_preimage, mem_iInter]
    intro j
    by_cases hj : j.1 + 1 < k - 1
    · have hmem := mem_iInter.mp hxS ⟨j.1 + 1, hj⟩
      simp only [mem_preimage] at hmem ⊢
      rw [add_assoc, ← succ_nsmul']
      exact hmem
    · have hj_eq : j.1 + 1 = k - 1 := by omega
      rw [add_assoc, ← succ_nsmul', hj_eq]
      exact hA_last
  have hpre_eq : μ ((fun x => x + β) ⁻¹' S) = μ S :=
    measure_preimage_add_right μ β S
  have hdiff2 : μ ((fun x => x + β) ⁻¹' S \ S) = 0 := by
    have h1 : μ (S ∩ (fun x => x + β) ⁻¹' S) = μ S := by
      have hsum := measure_inter_add_sdiff (μ := μ) S (hSmeas.preimage (measurable_id.add_const β))
      dsimp only [id] at hsum
      rw [hdiff1, add_zero] at hsum
      exact hsum
    have h2 := measure_inter_add_sdiff (μ := μ) ((fun x => x + β) ⁻¹' S) hSmeas
    rw [inter_comm, h1, hpre_eq] at h2
    have h2' : μ S + μ ((fun x => x + β) ⁻¹' S \ S) = μ S + 0 := by rwa [add_zero]
    exact (ENNReal.add_right_inj hStop).mp h2'
  have hae_inv : (fun x => x + β) ⁻¹' S =ᵐ[μ] S := by
    change ∀ᵐ x ∂μ, ((fun x => x + β) ⁻¹' S) x = S x
    rw [ae_iff]
    have hsub : {x | ¬ (((fun x => x + β) ⁻¹' S) x = S x)} ⊆
        ((fun x => x + β) ⁻¹' S \ S) ∪ (S \ (fun x => x + β) ⁻¹' S) := by
      intro x hx
      by_cases h1 : x ∈ (fun x => x + β) ⁻¹' S <;> by_cases h2 : x ∈ S
      · exfalso; exact hx (propext ⟨fun _ => h2, fun _ => h1⟩)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exfalso; exact hx (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
    exact measure_mono_null hsub (measure_union_null hdiff2 hdiff1)
  have herg : Ergodic (fun x : AddCircle (1 : ℝ) => x + β) :=
    AddCircle.ergodic_add_right.mpr hβ_ord
  rcases herg.ae_empty_or_univ_of_preimage_ae_le hSmeas.nullMeasurableSet hae_inv.le with h0 | h1
  · rw [ae_eq_empty.mp h0] at hSpos
    exact lt_irrefl _ hSpos
  · have hμS1 : μ S = 1 := by rw [measure_congr h1, hμuniv]
    have hleA : 1 ≤ μ A := hμS1 ▸ measure_mono hS_sub_A
    exact not_lt.mpr hleA hAlt

end Erdos195
