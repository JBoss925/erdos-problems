module

public import Erdos273.Basic
public import Erdos273.BBMSTData
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity

/-!
# Exact Finite-Rational BBMST Distortion Method & World-Record Obstructions for Erdős #273

This module provides:
1. **Exact Finite-Rational BBMST Distortion Theorem** (Balister–Bollobás–Morris–Sahasrabudhe–Tiba,
   *Inventiones Mathematicae* 2022, Theorems 3.1–3.2):
   Constructs the distorted probability measure `prob` inductively over a finite product space
   `Space ms ≅ ∏ j, Fin (p_j ^ e_j)` using purely rational arithmetic (`ℚ`), proves the exact
   stage-wise cylinder bound (`sum_prob_box_le`), the first+second moment BBMST non-covering
   criterion (`bbmst_covering_lower_bound`), and the **Infinite-Tail Union-Bound Lemma**.
2. **Parity-Conserved BBMST & Branch-and-Bound Tree Engine** for Erdős Problem #273.
3. **Three Machine-Checked Landmark Obstruction Theorems** (zero `sorry`, zero `native_decide`):
   - `erdos273_max_prime_gt_947` (World Record: every solution uses a prime `p > 947`, i.e. `p ≥ 953`)
   - `no_erdos273_seven_smooth` (No solution can have all `p - 1` be `7`-smooth)
   - `omega_lcm_ge_five` (Every solution has `ω(lcm_i (p_i - 1)) ≥ 5`)
-/

@[expose] public section

open Pointwise

namespace Erdos273
namespace BBMST

/-! ## Section 1: Abstract Finite-Rational BBMST Distortion Theorem -/

/-- Finite product space `Fin m₀ × Fin m₁ × ... × Unit`, ordered with the newest stage at the head
so that inductive measure extensions require no dependent-type casts. -/
def Space : List ℕ → Type
  | [] => Unit
  | m :: ms => Fin m × Space ms

instance instFintypeSpace : (ms : List ℕ) → Fintype (Space ms)
  | [] => inferInstanceAs (Fintype Unit)
  | m :: ms => @instFintypeProd (Fin m) (Space ms) inferInstance (instFintypeSpace ms)

instance instDecidableEqSpace : (ms : List ℕ) → DecidableEq (Space ms)
  | [] => inferInstanceAs (DecidableEq Unit)
  | m :: ms => @instDecidableEqProd (Fin m) (Space ms) inferInstance (instDecidableEqSpace ms)

/-- A cylinder/box predicate on `Space ms`. `none` at a coordinate means unconstrained (`Set.univ`),
incurring distortion factor `1` rather than `(1 - δ)⁻¹`. -/
def Box : List ℕ → Type
  | [] => Unit
  | m :: ms => Option (Fin m → Bool) × Box ms

/-- Membership test for a `Box`. -/
def memBox : {ms : List ℕ} → Box ms → Space ms → Bool
  | [], (), () => true
  | _ :: _, (none, b), (_, y) => memBox b y
  | _ :: _, (some P, b), (z, y) => P z && memBox b y

/-- Coordinate-wise intersection of two boxes. -/
def interBox : {ms : List ℕ} → Box ms → Box ms → Box ms
  | [], (), () => ()
  | _ :: _, (none, b₁), (o₂, b₂) => (o₂, interBox b₁ b₂)
  | _ :: _, (some P₁, b₁), (none, b₂) => (some P₁, interBox b₁ b₂)
  | _ :: _, (some P₁, b₁), (some P₂, b₂) => (some (fun z => P₁ z && P₂ z), interBox b₁ b₂)

theorem memBox_interBox : ∀ {ms : List ℕ} (b₁ b₂ : Box ms) (x : Space ms),
    memBox (interBox b₁ b₂) x = (memBox b₁ x && memBox b₂ x)
  | [], (), (), () => rfl
  | _ :: _, (none, b₁), (none, b₂), (_, y) => memBox_interBox b₁ b₂ y
  | _ :: _, (none, b₁), (some P₂, b₂), (z, y) => by
      simp only [interBox, memBox, memBox_interBox b₁ b₂ y]
      cases P₂ z <;> simp
  | _ :: _, (some P₁, b₁), (none, b₂), (z, y) => by
      simp only [interBox, memBox, memBox_interBox b₁ b₂ y]
      cases P₁ z <;> simp
  | _ :: _, (some P₁, b₁), (some P₂, b₂), (z, y) => by
      simp only [interBox, memBox, memBox_interBox b₁ b₂ y]
      cases P₁ z <;> cases P₂ z <;> simp

/-- An inductive chain of BBMST distortion stages on `Space ms`. -/
inductive DistortChain : List ℕ → Type
  | nil : DistortChain []
  | cons {ms : List ℕ} (m : ℕ) (hm : 0 < m) (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
      (bad : Space ms → Fin m → Bool) (rest : DistortChain ms) : DistortChain (m :: ms)

/-- Conditional uniform density `α(y) ∈ [0, 1] ∩ ℚ` of the bad set on fiber `y`. -/
def alpha {ms : List ℕ} {m : ℕ} (bad : Space ms → Fin m → Bool) (y : Space ms) : ℚ :=
  ((Finset.univ.filter (fun z : Fin m => bad y z = true)).card : ℚ) / (m : ℚ)

theorem alpha_nonneg {ms : List ℕ} {m : ℕ} (bad : Space ms → Fin m → Bool) (y : Space ms) :
    0 ≤ alpha bad y := by
  unfold alpha
  positivity

theorem alpha_le_one {ms : List ℕ} {m : ℕ} (hm : 0 < m)
    (bad : Space ms → Fin m → Bool) (y : Space ms) :
    alpha bad y ≤ 1 := by
  unfold alpha
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  rw [div_le_one hmQ]
  have hcard : (Finset.univ.filter (fun z : Fin m => bad y z = true)).card ≤ m := by
    calc (Finset.univ.filter (fun z : Fin m => bad y z = true)).card
        ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := Fintype.card_fin m
  exact_mod_cast hcard

/-- Single-stage BBMST distorted transition kernel `w(y, z)` on fiber `Fin m`. -/
def transW {ms : List ℕ} {m : ℕ} (δ : ℚ) (bad : Space ms → Fin m → Bool)
    (y : Space ms) (z : Fin m) : ℚ :=
  if alpha bad y ≤ δ then
    if bad y z then 0 else 1 / ((1 - alpha bad y) * (m : ℚ))
  else
    if bad y z then (alpha bad y - δ) / (alpha bad y * (1 - δ) * (m : ℚ))
    else 1 / ((1 - δ) * (m : ℚ))

theorem transW_nonneg {ms : List ℕ} {m : ℕ} (hm : 0 < m) {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (bad : Space ms → Fin m → Bool) (y : Space ms) (z : Fin m) :
    0 ≤ transW δ bad y z := by
  unfold transW
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  by_cases h1 : alpha bad y ≤ δ
  · simp only [h1, ↓reduceIte]
    by_cases h2 : bad y z = true
    · simp [h2]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have h1a : 0 < 1 - alpha bad y := by linarith
      positivity
  · simp only [h1, ↓reduceIte]
    have h1d : 0 < 1 - δ := by linarith
    have ha : 0 < alpha bad y := by linarith
    have had : 0 ≤ alpha bad y - δ := by linarith
    by_cases h2 : bad y z = true
    · simp only [h2, ↓reduceIte]
      positivity
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      positivity

theorem transW_le {ms : List ℕ} {m : ℕ} (hm : 0 < m) {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (bad : Space ms → Fin m → Bool) (y : Space ms) (z : Fin m) :
    transW δ bad y z ≤ 1 / ((1 - δ) * (m : ℚ)) := by
  unfold transW
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have h1d : 0 < 1 - δ := by linarith
  by_cases h1 : alpha bad y ≤ δ
  · simp only [h1, ↓reduceIte]
    by_cases h2 : bad y z = true
    · simp only [h2, ↓reduceIte]
      positivity
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have h1a : 0 < 1 - alpha bad y := by linarith
      have hden : (1 - δ) * (m : ℚ) ≤ (1 - alpha bad y) * (m : ℚ) := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hden
  · simp only [h1, ↓reduceIte]
    have ha : 0 < alpha bad y := by linarith
    by_cases h2 : bad y z = true
    · simp only [h2, ↓reduceIte]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdm : 0 < (1 - δ) * (m : ℚ) := mul_pos h1d hmQ
      nlinarith
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact le_rfl

theorem sum_transW {ms : List ℕ} {m : ℕ} (hm : 0 < m) {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (bad : Space ms → Fin m → Bool) (y : Space ms) :
    ∑ z : Fin m, transW δ bad y z = 1 := by
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hm0 : (m : ℚ) ≠ 0 := ne_of_gt hmQ
  have h1d : 0 < 1 - δ := by linarith
  have h1d0 : 1 - δ ≠ 0 := ne_of_gt h1d
  set F := Finset.univ.filter (fun z : Fin m => bad y z = true)
  set G := Finset.univ.filter (fun z : Fin m => ¬ (bad y z = true))
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
    (fun z => bad y z = true) (fun z => transW δ bad y z)).symm
  rw [hsplit]
  have hcard_sum : F.card + G.card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun z => bad y z = true)
    simpa [F, G, Fintype.card_fin] using h
  have hcardQ : (F.card : ℚ) + (G.card : ℚ) = (m : ℚ) := by exact_mod_cast hcard_sum
  have ha_def : alpha bad y = (F.card : ℚ) / (m : ℚ) := rfl
  have hG_div : (G.card : ℚ) / (m : ℚ) = 1 - alpha bad y := by
    rw [ha_def]
    field_simp
    linarith
  by_cases hle : alpha bad y ≤ δ
  · have h1a : 1 - alpha bad y ≠ 0 := by linarith
    have hF : ∑ z ∈ F, transW δ bad y z = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      have hbz : bad y z = true := (Finset.mem_filter.mp hz).2
      simp [transW, hle, hbz]
    have hG : ∑ z ∈ G, transW δ bad y z = (G.card : ℚ) * (1 / ((1 - alpha bad y) * (m : ℚ))) := by
      calc ∑ z ∈ G, transW δ bad y z
          = ∑ _z ∈ G, (1 / ((1 - alpha bad y) * (m : ℚ))) := by
              apply Finset.sum_congr rfl
              intro z hz
              have hbz : bad y z = false := by
                have := (Finset.mem_filter.mp hz).2
                cases h : bad y z <;> simp_all
              simp [transW, hle, hbz]
        _ = (G.card : ℚ) * (1 / ((1 - alpha bad y) * (m : ℚ))) := by simp
    rw [hF, hG, zero_add]
    have hGq : (G.card : ℚ) = (1 - alpha bad y) * (m : ℚ) := by
      have := congrArg (· * (m : ℚ)) hG_div
      field_simp at this
      linarith
    rw [hGq]
    field_simp
  · have ha_pos : 0 < alpha bad y := by linarith
    have ha0 : alpha bad y ≠ 0 := ne_of_gt ha_pos
    have hF : ∑ z ∈ F, transW δ bad y z =
        (F.card : ℚ) * ((alpha bad y - δ) / (alpha bad y * (1 - δ) * (m : ℚ))) := by
      calc ∑ z ∈ F, transW δ bad y z
          = ∑ _z ∈ F, ((alpha bad y - δ) / (alpha bad y * (1 - δ) * (m : ℚ))) := by
              apply Finset.sum_congr rfl
              intro z hz
              have hbz : bad y z = true := (Finset.mem_filter.mp hz).2
              simp [transW, hle, hbz]
        _ = (F.card : ℚ) * ((alpha bad y - δ) / (alpha bad y * (1 - δ) * (m : ℚ))) := by simp
    have hG : ∑ z ∈ G, transW δ bad y z = (G.card : ℚ) * (1 / ((1 - δ) * (m : ℚ))) := by
      calc ∑ z ∈ G, transW δ bad y z
          = ∑ _z ∈ G, (1 / ((1 - δ) * (m : ℚ))) := by
              apply Finset.sum_congr rfl
              intro z hz
              have hbz : bad y z = false := by
                have := (Finset.mem_filter.mp hz).2
                cases h : bad y z <;> simp_all
              simp [transW, hle, hbz]
        _ = (G.card : ℚ) * (1 / ((1 - δ) * (m : ℚ))) := by simp
    rw [hF, hG]
    have hFq : (F.card : ℚ) = alpha bad y * (m : ℚ) := by
      rw [ha_def]; field_simp
    have hGq : (G.card : ℚ) = (1 - alpha bad y) * (m : ℚ) := by
      have := congrArg (· * (m : ℚ)) hG_div
      field_simp at this
      linarith
    rw [hFq, hGq]
    field_simp
    ring

theorem sum_transW_bad {ms : List ℕ} {m : ℕ} (hm : 0 < m) {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (bad : Space ms → Fin m → Bool) (y : Space ms) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin m => bad y z = true), transW δ bad y z =
      if alpha bad y ≤ δ then 0 else (alpha bad y - δ) / (1 - δ) := by
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hm0 : (m : ℚ) ≠ 0 := ne_of_gt hmQ
  have h1d0 : 1 - δ ≠ 0 := by linarith
  set F := Finset.univ.filter (fun z : Fin m => bad y z = true)
  by_cases hle : alpha bad y ≤ δ
  · simp only [hle, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro z hz
    have hbz : bad y z = true := (Finset.mem_filter.mp hz).2
    simp [transW, hle, hbz]
  · simp only [hle, ↓reduceIte]
    have ha0 : alpha bad y ≠ 0 := by linarith
    have hF : ∑ z ∈ F, transW δ bad y z =
        (F.card : ℚ) * ((alpha bad y - δ) / (alpha bad y * (1 - δ) * (m : ℚ))) := by
      calc ∑ z ∈ F, transW δ bad y z
          = ∑ _z ∈ F, ((alpha bad y - δ) / (alpha bad y * (1 - δ) * (m : ℚ))) := by
              apply Finset.sum_congr rfl
              intro z hz
              have hbz : bad y z = true := (Finset.mem_filter.mp hz).2
              simp [transW, hle, hbz]
        _ = (F.card : ℚ) * ((alpha bad y - δ) / (alpha bad y * (1 - δ) * (m : ℚ))) := by simp
    rw [hF]
    have ha_def : alpha bad y = (F.card : ℚ) / (m : ℚ) := rfl
    have hFq : (F.card : ℚ) = alpha bad y * (m : ℚ) := by
      rw [ha_def]; field_simp
    rw [hFq]
    field_simp

theorem sum_transW_bad_le_alpha {ms : List ℕ} {m : ℕ} (hm : 0 < m)
    {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (bad : Space ms → Fin m → Bool) (y : Space ms) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin m => bad y z = true), transW δ bad y z ≤
      alpha bad y := by
  rw [sum_transW_bad hm hδ0 hδ1 bad y]
  have ha0 : 0 ≤ alpha bad y := alpha_nonneg bad y
  have ha1 : alpha bad y ≤ 1 := alpha_le_one hm bad y
  split_ifs with hle
  · exact ha0
  · have h1d : 0 < 1 - δ := by linarith
    rw [div_le_iff₀ h1d]
    nlinarith

theorem sum_transW_bad_le_sq {ms : List ℕ} {m : ℕ} (hm : 0 < m)
    {δ : ℚ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (bad : Space ms → Fin m → Bool) (y : Space ms) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin m => bad y z = true), transW δ bad y z ≤
      (alpha bad y) ^ 2 / (4 * δ * (1 - δ)) := by
  rw [sum_transW_bad hm (le_of_lt hδ0) hδ1 bad y]
  have h1d : 0 < 1 - δ := by linarith
  split_ifs with hle
  · positivity
  · rw [div_le_div_iff₀ h1d (by positivity)]
    nlinarith [sq_nonneg (alpha bad y - 2 * δ)]

/-- The inductively constructed BBMST distorted probability measure on `Space ms`. -/
def prob : {ms : List ℕ} → DistortChain ms → Space ms → ℚ
  | [], .nil, () => 1
  | _ :: _, .cons _ _ δ _ _ bad rest, (z, y) => prob rest y * transW δ bad y z

theorem prob_nonneg : ∀ {ms : List ℕ} (ch : DistortChain ms) (x : Space ms), 0 ≤ prob ch x
  | [], .nil, () => by simp [prob]
  | _ :: _, .cons _ hm _ hδ0 hδ1 bad rest, (z, y) => by
      simp only [prob]
      exact mul_nonneg (prob_nonneg rest y) (transW_nonneg hm hδ0 hδ1 bad y z)

theorem sum_prob : ∀ {ms : List ℕ} (ch : DistortChain ms), ∑ x : Space ms, prob ch x = 1
  | [], .nil => by
      change ∑ _x : Unit, (1 : ℚ) = 1
      simp
  | m :: ms, .cons _ hm δ hδ0 hδ1 bad rest => by
      change ∑ p : Fin m × Space ms, prob rest p.2 * transW δ bad p.2 p.1 = 1
      rw [Fintype.sum_prod_type_right]
      simp_rw [← Finset.mul_sum, sum_transW hm hδ0 hδ1 bad, mul_one]
      exact sum_prob rest

/-- Stage-wise upper bound on the `prob ch`-measure of a cylinder `Box`.
Unconstrained (`none`) coordinates contribute factor `1`; constrained coordinates `some P`
contribute `(|P| / m) * (1 - δ)⁻¹`. -/
def boxBound : {ms : List ℕ} → DistortChain ms → Box ms → ℚ
  | [], .nil, () => 1
  | _ :: _, .cons _ _ _ _ _ _ rest, (none, b) => boxBound rest b
  | m :: _, .cons _ _ δ _ _ _ rest, (some P, b) =>
      ((Finset.univ.filter (fun z : Fin m => P z = true)).card : ℚ) / ((1 - δ) * (m : ℚ)) *
      boxBound rest b

theorem boxBound_nonneg : ∀ {ms : List ℕ} (ch : DistortChain ms) (b : Box ms),
    0 ≤ boxBound ch b
  | [], .nil, () => by simp [boxBound]
  | _ :: _, .cons _ _ _ _ _ _ rest, (none, b) => boxBound_nonneg rest b
  | m :: _, .cons _ hm δ _ hδ1 _ rest, (some P, b) => by
      simp only [boxBound]
      have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      have h1d : 0 < 1 - δ := by linarith
      exact mul_nonneg (by positivity) (boxBound_nonneg rest b)

/-- **BBMST Cylinder Bound Lemma**: For every cylinder `b : Box ms`,
`P_ch(b) ≤ boxBound ch b`. -/
theorem sum_prob_box_le : ∀ {ms : List ℕ} (ch : DistortChain ms) (b : Box ms),
    ∑ x ∈ Finset.univ.filter (fun x : Space ms => memBox b x = true), prob ch x ≤
      boxBound ch b
  | [], .nil, () => by
      change ∑ _x ∈ Finset.univ.filter (fun _ : Unit => true = true), (1 : ℚ) ≤ 1
      simp
  | m :: ms, .cons _ hm δ hδ0 hδ1 bad rest, (none, b) => by
      have hrew : ∑ x ∈ Finset.univ.filter
              (fun x : Space (m :: ms) => memBox (ms := m :: ms) (none, b) x = true),
            prob (.cons m hm δ hδ0 hδ1 bad rest) x =
          ∑ y ∈ Finset.univ.filter (fun y : Space ms => memBox b y = true),
            prob rest y * (∑ z : Fin m, transW δ bad y z) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        change ∑ p : Fin m × Space ms,
            (if memBox b p.2 = true then prob rest p.2 * transW δ bad p.2 p.1 else 0) = _
        rw [Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : memBox b y = true
        · simp [hy, Finset.mul_sum]
        · simp [hy]
      rw [hrew]
      simp_rw [sum_transW hm hδ0 hδ1 bad, mul_one]
      exact sum_prob_box_le rest b
  | m :: ms, .cons _ hm δ hδ0 hδ1 bad rest, (some P, b) => by
      have hrew : ∑ x ∈ Finset.univ.filter
              (fun x : Space (m :: ms) => memBox (ms := m :: ms) (some P, b) x = true),
            prob (.cons m hm δ hδ0 hδ1 bad rest) x =
          ∑ y ∈ Finset.univ.filter (fun y : Space ms => memBox b y = true),
            prob rest y *
              (∑ z ∈ Finset.univ.filter (fun z : Fin m => P z = true), transW δ bad y z) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        change ∑ p : Fin m × Space ms,
            (if (P p.1 && memBox b p.2) = true then prob rest p.2 * transW δ bad p.2 p.1 else 0) = _
        rw [Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : memBox b y = true
        · simp only [hy, Bool.and_true, ↓reduceIte, Finset.sum_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          split_ifs <;> simp
        · simp [hy]
      rw [hrew]
      set factor : ℚ :=
        ((Finset.univ.filter (fun z : Fin m => P z = true)).card : ℚ) / ((1 - δ) * (m : ℚ))
      have hfactor_nn : 0 ≤ factor := by
        have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
        have h1d : 0 < 1 - δ := by linarith
        positivity
      have hstep : ∑ y ∈ Finset.univ.filter (fun y : Space ms => memBox b y = true),
            prob rest y *
              (∑ z ∈ Finset.univ.filter (fun z : Fin m => P z = true), transW δ bad y z) ≤
          ∑ y ∈ Finset.univ.filter (fun y : Space ms => memBox b y = true),
            prob rest y * factor := by
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (prob_nonneg rest y)
        calc ∑ z ∈ Finset.univ.filter (fun z : Fin m => P z = true), transW δ bad y z
            ≤ ∑ _z ∈ Finset.univ.filter (fun z : Fin m => P z = true),
                (1 / ((1 - δ) * (m : ℚ))) :=
              Finset.sum_le_sum (fun z _ => transW_le hm hδ0 hδ1 bad y z)
          _ = factor := by
              simp only [Finset.sum_const, nsmul_eq_mul, factor, div_eq_mul_inv, one_mul]
      calc _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Space ms => memBox b y = true),
                prob rest y * factor := hstep
        _ = (∑ y ∈ Finset.univ.filter (fun y : Space ms => memBox b y = true),
                prob rest y) * factor := (Finset.sum_mul _ _ _).symm
        _ ≤ boxBound rest b * factor :=
              mul_le_mul_of_nonneg_right (sum_prob_box_le rest b) hfactor_nn
        _ = boxBound (.cons m hm δ hδ0 hδ1 bad rest) (some P, b) := by
              simp [boxBound, factor, mul_comm]

/-- Whether `x : Space ms` hits the bad set at any stage of `ch`. -/
def inAnyBad : {ms : List ℕ} → DistortChain ms → Space ms → Bool
  | [], .nil, () => false
  | _ :: _, .cons _ _ _ _ _ bad rest, (z, y) => bad y z || inAnyBad rest y

/-- Inductive BBMST first+second moment bound on `P_ch(inAnyBad ch)`. -/
def stageBound : {ms : List ℕ} → DistortChain ms → ℚ
  | [], .nil => 0
  | _ :: _, .cons _ _ δ _ _ bad rest =>
      let m1 := ∑ y, prob rest y * alpha bad y
      let m2 := ∑ y, prob rest y * (alpha bad y) ^ 2
      (if δ = 0 then m1 else min m1 (m2 / (4 * δ * (1 - δ)))) + stageBound rest

/-- **BBMST Inductive Union Bound**: `P_ch(inAnyBad ch) ≤ stageBound ch`. -/
theorem sum_prob_inAnyBad_le : ∀ {ms : List ℕ} (ch : DistortChain ms),
    ∑ x ∈ Finset.univ.filter (fun x : Space ms => inAnyBad ch x = true), prob ch x ≤
      stageBound ch
  | [], .nil => by
      change ∑ _x ∈ Finset.univ.filter (fun _ : Unit => false = true), (1 : ℚ) ≤ 0
      simp
  | m :: ms, .cons _ hm δ hδ0 hδ1 bad rest => by
      have hle_split :
          ∑ x ∈ Finset.univ.filter (fun x : Space (m :: ms) =>
              inAnyBad (.cons m hm δ hδ0 hδ1 bad rest) x = true),
            prob (.cons m hm δ hδ0 hδ1 bad rest) x ≤
          (∑ x ∈ Finset.univ.filter (fun x : Fin m × Space ms => bad x.2 x.1 = true),
            prob rest x.2 * transW δ bad x.2 x.1) +
          (∑ x ∈ Finset.univ.filter (fun x : Fin m × Space ms => inAnyBad rest x.2 = true),
            prob rest x.2 * transW δ bad x.2 x.1) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        rintro ⟨z, y⟩ _
        have hnn : 0 ≤ prob rest y * transW δ bad y z :=
          mul_nonneg (prob_nonneg rest y) (transW_nonneg hm hδ0 hδ1 bad y z)
        simp only [inAnyBad, prob, Bool.or_eq_true]
        cases bad y z <;> cases inAnyBad rest y <;> simp [hnn]
      have hcur :
          ∑ x ∈ Finset.univ.filter (fun x : Fin m × Space ms => bad x.2 x.1 = true),
            prob rest x.2 * transW δ bad x.2 x.1 =
          ∑ y : Space ms, prob rest y *
            (∑ z ∈ Finset.univ.filter (fun z : Fin m => bad y z = true), transW δ bad y z) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> simp
      have hprev :
          ∑ x ∈ Finset.univ.filter (fun x : Fin m × Space ms => inAnyBad rest x.2 = true),
            prob rest x.2 * transW δ bad x.2 x.1 =
          ∑ y ∈ Finset.univ.filter (fun y : Space ms => inAnyBad rest y = true),
            prob rest y := by
        rw [Finset.sum_filter, Fintype.sum_prod_type_right, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : inAnyBad rest y = true
        · simp [hy, ← Finset.mul_sum, sum_transW hm hδ0 hδ1 bad]
        · simp [hy]
      have hterm1 :
          ∑ y : Space ms, prob rest y *
            (∑ z ∈ Finset.univ.filter (fun z : Fin m => bad y z = true), transW δ bad y z) ≤
          ∑ y : Space ms, prob rest y * alpha bad y := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (sum_transW_bad_le_alpha hm hδ0 hδ1 bad y)
          (prob_nonneg rest y)
      have hstage :
          ∑ y : Space ms, prob rest y *
            (∑ z ∈ Finset.univ.filter (fun z : Fin m => bad y z = true), transW δ bad y z) ≤
          if δ = 0 then ∑ y, prob rest y * alpha bad y
          else min (∑ y, prob rest y * alpha bad y)
            ((∑ y, prob rest y * (alpha bad y) ^ 2) / (4 * δ * (1 - δ))) := by
        split_ifs with hδeq
        · exact hterm1
        · apply le_min hterm1
          have hδpos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδeq)
          calc ∑ y : Space ms, prob rest y *
                (∑ z ∈ Finset.univ.filter (fun z : Fin m => bad y z = true), transW δ bad y z)
              ≤ ∑ y : Space ms, prob rest y * ((alpha bad y) ^ 2 / (4 * δ * (1 - δ))) := by
                apply Finset.sum_le_sum
                intro y _
                exact mul_le_mul_of_nonneg_left (sum_transW_bad_le_sq hm hδpos hδ1 bad y)
                  (prob_nonneg rest y)
            _ = (∑ y : Space ms, prob rest y * (alpha bad y) ^ 2) / (4 * δ * (1 - δ)) := by
                rw [Finset.sum_div]
                apply Finset.sum_congr rfl
                intro y _
                ring
      calc _ ≤ _ := hle_split
        _ = _ + _ := by rw [hcur, hprev]
        _ ≤ _ := add_le_add hstage (sum_prob_inAnyBad_le rest)

/-- **Abstract BBMST Non-Covering Criterion with Infinite-Tail Union Bound**:
If every point `x : Space ms` is covered either by `inAnyBad ch` or by at least one tail box
`tailBox i` (`i ∈ tailIdx`), then `1 ≤ stageBound ch + ∑ i ∈ tailIdx, boxBound ch (tailBox i)`. -/
theorem prob_cover_union_bound {ms : List ℕ} {ι : Type*} (ch : DistortChain ms)
    (tailIdx : Finset ι) (tailBox : ι → Box ms)
    (hcover : ∀ x : Space ms, inAnyBad ch x = true ∨ ∃ i ∈ tailIdx, memBox (tailBox i) x = true) :
    1 ≤ stageBound ch + ∑ i ∈ tailIdx, boxBound ch (tailBox i) := by
  have h1 : (1 : ℚ) = ∑ x : Space ms, prob ch x := (sum_prob ch).symm
  have hle : ∑ x : Space ms, prob ch x ≤
      (∑ x ∈ Finset.univ.filter (fun x : Space ms => inAnyBad ch x = true), prob ch x) +
      ∑ i ∈ tailIdx,
        ∑ x ∈ Finset.univ.filter (fun x : Space ms => memBox (tailBox i) x = true), prob ch x := by
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have hnn := prob_nonneg ch x
    rcases hcover x with hbad | ⟨i, hi, hbox⟩
    · simp only [hbad, ↓reduceIte]
      have htail_nn : 0 ≤ ∑ j ∈ tailIdx, if memBox (tailBox j) x = true then prob ch x else 0 :=
        Finset.sum_nonneg (fun j _ => by split_ifs <;> linarith)
      linarith
    · have hbad_nn : 0 ≤ if inAnyBad ch x = true then prob ch x else 0 := by
        split_ifs <;> linarith
      have hsingle : prob ch x ≤
          ∑ j ∈ tailIdx, if memBox (tailBox j) x = true then prob ch x else 0 := by
        calc prob ch x
            = (if memBox (tailBox i) x = true then prob ch x else 0) := by simp [hbox]
          _ ≤ ∑ j ∈ tailIdx, if memBox (tailBox j) x = true then prob ch x else 0 :=
              Finset.single_le_sum
                (f := fun j => if memBox (tailBox j) x = true then prob ch x else 0)
                (fun j _ => by split_ifs <;> linarith) hi
      linarith
  calc (1 : ℚ) = ∑ x : Space ms, prob ch x := h1
    _ ≤ _ := hle
    _ ≤ stageBound ch + ∑ i ∈ tailIdx, boxBound ch (tailBox i) :=
        add_le_add (sum_prob_inAnyBad_le ch)
          (Finset.sum_le_sum (fun i _ => sum_prob_box_le ch (tailBox i)))

/-! ## Section 2: Arithmetic Specialization to Covering Systems of `ℤ` -/

/-- An integer `z : ℤ` matches `x : Space ms` if `z ≡ x_j (mod m_j)` at every coordinate. -/
def MatchesSpace : (ms : List ℕ) → Space ms → ℤ → Prop
  | [], (), _ => True
  | m :: ms, (a, y), z => (m : ℤ) ∣ (z - (a.val : ℤ)) ∧ MatchesSpace ms y z

private theorem coprime_list_prod : ∀ {m : ℕ} {ms : List ℕ},
    (∀ m' ∈ ms, Nat.Coprime m m') → Nat.Coprime m ms.prod
  | _, [], _ => Nat.coprime_one_right _
  | _, m' :: ms, h => by
      simp only [List.prod_cons]
      exact (h m' List.mem_cons_self).mul_right
        (coprime_list_prod (fun k hk => h k (List.mem_cons_of_mem _ hk)))

private theorem matchesSpace_of_modEq : ∀ (ms : List ℕ) (y : Space ms) (z₀ z : ℕ),
    z ≡ z₀ [MOD ms.prod] → MatchesSpace ms y (z₀ : ℤ) → MatchesSpace ms y (z : ℤ)
  | [], (), _, _, _, _ => trivial
  | m :: ms, (a, y), z₀, z, hmod, ⟨hdvd, hrest⟩ => by
      simp only [List.prod_cons] at hmod
      have hm_mod : z ≡ z₀ [MOD m] := hmod.of_dvd (dvd_mul_right m ms.prod)
      have hms_mod : z ≡ z₀ [MOD ms.prod] := hmod.of_dvd (dvd_mul_left ms.prod m)
      have hsub : (m : ℤ) ∣ ((z : ℤ) - (z₀ : ℤ)) := Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hm_mod).symm
      refine ⟨?_, matchesSpace_of_modEq ms y z₀ z hms_mod hrest⟩
      have hsum := dvd_add hsub hdvd
      simpa [sub_add_sub_cancel] using hsum

/-- Chinese Remainder Theorem lifting for `Space ms` with pairwise coprime positive moduli. -/
theorem exists_nat_matchesSpace : ∀ (ms : List ℕ),
    ms.Pairwise Nat.Coprime → ∀ x : Space ms, ∃ z : ℕ, MatchesSpace ms x (z : ℤ)
  | [], _, () => ⟨0, trivial⟩
  | m :: ms, hpw, (a, y) => by
      rw [List.pairwise_cons] at hpw
      obtain ⟨z₀, hz₀⟩ := exists_nat_matchesSpace ms hpw.2 y
      have hcop : Nat.Coprime m ms.prod := coprime_list_prod hpw.1
      let res := Nat.chineseRemainder hcop a.val z₀
      refine ⟨res.val, ?_, matchesSpace_of_modEq ms y z₀ res.val res.property.2 hz₀⟩
      exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr res.property.1).symm

/-- Congruence predicate on `Fin (p ^ e)` testing `(p ^ a : ℤ) ∣ (z - r)`. -/
def congPred (p a : ℕ) (r : ℤ) (e : ℕ) (z : Fin (p ^ e)) : Bool :=
  decide (((p ^ a : ℕ) : ℤ) ∣ ((z.val : ℤ) - r))

theorem card_congPred_eq (p e a : ℕ) (hp : 0 < p) (ha : a ≤ e) (r : ℤ) :
    (Finset.univ.filter (fun z : Fin (p ^ e) => congPred p a r e z = true)).card =
      p ^ (e - a) := by
  set q := p ^ a
  set t := p ^ (e - a)
  have hq_pos : 0 < q := pow_pos hp a
  have hqt : q * t = p ^ e := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
  set r₀ : ℕ := (r % (q : ℤ)).toNat
  have hr₀_lt : r₀ < q := by
    have h1 : 0 ≤ r % (q : ℤ) := Int.emod_nonneg r (ne_of_gt hqZ_pos)
    have h2 : r % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos r hqZ_pos
    omega
  have hr₀_eq : (r₀ : ℤ) = r % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r (ne_of_gt hqZ_pos))
  have hr₀_dvd : (q : ℤ) ∣ ((r₀ : ℤ) - r) := by
    rw [hr₀_eq]
    refine ⟨-(r / (q : ℤ)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod r (q : ℤ)
    linarith
  let f : Fin t → Fin (p ^ e) := fun k =>
    ⟨r₀ + k.val * q, by
      have hk : k.val + 1 ≤ t := k.isLt
      calc r₀ + k.val * q < q + k.val * q := by omega
        _ = (k.val + 1) * q := by ring
        _ ≤ t * q := Nat.mul_le_mul_right q hk
        _ = p ^ e := by rw [mul_comm, hqt]⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hval : r₀ + k₁.val * q = r₀ + k₂.val * q := congrArg Fin.val h
    have hmul : k₁.val * q = k₂.val * q := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos hmul)
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun z : Fin (p ^ e) => congPred p a r e z = true) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, congPred,
      decide_eq_true_eq]
    constructor
    · rintro ⟨k, rfl⟩
      show (q : ℤ) ∣ ((r₀ + k.val * q : ℕ) : ℤ) - r
      push_cast
      have h1 : (q : ℤ) ∣ ((k.val : ℤ) * (q : ℤ)) := dvd_mul_left (q : ℤ) (k.val : ℤ)
      have h2 := dvd_add hr₀_dvd h1
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h2
    · intro hdvd
      have hdvd' : (q : ℤ) ∣ ((z.val : ℤ) - r) := hdvd
      have hsub : (q : ℤ) ∣ ((z.val : ℤ) - (r₀ : ℤ)) := by
        have := dvd_sub hdvd' hr₀_dvd
        simpa [sub_sub_sub_cancel_right] using this
      have hmod : z.val % q = r₀ := by
        have hmeq : (r₀ : ℤ) % (q : ℤ) = (z.val : ℤ) % (q : ℤ) :=
          Int.modEq_iff_dvd.mpr hsub
        have h1 : ((z.val % q : ℕ) : ℤ) = (z.val : ℤ) % (q : ℤ) := by norm_cast
        have h2 : ((r₀ % q : ℕ) : ℤ) = (r₀ : ℤ) % (q : ℤ) := by norm_cast
        have h3 : z.val % q = r₀ % q := by omega
        rwa [Nat.mod_eq_of_lt hr₀_lt] at h3
      have hk_lt : z.val / q < t := by
        have hz_lt : z.val < q * t := by rw [hqt]; exact z.isLt
        exact Nat.div_lt_of_lt_mul hz_lt
      refine ⟨⟨z.val / q, hk_lt⟩, Fin.ext ?_⟩
      change r₀ + (z.val / q) * q = z.val
      have hda := Nat.div_add_mod z.val q
      rw [hmod] at hda
      linarith
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

theorem card_inter_congPred_le (p e a₁ a₂ : ℕ) (hp : 0 < p) (ha₁ : a₁ ≤ e) (ha₂ : a₂ ≤ e)
    (r₁ r₂ : ℤ) :
    (Finset.univ.filter (fun z : Fin (p ^ e) =>
      (congPred p a₁ r₁ e z && congPred p a₂ r₂ e z) = true)).card ≤ p ^ (e - max a₁ a₂) := by
  rcases le_total a₁ a₂ with hle | hle
  · rw [max_eq_right hle, ← card_congPred_eq p e a₂ hp ha₂ r₂]
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hz ⊢
    exact hz.2
  · rw [max_eq_left hle, ← card_congPred_eq p e a₁ hp ha₁ r₁]
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hz ⊢
    exact hz.1

/-- List of prime-power moduli `[p₀ ^ exps p₀, ...]`. -/
abbrev modsOf (ps : List ℕ) (exps : ℕ → ℕ) : List ℕ :=
  ps.map (fun p => p ^ exps p)

/-- Smoothness predicate: `m > 0` and every prime factor of `m` lies in `ps`. -/
def IsSmooth (ps : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ ∀ q, q.Prime → q ∣ m → q ∈ ps

/-- Product of `(1 - δ p)⁻¹` over all `p ∈ ps` dividing `m`. -/
def nuList : List ℕ → (ℕ → ℚ) → ℕ → ℚ
  | [], _, _ => 1
  | p :: ps, δ, m => (if p ∣ m then 1 / (1 - δ p) else 1) * nuList ps δ m

/-- Product of `(1 - δ p)⁻¹` over all `p ∈ ps`. -/
def nuMaxList : List ℕ → (ℕ → ℚ) → ℚ
  | [], _ => 1
  | p :: ps, δ => (1 / (1 - δ p)) * nuMaxList ps δ

theorem nuList_nonneg : ∀ (ps : List ℕ) (δ : ℕ → ℚ) (m : ℕ),
    (∀ p ∈ ps, δ p < 1) → 0 ≤ nuList ps δ m
  | [], _, _, _ => by simp [nuList]
  | p :: ps, δ, m, hδ => by
      simp only [nuList]
      have h1d : 0 < 1 - δ p := by linarith [hδ p List.mem_cons_self]
      have hrest := nuList_nonneg ps δ m (fun q hq => hδ q (List.mem_cons_of_mem _ hq))
      split_ifs <;> positivity

theorem nuList_le_nuMaxList : ∀ (ps : List ℕ) (δ : ℕ → ℚ) (m : ℕ),
    (∀ p ∈ ps, 0 ≤ δ p ∧ δ p < 1) → nuList ps δ m ≤ nuMaxList ps δ
  | [], _, _, _ => by simp [nuList, nuMaxList]
  | p :: ps, δ, m, hδ => by
      simp only [nuList, nuMaxList]
      have hp := hδ p List.mem_cons_self
      have h1d : 0 < 1 - δ p := by linarith
      have hinv_ge1 : 1 ≤ 1 / (1 - δ p) := by rw [le_div_iff₀ h1d]; linarith
      have hrest := nuList_le_nuMaxList ps δ m (fun q hq => hδ q (List.mem_cons_of_mem _ hq))
      have hrest_nn := nuList_nonneg ps δ m (fun q hq => (hδ q (List.mem_cons_of_mem _ hq)).2)
      split_ifs
      · exact mul_le_mul_of_nonneg_left hrest (by positivity)
      · exact mul_le_mul hinv_ge1 hrest hrest_nn (by positivity)

/-- Build the `Box (modsOf ps exps)` corresponding to congruence `x ≡ r (mod m)`. -/
def congBox : (ps : List ℕ) → (exps : ℕ → ℕ) → ℕ → ℤ → Box (modsOf ps exps)
  | [], _, _, _ => ()
  | p :: ps, exps, m, r =>
      let head := if p ∣ m then some (congPred p (m.factorization p) r (exps p)) else none
      (head, congBox ps exps m r)

private theorem isSmooth_nil_eq_one {m : ℕ} (hm : IsSmooth [] m) : m = 1 := by
  by_contra hne
  have h1 : m ≠ 1 := hne
  obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd h1
  exact List.not_mem_nil (hm.2 q hqp hqdvd)

private theorem factor_out_prime {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m ∧
    ¬ (p ∣ (m / p ^ (m.factorization p))) := by
  have hdvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
  have hmul : p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m :=
    Nat.mul_div_cancel' hdvd
  refine ⟨hmul, ?_⟩
  intro hpdvd
  obtain ⟨k, hk⟩ := hpdvd
  have hpow : p ^ (m.factorization p + 1) ∣ m := by
    refine ⟨k, ?_⟩
    rw [pow_succ, mul_assoc, ← hk, hmul]
  have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hm)).mp hpow
  omega

private theorem isSmooth_div_prime {p m : ℕ} {ps : List ℕ} (hp : p.Prime) (hm : IsSmooth (p :: ps) m) :
    IsSmooth ps (m / p ^ (m.factorization p)) := by
  obtain ⟨hmul, hndvd⟩ := factor_out_prime hp hm.1
  have hpos : 0 < m / p ^ (m.factorization p) :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; exact Nat.ne_of_gt hm.1 hmul.symm)
  refine ⟨hpos, fun q hqp hqdvd => ?_⟩
  have hqm : q ∣ m := dvd_trans hqdvd (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p))
  rcases List.mem_cons.mp (hm.2 q hqp hqm) with rfl | hmem
  · exact absurd hqdvd hndvd
  · exact hmem

private theorem factor_div_eq_self_of_ne {p q m : ℕ} (hp : p.Prime) (_hq : q.Prime) (hne : q ≠ p)
    (hm : 0 < m) :
    (m / p ^ (m.factorization p)).factorization q = m.factorization q := by
  obtain ⟨hmul, _⟩ := factor_out_prime hp hm
  have hpos : 0 < m / p ^ (m.factorization p) :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; exact Nat.ne_of_gt hm hmul.symm)
  have hfac := Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos (m.factorization p)))
    (Nat.ne_of_gt hpos)
  rw [hmul] at hfac
  have hq_val := congrArg (fun f => f q) hfac
  simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow, Finsupp.single_apply,
    hne.symm, ↓reduceIte, zero_add] at hq_val
  exact hq_val.symm

theorem memBox_congBox_of_dvd : ∀ (ps : List ℕ) (exps : ℕ → ℕ) (m : ℕ) (r : ℤ)
    (x : Space (modsOf ps exps)) (z : ℤ),
    (∀ p ∈ ps, m.factorization p ≤ exps p) →
    MatchesSpace (modsOf ps exps) x z →
    (m : ℤ) ∣ (z - r) →
    memBox (congBox ps exps m r) x = true
  | [], _, _, _, (), _, _, _, _ => rfl
  | p :: ps, exps, m, r, (a, y), z, hexp, ⟨hmatch_p, hmatch_rest⟩, hdvd => by
      have hrest := memBox_congBox_of_dvd ps exps m r y z
        (fun q hq => hexp q (List.mem_cons_of_mem _ hq)) hmatch_rest hdvd
      simp only [congBox]
      split_ifs with hpm
      · simp only [memBox, Bool.and_eq_true, hrest, and_true, congPred, decide_eq_true_eq]
        have hpa_dvd_m : (p ^ (m.factorization p) : ℤ) ∣ (m : ℤ) := by
          exact_mod_cast Nat.ordProj_dvd m p
        have hpa_dvd_pe : (p ^ (m.factorization p) : ℤ) ∣ (p ^ (exps p) : ℤ) := by
          exact_mod_cast Nat.pow_dvd_pow p (hexp p List.mem_cons_self)
        have h1 : (p ^ (m.factorization p) : ℤ) ∣ (z - r) := dvd_trans hpa_dvd_m hdvd
        have h2 : (p ^ (m.factorization p) : ℤ) ∣ (z - (a.val : ℤ)) := dvd_trans hpa_dvd_pe hmatch_p
        have h3 := dvd_sub h1 h2
        simpa [sub_sub_sub_cancel_left] using h3
      · simpa [memBox] using hrest

/-- Recursive BBMST chain builder for a list of distinct primes `ps` (head = last/largest stage),
peeling off `I_p = {i ∈ I_cur | p ∣ d i}` at each prime `p`. -/
def buildChain {ι : Type*} (exps : ℕ → ℕ) (δ : ℕ → ℚ) (d : ι → ℕ) (r : ι → ℤ) :
    (ps : List ℕ) → (∀ p ∈ ps, p.Prime) → (∀ p ∈ ps, 0 ≤ δ p ∧ δ p < 1) →
    Finset ι → DistortChain (modsOf ps exps)
  | [], _, _, _ => .nil
  | p :: ps, hpr, hδ, I_cur =>
      let I_p := I_cur.filter (fun i => p ∣ d i)
      let I_next := I_cur.filter (fun i => ¬ (p ∣ d i))
      let rest := buildChain exps δ d r ps
        (fun q hq => hpr q (List.mem_cons_of_mem _ hq))
        (fun q hq => hδ q (List.mem_cons_of_mem _ hq))
        I_next
      let bad : Space (modsOf ps exps) → Fin (p ^ exps p) → Bool := fun y z =>
        decide (∃ i ∈ I_p,
          memBox (congBox ps exps (d i / p ^ ((d i).factorization p)) (r i)) y = true ∧
          congPred p ((d i).factorization p) (r i) (exps p) z = true)
      .cons (p ^ exps p) (pow_pos (hpr p List.mem_cons_self).pos _)
        (δ p) (hδ p List.mem_cons_self).1 (hδ p List.mem_cons_self).2 bad rest

theorem boxBound_buildChain_congBox {ι : Type*} (exps : ℕ → ℕ) (δ : ℕ → ℚ) (d : ι → ℕ) (r : ι → ℤ) :
    ∀ (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (_hnd : ps.Nodup)
      (hδ : ∀ p ∈ ps, 0 ≤ δ p ∧ δ p < 1) (I_cur : Finset ι)
      (m : ℕ) (r₀ : ℤ),
      IsSmooth ps m → (∀ p ∈ ps, m.factorization p ≤ exps p) →
      boxBound (buildChain exps δ d r ps hpr hδ I_cur) (congBox ps exps m r₀) =
        nuList ps δ m / (m : ℚ)
  | [], _, _, _, _, m, _, hm, _ => by
      have hm1 : m = 1 := isSmooth_nil_eq_one hm
      subst hm1
      simp [buildChain, congBox, boxBound, nuList]
  | p :: ps, hpr, hnd, hδ, I_cur, m, r₀, hm, hexp => by
      rw [List.nodup_cons] at hnd
      have hp : p.Prime := hpr p List.mem_cons_self
      have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      have hps_δ : ∀ q ∈ ps, 0 ≤ δ q ∧ δ q < 1 := fun q hq => hδ q (List.mem_cons_of_mem _ hq)
      have h1d : 1 - δ p ≠ 0 := by linarith [(hδ p List.mem_cons_self).2]
      set m' := m / p ^ (m.factorization p)
      have hm'_sm : IsSmooth ps m' := isSmooth_div_prime hp hm
      have hmul : p ^ (m.factorization p) * m' = m := (factor_out_prime hp hm.1).1
      have hbox_eq : congBox ps exps m r₀ = congBox ps exps m' r₀ := by
        have aux : ∀ (qs : List ℕ), (∀ q ∈ qs, q.Prime ∧ q ≠ p) →
            congBox qs exps m r₀ = congBox qs exps m' r₀ := by
          intro qs hqs
          induction qs with
          | nil => rfl
          | cons q qs ih =>
              have ⟨hq, hqne⟩ := hqs q List.mem_cons_self
              have hfac_eq : m'.factorization q = m.factorization q :=
                factor_div_eq_self_of_ne hp hq hqne hm.1
              have hdvd_iff : q ∣ m ↔ q ∣ m' := by
                rw [hq.dvd_iff_one_le_factorization (Nat.ne_of_gt hm.1),
                    hq.dvd_iff_one_le_factorization (Nat.ne_of_gt hm'_sm.1), hfac_eq]
              simp only [congBox, hdvd_iff, hfac_eq]
              rw [ih (fun k hk => hqs k (List.mem_cons_of_mem _ hk))]
        exact aux ps (fun q hq => ⟨hps_pr q hq, fun hqp => hnd.1 (hqp ▸ hq)⟩)
      have hnu_eq : nuList ps δ m = nuList ps δ m' := by
        have aux : ∀ (qs : List ℕ), (∀ q ∈ qs, q.Prime ∧ q ≠ p) →
            nuList qs δ m = nuList qs δ m' := by
          intro qs hqs
          induction qs with
          | nil => rfl
          | cons q qs ih =>
              have ⟨hq, hqne⟩ := hqs q List.mem_cons_self
              have hfac_eq : m'.factorization q = m.factorization q :=
                factor_div_eq_self_of_ne hp hq hqne hm.1
              have hdvd_iff : q ∣ m ↔ q ∣ m' := by
                rw [hq.dvd_iff_one_le_factorization (Nat.ne_of_gt hm.1),
                    hq.dvd_iff_one_le_factorization (Nat.ne_of_gt hm'_sm.1), hfac_eq]
              simp only [nuList, hdvd_iff, ih (fun k hk => hqs k (List.mem_cons_of_mem _ hk))]
        exact aux ps (fun q hq => ⟨hps_pr q hq, fun hqp => hnd.1 (hqp ▸ hq)⟩)
      have hexp' : ∀ q ∈ ps, m'.factorization q ≤ exps q := by
        intro q hq
        rw [factor_div_eq_self_of_ne hp (hps_pr q hq) (fun hqp => hnd.1 (hqp ▸ hq)) hm.1]
        exact hexp q (List.mem_cons_of_mem _ hq)
      have ih := boxBound_buildChain_congBox exps δ d r ps hps_pr hnd.2 hps_δ
        (I_cur.filter (fun i => ¬ (p ∣ d i))) m' r₀ hm'_sm hexp'
      simp only [buildChain, congBox, nuList]
      by_cases hpm : p ∣ m
      · simp only [hpm, ↓reduceIte, boxBound, hbox_eq, ih, ← hnu_eq]
        rw [card_congPred_eq p (exps p) (m.factorization p) hp.pos (hexp p List.mem_cons_self) r₀]
        have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
        have hm'_pos : (0 : ℚ) < (m' : ℚ) := by exact_mod_cast hm'_sm.1
        have hm_eq : (m : ℚ) = (p : ℚ) ^ (m.factorization p) * (m' : ℚ) := by
          exact_mod_cast hmul.symm
        have hpow_eq : ((p ^ (exps p - m.factorization p) : ℕ) : ℚ) * ((p ^ (m.factorization p) : ℕ) : ℚ) =
            ((p ^ (exps p) : ℕ) : ℚ) := by
          norm_cast
          rw [← pow_add, Nat.sub_add_cancel (hexp p List.mem_cons_self)]
        rw [hm_eq]
        push_cast at hpow_eq ⊢
        field_simp
        calc (p : ℚ) ^ (exps p - m.factorization p) * nuList ps δ m * (p : ℚ) ^ m.factorization p
            = ((p : ℚ) ^ (exps p - m.factorization p) * (p : ℚ) ^ m.factorization p) * nuList ps δ m := by ring
          _ = (p : ℚ) ^ exps p * nuList ps δ m := by rw [hpow_eq]
      · simp only [hpm, ↓reduceIte, boxBound, one_mul, hbox_eq, ih, ← hnu_eq]
        have hfac0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
        have hm'eq : m' = m := by simp [m', hfac0]
        rw [hm'eq]

theorem boxBound_buildChain_interBox_le {ι : Type*} (exps : ℕ → ℕ) (δ : ℕ → ℚ) (d : ι → ℕ) (r : ι → ℤ) :
    ∀ (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (_hnd : ps.Nodup)
      (hδ : ∀ p ∈ ps, 0 ≤ δ p ∧ δ p < 1) (I_cur : Finset ι)
      (m₁ m₂ : ℕ) (r₁ r₂ : ℤ),
      IsSmooth ps m₁ → IsSmooth ps m₂ →
      (∀ p ∈ ps, m₁.factorization p ≤ exps p) →
      (∀ p ∈ ps, m₂.factorization p ≤ exps p) →
      boxBound (buildChain exps δ d r ps hpr hδ I_cur)
          (interBox (congBox ps exps m₁ r₁) (congBox ps exps m₂ r₂)) ≤
        nuList ps δ (Nat.lcm m₁ m₂) / (Nat.lcm m₁ m₂ : ℚ)
  | [], _, _, _, _, m₁, m₂, _, _, hm₁, hm₂, _, _ => by
      rw [isSmooth_nil_eq_one hm₁, isSmooth_nil_eq_one hm₂]
      simp [buildChain, congBox, interBox, boxBound, nuList]
  | p :: ps, hpr, hnd, hδ, I_cur, m₁, m₂, r₁, r₂, hm₁, hm₂, hexp₁, hexp₂ => by
      rw [List.nodup_cons] at hnd
      have hp : p.Prime := hpr p List.mem_cons_self
      have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      have hps_δ : ∀ q ∈ ps, 0 ≤ δ q ∧ δ q < 1 := fun q hq => hδ q (List.mem_cons_of_mem _ hq)
      have h1d_pos : 0 < 1 - δ p := by linarith [(hδ p List.mem_cons_self).2]
      set m₁' := m₁ / p ^ (m₁.factorization p)
      set m₂' := m₂ / p ^ (m₂.factorization p)
      have hm₁'_sm : IsSmooth ps m₁' := isSmooth_div_prime hp hm₁
      have hm₂'_sm : IsSmooth ps m₂' := isSmooth_div_prime hp hm₂
      have hm₁_mul : p ^ (m₁.factorization p) * m₁' = m₁ := (factor_out_prime hp hm₁.1).1
      have hm₂_mul : p ^ (m₂.factorization p) * m₂' = m₂ := (factor_out_prime hp hm₂.1).1
      have hbox₁_eq : congBox ps exps m₁ r₁ = congBox ps exps m₁' r₁ := by
        have aux : ∀ (qs : List ℕ), (∀ q ∈ qs, q.Prime ∧ q ≠ p) →
            congBox qs exps m₁ r₁ = congBox qs exps m₁' r₁ := by
          intro qs hqs
          induction qs with
          | nil => rfl
          | cons q qs ih =>
              have ⟨hq, hqne⟩ := hqs q List.mem_cons_self
              have hfac_eq : m₁'.factorization q = m₁.factorization q :=
                factor_div_eq_self_of_ne hp hq hqne hm₁.1
              have hdvd_iff : q ∣ m₁ ↔ q ∣ m₁' := by
                rw [hq.dvd_iff_one_le_factorization (Nat.ne_of_gt hm₁.1),
                    hq.dvd_iff_one_le_factorization (Nat.ne_of_gt hm₁'_sm.1), hfac_eq]
              simp only [congBox, hdvd_iff, hfac_eq]
              rw [ih (fun k hk => hqs k (List.mem_cons_of_mem _ hk))]
        exact aux ps (fun q hq => ⟨hps_pr q hq, fun hqp => hnd.1 (hqp ▸ hq)⟩)
      have hbox₂_eq : congBox ps exps m₂ r₂ = congBox ps exps m₂' r₂ := by
        have aux : ∀ (qs : List ℕ), (∀ q ∈ qs, q.Prime ∧ q ≠ p) →
            congBox qs exps m₂ r₂ = congBox qs exps m₂' r₂ := by
          intro qs hqs
          induction qs with
          | nil => rfl
          | cons q qs ih =>
              have ⟨hq, hqne⟩ := hqs q List.mem_cons_self
              have hfac_eq : m₂'.factorization q = m₂.factorization q :=
                factor_div_eq_self_of_ne hp hq hqne hm₂.1
              have hdvd_iff : q ∣ m₂ ↔ q ∣ m₂' := by
                rw [hq.dvd_iff_one_le_factorization (Nat.ne_of_gt hm₂.1),
                    hq.dvd_iff_one_le_factorization (Nat.ne_of_gt hm₂'_sm.1), hfac_eq]
              simp only [congBox, hdvd_iff, hfac_eq]
              rw [ih (fun k hk => hqs k (List.mem_cons_of_mem _ hk))]
        exact aux ps (fun q hq => ⟨hps_pr q hq, fun hqp => hnd.1 (hqp ▸ hq)⟩)
      have hexp₁' : ∀ q ∈ ps, m₁'.factorization q ≤ exps q := fun q hq => by
        rw [factor_div_eq_self_of_ne hp (hps_pr q hq) (fun hqp => hnd.1 (hqp ▸ hq)) hm₁.1]
        exact hexp₁ q (List.mem_cons_of_mem _ hq)
      have hexp₂' : ∀ q ∈ ps, m₂'.factorization q ≤ exps q := fun q hq => by
        rw [factor_div_eq_self_of_ne hp (hps_pr q hq) (fun hqp => hnd.1 (hqp ▸ hq)) hm₂.1]
        exact hexp₂ q (List.mem_cons_of_mem _ hq)
      have ih := boxBound_buildChain_interBox_le exps δ d r ps hps_pr hnd.2 hps_δ
        (I_cur.filter (fun i => ¬ (p ∣ d i))) m₁' m₂' r₁ r₂ hm₁'_sm hm₂'_sm hexp₁' hexp₂'
      -- Relation between lcm(m₁, m₂) and p^(max a₁ a₂) * lcm(m₁', m₂')
      set L := Nat.lcm m₁ m₂
      set L' := Nat.lcm m₁' m₂'
      have hL_pos : 0 < L := Nat.lcm_pos hm₁.1 hm₂.1
      have hL'_pos : 0 < L' := Nat.lcm_pos hm₁'_sm.1 hm₂'_sm.1
      have hL_eq : L = p ^ (max (m₁.factorization p) (m₂.factorization p)) * L' := by
        apply Nat.eq_of_factorization_eq (Nat.ne_of_gt hL_pos)
          (Nat.ne_of_gt (mul_pos (pow_pos hp.pos _) hL'_pos))
        intro q
        rw [Nat.factorization_lcm (Nat.ne_of_gt hm₁.1) (Nat.ne_of_gt hm₂.1),
            Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos _)) (Nat.ne_of_gt hL'_pos),
            Nat.factorization_lcm (Nat.ne_of_gt hm₁'_sm.1) (Nat.ne_of_gt hm₂'_sm.1)]
        simp only [Finsupp.sup_apply, Finsupp.add_apply, hp.factorization_pow, Finsupp.single_apply]
        by_cases hqp : q = p
        · subst hqp
          have h1 : m₁'.factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (factor_out_prime hp hm₁.1).2
          have h2 : m₂'.factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (factor_out_prime hp hm₂.1).2
          simp [h1, h2]
        · by_cases hqpr : q.Prime
          · have h1 : m₁'.factorization q = m₁.factorization q :=
              factor_div_eq_self_of_ne hp hqpr hqp hm₁.1
            have h2 : m₂'.factorization q = m₂.factorization q :=
              factor_div_eq_self_of_ne hp hqpr hqp hm₂.1
            have hne : p ≠ q := Ne.symm hqp
            simp [hne, h1, h2]
          · simp [Nat.factorization_eq_zero_of_not_prime _ hqpr, Ne.symm hqp]
      have hnuL_eq : nuList ps δ L = nuList ps δ L' := by
        have aux : ∀ (qs : List ℕ), (∀ q ∈ qs, q.Prime ∧ q ≠ p) →
            nuList qs δ L = nuList qs δ L' := by
          intro qs hqs
          induction qs with
          | nil => rfl
          | cons q qs ihq =>
              have ⟨hq, hqne⟩ := hqs q List.mem_cons_self
              have hdvd_iff : q ∣ L ↔ q ∣ L' := by
                rw [hL_eq, hq.dvd_mul]
                constructor
                · rintro (hpow | hL')
                  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hpow)) hqne
                  · exact hL'
                · exact Or.inr
              simp only [nuList, hdvd_iff, ihq (fun k hk => hqs k (List.mem_cons_of_mem _ hk))]
        exact aux ps (fun q hq => ⟨hps_pr q hq, fun hqp => hnd.1 (hqp ▸ hq)⟩)
      have hpdvd_L : p ∣ L ↔ p ∣ m₁ ∨ p ∣ m₂ := by
        constructor
        · intro h
          rcases (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hL_pos)).mp h with hpos
          rw [Nat.factorization_lcm (Nat.ne_of_gt hm₁.1) (Nat.ne_of_gt hm₂.1),
              Finsupp.sup_apply] at hpos
          rcases le_max_iff.mp hpos with h1 | h2
          · exact Or.inl ((hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hm₁.1)).mpr h1)
          · exact Or.inr ((hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hm₂.1)).mpr h2)
        · rintro (h1 | h2)
          · exact dvd_trans h1 (Nat.dvd_lcm_left m₁ m₂)
          · exact dvd_trans h2 (Nat.dvd_lcm_right m₁ m₂)
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
      have hL'_posQ : (0 : ℚ) < (L' : ℚ) := by exact_mod_cast hL'_pos
      have hnuL'_nn : 0 ≤ nuList ps δ L' :=
        nuList_nonneg ps δ L' (fun q hq => (hps_δ q hq).2)
      have hmax_le : max (m₁.factorization p) (m₂.factorization p) ≤ exps p :=
        max_le (hexp₁ p List.mem_cons_self) (hexp₂ p List.mem_cons_self)
      have hL_cast : (L : ℚ) = (p : ℚ) ^ (max (m₁.factorization p) (m₂.factorization p)) * (L' : ℚ) := by
        exact_mod_cast hL_eq
      have hpow_cancel : ∀ (k : ℕ), k ≤ exps p →
          ((p ^ (exps p - k) : ℕ) : ℚ) / ((1 - δ p) * ((p ^ exps p : ℕ) : ℚ)) =
          1 / (1 - δ p) / ((p : ℚ) ^ k) := by
        intro k hk
        have hpe : ((p ^ (exps p - k) : ℕ) : ℚ) * ((p ^ k : ℕ) : ℚ) = ((p ^ exps p : ℕ) : ℚ) := by
          norm_cast; rw [← pow_add, Nat.sub_add_cancel hk]
        push_cast at hpe ⊢
        field_simp
        nlinarith [hpe]
      simp only [buildChain, congBox, nuList, hpdvd_L, hnuL_eq]
      by_cases h1 : p ∣ m₁ <;> by_cases h2 : p ∣ m₂
      · simp only [h1, h2, or_self, ↓reduceIte, interBox, boxBound, hbox₁_eq, hbox₂_eq]
        have hcard := card_inter_congPred_le p (exps p) (m₁.factorization p) (m₂.factorization p)
          hp.pos (hexp₁ p List.mem_cons_self) (hexp₂ p List.mem_cons_self) r₁ r₂
        have hcardQ : ((Finset.univ.filter (fun z : Fin (p ^ exps p) =>
            (congPred p (m₁.factorization p) r₁ (exps p) z &&
              congPred p (m₂.factorization p) r₂ (exps p) z) = true)).card : ℚ) /
            ((1 - δ p) * ((p ^ exps p : ℕ) : ℚ)) ≤
            1 / (1 - δ p) / ((p : ℚ) ^ max (m₁.factorization p) (m₂.factorization p)) := by
          rw [← hpow_cancel _ hmax_le]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        have hbb_nn : 0 ≤ boxBound (buildChain exps δ d r ps hps_pr hps_δ
            (I_cur.filter (fun i => ¬ (p ∣ d i))))
            (interBox (congBox ps exps m₁' r₁) (congBox ps exps m₂' r₂)) :=
          boxBound_nonneg _ _
        calc _ ≤ (1 / (1 - δ p) / ((p : ℚ) ^ max (m₁.factorization p) (m₂.factorization p))) *
                (nuList ps δ L' / (L' : ℚ)) :=
              mul_le_mul hcardQ ih hbb_nn (by positivity)
          _ = 1 / (1 - δ p) * nuList ps δ L' / (L : ℚ) := by
              rw [hL_cast]; ring
      · simp only [h1, h2, or_false, ↓reduceIte, interBox, boxBound, hbox₁_eq, hbox₂_eq]
        have hfac2 : m₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2
        have hmax1 : max (m₁.factorization p) (m₂.factorization p) = m₁.factorization p := by
          rw [hfac2, Nat.max_zero]
        rw [card_congPred_eq p (exps p) (m₁.factorization p) hp.pos (hexp₁ p List.mem_cons_self) r₁,
            hpow_cancel _ (hexp₁ p List.mem_cons_self)]
        calc _ ≤ (1 / (1 - δ p) / (p : ℚ) ^ m₁.factorization p) * (nuList ps δ L' / (L' : ℚ)) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = 1 / (1 - δ p) * nuList ps δ L' / (L : ℚ) := by
              rw [hL_cast, hmax1]; ring
      · simp only [h1, h2, false_or, ↓reduceIte, interBox, boxBound, hbox₁_eq, hbox₂_eq]
        have hfac1 : m₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h1
        have hmax2 : max (m₁.factorization p) (m₂.factorization p) = m₂.factorization p := by
          rw [hfac1, Nat.zero_max]
        rw [card_congPred_eq p (exps p) (m₂.factorization p) hp.pos (hexp₂ p List.mem_cons_self) r₂,
            hpow_cancel _ (hexp₂ p List.mem_cons_self)]
        calc _ ≤ (1 / (1 - δ p) / (p : ℚ) ^ m₂.factorization p) * (nuList ps δ L' / (L' : ℚ)) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = 1 / (1 - δ p) * nuList ps δ L' / (L : ℚ) := by
              rw [hL_cast, hmax2]; ring
      · simp only [h1, h2, or_self, ↓reduceIte, interBox, boxBound, one_mul, hbox₁_eq, hbox₂_eq]
        have hfac1 : m₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h1
        have hfac2 : m₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2
        have hLeq : L = L' := by simp [hL_eq, hfac1, hfac2]
        simpa [hLeq] using ih

/-- Exact rational BBMST bound `η(ps, I_fin, d, δ)` summed over stages `p ∈ ps`. -/
def bbmstBound {ι : Type*} (d : ι → ℕ) (δ : ℕ → ℚ) : List ℕ → Finset ι → ℚ
  | [], _ => 0
  | p :: ps, I_cur =>
      let I_p := I_cur.filter (fun i => p ∣ d i)
      let I_next := I_cur.filter (fun i => ¬ (p ∣ d i))
      let m1 : ℚ := ∑ i ∈ I_p, nuList ps δ (d i / p ^ ((d i).factorization p)) / (d i : ℚ)
      let m2 : ℚ := ∑ i₁ ∈ I_p, ∑ i₂ ∈ I_p,
        let a₁ := (d i₁).factorization p
        let a₂ := (d i₂).factorization p
        let mp₁ := d i₁ / p ^ a₁
        let mp₂ := d i₂ / p ^ a₂
        nuList ps δ (Nat.lcm mp₁ mp₂) /
          (((p ^ a₁ : ℕ) : ℚ) * ((p ^ a₂ : ℕ) : ℚ) * (Nat.lcm mp₁ mp₂ : ℚ))
      let stage := if δ p = 0 then m1 else min m1 (m2 / (4 * δ p * (1 - δ p)))
      stage + bbmstBound d δ ps I_next

theorem stageBound_buildChain_le {ι : Type*} (exps : ℕ → ℕ) (δ : ℕ → ℚ) (d : ι → ℕ) (r : ι → ℤ) :
    ∀ (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (_hnd : ps.Nodup)
      (hδ : ∀ p ∈ ps, 0 ≤ δ p ∧ δ p < 1) (I_cur : Finset ι),
      (∀ i ∈ I_cur, IsSmooth ps (d i)) →
      (∀ i ∈ I_cur, ∀ p ∈ ps, (d i).factorization p ≤ exps p) →
      stageBound (buildChain exps δ d r ps hpr hδ I_cur) ≤ bbmstBound d δ ps I_cur
  | [], _, _, _, _, _, _ => by simp [buildChain, stageBound, bbmstBound]
  | p :: ps, hpr, hnd, hδ, I_cur, hsm, hexp => by
      rw [List.nodup_cons] at hnd
      have hp : p.Prime := hpr p List.mem_cons_self
      have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      have hps_δ : ∀ q ∈ ps, 0 ≤ δ q ∧ δ q < 1 := fun q hq => hδ q (List.mem_cons_of_mem _ hq)
      set I_p := I_cur.filter (fun i => p ∣ d i)
      set I_next := I_cur.filter (fun i => ¬ (p ∣ d i))
      set rest := buildChain exps δ d r ps hps_pr hps_δ I_next
      set bad : Space (modsOf ps exps) → Fin (p ^ exps p) → Bool := fun y z =>
        decide (∃ i ∈ I_p,
          memBox (congBox ps exps (d i / p ^ ((d i).factorization p)) (r i)) y = true ∧
          congPred p ((d i).factorization p) (r i) (exps p) z = true)
      have hI_next_sm : ∀ i ∈ I_next, IsSmooth ps (d i) := by
        intro i hi
        have hi' := Finset.mem_filter.mp hi
        have hsm_i := hsm i hi'.1
        refine ⟨hsm_i.1, fun q hqp hqd => ?_⟩
        rcases List.mem_cons.mp (hsm_i.2 q hqp hqd) with rfl | hmem
        · exact absurd hqd hi'.2
        · exact hmem
      have ih := stageBound_buildChain_le exps δ d r ps hps_pr hnd.2 hps_δ I_next hI_next_sm
        (fun i hi q hq => hexp i (Finset.mem_filter.mp hi).1 q (List.mem_cons_of_mem _ hq))
      -- Pointwise union bound: alpha bad y ≤ beta y
      let beta : Space (modsOf ps exps) → ℚ := fun y =>
        ∑ i ∈ I_p,
          if memBox (congBox ps exps (d i / p ^ ((d i).factorization p)) (r i)) y = true
          then (1 : ℚ) / ((p ^ ((d i).factorization p) : ℕ) : ℚ)
          else 0
      have halpha_le_beta : ∀ y, alpha bad y ≤ beta y := by
        intro y
        unfold alpha
        have hsub : Finset.univ.filter (fun z : Fin (p ^ exps p) => bad y z = true) ⊆
            I_p.biUnion (fun i =>
              if memBox (congBox ps exps (d i / p ^ ((d i).factorization p)) (r i)) y = true
              then Finset.univ.filter (fun z : Fin (p ^ exps p) =>
                congPred p ((d i).factorization p) (r i) (exps p) z = true)
              else ∅) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, decide_eq_true_eq] at hz
          obtain ⟨i, hi, hbox, hcong⟩ := hz
          rw [Finset.mem_biUnion]
          refine ⟨i, hi, ?_⟩
          simp [hbox, hcong]
        have hcard : (Finset.univ.filter (fun z : Fin (p ^ exps p) => bad y z = true)).card ≤
            ∑ i ∈ I_p,
              (if memBox (congBox ps exps (d i / p ^ ((d i).factorization p)) (r i)) y = true
               then (Finset.univ.filter (fun z : Fin (p ^ exps p) =>
                 congPred p ((d i).factorization p) (r i) (exps p) z = true)).card
               else 0) := by
          calc (Finset.univ.filter (fun z : Fin (p ^ exps p) => bad y z = true)).card
              ≤ (I_p.biUnion _).card := Finset.card_le_card hsub
            _ ≤ ∑ i ∈ I_p, _ := Finset.card_biUnion_le
            _ = _ := by
                apply Finset.sum_congr rfl
                intro i _
                split_ifs <;> simp
        have hpe_pos : (0 : ℚ) < ((p ^ exps p : ℕ) : ℚ) := by exact_mod_cast pow_pos hp.pos _
        calc ((Finset.univ.filter (fun z : Fin (p ^ exps p) => bad y z = true)).card : ℚ) /
              ((p ^ exps p : ℕ) : ℚ)
            ≤ (∑ i ∈ I_p,
                if memBox (congBox ps exps (d i / p ^ ((d i).factorization p)) (r i)) y = true
                then ((Finset.univ.filter (fun z : Fin (p ^ exps p) =>
                  congPred p ((d i).factorization p) (r i) (exps p) z = true)).card : ℚ)
                else 0) / ((p ^ exps p : ℕ) : ℚ) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hpe_pos)
              exact_mod_cast hcard
          _ = ∑ i ∈ I_p,
                (if memBox (congBox ps exps (d i / p ^ ((d i).factorization p)) (r i)) y = true
                 then ((Finset.univ.filter (fun z : Fin (p ^ exps p) =>
                   congPred p ((d i).factorization p) (r i) (exps p) z = true)).card : ℚ)
                 else 0) / ((p ^ exps p : ℕ) : ℚ) := Finset.sum_div _ _ _
          _ = beta y := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi_cur : i ∈ I_cur := (Finset.mem_filter.mp hi).1
              have hai : (d i).factorization p ≤ exps p := hexp i hi_cur p List.mem_cons_self
              split_ifs
              · rw [card_congPred_eq p (exps p) ((d i).factorization p) hp.pos hai (r i)]
                have hpe : ((p ^ (exps p - (d i).factorization p) : ℕ) : ℚ) *
                    ((p ^ ((d i).factorization p) : ℕ) : ℚ) = ((p ^ exps p : ℕ) : ℚ) := by
                  norm_cast; rw [← pow_add, Nat.sub_add_cancel hai]
                have hpa_pos : (0 : ℚ) < ((p ^ ((d i).factorization p) : ℕ) : ℚ) := by
                  exact_mod_cast pow_pos hp.pos _
                field_simp
                linarith [hpe]
              · simp
      -- First moment bound: E[alpha] ≤ E[beta] ≤ m1
      have hm1_le : ∑ y, prob rest y * alpha bad y ≤
          ∑ i ∈ I_p, nuList ps δ (d i / p ^ ((d i).factorization p)) / (d i : ℚ) := by
        calc ∑ y, prob rest y * alpha bad y
            ≤ ∑ y, prob rest y * beta y :=
              Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (halpha_le_beta y)
                (prob_nonneg rest y))
          _ = ∑ i ∈ I_p,
                (∑ y ∈ Finset.univ.filter (fun y =>
                  memBox (congBox ps exps (d i / p ^ ((d i).factorization p)) (r i)) y = true),
                  prob rest y) * ((1 : ℚ) / ((p ^ ((d i).factorization p) : ℕ) : ℚ)) := by
              simp_rw [beta, Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_filter, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro y _
              split_ifs <;> simp
          _ ≤ ∑ i ∈ I_p,
                (nuList ps δ (d i / p ^ ((d i).factorization p)) /
                  ((d i / p ^ ((d i).factorization p) : ℕ) : ℚ)) *
                ((1 : ℚ) / ((p ^ ((d i).factorization p) : ℕ) : ℚ)) := by
              apply Finset.sum_le_sum
              intro i hi
              have hi_cur : i ∈ I_cur := (Finset.mem_filter.mp hi).1
              have hsm_i := isSmooth_div_prime hp (hsm i hi_cur)
              have hexp_i : ∀ q ∈ ps, (d i / p ^ ((d i).factorization p)).factorization q ≤ exps q := by
                intro q hq
                rw [factor_div_eq_self_of_ne hp (hps_pr q hq) (fun hqp => hnd.1 (hqp ▸ hq)) (hsm i hi_cur).1]
                exact hexp i hi_cur q (List.mem_cons_of_mem _ hq)
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [← boxBound_buildChain_congBox exps δ d r ps hps_pr hnd.2 hps_δ I_next
                (d i / p ^ ((d i).factorization p)) (r i) hsm_i hexp_i]
              exact sum_prob_box_le rest _
          _ = ∑ i ∈ I_p, nuList ps δ (d i / p ^ ((d i).factorization p)) / (d i : ℚ) := by
              apply Finset.sum_congr rfl
              intro i hi
              have hi_cur : i ∈ I_cur := (Finset.mem_filter.mp hi).1
              have hmul := (factor_out_prime hp (hsm i hi_cur).1).1
              have hcast : ((p ^ ((d i).factorization p) : ℕ) : ℚ) *
                  ((d i / p ^ ((d i).factorization p) : ℕ) : ℚ) = (d i : ℚ) := by
                exact_mod_cast hmul
              rw [← hcast]
              ring
      -- Second moment bound: E[alpha^2] ≤ E[beta^2] ≤ m2
      have hm2_le : ∑ y, prob rest y * (alpha bad y) ^ 2 ≤
          ∑ i₁ ∈ I_p, ∑ i₂ ∈ I_p,
            nuList ps δ (Nat.lcm (d i₁ / p ^ ((d i₁).factorization p))
              (d i₂ / p ^ ((d i₂).factorization p))) /
            (((p ^ ((d i₁).factorization p) : ℕ) : ℚ) *
             ((p ^ ((d i₂).factorization p) : ℕ) : ℚ) *
             (Nat.lcm (d i₁ / p ^ ((d i₁).factorization p))
              (d i₂ / p ^ ((d i₂).factorization p)) : ℚ)) := by
        have hsq : ∀ y, (alpha bad y) ^ 2 ≤ (beta y) ^ 2 := fun y =>
          pow_le_pow_left₀ (alpha_nonneg bad y) (halpha_le_beta y) 2
        calc ∑ y, prob rest y * (alpha bad y) ^ 2
            ≤ ∑ y, prob rest y * (beta y) ^ 2 :=
              Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hsq y) (prob_nonneg rest y))
          _ = ∑ i₁ ∈ I_p, ∑ i₂ ∈ I_p,
                (∑ y ∈ Finset.univ.filter (fun y =>
                  memBox (interBox
                    (congBox ps exps (d i₁ / p ^ ((d i₁).factorization p)) (r i₁))
                    (congBox ps exps (d i₂ / p ^ ((d i₂).factorization p)) (r i₂))) y = true),
                  prob rest y) *
                (((1 : ℚ) / ((p ^ ((d i₁).factorization p) : ℕ) : ℚ)) *
                 ((1 : ℚ) / ((p ^ ((d i₂).factorization p) : ℕ) : ℚ))) := by
              have hbeta_sq : ∀ y, prob rest y * (beta y) ^ 2 =
                  ∑ i₁ ∈ I_p, ∑ i₂ ∈ I_p,
                    (if memBox (interBox
                        (congBox ps exps (d i₁ / p ^ ((d i₁).factorization p)) (r i₁))
                        (congBox ps exps (d i₂ / p ^ ((d i₂).factorization p)) (r i₂))) y = true
                     then prob rest y *
                       (((1 : ℚ) / ((p ^ ((d i₁).factorization p) : ℕ) : ℚ)) *
                        ((1 : ℚ) / ((p ^ ((d i₂).factorization p) : ℕ) : ℚ)))
                     else 0) := by
                intro y
                dsimp only [beta]
                rw [sq, Finset.sum_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i₁ _
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro i₂ _
                rw [memBox_interBox]
                cases memBox (congBox ps exps (d i₁ / p ^ ((d i₁).factorization p)) (r i₁)) y <;>
                cases memBox (congBox ps exps (d i₂ / p ^ ((d i₂).factorization p)) (r i₂)) y <;>
                simp
              simp_rw [hbeta_sq]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i₁ _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i₂ _
              rw [Finset.sum_filter, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro y _
              split_ifs <;> simp
          _ ≤ ∑ i₁ ∈ I_p, ∑ i₂ ∈ I_p,
                (nuList ps δ (Nat.lcm (d i₁ / p ^ ((d i₁).factorization p))
                  (d i₂ / p ^ ((d i₂).factorization p))) /
                 (Nat.lcm (d i₁ / p ^ ((d i₁).factorization p))
                  (d i₂ / p ^ ((d i₂).factorization p)) : ℚ)) *
                (((1 : ℚ) / ((p ^ ((d i₁).factorization p) : ℕ) : ℚ)) *
                 ((1 : ℚ) / ((p ^ ((d i₂).factorization p) : ℕ) : ℚ))) := by
              apply Finset.sum_le_sum
              intro i₁ hi₁
              apply Finset.sum_le_sum
              intro i₂ hi₂
              have hi₁_cur := (Finset.mem_filter.mp hi₁).1
              have hi₂_cur := (Finset.mem_filter.mp hi₂).1
              have hsm₁ := isSmooth_div_prime hp (hsm i₁ hi₁_cur)
              have hsm₂ := isSmooth_div_prime hp (hsm i₂ hi₂_cur)
              have hexp₁ : ∀ q ∈ ps, (d i₁ / p ^ ((d i₁).factorization p)).factorization q ≤ exps q := by
                intro q hq
                rw [factor_div_eq_self_of_ne hp (hps_pr q hq) (fun hqp => hnd.1 (hqp ▸ hq)) (hsm i₁ hi₁_cur).1]
                exact hexp i₁ hi₁_cur q (List.mem_cons_of_mem _ hq)
              have hexp₂ : ∀ q ∈ ps, (d i₂ / p ^ ((d i₂).factorization p)).factorization q ≤ exps q := by
                intro q hq
                rw [factor_div_eq_self_of_ne hp (hps_pr q hq) (fun hqp => hnd.1 (hqp ▸ hq)) (hsm i₂ hi₂_cur).1]
                exact hexp i₂ hi₂_cur q (List.mem_cons_of_mem _ hq)
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact le_trans (sum_prob_box_le rest _)
                (boxBound_buildChain_interBox_le exps δ d r ps hps_pr hnd.2 hps_δ I_next
                  _ _ (r i₁) (r i₂) hsm₁ hsm₂ hexp₁ hexp₂)
          _ = _ := by
              apply Finset.sum_congr rfl
              intro i₁ _
              apply Finset.sum_congr rfl
              intro i₂ _
              ring
      -- Combine stage bound + inductive bound
      simp only [buildChain, stageBound, bbmstBound]
      apply add_le_add _ ih
      split_ifs with hδ0
      · exact hm1_le
      · have hδpos : 0 < δ p := lt_of_le_of_ne (hδ p List.mem_cons_self).1 (Ne.symm hδ0)
        have h1d : 0 < 1 - δ p := by linarith [(hδ p List.mem_cons_self).2]
        exact min_le_min hm1_le (div_le_div_of_nonneg_right hm2_le (by positivity))

private theorem inAnyBad_buildChain_of_dvd {ι : Type*} (exps : ℕ → ℕ) (δ : ℕ → ℚ)
    (d : ι → ℕ) (r : ι → ℤ) :
    ∀ (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (_hnd : ps.Nodup)
      (hδ : ∀ p ∈ ps, 0 ≤ δ p ∧ δ p < 1) (I_cur : Finset ι)
      (x : Space (modsOf ps exps)) (z : ℤ),
      MatchesSpace (modsOf ps exps) x z →
      (∀ i ∈ I_cur, IsSmooth ps (d i) ∧ 2 ≤ d i) →
      (∀ i ∈ I_cur, ∀ p ∈ ps, (d i).factorization p ≤ exps p) →
      (∃ i ∈ I_cur, (d i : ℤ) ∣ (z - r i)) →
      inAnyBad (buildChain exps δ d r ps hpr hδ I_cur) x = true
  | [], _, _, _, I_cur, (), _, _, hsm, _, ⟨i, hi, _⟩ => by
      have h1 := isSmooth_nil_eq_one (hsm i hi).1
      have h2 := (hsm i hi).2
      omega
  | p :: ps, hpr, hnd, hδ, I_cur, (a, y), z, ⟨hmatch_p, hmatch_rest⟩, hsm, hexp, ⟨i, hi, hdvd⟩ => by
      rw [List.nodup_cons] at hnd
      have hp : p.Prime := hpr p List.mem_cons_self
      have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      simp only [buildChain, inAnyBad, Bool.or_eq_true]
      by_cases hpi : p ∣ d i
      · left
        rw [decide_eq_true_eq]
        refine ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩, ?_, ?_⟩
        · have hm' : (d i / p ^ ((d i).factorization p) : ℤ) ∣ (z - r i) :=
            dvd_trans (by exact_mod_cast Nat.div_dvd_of_dvd (Nat.ordProj_dvd (d i) p)) hdvd
          have hexp' : ∀ q ∈ ps, (d i / p ^ ((d i).factorization p)).factorization q ≤ exps q := by
            intro q hq
            rw [factor_div_eq_self_of_ne hp (hps_pr q hq) (fun hqp => hnd.1 (hqp ▸ hq)) (hsm i hi).1.1]
            exact hexp i hi q (List.mem_cons_of_mem _ hq)
          exact memBox_congBox_of_dvd ps exps _ (r i) y z hexp' hmatch_rest hm'
        · simp only [congPred, decide_eq_true_eq]
          have hpa_dvd_d : (p ^ ((d i).factorization p) : ℤ) ∣ (d i : ℤ) := by
            exact_mod_cast Nat.ordProj_dvd (d i) p
          have hpa_dvd_pe : (p ^ ((d i).factorization p) : ℤ) ∣ (p ^ (exps p) : ℤ) := by
            exact_mod_cast Nat.pow_dvd_pow p (hexp i hi p List.mem_cons_self)
          have h1 : (p ^ ((d i).factorization p) : ℤ) ∣ (z - r i) := dvd_trans hpa_dvd_d hdvd
          have h2 : (p ^ ((d i).factorization p) : ℤ) ∣ (z - (a.val : ℤ)) := dvd_trans hpa_dvd_pe hmatch_p
          have h3 := dvd_sub h1 h2
          simpa [sub_sub_sub_cancel_left] using h3
      · right
        apply inAnyBad_buildChain_of_dvd exps δ d r ps hps_pr hnd.2
          (fun q hq => hδ q (List.mem_cons_of_mem _ hq))
          (I_cur.filter (fun j => ¬ (p ∣ d j))) y z hmatch_rest
        · intro j hj
          have hj' := Finset.mem_filter.mp hj
          refine ⟨⟨(hsm j hj'.1).1.1, fun q hqp hqd => ?_⟩, (hsm j hj'.1).2⟩
          rcases List.mem_cons.mp ((hsm j hj'.1).1.2 q hqp hqd) with rfl | hmem
          · exact absurd hqd hj'.2
          · exact hmem
        · intro j hj q hq
          exact hexp j (Finset.mem_filter.mp hj).1 q (List.mem_cons_of_mem _ hq)
        · exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpi⟩, hdvd⟩

private theorem pairwise_coprime_modsOf (exps : ℕ → ℕ) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → ps.Nodup → (modsOf ps exps).Pairwise Nat.Coprime
  | [], _, _ => List.Pairwise.nil
  | p :: ps, hpr, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [modsOf, List.map_cons, List.pairwise_cons, List.mem_map]
      refine ⟨?_, pairwise_coprime_modsOf exps ps
        (fun q hq => hpr q (List.mem_cons_of_mem _ hq)) hnd.2⟩
      rintro _ ⟨q, hq, rfl⟩
      have hp := hpr p List.mem_cons_self
      have hqp := hpr q (List.mem_cons_of_mem _ hq)
      have hne : p ≠ q := fun h => hnd.1 (h ▸ hq)
      exact ((Nat.coprime_primes hp hqp).mpr hne).pow (exps p) (exps q)

/-- **Exact Finite-Rational BBMST Non-Covering Theorem with Infinite-Tail Union Bound**
(Balister–Bollobás–Morris–Sahasrabudhe–Tiba 2022, Theorems 3.1–3.2):
If a finite collection of congruences `(d i, r i)` (`i ∈ I`, all moduli `d i ≥ 2` and `ps`-smooth)
covers `ℤ`, then for ANY distortion subset `I_fin ⊆ I` and ANY distortion vector
`δ : ℕ → ℚ` (`0 ≤ δ p < 1` on `ps`):
`1 ≤ bbmstBound d δ ps I_fin + nuMaxList ps δ * ∑ i ∈ I \ I_fin, (1 : ℚ) / (d i)`. -/
theorem bbmst_covering_lower_bound {ι : Type*} [DecidableEq ι]
    (I I_fin : Finset ι) (hsub : I_fin ⊆ I)
    (d : ι → ℕ) (r : ι → ℤ)
    (hcover : ∀ z : ℤ, ∃ i ∈ I, (d i : ℤ) ∣ (z - r i))
    (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hsm : ∀ i ∈ I, IsSmooth ps (d i) ∧ 2 ≤ d i)
    (δ : ℕ → ℚ) (hδ : ∀ p ∈ ps, 0 ≤ δ p ∧ δ p < 1) :
    1 ≤ bbmstBound d δ ps I_fin + nuMaxList ps δ * ∑ i ∈ I \ I_fin, (1 : ℚ) / (d i : ℚ) := by
  let exps : ℕ → ℕ := fun p => 1 + I.sup (fun i => (d i).factorization p)
  have hexp : ∀ i ∈ I, ∀ p ∈ ps, (d i).factorization p ≤ exps p := by
    intro i hi p _
    have hle : (d i).factorization p ≤ I.sup (fun j => (d j).factorization p) :=
      Finset.le_sup (f := fun j => (d j).factorization p) hi
    dsimp only [exps]
    omega
  let ch := buildChain exps δ d r ps hpr hδ I_fin
  have hcover_space : ∀ x : Space (modsOf ps exps),
      inAnyBad ch x = true ∨
      ∃ i ∈ I \ I_fin, memBox (congBox ps exps (d i) (r i)) x = true := by
    intro x
    obtain ⟨z, hz⟩ := exists_nat_matchesSpace (modsOf ps exps)
      (pairwise_coprime_modsOf exps ps hpr hnd) x
    obtain ⟨i, hi, hdvd⟩ := hcover (z : ℤ)
    by_cases hifin : i ∈ I_fin
    · left
      exact inAnyBad_buildChain_of_dvd exps δ d r ps hpr hnd hδ I_fin x (z : ℤ) hz
        (fun j hj => hsm j (hsub hj)) (fun j hj => hexp j (hsub hj)) ⟨i, hifin, hdvd⟩
    · right
      refine ⟨i, Finset.mem_sdiff.mpr ⟨hi, hifin⟩, ?_⟩
      exact memBox_congBox_of_dvd ps exps (d i) (r i) x (z : ℤ) (hexp i hi) hz hdvd
  have hmain := prob_cover_union_bound ch (I \ I_fin) (fun i => congBox ps exps (d i) (r i))
    hcover_space
  have hstage := stageBound_buildChain_le exps δ d r ps hpr hnd hδ I_fin
    (fun i hi => (hsm i (hsub hi)).1) (fun i hi => hexp i (hsub hi))
  have htail : ∑ i ∈ I \ I_fin, boxBound ch (congBox ps exps (d i) (r i)) ≤
      nuMaxList ps δ * ∑ i ∈ I \ I_fin, (1 : ℚ) / (d i : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hiI := (Finset.mem_sdiff.mp hi).1
    rw [boxBound_buildChain_congBox exps δ d r ps hpr hnd hδ I_fin (d i) (r i)
      (hsm i hiI).1 (hexp i hiI)]
    have hnu := nuList_le_nuMaxList ps δ (d i) hδ
    have hd_pos : (0 : ℚ) < (d i : ℚ) := by exact_mod_cast (hsm i hiI).1.1
    calc nuList ps δ (d i) / (d i : ℚ)
        ≤ nuMaxList ps δ / (d i : ℚ) := div_le_div_of_nonneg_right hnu (le_of_lt hd_pos)
      _ = nuMaxList ps δ * (1 / (d i : ℚ)) := by ring
  linarith

/-- Immediate `δ = 0` corollary of BBMST: every finite covering system of `ℤ` with moduli `d i ≥ 2`
satisfies `∑ i ∈ I, (1 : ℚ) / d i ≥ 1`. -/
theorem covering_sum_inv_ge_one {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (d : ι → ℕ) (r : ι → ℤ)
    (hd : ∀ i ∈ I, 2 ≤ d i)
    (hcover : ∀ z : ℤ, ∃ i ∈ I, (d i : ℤ) ∣ (z - r i)) :
    (1 : ℚ) ≤ ∑ i ∈ I, (1 : ℚ) / (d i : ℚ) := by
  let psFin : Finset ℕ := I.biUnion (fun i => (d i).primeFactors)
  let ps : List ℕ := psFin.toList
  have hpr : ∀ p ∈ ps, p.Prime := by
    intro p hp
    have hmem := Finset.mem_toList.mp hp
    obtain ⟨i, _, hip⟩ := Finset.mem_biUnion.mp hmem
    exact Nat.prime_of_mem_primeFactors hip
  have hnd : ps.Nodup := Finset.nodup_toList psFin
  have hsm : ∀ i ∈ I, IsSmooth ps (d i) ∧ 2 ≤ d i := by
    intro i hi
    have h2 := hd i hi
    refine ⟨⟨by omega, fun q hqp hqd => ?_⟩, h2⟩
    rw [Finset.mem_toList, Finset.mem_biUnion]
    exact ⟨i, hi, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩⟩
  have hbb := bbmst_covering_lower_bound I ∅ (Finset.empty_subset I) d r hcover ps hpr hnd hsm
    (fun _ => 0) (fun _ _ => ⟨le_rfl, by norm_num⟩)
  have hbb0 : bbmstBound d (fun _ => 0) ps ∅ = 0 := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [bbmstBound, ih]
  have hnu1 : nuMaxList ps (fun _ => 0) = 1 := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [nuMaxList, ih]
  simpa [hbb0, hnu1] using hbb

/-! ## Section 3: Parity-Conserved Reduction of Erdős #273 Solutions -/

/-- Effective modulus in System E on `2 mod 4`: halves even `q` and preserves odd `q`. -/
def qEff (q : ℕ) : ℕ :=
  if 2 ∣ q then q / 2 else q

theorem qEff_dvd (q : ℕ) : qEff q ∣ q := by
  unfold qEff
  split_ifs with h
  · exact Nat.div_dvd_of_dvd h
  · exact dvd_rfl

theorem qEff_ge_two {q : ℕ} (hq : 3 ≤ q) : 2 ≤ qEff q := by
  unfold qEff
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    omega
  · omega

theorem isSmooth_qEff {ps : List ℕ} {q : ℕ} (hq : 3 ≤ q) (hsm : IsSmooth ps q) :
    IsSmooth ps (qEff q) := by
  have h2 := qEff_ge_two hq
  exact ⟨by omega, fun r hr hrd => hsm.2 r hr (dvd_trans hrd (qEff_dvd q))⟩

theorem le_two_mul_qEff (q : ℕ) : q ≤ 2 * qEff q := by
  unfold qEff
  split_ifs with h
  · omega
  · omega

/-- A disjoint `(Q_O, Q_E)` parity-conserved split extracted from any Erdős #273 solution:
`Q_O` covers `ℤ` directly and `Q_E` covers `ℤ` with effective moduli `qEff`. -/
structure ParitySplit where
  Q_O : Finset ℕ
  Q_E : Finset ℕ
  disj : Disjoint Q_O Q_E
  ge3_O : ∀ q ∈ Q_O, 3 ≤ q ∧ (2 * q + 1).Prime
  ge3_E : ∀ q ∈ Q_E, 3 ≤ q ∧ (2 * q + 1).Prime
  r_O : ℕ → ℤ
  r_E : ℕ → ℤ
  cover_O : ∀ k : ℤ, ∃ q ∈ Q_O, (q : ℤ) ∣ (k - r_O q)
  cover_E : ∀ k : ℤ, ∃ q ∈ Q_E, (qEff q : ℤ) ∣ (k - r_E q)

/-- Extract a disjoint `ParitySplit` from any solution to Erdős Problem #273. -/
theorem paritySplit_of_erdos273
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    ∃ sp : ParitySplit, ∀ q ∈ sp.Q_O ∪ sp.Q_E, ∃ i, p i = 2 * q + 1 := by
  classical
  have : Fintype c.ι := c.fintypeIndex
  let qOf : c.ι → ℕ := fun i => (p i - 1) / 2
  have hq_spec : ∀ i, 2 * qOf i = p i - 1 ∧ 2 * qOf i + 1 = p i ∧ 2 ≤ qOf i := by
    intro i
    obtain ⟨hpr, h5, _⟩ := hp i
    have hodd : p i % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (p i) with h0 | h1
      · have h2dvd : 2 ∣ p i := Nat.dvd_of_mod_eq_zero h0
        have heq : 2 = p i := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2dvd
        omega
      · exact h1
    dsimp only [qOf]
    omega
  have hq_inj : Function.Injective qOf := by
    intro i j hij
    have hmod_eq : p i - 1 = p j - 1 := by
      have hi := (hq_spec i).1
      have hj := (hq_spec j).1
      omega
    apply c.injective_moduli
    rw [(hp i).2.2, (hp j).2.2, hmod_eq]
  -- Shift residues so that if qOf i₀ = 2 (p = 5) is present, its residue becomes 0 (mod 4).
  let shift : ℤ := if h : ∃ i, qOf i = 2 then c.residue h.choose else 0
  let r' : c.ι → ℤ := fun i => c.residue i - shift
  have hr'_zero_of_two : ∀ i, qOf i = 2 → r' i = 0 := by
    intro i hi
    have hex : ∃ j, qOf j = 2 := ⟨i, hi⟩
    have heq : i = hex.choose := hq_inj (hi.trans hex.choose_spec.symm)
    simp only [r', shift, hex, ↓reduceDIte, heq, sub_self]
  have hcover' : ∀ x : ℤ, ∃ i, ((2 * qOf i : ℕ) : ℤ) ∣ (x - r' i) := by
    intro x
    have hmem : x + shift ∈ ⋃ i, c.coset i := by rw [c.iUnion_cosets]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    refine ⟨i, ?_⟩
    have hcos : x + shift ∈ ({c.residue i} : Set ℤ) + (Ideal.span {((p i - 1 : ℕ) : ℤ)} : Set ℤ) := by
      simpa [CoveringSystem.coset, (hp i).2.2] using hi
    have hdvd : ((p i - 1 : ℕ) : ℤ) ∣ (x + shift - c.residue i) :=
      (mem_coset_ideal_span_iff _ _ _).mp hcos
    rw [← (hq_spec i).1] at hdvd
    have heq : x + shift - c.residue i = x - r' i := by dsimp [r']; ring
    rwa [heq] at hdvd
  let I_O : Finset c.ι := Finset.univ.filter (fun i => 3 ≤ qOf i ∧ r' i % 2 ≠ 0)
  let I_E : Finset c.ι := Finset.univ.filter (fun i => 3 ≤ qOf i ∧ r' i % 2 = 0)
  let Q_O : Finset ℕ := I_O.image qOf
  let Q_E : Finset ℕ := I_E.image qOf
  have hdisj : Disjoint Q_O Q_E := by
    rw [Finset.disjoint_left]
    intro q hqO hqE
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hqO
    obtain ⟨i₂, hi₂, hqeq⟩ := Finset.mem_image.mp hqE
    have hi_eq : i₁ = i₂ := hq_inj hqeq.symm
    subst hi_eq
    have h1 := (Finset.mem_filter.mp hi₁).2.2
    have h2 := (Finset.mem_filter.mp hi₂).2.2
    exact h1 h2
  let r_O : ℕ → ℤ := fun q =>
    if h : ∃ i ∈ I_O, qOf i = q then (r' h.choose - 1) / 2 else 0
  let r_E : ℕ → ℤ := fun q =>
    if h : ∃ i ∈ I_E, qOf i = q then
      let s := r' h.choose / 2
      if 2 ∣ q then (s - 1) / 2 else (((q + 1) / 2 : ℕ) : ℤ) * (s - 1)
    else 0
  refine ⟨⟨Q_O, Q_E, hdisj, ?_, ?_, r_O, r_E, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨(Finset.mem_filter.mp hi).2.1, ?_⟩
    rw [(hq_spec i).2.1]
    exact (hp i).1
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨(Finset.mem_filter.mp hi).2.1, ?_⟩
    rw [(hq_spec i).2.1]
    exact (hp i).1
  · intro k
    obtain ⟨i, ⟨t, ht⟩⟩ := hcover' (2 * k + 1)
    push_cast at ht
    have hodd : r' i % 2 ≠ 0 := by
      have : 2 * k + 1 - r' i = 2 * ((qOf i : ℤ) * t) := by linarith
      omega
    have hge3 : 3 ≤ qOf i := by
      have hge2 := (hq_spec i).2.2
      by_contra hlt
      have h2 : qOf i = 2 := by omega
      have hz := hr'_zero_of_two i h2
      omega
    have hiO : i ∈ I_O := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge3, hodd⟩
    have hex : ∃ j ∈ I_O, qOf j = qOf i := ⟨i, hiO, rfl⟩
    have hch : hex.choose = i := hq_inj hex.choose_spec.2
    refine ⟨qOf i, Finset.mem_image_of_mem qOf hiO, ⟨t, ?_⟩⟩
    have hrO : r_O (qOf i) = (r' i - 1) / 2 := by simp only [r_O, hex, ↓reduceDIte, hch]
    rw [hrO]
    have h2eq : 2 * ((r' i - 1) / 2) = r' i - 1 := by omega
    linarith
  · intro k
    obtain ⟨i, ⟨t, ht⟩⟩ := hcover' (4 * k + 2)
    push_cast at ht
    have heven : r' i % 2 = 0 := by
      have : 4 * k + 2 - r' i = 2 * ((qOf i : ℤ) * t) := by linarith
      omega
    have hge3 : 3 ≤ qOf i := by
      have hge2 := (hq_spec i).2.2
      by_contra hlt
      have h2 : qOf i = 2 := by omega
      have hz := hr'_zero_of_two i h2
      rw [h2, hz] at ht
      push_cast at ht
      omega
    have hiE : i ∈ I_E := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge3, heven⟩
    have hex : ∃ j ∈ I_E, qOf j = qOf i := ⟨i, hiE, rfl⟩
    have hch : hex.choose = i := hq_inj hex.choose_spec.2
    refine ⟨qOf i, Finset.mem_image_of_mem qOf hiE, ?_⟩
    set s : ℤ := r' i / 2
    have hs : 2 * s = r' i := by omega
    have hq_dvd : (qOf i : ℤ) ∣ (2 * k + 1 - s) := ⟨t, by linarith⟩
    by_cases h2q : 2 ∣ qOf i
    · have hrE : r_E (qOf i) = (s - 1) / 2 := by
        simp only [r_E, hex, ↓reduceDIte, hch, h2q, ↓reduceIte, s]
      rw [hrE]
      simp only [qEff, h2q, ↓reduceIte]
      obtain ⟨q', hq'⟩ := h2q
      have hq'div : qOf i / 2 = q' := by omega
      rw [hq'div]
      refine ⟨t, ?_⟩
      have hq'Z : (qOf i : ℤ) = 2 * (q' : ℤ) := by exact_mod_cast hq'
      have h2t : 2 * k + 1 - s = 2 * (q' : ℤ) * t := by
        have h1 : 2 * k + 1 - s = (qOf i : ℤ) * t := by linarith
        rw [h1, hq'Z]
      have hs_odd : s % 2 = 1 := by
        have : 2 * k + 1 - s = 2 * ((q' : ℤ) * t) := by linarith
        omega
      have h2s : 2 * ((s - 1) / 2) = s - 1 := by omega
      linarith
    · have hrE : r_E (qOf i) = (((qOf i + 1) / 2 : ℕ) : ℤ) * (s - 1) := by
        simp only [r_E, hex, ↓reduceDIte, hch, h2q, ↓reduceIte, s]
      rw [hrE]
      simp only [qEff, h2q, ↓reduceIte]
      have hodd_q : qOf i % 2 = 1 := by omega
      have h2half : (2 : ℤ) * (((qOf i + 1) / 2 : ℕ) : ℤ) = (qOf i : ℤ) + 1 := by omega
      have h2dvd : (qOf i : ℤ) ∣ 2 * (k - (((qOf i + 1) / 2 : ℕ) : ℤ) * (s - 1)) := by
        refine ⟨t - (s - 1), ?_⟩
        have h1 : 2 * k + 1 - s = (qOf i : ℤ) * t := by linarith
        calc 2 * (k - (((qOf i + 1) / 2 : ℕ) : ℤ) * (s - 1))
            = 2 * k - (2 * (((qOf i + 1) / 2 : ℕ) : ℤ)) * (s - 1) := by ring
          _ = 2 * k - ((qOf i : ℤ) + 1) * (s - 1) := by rw [h2half]
          _ = (2 * k + 1 - s) - (qOf i : ℤ) * (s - 1) := by ring
          _ = (qOf i : ℤ) * t - (qOf i : ℤ) * (s - 1) := by rw [h1]
          _ = (qOf i : ℤ) * (t - (s - 1)) := by ring
      have hcop : IsCoprime (qOf i : ℤ) 2 := by
        have hnc : Nat.Coprime (qOf i) 2 := by
          rw [Nat.coprime_comm]
          exact Nat.prime_two.coprime_iff_not_dvd.mpr h2q
        exact_mod_cast hnc.isCoprime
      exact hcop.dvd_of_dvd_mul_left h2dvd
  · intro q hq
    rcases Finset.mem_union.mp hq with hO | hE
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hO
      exact ⟨i, (hq_spec i).2.1.symm⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
      exact ⟨i, (hq_spec i).2.1.symm⟩

/-- **Exact Parity Conservation Law**: `∑_{q ∈ Q_O ∪ Q_E} 1/q ≥ 3/2`. -/
theorem parity_conservation_ge_three_halves (sp : ParitySplit) :
    (3 : ℚ) / 2 ≤ ∑ q ∈ sp.Q_O ∪ sp.Q_E, (1 : ℚ) / (q : ℚ) := by
  have hO := covering_sum_inv_ge_one sp.Q_O id sp.r_O
    (fun q hq => by simp only [id_eq]; have := (sp.ge3_O q hq).1; omega) sp.cover_O
  have hE := covering_sum_inv_ge_one sp.Q_E qEff sp.r_E
    (fun q hq => qEff_ge_two (sp.ge3_E q hq).1) sp.cover_E
  have hE2 : ∑ q ∈ sp.Q_E, (1 : ℚ) / (qEff q : ℚ) ≤ 2 * ∑ q ∈ sp.Q_E, (1 : ℚ) / (q : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hq_pos : (0 : ℚ) < (q : ℚ) := by have := (sp.ge3_E q hq).1; positivity
    have hqe_pos : (0 : ℚ) < (qEff q : ℚ) := by have := qEff_ge_two (sp.ge3_E q hq).1; positivity
    have hle : (q : ℚ) ≤ 2 * (qEff q : ℚ) := by exact_mod_cast le_two_mul_qEff q
    rw [mul_one_div, div_le_div_iff₀ hqe_pos hq_pos]
    linarith
  rw [Finset.sum_union sp.disj]
  simp only [id_eq] at hO
  linarith

/-! ## Section 4: Soundness of the Fixed-Point Pre-Aggregated `BBMSTData` Engine -/

open BBMSTData

/-- Rational upper bound for `ceilDiv`: `(a : ℚ) / b ≤ ceilDiv a b`. -/
theorem div_le_ceilDiv (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (ceilDiv a b : ℚ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbQ]
  have h : a ≤ ((a + b - 1) / b) * b := by
    have hdiv := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at hdiv
    omega
  exact_mod_cast h

/-- Scaled rational upper bound: `(a : ℚ) / b ≤ (ceilDiv (a * S) b : ℚ) / S`. -/
theorem div_le_ceilDiv_div_scale (a b S : ℕ) (hb : 0 < b) (hS : 0 < S) :
    (a : ℚ) / (b : ℚ) ≤ (ceilDiv (a * S) b : ℚ) / (S : ℚ) := by
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  rw [le_div_iff₀ hS_pos]
  calc (a : ℚ) / (b : ℚ) * (S : ℚ) = ((a * S : ℕ) : ℚ) / (b : ℚ) := by push_cast; ring
    _ ≤ (ceilDiv (a * S) b : ℚ) := div_le_ceilDiv (a * S) b hb

private theorem two_mul_mod_lt {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) : 2 * (a % b) < a := by
  by_cases h2 : 2 * b ≤ a
  · have hlt := Nat.mod_lt a hb
    omega
  · have hq : a / b = 1 := by
      have hge : 1 ≤ a / b := Nat.div_pos hba hb
      have hlt : a / b < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hdiv := Nat.div_add_mod a b
    rw [hq] at hdiv
    omega

/-- `gcdFuel fuel a b = Nat.gcd a b` whenever `b < 2 ^ (fuel / 2)`. -/
theorem gcdFuel_eq_gcd : ∀ (fuel a b : ℕ), b < 2 ^ (fuel / 2) → gcdFuel fuel a b = Nat.gcd a b
  | 0, a, b, hb => by
      have hb0 : b = 0 := by simp at hb; omega
      subst hb0
      simp [gcdFuel]
  | 1, a, b, hb => by
      have hb0 : b = 0 := by simp at hb; omega
      subst hb0
      simp [gcdFuel]
  | fuel + 2, a, b, hb => by
      by_cases hb0 : b = 0
      · subst hb0
        simp [gcdFuel]
      · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
        have hb_beq : (b == 0) = false := beq_false_of_ne hb0
        simp only [gcdFuel, hb_beq, Bool.false_eq_true, ↓reduceIte]
        by_cases hm0 : a % b = 0
        · simp only [hm0, beq_self_eq_true, ↓reduceIte]
          rw [Nat.gcd_comm a b, Nat.gcd_rec, hm0, Nat.gcd_zero_left]
        · have hm_pos : 0 < a % b := Nat.pos_of_ne_zero hm0
          have hm_beq : (a % b == 0) = false := beq_false_of_ne hm0
          simp only [hm_beq, Bool.false_eq_true, ↓reduceIte]
          have hlt_b : a % b < b := Nat.mod_lt a hb_pos
          have hhalf : 2 * (b % (a % b)) < b := two_mul_mod_lt hm_pos (Nat.le_of_lt hlt_b)
          have hpow : 2 ^ ((fuel + 2) / 2) = 2 * 2 ^ (fuel / 2) := by
            have hdiv : (fuel + 2) / 2 = fuel / 2 + 1 := by omega
            rw [hdiv, pow_succ']
          have hlt2 : b % (a % b) < 2 ^ (fuel / 2) := by omega
          rw [gcdFuel_eq_gcd fuel (a % b) (b % (a % b)) hlt2]
          calc (a % b).gcd (b % (a % b))
              = (b % (a % b)).gcd (a % b) := Nat.gcd_comm _ _
            _ = (a % b).gcd b := (Nat.gcd_rec (a % b) b).symm
            _ = b.gcd a := (Nat.gcd_rec b a).symm
            _ = a.gcd b := Nat.gcd_comm _ _

theorem natLcm_eq_lcm {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) (hb_lt : b < 32768) :
    natLcm a b = Nat.lcm a b := by
  have hgcd : gcdFuel 30 a b = Nat.gcd a b :=
    gcdFuel_eq_gcd 30 a b (by simpa using hb_lt)
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hg_ne : (Nat.gcd a b == 0) = false := beq_false_of_ne (Nat.ne_of_gt hg_pos)
  simp only [natLcm, hgcd, hg_ne, Bool.false_eq_true, ↓reduceIte]
  have hmul : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  have hdvd : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have h1 : Nat.gcd a b * ((a / Nat.gcd a b) * b) = Nat.gcd a b * Nat.lcm a b := by
    calc Nat.gcd a b * ((a / Nat.gcd a b) * b)
        = (Nat.gcd a b * (a / Nat.gcd a b)) * b := by ring
      _ = a * b := by rw [Nat.mul_div_cancel' hdvd]
      _ = Nat.gcd a b * Nat.lcm a b := hmul.symm
  exact Nat.eq_of_mul_eq_mul_left hg_pos h1

/-! ### Bucket Table Evaluation Lemmas -/

/-- Rational evaluation of a bucket table against key weight `f : κ → ℚ`. -/
def evalBuckets {κ : Type} (f : κ → ℚ) : List (κ × ℕ) → ℚ
  | [] => 0
  | (k, v) :: rest => (v : ℚ) * f k + evalBuckets f rest

theorem evalBuckets_addBucket {κ : Type} [BEq κ] [LawfulBEq κ] (f : κ → ℚ)
    (k : κ) (v : ℕ) (tbl : List (κ × ℕ)) :
    evalBuckets f (addBucket k v tbl) = (v : ℚ) * f k + evalBuckets f tbl := by
  induction tbl with
  | nil => simp [addBucket, evalBuckets]
  | cons kv rest ih =>
      rcases kv with ⟨k', v'⟩
      simp only [addBucket]
      split_ifs with h
      · have hk : k = k' := beq_iff_eq.mp h
        subst hk
        simp only [evalBuckets, Nat.cast_add]
        ring
      · simp only [evalBuckets, ih]
        ring

theorem evalBuckets_mergeTables {κ : Type} [BEq κ] [LawfulBEq κ] (f : κ → ℚ)
    (t₁ t₂ : List (κ × ℕ)) :
    evalBuckets f (mergeTables t₁ t₂) = evalBuckets f t₁ + evalBuckets f t₂ := by
  unfold mergeTables
  induction t₂ generalizing t₁ with
  | nil => simp [evalBuckets]
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [List.foldl_cons, ih, evalBuckets_addBucket, evalBuckets]
      ring

theorem evalBuckets_mergeTablePairs {κ : Type} [BEq κ] [LawfulBEq κ] (f : κ → ℚ)
    (ts : List (List (κ × ℕ))) :
    ((mergeTablePairs ts).map (evalBuckets f)).sum = (ts.map (evalBuckets f)).sum := by
  match ts with
  | [] => simp [mergeTablePairs]
  | [t] => simp [mergeTablePairs]
  | t₁ :: t₂ :: rest =>
      simp only [mergeTablePairs, List.map_cons, List.sum_cons, evalBuckets_mergeTables,
        evalBuckets_mergeTablePairs f rest, add_assoc]

theorem evalBuckets_mergeTableListAux {κ : Type} [BEq κ] [LawfulBEq κ] (f : κ → ℚ) :
    ∀ (fuel : ℕ) (ts : List (List (κ × ℕ))),
      evalBuckets f (mergeTableListAux fuel ts) = (ts.map (evalBuckets f)).sum
  | _, [] => by simp [mergeTableListAux, evalBuckets]
  | _, [t] => by simp [mergeTableListAux]
  | 0, t₁ :: t₂ :: ts => by
      simp only [mergeTableListAux]
      have hfold : ∀ (xs : List (List (κ × ℕ))) (init : List (κ × ℕ)),
          evalBuckets f (xs.foldl mergeTables init) =
            evalBuckets f init + (xs.map (evalBuckets f)).sum := by
        intro xs
        induction xs with
        | nil => intro init; simp
        | cons x rs ih =>
            intro init
            simp only [List.foldl_cons, ih, evalBuckets_mergeTables, List.map_cons, List.sum_cons]
            ring
      rw [hfold]
      simp only [List.map_cons, List.sum_cons]
  | fuel + 1, t₁ :: t₂ :: rest => by
      simp only [mergeTableListAux]
      rw [evalBuckets_mergeTableListAux f fuel (mergeTablePairs (t₁ :: t₂ :: rest)),
          evalBuckets_mergeTablePairs]

theorem evalBuckets_mergeTableList {κ : Type} [BEq κ] [LawfulBEq κ] (f : κ → ℚ)
    (ts : List (List (κ × ℕ))) :
    evalBuckets f (mergeTableList ts) = (ts.map (evalBuckets f)).sum :=
  evalBuckets_mergeTableListAux f 10 ts

theorem evalBuckets_buildM1UChunk (S : ℕ) (f : BucketKey → ℚ) (c : List ModItem) :
    evalBuckets f (buildM1UChunk S c) =
      (c.map (fun u => (ceilDiv S u.q : ℚ) * f (u.mpp, min u.v2 2))).sum := by
  unfold buildM1UChunk
  suffices ∀ (init : List (BucketKey × ℕ)),
      evalBuckets f (c.foldl (fun tbl u => addBucket (u.mpp, min u.v2 2) (ceilDiv S u.q) tbl) init) =
      evalBuckets f init + (c.map (fun u => (ceilDiv S u.q : ℚ) * f (u.mpp, min u.v2 2))).sum by
    simpa [evalBuckets] using this []
  induction c with
  | nil => intro init; simp
  | cons u rest ih =>
      intro init
      simp only [List.foldl_cons, ih, evalBuckets_addBucket, List.map_cons, List.sum_cons]
      ring

theorem evalBuckets_buildM1UChunks (S : ℕ) (f : BucketKey → ℚ) (cs : List (List ModItem)) :
    evalBuckets f (buildM1UChunks S cs) =
      (cs.flatten.map (fun u => (ceilDiv S u.q : ℚ) * f (u.mpp, min u.v2 2))).sum := by
  unfold buildM1UChunks
  suffices ∀ (init : List (BucketKey × ℕ)),
      evalBuckets f (cs.foldl (fun tbl c => mergeTables tbl (buildM1UChunk S c)) init) =
      evalBuckets f init + (cs.flatten.map (fun u => (ceilDiv S u.q : ℚ) * f (u.mpp, min u.v2 2))).sum by
    simpa [evalBuckets] using this []
  induction cs with
  | nil => intro init; simp
  | cons c rest ih =>
      intro init
      simp only [List.foldl_cons, ih, evalBuckets_mergeTables, evalBuckets_buildM1UChunk,
        List.flatten_cons, List.map_append, List.sum_append]
      ring

def pairKey (u₁ u₂ : ModItem) : BucketKey :=
  (mergePrimes u₁.mpp u₂.mpp, min (max u₁.v2 u₂.v2) 2)

theorem evalBuckets_buildM2CrossChunk (S : ℕ) (f : BucketKey → ℚ)
    (c₁ c₂ : List ModItem) :
    evalBuckets f (buildM2CrossChunk S c₁ c₂) =
      (c₁.map (fun u₁ =>
        (c₂.map (fun u₂ =>
          (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp) : ℚ) *
            f (pairKey u₁ u₂))).sum)).sum := by
  unfold buildM2CrossChunk
  have hinner : ∀ (u₁ : ModItem) (init : List (BucketKey × ℕ)),
      evalBuckets f (c₂.foldl (fun tbl2 u₂ =>
        addBucket (pairKey u₁ u₂) (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp)) tbl2) init) =
      evalBuckets f init +
        (c₂.map (fun u₂ =>
          (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp) : ℚ) * f (pairKey u₁ u₂))).sum := by
    intro u₁
    induction c₂ with
    | nil => intro init; simp
    | cons u₂ rest ih =>
        intro init
        simp only [List.foldl_cons, ih, evalBuckets_addBucket, List.map_cons, List.sum_cons]
        ring
  suffices ∀ (init : List (BucketKey × ℕ)),
      evalBuckets f (c₁.foldl (fun tbl u₁ =>
        let row := c₂.foldl (fun tbl2 u₂ =>
          addBucket (pairKey u₁ u₂) (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp)) tbl2) []
        mergeTables tbl row) init) =
      evalBuckets f init +
        (c₁.map (fun u₁ =>
          (c₂.map (fun u₂ =>
            (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp) : ℚ) * f (pairKey u₁ u₂))).sum)).sum by
    simpa [pairKey, evalBuckets] using this []
  induction c₁ with
  | nil => intro init; simp
  | cons u₁ rest ih =>
      intro init
      simp only [List.foldl_cons, ih, evalBuckets_mergeTables, hinner u₁ [], evalBuckets,
        zero_add, List.map_cons, List.sum_cons]
      ring

theorem evalBuckets_buildM2CrossChunk_le (S : ℕ) (f : BucketKey → ℚ)
    (g : ModItem → ModItem → ℚ) (c₁ c₂ : List ModItem)
    (h1 : ∀ u ∈ c₁, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768)
    (h2 : ∀ u ∈ c₂, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768)
    (hg_symm : ∀ u₁ ∈ c₁, ∀ u₂ ∈ c₂, g u₁ u₂ = g u₂ u₁)
    (hg_le : ∀ u₁ ∈ c₁, ∀ u₂ ∈ c₂, 0 ≤ g u₁ u₂ ∧ g u₁ u₂ ≤ f (pairKey u₁ u₂)) :
    (c₁.map (fun u₁ =>
      (c₂.map (fun u₂ =>
        ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂ +
        ((S : ℚ) / ((u₂.pe * u₁.pe * Nat.lcm u₂.mp u₁.mp : ℕ) : ℚ)) * g u₂ u₁)).sum)).sum ≤
    evalBuckets f (buildM2CrossChunk S c₁ c₂) := by
  rw [evalBuckets_buildM2CrossChunk]
  have hsum_le : ∀ (xs : List ModItem) (p q : ModItem → ℚ),
      (∀ x ∈ xs, p x ≤ q x) → (xs.map p).sum ≤ (xs.map q).sum := by
    intro xs p q hpq
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hpq x List.mem_cons_self)
          (ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy)))
  apply hsum_le
  intro u₁ hu₁
  apply hsum_le
  intro u₂ hu₂
  obtain ⟨hpe₁, hmp₁, _⟩ := h1 u₁ hu₁
  obtain ⟨hpe₂, hmp₂, hlt₂⟩ := h2 u₂ hu₂
  have hlcm_eq : natLcm u₁.mp u₂.mp = Nat.lcm u₁.mp u₂.mp := natLcm_eq_lcm hmp₁ hmp₂ hlt₂
  have hlcm_pos : 0 < Nat.lcm u₁.mp u₂.mp := Nat.lcm_pos hmp₁ hmp₂
  have hden_pos : 0 < u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp := by positivity
  have hcomm_den : u₂.pe * u₁.pe * Nat.lcm u₂.mp u₁.mp = u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp := by
    rw [Nat.lcm_comm, mul_comm u₂.pe u₁.pe]
  obtain ⟨hg_nn, hg_f⟩ := hg_le u₁ hu₁ u₂ hu₂
  have hf_nn : 0 ≤ f (pairKey u₁ u₂) := le_trans hg_nn hg_f
  rw [hcomm_den, ← hg_symm u₁ hu₁ u₂ hu₂, hlcm_eq]
  have hcomb : ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂ +
      ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂ =
      (((2 * S : ℕ) : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂ := by
    push_cast; ring
  rw [hcomb]
  exact mul_le_mul (div_le_ceilDiv (2 * S) _ hden_pos) hg_f hg_nn (by positivity)

theorem evalBuckets_buildM2DiagChunk_le (S : ℕ) (f : BucketKey → ℚ)
    (g : ModItem → ModItem → ℚ) (c : List ModItem)
    (hc : ∀ u ∈ c, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768)
    (hg_symm : ∀ u₁ ∈ c, ∀ u₂ ∈ c, g u₁ u₂ = g u₂ u₁)
    (hg_le : ∀ u₁ ∈ c, ∀ u₂ ∈ c, 0 ≤ g u₁ u₂ ∧ g u₁ u₂ ≤ f (pairKey u₁ u₂)) :
    (c.map (fun u₁ =>
      (c.map (fun u₂ =>
        ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum ≤
    evalBuckets f (buildM2DiagChunk S c) := by
  induction c with
  | nil => simp [buildM2DiagChunk, evalBuckets]
  | cons u₁ rest ih =>
      have hu₁ := hc u₁ List.mem_cons_self
      have hrest := fun u hu => hc u (List.mem_cons_of_mem _ hu)
      have hih := ih hrest
        (fun a ha b hb => hg_symm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun a ha b hb => hg_le a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      -- Decompose the double sum on (u₁ :: rest) into diag + cross + rest×rest
      have hsplit :
          ((u₁ :: rest).map (fun a =>
            ((u₁ :: rest).map (fun b =>
              ((S : ℚ) / ((a.pe * b.pe * Nat.lcm a.mp b.mp : ℕ) : ℚ)) * g a b)).sum)).sum =
          ((S : ℚ) / ((u₁.pe * u₁.pe * Nat.lcm u₁.mp u₁.mp : ℕ) : ℚ)) * g u₁ u₁ +
          (rest.map (fun u₂ =>
            ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂ +
            ((S : ℚ) / ((u₂.pe * u₁.pe * Nat.lcm u₂.mp u₁.mp : ℕ) : ℚ)) * g u₂ u₁)).sum +
          (rest.map (fun a =>
            (rest.map (fun b =>
              ((S : ℚ) / ((a.pe * b.pe * Nat.lcm a.mp b.mp : ℕ) : ℚ)) * g a b)).sum)).sum := by
        simp only [List.map_cons, List.sum_cons]
        have hsum_add : ∀ (xs : List ModItem) (p q : ModItem → ℚ),
            (xs.map (fun x => p x + q x)).sum = (xs.map p).sum + (xs.map q).sum := by
          intro xs p q
          induction xs with
          | nil => simp
          | cons x r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
        rw [hsum_add, hsum_add]
        ring
      rw [hsplit]
      simp only [buildM2DiagChunk, evalBuckets_mergeTables]
      -- Evaluate `row`
      have hrow : ∀ (xs : List ModItem) (init : List (BucketKey × ℕ)),
          evalBuckets f (xs.foldl (fun tbl u₂ =>
            addBucket (pairKey u₁ u₂) (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp)) tbl) init) =
          evalBuckets f init +
            (xs.map (fun u₂ =>
              (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp) : ℚ) * f (pairKey u₁ u₂))).sum := by
        intro xs
        induction xs with
        | nil => intro init; simp
        | cons u₂ xs ihx =>
            intro init
            simp only [List.foldl_cons, ihx, evalBuckets_addBucket, List.map_cons, List.sum_cons]
            ring
      have hrow_eq :
          evalBuckets f (rest.foldl (fun tbl u₂ =>
            addBucket (mergePrimes u₁.mpp u₂.mpp, min (max u₁.v2 u₂.v2) 2)
              (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp)) tbl)
            [((mergePrimes u₁.mpp u₁.mpp, min u₁.v2 2), ceilDiv S (u₁.pe * u₁.pe * u₁.mp))]) =
          (ceilDiv S (u₁.pe * u₁.pe * u₁.mp) : ℚ) * f (pairKey u₁ u₁) +
          (rest.map (fun u₂ =>
            (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp) : ℚ) * f (pairKey u₁ u₂))).sum := by
        simpa [pairKey, evalBuckets] using hrow rest
          [((mergePrimes u₁.mpp u₁.mpp, min u₁.v2 2), ceilDiv S (u₁.pe * u₁.pe * u₁.mp))]
      rw [hrow_eq]
      apply add_le_add _ hih
      apply add_le_add
      · obtain ⟨hg_nn, hg_f⟩ := hg_le u₁ List.mem_cons_self u₁ List.mem_cons_self
        have hden_pos : 0 < u₁.pe * u₁.pe * u₁.mp := by obtain ⟨h1, h2, _⟩ := hu₁; positivity
        rw [Nat.lcm_self]
        exact mul_le_mul (div_le_ceilDiv S _ hden_pos) hg_f hg_nn (by positivity)
      · have hcross := evalBuckets_buildM2CrossChunk_le S f g [u₁] rest
          (fun u hu => by simp only [List.mem_singleton] at hu; rcases hu with rfl; exact hu₁)
          hrest
          (fun a ha b hb => by simp only [List.mem_singleton] at ha; subst ha; exact hg_symm a List.mem_cons_self b (List.mem_cons_of_mem _ hb))
          (fun a ha b hb => by simp only [List.mem_singleton] at ha; subst ha; exact hg_le a List.mem_cons_self b (List.mem_cons_of_mem _ hb))
        rw [evalBuckets_buildM2CrossChunk] at hcross
        simpa using hcross

theorem evalBuckets_buildM2UUChunks_le (S : ℕ) (f : BucketKey → ℚ)
    (g : ModItem → ModItem → ℚ) (cs : List (List ModItem))
    (hcs : ∀ u ∈ cs.flatten, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768)
    (hg_symm : ∀ u₁ ∈ cs.flatten, ∀ u₂ ∈ cs.flatten, g u₁ u₂ = g u₂ u₁)
    (hg_le : ∀ u₁ ∈ cs.flatten, ∀ u₂ ∈ cs.flatten, 0 ≤ g u₁ u₂ ∧ g u₁ u₂ ≤ f (pairKey u₁ u₂)) :
    (cs.flatten.map (fun u₁ =>
      (cs.flatten.map (fun u₂ =>
        ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum ≤
    evalBuckets f (buildM2UUChunks S cs) := by
  unfold buildM2UUChunks
  rw [evalBuckets_mergeTableList]
  induction cs with
  | nil => simp [buildM2UURows]
  | cons c rest ih =>
      have hc : ∀ u ∈ c, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768 :=
        fun u hu => hcs u (by simp [hu])
      have hrest : ∀ u ∈ rest.flatten, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768 :=
        fun u hu => hcs u (by simp [hu])
      have hih := ih hrest
        (fun a ha b hb => hg_symm a (by simp [ha]) b (by simp [hb]))
        (fun a ha b hb => hg_le a (by simp [ha]) b (by simp [hb]))
      have hsplit :
          ((c ++ rest.flatten).map (fun u₁ =>
            ((c ++ rest.flatten).map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum =
          (c.map (fun u₁ =>
            (c.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum +
          (c.map (fun u₁ =>
            (rest.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂ +
              ((S : ℚ) / ((u₂.pe * u₁.pe * Nat.lcm u₂.mp u₁.mp : ℕ) : ℚ)) * g u₂ u₁)).sum)).sum +
          (rest.flatten.map (fun u₁ =>
            (rest.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum := by
        have hsum_add : ∀ (xs : List ModItem) (p q : ModItem → ℚ),
            (xs.map (fun x => p x + q x)).sum = (xs.map p).sum + (xs.map q).sum := by
          intro xs p q
          induction xs with
          | nil => simp
          | cons x r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
        have hswap : ∀ (xs ys : List ModItem) (h : ModItem → ModItem → ℚ),
            (xs.map (fun x => (ys.map (fun y => h x y)).sum)).sum =
            (ys.map (fun y => (xs.map (fun x => h x y)).sum)).sum := by
          intro xs ys h
          induction xs with
          | nil =>
              induction ys with
              | nil => simp
              | cons y r _ => simp
          | cons x r ihx =>
              simp only [List.map_cons, List.sum_cons, ihx]
              exact (hsum_add ys (fun y => h x y) (fun y => (r.map (fun a => h a y)).sum)).symm
        simp only [List.map_append, List.sum_append]
        have h1 : (c.map (fun u₁ => (rest.flatten.map (fun u₂ =>
            ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂ +
            ((S : ℚ) / ((u₂.pe * u₁.pe * Nat.lcm u₂.mp u₁.mp : ℕ) : ℚ)) * g u₂ u₁)).sum)).sum =
          (c.map (fun u₁ => (rest.flatten.map (fun u₂ =>
            ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum +
          (rest.flatten.map (fun u₂ => (c.map (fun u₁ =>
            ((S : ℚ) / ((u₂.pe * u₁.pe * Nat.lcm u₂.mp u₁.mp : ℕ) : ℚ)) * g u₂ u₁)).sum)).sum := by
          have h1a : (c.map (fun u₁ => (rest.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂ +
              ((S : ℚ) / ((u₂.pe * u₁.pe * Nat.lcm u₂.mp u₁.mp : ℕ) : ℚ)) * g u₂ u₁)).sum)).sum =
            (c.map (fun u₁ => (rest.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum +
              (rest.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₂.pe * u₁.pe * Nat.lcm u₂.mp u₁.mp : ℕ) : ℚ)) * g u₂ u₁)).sum)).sum := by
            congr 1; apply List.map_congr_left; intro u₁ _
            exact hsum_add rest.flatten _ _
          rw [h1a, hsum_add]
          congr 1
          exact hswap c rest.flatten _
        have h2a : (c.map (fun u₁ => (c.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum +
            (rest.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum =
          (c.map (fun u₁ => (c.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum +
          (c.map (fun u₁ => (rest.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum :=
          hsum_add c _ _
        have h2b : (rest.flatten.map (fun u₁ => (c.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum +
            (rest.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum =
          (rest.flatten.map (fun u₁ => (c.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum +
          (rest.flatten.map (fun u₁ => (rest.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂)).sum)).sum :=
          hsum_add rest.flatten _ _
        rw [h1, h2a, h2b]
        ring
      simp only [List.flatten_cons, buildM2UURows, List.map_cons, List.sum_cons,
        evalBuckets_mergeTableList]
      rw [hsplit]
      apply add_le_add _ hih
      apply add_le_add
      · exact evalBuckets_buildM2DiagChunk_le S f g c hc
          (fun a ha b hb => hg_symm a (by simp [ha]) b (by simp [hb]))
          (fun a ha b hb => hg_le a (by simp [ha]) b (by simp [hb]))
      · have hcross_all : ∀ (rs : List (List ModItem)),
            (∀ u ∈ rs.flatten, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768) →
            (∀ a ∈ c, ∀ b ∈ rs.flatten, g a b = g b a) →
            (∀ a ∈ c, ∀ b ∈ rs.flatten, 0 ≤ g a b ∧ g a b ≤ f (pairKey a b)) →
            (c.map (fun u₁ =>
              (rs.flatten.map (fun u₂ =>
                ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g u₁ u₂ +
                ((S : ℚ) / ((u₂.pe * u₁.pe * Nat.lcm u₂.mp u₁.mp : ℕ) : ℚ)) * g u₂ u₁)).sum)).sum ≤
            ((rs.map (buildM2CrossChunk S c)).map (evalBuckets f)).sum := by
          intro rs
          induction rs with
          | nil => intro _ _ _; simp
          | cons c₂ rs' ihr =>
              intro hrs hgs hgl
              have hcross := evalBuckets_buildM2CrossChunk_le S f g c c₂ hc
                (fun u hu => hrs u (by simp [hu]))
                (fun a ha b hb => hgs a ha b (by simp [hb]))
                (fun a ha b hb => hgl a ha b (by simp [hb]))
              have hrest2 := ihr
                (fun u hu => hrs u (by simp [hu]))
                (fun a ha b hb => hgs a ha b (by simp [hb]))
                (fun a ha b hb => hgl a ha b (by simp [hb]))
              simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons,
                List.sum_cons]
              have hsum_add : ∀ (xs : List ModItem) (p q : ModItem → ℚ),
                  (xs.map (fun x => p x + q x)).sum = (xs.map p).sum + (xs.map q).sum := by
                intro xs p q
                induction xs with
                | nil => simp
                | cons x r ihs => simp only [List.map_cons, List.sum_cons, ihs]; ring
              rw [hsum_add]
              exact add_le_add hcross hrest2
        exact hcross_all rest hrest
          (fun a ha b hb => hg_symm a (by simp [ha]) b (by simp [hb]))
          (fun a ha b hb => hg_le a (by simp [ha]) b (by simp [hb]))

theorem evalBuckets_buildM2BU_one_le (S : ℕ) (f : BucketKey → ℚ)
    (g : ModItem → ModItem → ℚ) (b : ModItem) (cs : List (List ModItem))
    (hb : 0 < b.pe ∧ 0 < b.mp ∧ b.mp < 32768)
    (hcs : ∀ u ∈ cs.flatten, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768)
    (hg_symm : ∀ u ∈ cs.flatten, g b u = g u b)
    (hg_le : ∀ u ∈ cs.flatten, 0 ≤ g b u ∧ g b u ≤ f (pairKey b u)) :
    (cs.flatten.map (fun u =>
      ((S : ℚ) / ((b.pe * u.pe * Nat.lcm b.mp u.mp : ℕ) : ℚ)) * g b u +
      ((S : ℚ) / ((u.pe * b.pe * Nat.lcm u.mp b.mp : ℕ) : ℚ)) * g u b)).sum ≤
    evalBuckets f (mergeTableList (cs.map (buildM2CrossChunk S [b]))) := by
  rw [evalBuckets_mergeTableList]
  induction cs with
  | nil => simp
  | cons c rest ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have hcross := evalBuckets_buildM2CrossChunk_le S f g [b] c
        (fun u hu => by simp at hu; subst hu; exact hb)
        (fun u hu => hcs u (by simp [hu]))
        (fun a ha u hu => by simp at ha; subst ha; exact hg_symm u (by simp [hu]))
        (fun a ha u hu => by simp at ha; subst ha; exact hg_le u (by simp [hu]))
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcross
      exact add_le_add hcross (ih
        (fun u hu => hcs u (by simp [hu]))
        (fun u hu => hg_symm u (by simp [hu]))
        (fun u hu => hg_le u (by simp [hu])))

/-! ### `deltaOf`, `nuND`, and `foldl` Ceil-Sum Soundness -/

/-- Rational distortion function `δ p = lookupD defaultHi base dlist p / denom`. -/
def deltaOf (denom defaultHi : ℕ) (base dlist : List (ℕ × ℕ)) (p : ℕ) : ℚ :=
  (lookupD defaultHi base dlist p : ℚ) / (denom : ℚ)

theorem lookupD_lt_denom {denom defaultHi : ℕ} {base dlist : List (ℕ × ℕ)}
    (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (hden : 0 < denom) (p : ℕ) :
    lookupD defaultHi base dlist p < denom := by
  have hlook : ∀ (xs : List (ℕ × ℕ)) (n : ℕ),
      xs.all (fun kv => kv.2 < denom) = true → lookupList xs p = some n → n < denom := by
    intro xs n hall hres
    induction xs with
    | nil => simp [lookupList] at hres
    | cons kv rest ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
        simp only [lookupList] at hres
        split_ifs at hres
        · injection hres with h; subst h; exact hall.1
        · exact ih hall.2 hres
  unfold lookupD
  cases h1 : lookupList dlist p with
  | some n => exact hlook dlist n hdlist h1
  | none =>
      cases h2 : lookupList base p with
      | some n => exact hlook base n hbase h2
      | none => split_ifs <;> omega

theorem deltaOf_bounds {denom defaultHi : ℕ} {base dlist : List (ℕ × ℕ)}
    (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true) (p : ℕ) :
    0 ≤ deltaOf denom defaultHi base dlist p ∧ deltaOf denom defaultHi base dlist p < 1 := by
  unfold deltaOf
  have hdQ : (0 : ℚ) < (denom : ℚ) := by exact_mod_cast hden
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hdQ]
  exact_mod_cast lookupD_lt_denom hdef hbase hdlist hden p

def nuFactor (denom defaultHi : ℕ) (base dlist : List (ℕ × ℕ))
    (skip2 : Bool) (r : ℕ) : ℚ :=
  if skip2 && r == 2 then 1 else 1 / (1 - deltaOf denom defaultHi base dlist r)

theorem nuND_pos_and_eq (denom defaultHi : ℕ) (base dlist : List (ℕ × ℕ))
    (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (skip2 : Bool) (supp : List ℕ) :
    0 < (nuND denom defaultHi base dlist skip2 supp).2 ∧
    ((nuND denom defaultHi base dlist skip2 supp).1 : ℚ) /
      ((nuND denom defaultHi base dlist skip2 supp).2 : ℚ) =
      (supp.map (nuFactor denom defaultHi base dlist skip2)).prod := by
  unfold nuND
  suffices ∀ (acc : ℕ × ℕ), 0 < acc.2 →
      let res := supp.foldl (fun (a : ℕ × ℕ) r =>
        if skip2 && r == 2 then a
        else
          let d := lookupD defaultHi base dlist r
          if d == 0 then a else (a.1 * denom, a.2 * (denom - d))) acc
      0 < res.2 ∧ (res.1 : ℚ) / (res.2 : ℚ) =
        ((acc.1 : ℚ) / (acc.2 : ℚ)) * (supp.map (nuFactor denom defaultHi base dlist skip2)).prod by
    simpa using this (1, 1) (by omega)
  induction supp with
  | nil => intro acc hacc; simp [hacc]
  | cons r rest ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      by_cases hskip : (skip2 && r == 2) = true
      · simp only [hskip, ↓reduceIte, nuFactor, one_mul]
        exact ih acc hacc
      · simp only [hskip, Bool.false_eq_true, ↓reduceIte, nuFactor]
        set d := lookupD defaultHi base dlist r
        have hd_lt : d < denom := lookupD_lt_denom hdef hbase hdlist hden r
        by_cases hd0 : d = 0
        · have hbeq : (d == 0) = true := beq_iff_eq.mpr hd0
          have hdel0 : deltaOf denom defaultHi base dlist r = 0 := by simp [deltaOf, d, hd0]
          simp only [hbeq, ↓reduceIte, hdel0, sub_zero, div_one, one_mul]
          exact ih acc hacc
        · have hbeq : (d == 0) = false := beq_false_of_ne hd0
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          have hacc2 : 0 < acc.2 * (denom - d) := mul_pos hacc (by omega)
          obtain ⟨hpos, heq⟩ := ih (acc.1 * denom, acc.2 * (denom - d)) hacc2
          refine ⟨hpos, ?_⟩
          rw [heq]
          have hstep : ((acc.1 * denom : ℕ) : ℚ) / ((acc.2 * (denom - d) : ℕ) : ℚ) =
              ((acc.1 : ℚ) / (acc.2 : ℚ)) * (1 / (1 - deltaOf denom defaultHi base dlist r)) := by
            have hsub : ((denom - d : ℕ) : ℚ) = (denom : ℚ) - (d : ℚ) := by
              rw [Nat.cast_sub (Nat.le_of_lt hd_lt)]
            have hdQ : (0 : ℚ) < (denom : ℚ) := by exact_mod_cast hden
            have hsub_pos : (0 : ℚ) < (denom : ℚ) - (d : ℚ) := by
              have : (d : ℚ) < (denom : ℚ) := by exact_mod_cast hd_lt
              linarith
            have hacc_ne : (acc.2 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hacc
            simp only [deltaOf, d, Nat.cast_mul, hsub]
            field_simp
          rw [hstep, mul_assoc]

private theorem finset_prod_le_list_prod {f : ℕ → ℚ} (hf : ∀ x, 1 ≤ f x) :
    ∀ (L : List ℕ) (A : Finset ℕ), (∀ x ∈ A, x ∈ L) → ∏ x ∈ A, f x ≤ (L.map f).prod
  | [], A, hA => by
      have hAe : A = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => List.not_mem_nil (hA x hx))
      subst hAe; simp
  | x :: xs, A, hA => by
      simp only [List.map_cons, List.prod_cons]
      have hfx : 1 ≤ f x := hf x
      by_cases hx : x ∈ A
      · have hsub : ∀ y ∈ A.erase x, y ∈ xs := by
          intro y hy
          have hmem := Finset.mem_erase.mp hy
          rcases List.mem_cons.mp (hA y hmem.2) with rfl | hxs
          · exact absurd rfl hmem.1
          · exact hxs
        rw [← Finset.mul_prod_erase A f hx]
        exact mul_le_mul_of_nonneg_left (finset_prod_le_list_prod hf xs (A.erase x) hsub) (by linarith)
      · have hsub : ∀ y ∈ A, y ∈ xs := by
          intro y hy
          rcases List.mem_cons.mp (hA y hy) with rfl | hxs
          · exact absurd hy hx
          · exact hxs
        have hih := finset_prod_le_list_prod hf xs A hsub
        have hnn : 0 ≤ ∏ y ∈ A, f y := Finset.prod_nonneg (fun y _ => by linarith [hf y])
        calc ∏ y ∈ A, f y = 1 * ∏ y ∈ A, f y := (one_mul _).symm
          _ ≤ f x * (xs.map f).prod := mul_le_mul hfx hih hnn (by linarith)

private theorem nuList_eq_finset_prod (δ : ℕ → ℚ) (m : ℕ) :
    ∀ (ps : List ℕ), ps.Nodup →
      nuList ps δ m = ∏ r ∈ ps.toFinset.filter (fun r => r ∣ m), (1 / (1 - δ r))
  | [], _ => by simp [nuList]
  | p :: ps, hnd => by
      rw [List.nodup_cons] at hnd
      simp only [nuList, List.toFinset_cons]
      rw [nuList_eq_finset_prod δ m ps hnd.2]
      by_cases hpm : p ∣ m
      · have hnot : p ∉ ps.toFinset.filter (fun r => r ∣ m) := by
          simp [hnd.1]
        have hfilt : (insert p ps.toFinset).filter (fun r => r ∣ m) =
            insert p (ps.toFinset.filter (fun r => r ∣ m)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hr, hd⟩; exact Or.inl rfl; exact Or.inr ⟨hr, hd⟩
          · rintro (rfl | ⟨hr, hd⟩); exact ⟨Or.inl rfl, hpm⟩; exact ⟨Or.inr hr, hd⟩
        rw [hfilt, Finset.prod_insert hnot]
        simp [hpm]
      · have hfilt : (insert p ps.toFinset).filter (fun r => r ∣ m) =
            ps.toFinset.filter (fun r => r ∣ m) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hr, hd⟩; exact absurd hd hpm; exact ⟨hr, hd⟩
          · rintro ⟨hr, hd⟩; exact ⟨Or.inr hr, hd⟩
        rw [hfilt]
        simp [hpm]

theorem nuList_le_nuND (denom defaultHi : ℕ) (base dlist : List (ℕ × ℕ))
    (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (ps : List ℕ) (hnd : ps.Nodup) (skip2 : Bool) (m : ℕ) (supp : List ℕ)
    (hsub : ∀ r ∈ ps, r ∣ m → r ∈ supp)
    (hskip2 : skip2 = true → ¬ (2 ∣ m)) :
    nuList ps (deltaOf denom defaultHi base dlist) m ≤
      ((nuND denom defaultHi base dlist skip2 supp).1 : ℚ) /
        ((nuND denom defaultHi base dlist skip2 supp).2 : ℚ) := by
  rw [(nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist skip2 supp).2,
      nuList_eq_finset_prod _ m ps hnd]
  have hf_ge1 : ∀ r, 1 ≤ nuFactor denom defaultHi base dlist skip2 r := by
    intro r
    unfold nuFactor
    split_ifs
    · exact le_rfl
    · obtain ⟨h0, h1⟩ := deltaOf_bounds hden hdef hbase hdlist r
      rw [le_div_iff₀ (by linarith)]
      linarith
  have heq : ∏ r ∈ ps.toFinset.filter (fun r => r ∣ m),
        (1 / (1 - deltaOf denom defaultHi base dlist r)) =
      ∏ r ∈ ps.toFinset.filter (fun r => r ∣ m),
        nuFactor denom defaultHi base dlist skip2 r := by
    apply Finset.prod_congr rfl
    intro r hr
    have hrd : r ∣ m := (Finset.mem_filter.mp hr).2
    unfold nuFactor
    have hnot : (skip2 && r == 2) = false := by
      cases hs : skip2
      · simp
      · have hne : r ≠ 2 := fun h2 => hskip2 hs (h2 ▸ hrd)
        simp [beq_false_of_ne hne]
    simp [hnot]
  rw [heq]
  apply finset_prod_le_list_prod hf_ge1 supp
  intro r hr
  have hr' := Finset.mem_filter.mp hr
  exact hsub r (List.mem_toFinset.mp hr'.1) hr'.2

theorem nuMaxList_le_nuND (denom defaultHi : ℕ) (base dlist : List (ℕ × ℕ))
    (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (ps : List ℕ) (_hnd : ps.Nodup) :
    nuMaxList ps (deltaOf denom defaultHi base dlist) ≤
      ((nuND denom defaultHi base dlist false ps).1 : ℚ) /
        ((nuND denom defaultHi base dlist false ps).2 : ℚ) := by
  rw [(nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist false ps).2]
  have hprod_eq : ∀ (qs : List ℕ),
      nuMaxList qs (deltaOf denom defaultHi base dlist) =
        (qs.map (nuFactor denom defaultHi base dlist false)).prod := by
    intro qs
    induction qs with
    | nil => simp [nuMaxList]
    | cons p rest ih => simp [nuMaxList, nuFactor, ih]
  rw [hprod_eq]

private theorem foldl_add_ceilDiv_le {κ : Type} (tbl : List (κ × ℕ))
    (g : κ → ℕ × ℕ) (hg : ∀ kv ∈ tbl, 0 < (g kv.1).2) :
    evalBuckets (fun k => ((g k).1 : ℚ) / ((g k).2 : ℚ)) tbl ≤
      ((tbl.foldl (fun acc kv => acc + ceilDiv (kv.2 * (g kv.1).1) (g kv.1).2) 0 : ℕ) : ℚ) := by
  suffices ∀ (init : ℕ),
      (init : ℚ) + evalBuckets (fun k => ((g k).1 : ℚ) / ((g k).2 : ℚ)) tbl ≤
      ((tbl.foldl (fun acc kv => acc + ceilDiv (kv.2 * (g kv.1).1) (g kv.1).2) init : ℕ) : ℚ) by
    simpa using this 0
  induction tbl with
  | nil => intro init; simp [evalBuckets]
  | cons kv rest ih =>
      intro init
      rcases kv with ⟨k, v⟩
      simp only [List.foldl_cons, evalBuckets]
      have hpos := hg (k, v) List.mem_cons_self
      have hstep : (v : ℚ) * (((g k).1 : ℚ) / ((g k).2 : ℚ)) ≤
          (ceilDiv (v * (g k).1) (g k).2 : ℚ) := by
        calc (v : ℚ) * (((g k).1 : ℚ) / ((g k).2 : ℚ))
            = ((v * (g k).1 : ℕ) : ℚ) / ((g k).2 : ℚ) := by push_cast; ring
          _ ≤ (ceilDiv (v * (g k).1) (g k).2 : ℚ) := div_le_ceilDiv _ _ hpos
      have hih := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))
        (init + ceilDiv (v * (g k).1) (g k).2)
      push_cast at hih
      linarith

/-! ### `checkItem`, `isSmoothBool`, and `checkPoolSmooth` Soundness -/

theorem isPowOf_sound (p : ℕ) : ∀ (fuel n : ℕ), isPowOf p fuel n = true → ∃ a, p ^ a = n
  | 0, n, h => by
      simp only [isPowOf, beq_iff_eq] at h
      exact ⟨0, by simp [h]⟩
  | fuel + 1, n, h => by
      simp only [isPowOf] at h
      split_ifs at h with h1
      · exact ⟨0, by simp [beq_iff_eq.mp h1]⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨a, ha⟩ := isPowOf_sound p fuel (n / p) h.2
        refine ⟨a + 1, ?_⟩
        rw [pow_succ', ha, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)]

theorem stripPrime_sound (p : ℕ) : ∀ (fuel n : ℕ),
    0 < n → ∃ k, p ^ k * stripPrime p fuel n = n
  | 0, n, _ => ⟨0, by simp [stripPrime]⟩
  | fuel + 1, n, hn => by
      simp only [stripPrime]
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h.2
        have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
        obtain ⟨k, hk⟩ := stripPrime_sound p fuel (n / p) hpos
        refine ⟨k + 1, ?_⟩
        rw [pow_succ', mul_assoc, hk, Nat.mul_div_cancel' hdvd]
      · exact ⟨0, by simp⟩

theorem isSmoothBool_sound (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime)
    (n : ℕ) (h : isSmoothBool ps n = true) :
    IsSmooth ps n := by
  simp only [isSmoothBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have haux : ∀ (qs : List ℕ), (∀ p ∈ qs, p.Prime) →
      ∀ (m : ℕ), 0 < m → qs.foldl (fun cur p => stripPrime p 25 cur) m = 1 →
      ∀ r, r.Prime → r ∣ m → r ∈ qs := by
    intro qs
    induction qs with
    | nil =>
        intro _ m _ h1 r hr hrd
        simp only [List.foldl_nil] at h1
        subst h1
        exact absurd (Nat.le_of_dvd Nat.one_pos hrd) (by have := hr.two_le; omega)
    | cons p rest ih =>
        intro hqpr m hm hfold r hr hrd
        simp only [List.foldl_cons] at hfold
        obtain ⟨k, hk⟩ := stripPrime_sound p 25 m hm
        have hm'_pos : 0 < stripPrime p 25 m := by
          by_contra h0
          have heq : stripPrime p 25 m = 0 := by omega
          rw [heq, mul_zero] at hk
          omega
        rw [← hk] at hrd
        rcases hr.dvd_mul.mp hrd with hpow | hm'
        · have hrp : r ∣ p := hr.dvd_of_dvd_pow hpow
          have hp : p.Prime := hqpr p List.mem_cons_self
          have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
          exact heq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem p
            (ih (fun q hq => hqpr q (List.mem_cons_of_mem _ hq)) _ hm'_pos hfold r hr hm')
  exact haux ps hpr n h.1 h.2

/-- All items (`branched` and `unbranchedChunks`) in a stage. -/
def stageItems (st : StageData) : List ModItem :=
  st.branched ++ st.unbranchedChunks.flatten

/-- All moduli `q` covered by `stages`. -/
def poolQList (stages : List StageData) : List ℕ :=
  stages.flatMap (fun st => (stageItems st).map ModItem.q)

/-- Finset of all moduli `q` covered by `stages`. -/
def poolQFinset (stages : List StageData) : Finset ℕ :=
  (poolQList stages).toFinset

/-- Fast smoothness and small-`mp` check for a single item using its prime-support list `it.mpp`. -/
def checkItemSmooth (psTail : List ℕ) (it : ModItem) : Bool :=
  it.mpp.all (fun r => psTail.contains r) && isSmoothBool it.mpp it.mp && (it.mp < 32768)

private theorem checkItemSmooth_sound {psTail : List ℕ} {it : ModItem}
    (hpr : ∀ r ∈ psTail, r.Prime) (h : checkItemSmooth psTail it = true) :
    IsSmooth psTail it.mp ∧ it.mp < 32768 := by
  simp only [checkItemSmooth, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hsub : ∀ r ∈ it.mpp, r ∈ psTail := fun r hr => List.contains_iff_mem.mp (h.1.1 r hr)
  have hsm := isSmoothBool_sound it.mpp (fun r hr => hpr r (hsub r hr)) it.mp h.1.2
  exact ⟨⟨hsm.1, fun r hr hrd => hsub r (hsm.2 r hr hrd)⟩, h.2⟩

/-- Fast smoothness, small-`mp`, and `p = 2` tail-position check for all stages. -/
def checkPoolSmooth : List StageData → Bool
  | [] => true
  | st :: rest =>
      let psTail := rest.map StageData.p
      (if st.p == 2 then rest.isEmpty else true) &&
      st.branched.all (checkItemSmooth psTail) &&
      st.unbranchedChunks.all (fun c => c.all (checkItemSmooth psTail)) &&
      checkPoolSmooth rest

theorem inPool_sound (stages : List StageData) (q : ℕ) (h : inPool stages q = true) :
    q ∈ poolQFinset stages := by
  simp only [inPool, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨st, hst, hmem⟩ := h
  simp only [poolQFinset, List.mem_toFinset, poolQList, List.mem_flatMap, List.mem_map,
    stageItems, List.mem_append, List.mem_flatten]
  rcases hmem with ⟨it, hit, rfl⟩ | ⟨c, hc, it, hit, rfl⟩
  · exact ⟨st, hst, it, Or.inl hit, rfl⟩
  · exact ⟨st, hst, it, Or.inr ⟨c, hc, hit⟩, rfl⟩

/-- Exact arithmetic properties extracted from `checkItem p psTail it = true`. -/
structure ItemSpec (p : ℕ) (psTail : List ℕ) (it : ModItem) : Prop where
  ge3 : 3 ≤ it.q
  mp_pos : 0 < it.mp
  pe_gt1 : 1 < it.pe
  mul_eq : it.mp * it.pe = it.q
  p_dvd : p ∣ it.q
  pe_eq : it.pe = p ^ (it.q.factorization p)
  mp_eq : it.mp = it.q / p ^ (it.q.factorization p)
  v2_eq : it.v2 = it.q.factorization 2
  mpp_sub : ∀ r ∈ psTail, r ∣ it.mp → r ∈ it.mpp
  mp_smooth : IsSmooth psTail it.mp
  mp_lt : it.mp < 32768

theorem checkItem_spec {p : ℕ} {psTail : List ℕ} {it : ModItem}
    (hp : p.Prime) (hpr : ∀ r ∈ psTail, r.Prime)
    (hchk : checkItem p psTail it = true)
    (hsm : checkItemSmooth psTail it = true) :
    ItemSpec p psTail it := by
  simp only [checkItem, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, Bool.or_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hge3, hmul⟩, hpe1⟩, hpow⟩, hmp_ndvd⟩, hv2_dvd⟩, hv2_ndvd⟩, hmpp⟩
  obtain ⟨hmp_sm, hlt⟩ := checkItemSmooth_sound hpr hsm
  obtain ⟨a, ha⟩ := isPowOf_sound p 25 it.pe hpow
  have hq_pos : 0 < it.q := by omega
  have hfac_p : it.q.factorization p = a := by
    have hmul' : it.q = p ^ a * it.mp := by rw [ha, mul_comm, hmul]
    rw [hmul', Nat.factorization_mul (Nat.ne_of_gt (pow_pos hp.pos a)) (Nat.ne_of_gt hmp_sm.1)]
    have hnd : ¬ (p ∣ it.mp) := fun hd => hmp_ndvd (Nat.mod_eq_zero_of_dvd hd)
    simp [hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hnd]
  have hpe_eq : it.pe = p ^ (it.q.factorization p) := by rw [hfac_p, ha]
  have hmp_eq : it.mp = it.q / p ^ (it.q.factorization p) := by
    rw [← hpe_eq, ← hmul, Nat.mul_div_cancel it.mp (by omega)]
  have hp_dvd : p ∣ it.q := by
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero] at ha
      omega
    rw [← hmul, ← ha]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) it.mp
  have hv2_eq : it.v2 = it.q.factorization 2 := by
    have hd1 : 2 ^ it.v2 ∣ it.q := Nat.dvd_of_mod_eq_zero hv2_dvd
    have hd2 : ¬ (2 ^ (it.v2 + 1) ∣ it.q) := fun hd => hv2_ndvd (Nat.mod_eq_zero_of_dvd hd)
    have hle1 : it.v2 ≤ it.q.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hq_pos)).mp hd1
    have hlt2 : ¬ (it.v2 + 1 ≤ it.q.factorization 2) := fun h =>
      hd2 ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hq_pos)).mpr h)
    omega
  refine ⟨hge3, hmp_sm.1, hpe1, hmul, hp_dvd, hpe_eq, hmp_eq, hv2_eq, ?_, hmp_sm, hlt⟩
  intro r hr hrd
  rcases hmpp r hr with hnd | hmem
  · exact absurd (Nat.mod_eq_zero_of_dvd hrd) hnd
  · exact List.contains_iff_mem.mp hmem

/-- `qEff` arithmetic identities for a certified `ModItem`. -/
theorem itemSpec_qEff_odd {p : ℕ} {psTail : List ℕ} {it : ModItem}
    (hp : p.Prime) (hp2 : p ≠ 2) (hs : ItemSpec p psTail it) :
    (qEff it.q).factorization p = it.q.factorization p ∧
    p ∣ qEff it.q ∧
    (qEff it.q / p ^ ((qEff it.q).factorization p)) = qEff it.mp ∧
    (2 ∣ it.mp ↔ 1 ≤ it.v2) ∧
    (2 ∣ qEff it.mp ↔ 2 ≤ it.v2) ∧
    (∀ r ∈ psTail, r ∣ qEff it.mp → r ∈ it.mpp) := by
  have hq_pos : 0 < it.q := by have := hs.ge3; omega
  have h2_iff : 2 ∣ it.q ↔ 1 ≤ it.v2 := by
    rw [hs.v2_eq, Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hq_pos)]
  have h2_mp : 2 ∣ it.mp ↔ 2 ∣ it.q := by
    rw [← hs.mul_eq, Nat.prime_two.dvd_mul]
    constructor
    · exact Or.inl
    · rintro (h | hpe)
      · exact h
      · rw [hs.pe_eq] at hpe
        have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hpe
        exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm hp2
  have hmp_v2 : it.mp.factorization 2 = it.v2 := by
    rw [hs.v2_eq, hs.mp_eq]
    exact factor_div_eq_self_of_ne hp Nat.prime_two hp2.symm hq_pos
  have hqeff_mul : qEff it.mp * it.pe = qEff it.q := by
    unfold qEff
    by_cases h2q : 2 ∣ it.q
    · have h2m : 2 ∣ it.mp := h2_mp.mpr h2q
      simp only [h2q, h2m, ↓reduceIte]
      have hmul : 2 * (it.mp / 2 * it.pe) = 2 * (it.q / 2) := by
        calc 2 * (it.mp / 2 * it.pe) = (2 * (it.mp / 2)) * it.pe := by ring
          _ = it.mp * it.pe := by rw [Nat.mul_div_cancel' h2m]
          _ = it.q := hs.mul_eq
          _ = 2 * (it.q / 2) := (Nat.mul_div_cancel' h2q).symm
      omega
    · have h2m : ¬ (2 ∣ it.mp) := fun h => h2q (h2_mp.mp h)
      simp only [h2q, h2m, ↓reduceIte, hs.mul_eq]
  have hqeff_mp_pos : 0 < qEff it.mp := by
    unfold qEff
    split_ifs with h
    · exact Nat.div_pos (Nat.le_of_dvd hs.mp_pos h) (by omega)
    · exact hs.mp_pos
  have hndvd_p : ¬ (p ∣ qEff it.mp) := by
    intro h
    have hpm : p ∣ it.mp := dvd_trans h (qEff_dvd it.mp)
    have hmul_p : p ^ (it.q.factorization p + 1) ∣ it.q := by
      rw [pow_succ, mul_comm (p ^ it.q.factorization p) p, ← hs.pe_eq, ← hs.mul_eq]
      exact Nat.mul_dvd_mul_right hpm it.pe
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hq_pos)).mp hmul_p
    omega
  have hfac_p : (qEff it.q).factorization p = it.q.factorization p := by
    rw [← hqeff_mul, hs.pe_eq,
        Nat.factorization_mul (Nat.ne_of_gt hqeff_mp_pos) (Nat.ne_of_gt (pow_pos hp.pos _))]
    simp [hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hndvd_p]
  have hpdvd : p ∣ qEff it.q := by
    rw [← hqeff_mul, hs.pe_eq]
    have ha1 : 1 ≤ it.q.factorization p :=
      (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hq_pos)).mp hs.p_dvd
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hdiv_eq : qEff it.q / p ^ ((qEff it.q).factorization p) = qEff it.mp := by
    have hpe_pos : 0 < it.pe := by have := hs.pe_gt1; omega
    rw [hfac_p, ← hs.pe_eq, ← hqeff_mul, Nat.mul_div_cancel _ hpe_pos]
  have h2_qeff : 2 ∣ qEff it.mp ↔ 2 ≤ it.v2 := by
    unfold qEff
    by_cases h2m : 2 ∣ it.mp
    · simp only [h2m, ↓reduceIte]
      constructor
      · intro h2d
        have h4 : 2 ^ 2 ∣ it.mp := by
          obtain ⟨k, hk⟩ := h2d
          refine ⟨k, ?_⟩
          have := Nat.mul_div_cancel' h2m
          rw [hk] at this
          linarith
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hs.mp_pos)).mp h4
        omega
      · intro hv2
        have h4 : 2 ^ 2 ∣ it.mp :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hs.mp_pos)).mpr (by omega)
        obtain ⟨k, hk⟩ := h4
        refine ⟨k, ?_⟩
        omega
    · simp only [h2m, ↓reduceIte]
      have hv0 : it.v2 = 0 := by
        have hnot1 : ¬ (1 ≤ it.v2) := fun h => h2m (h2_mp.mpr (h2_iff.mpr h))
        omega
      constructor
      · intro h; exact h.elim
      · intro h; omega
  refine ⟨hfac_p, hpdvd, hdiv_eq, h2_mp.trans h2_iff, h2_qeff, ?_⟩
  intro r hr hrd
  exact hs.mpp_sub r hr (dvd_trans hrd (qEff_dvd it.mp))

theorem lcm_qEff_rel (m₁ m₂ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (if 2 ∣ m₁ ∨ 2 ∣ m₂ then 2 * Nat.lcm (qEff m₁) (qEff m₂) = Nat.lcm m₁ m₂
     else Nat.lcm (qEff m₁) (qEff m₂) = Nat.lcm m₁ m₂) ∧
    (2 ∣ Nat.lcm (qEff m₁) (qEff m₂) ↔ 2 ≤ max (m₁.factorization 2) (m₂.factorization 2)) := by
  have hq1_pos : 0 < qEff m₁ := by unfold qEff; split_ifs with h; exact Nat.div_pos (Nat.le_of_dvd hm₁ h) (by omega); exact hm₁
  have hq2_pos : 0 < qEff m₂ := by unfold qEff; split_ifs with h; exact Nat.div_pos (Nat.le_of_dvd hm₂ h) (by omega); exact hm₂
  have hfac_qeff : ∀ (m : ℕ), 0 < m → ∀ r,
      (qEff m).factorization r = if r = 2 then m.factorization 2 - 1 else m.factorization r := by
    intro m hm r
    unfold qEff
    by_cases h2 : 2 ∣ m
    · simp only [h2, ↓reduceIte]
      have hpos : 0 < m / 2 := Nat.div_pos (Nat.le_of_dvd hm h2) (by omega)
      have hmul : 2 * (m / 2) = m := Nat.mul_div_cancel' h2
      have hf := Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (Nat.ne_of_gt hpos)
      rw [hmul] at hf
      have hr := congrArg (fun f => f r) hf
      simp only [Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_apply] at hr
      by_cases hr2 : r = 2
      · subst hr2; simp only [↓reduceIte] at hr ⊢; omega
      · have hne : (2 : ℕ) ≠ r := Ne.symm hr2
        simp only [hr2, hne, ↓reduceIte, zero_add] at hr ⊢; omega
    · simp only [h2, ↓reduceIte]
      split_ifs with hr2
      · subst hr2; simp [Nat.factorization_eq_zero_of_not_dvd h2]
      · rfl
  have h2_lcm : 2 ∣ Nat.lcm (qEff m₁) (qEff m₂) ↔
      2 ≤ max (m₁.factorization 2) (m₂.factorization 2) := by
    have hl_pos : 0 < Nat.lcm (qEff m₁) (qEff m₂) := Nat.lcm_pos hq1_pos hq2_pos
    rw [Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hl_pos),
        Nat.factorization_lcm (Nat.ne_of_gt hq1_pos) (Nat.ne_of_gt hq2_pos),
        Finsupp.sup_apply, hfac_qeff m₁ hm₁ 2, hfac_qeff m₂ hm₂ 2]
    simp only [↓reduceIte]
    omega
  refine ⟨?_, h2_lcm⟩
  split_ifs with h2
  · apply Nat.eq_of_factorization_eq
      (Nat.ne_of_gt (mul_pos (by omega) (Nat.lcm_pos hq1_pos hq2_pos)))
      (Nat.ne_of_gt (Nat.lcm_pos hm₁ hm₂))
    intro r
    rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) (Nat.ne_of_gt (Nat.lcm_pos hq1_pos hq2_pos)),
        Nat.factorization_lcm (Nat.ne_of_gt hq1_pos) (Nat.ne_of_gt hq2_pos),
        Nat.factorization_lcm (Nat.ne_of_gt hm₁) (Nat.ne_of_gt hm₂)]
    simp only [Finsupp.add_apply, Finsupp.sup_apply, Nat.prime_two.factorization,
      Finsupp.single_apply, hfac_qeff m₁ hm₁ r, hfac_qeff m₂ hm₂ r]
    by_cases hr2 : r = 2
    · subst hr2
      simp only [↓reduceIte]
      have hge1 : 1 ≤ max (m₁.factorization 2) (m₂.factorization 2) := by
        rcases h2 with h21 | h22
        · have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hm₁)).mp h21; omega
        · have := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hm₂)).mp h22; omega
      omega
    · have hne : (2 : ℕ) ≠ r := Ne.symm hr2
      simp [hr2, hne]
  · have h21 : ¬ (2 ∣ m₁) := fun h => h2 (Or.inl h)
    have h22 : ¬ (2 ∣ m₂) := fun h => h2 (Or.inr h)
    simp [qEff, h21, h22]

/-! ### List-Sum and `sumPairs` Upper Bound Helpers -/

private theorem sum_finset_le_list_map {I : Finset ℕ} {L : List ModItem} {f : ℕ → ℚ}
    (hsub : ∀ q ∈ I, ∃ it ∈ L, it.q = q)
    (hnn : ∀ it ∈ L, 0 ≤ f it.q) :
    ∑ q ∈ I, f q ≤ (L.map (fun it => f it.q)).sum := by
  have hsubF : I ⊆ (L.map ModItem.q).toFinset := by
    intro q hq
    obtain ⟨it, hit, rfl⟩ := hsub q hq
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hit)
  have h1 : ∑ q ∈ I, f q ≤ ∑ q ∈ (L.map ModItem.q).toFinset, f q := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubF
    intro q hq _
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact hnn it hit
  have h2 : ∀ (xs : List ModItem), (∀ it ∈ xs, 0 ≤ f it.q) →
      ∑ q ∈ (xs.map ModItem.q).toFinset, f q ≤ (xs.map (fun it => f it.q)).sum := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons it rest ih =>
        intro hxs
        simp only [List.map_cons, List.toFinset_cons, List.sum_cons]
        have hih := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        have hit_nn := hxs it List.mem_cons_self
        by_cases hmem : it.q ∈ (rest.map ModItem.q).toFinset
        · rw [Finset.insert_eq_of_mem hmem]
          linarith
        · rw [Finset.sum_insert hmem]
          linarith
  exact le_trans h1 (h2 L hnn)

private theorem sum_finset_sq_le_list_map {I : Finset ℕ} {L : List ModItem} {g : ℕ → ℕ → ℚ}
    (hsub : ∀ q ∈ I, ∃ it ∈ L, it.q = q)
    (hnn : ∀ it₁ ∈ L, ∀ it₂ ∈ L, 0 ≤ g it₁.q it₂.q) :
    ∑ q₁ ∈ I, ∑ q₂ ∈ I, g q₁ q₂ ≤
      (L.map (fun it₁ => (L.map (fun it₂ => g it₁.q it₂.q)).sum)).sum := by
  have hstep1 : ∑ q₁ ∈ I, ∑ q₂ ∈ I, g q₁ q₂ ≤
      ∑ q₁ ∈ I, (L.map (fun it₂ => g q₁ it₂.q)).sum := by
    apply Finset.sum_le_sum
    intro q₁ hq₁
    obtain ⟨it₁, hit₁, rfl⟩ := hsub q₁ hq₁
    exact sum_finset_le_list_map hsub (fun it₂ hit₂ => hnn it₁ hit₁ it₂ hit₂)
  refine le_trans hstep1 ?_
  apply sum_finset_le_list_map (f := fun q₁ => (L.map (fun it₂ => g q₁ it₂.q)).sum) hsub
  intro it₁ hit₁
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨it₂, hit₂, rfl⟩ := List.mem_map.mp hx
    exact hnn it₁ hit₁ it₂ hit₂)

private theorem sumPairs_ge {B : List ModItem} {g : ModItem → ModItem → ℚ}
    {h : ModItem → ModItem → ℕ → ℕ}
    (hdiag : ∀ b ∈ B, g b b ≤ (h b b 1 : ℚ))
    (hoff : ∀ b₁ ∈ B, ∀ b₂ ∈ B, g b₁ b₂ + g b₂ b₁ ≤ (h b₁ b₂ 2 : ℚ)) :
    (B.map (fun b₁ => (B.map (fun b₂ => g b₁ b₂)).sum)).sum ≤ (sumPairs h B : ℚ) := by
  induction B with
  | nil => simp [sumPairs]
  | cons b rest ih =>
      have hsplit :
          ((b :: rest).map (fun x => ((b :: rest).map (fun y => g x y)).sum)).sum =
          g b b + (rest.map (fun y => g b y + g y b)).sum +
          (rest.map (fun x => (rest.map (fun y => g x y)).sum)).sum := by
        have hsum_add : ∀ (xs : List ModItem) (p q : ModItem → ℚ),
            (xs.map (fun x => p x + q x)).sum = (xs.map p).sum + (xs.map q).sum := by
          intro xs p q
          induction xs with
          | nil => simp
          | cons x r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
        simp only [List.map_cons, List.sum_cons, hsum_add]
        ring
      have hfold : ∀ (xs : List ModItem) (init : ℕ),
          (∀ y ∈ xs, g b y + g y b ≤ (h b y 2 : ℚ)) →
          (init : ℚ) + (xs.map (fun y => g b y + g y b)).sum ≤
            ((xs.foldl (fun acc y => acc + h b y 2) init : ℕ) : ℚ) := by
        intro xs
        induction xs with
        | nil => intro init _; simp
        | cons y rs ihr =>
            intro init hy
            simp only [List.map_cons, List.sum_cons, List.foldl_cons]
            have h1 := hy y List.mem_cons_self
            have h2 := ihr (init + h b y 2) (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            push_cast at h2
            linarith
      rw [hsplit]
      simp only [sumPairs, Nat.cast_add]
      have h1 := hdiag b List.mem_cons_self
      have h2 := hfold rest 0 (fun y hy => hoff b List.mem_cons_self y (List.mem_cons_of_mem _ hy))
      simp only [Nat.cast_zero, zero_add] at h2
      have h3 := ih
        (fun x hx => hdiag x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => hoff x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      linarith

private theorem list_sum_map_append {α : Type*} (L₁ L₂ : List α) (f : α → ℚ) :
    ((L₁ ++ L₂).map f).sum = (L₁.map f).sum + (L₂.map f).sum := by
  simp [List.map_append, List.sum_append]

private theorem list_sum_sq_append {α : Type*} (B U : List α) (g : α → α → ℚ) :
    ((B ++ U).map (fun x => ((B ++ U).map (fun y => g x y)).sum)).sum =
    (U.map (fun x => (U.map (fun y => g x y)).sum)).sum +
    (B.map (fun b => (U.map (fun u => g b u + g u b)).sum)).sum +
    (B.map (fun x => (B.map (fun y => g x y)).sum)).sum := by
  have hsum_add : ∀ (xs : List α) (p q : α → ℚ),
      (xs.map (fun x => p x + q x)).sum = (xs.map p).sum + (xs.map q).sum := by
    intro xs p q
    induction xs with
    | nil => simp
    | cons x r ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
  have hswap : ∀ (xs ys : List α) (h : α → α → ℚ),
      (xs.map (fun x => (ys.map (fun y => h x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => h x y)).sum)).sum := by
    intro xs ys h
    induction xs with
    | nil =>
        induction ys with
        | nil => simp
        | cons y r _ => simp
    | cons x r ihx =>
        simp only [List.map_cons, List.sum_cons, ihx]
        exact (hsum_add ys (fun y => h x y) (fun y => (r.map (fun a => h a y)).sum)).symm
  simp only [List.map_append, List.sum_append]
  have h1 : (B.map (fun x => (B.map (fun y => g x y)).sum + (U.map (fun y => g x y)).sum)).sum =
      (B.map (fun x => (B.map (fun y => g x y)).sum)).sum +
      (B.map (fun x => (U.map (fun y => g x y)).sum)).sum := hsum_add B _ _
  have h2 : (U.map (fun x => (B.map (fun y => g x y)).sum + (U.map (fun y => g x y)).sum)).sum =
      (U.map (fun x => (B.map (fun y => g x y)).sum)).sum +
      (U.map (fun x => (U.map (fun y => g x y)).sum)).sum := hsum_add U _ _
  have h3 : (B.map (fun b => (U.map (fun u => g b u + g u b)).sum)).sum =
      (B.map (fun b => (U.map (fun u => g b u)).sum)).sum +
      (B.map (fun b => (U.map (fun u => g u b)).sum)).sum := by
    calc (B.map (fun b => (U.map (fun u => g b u + g u b)).sum)).sum
        = (B.map (fun b => (U.map (fun u => g b u)).sum + (U.map (fun u => g u b)).sum)).sum := by
          congr 1; apply List.map_congr_left; intro b _; exact hsum_add U _ _
      _ = _ := hsum_add B _ _
  rw [h1, h2, h3, hswap U B g]
  ring

private theorem foldl_nat_add_ge {α : Type*} (xs : List α) (f : α → ℚ) (h : α → ℕ)
    (hle : ∀ x ∈ xs, f x ≤ (h x : ℚ)) :
    (xs.map f).sum ≤ ((xs.foldl (fun acc x => acc + h x) 0 : ℕ) : ℚ) := by
  suffices ∀ (init : ℕ), (init : ℚ) + (xs.map f).sum ≤
      ((xs.foldl (fun acc x => acc + h x) init : ℕ) : ℚ) by
    simpa using this 0
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
      intro init
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      have h1 := hle x List.mem_cons_self
      have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy)) (init + h x)
      push_cast at h2
      linarith

private theorem foldl_zip_bu_ge (S : ℕ) (B : List ModItem) (cs : List (List ModItem))
    (g : ModItem → ModItem → ℚ) (fb : ModItem → BucketKey → ℕ × ℕ)
    (hfb_pos : ∀ b ∈ B, ∀ kv ∈ mergeTableList (cs.map (buildM2CrossChunk S [b])), 0 < (fb b kv.1).2)
    (hbu_le : ∀ b ∈ B,
      (cs.flatten.map (fun u => g b u + g u b)).sum ≤
        evalBuckets (fun k => ((fb b k).1 : ℚ) / ((fb b k).2 : ℚ))
          (mergeTableList (cs.map (buildM2CrossChunk S [b])))) :
    (B.map (fun b => (cs.flatten.map (fun u => g b u + g u b)).sum)).sum ≤
      (((B.zip (buildM2BUChunks S B cs)).foldl (fun acc (b, tbl) =>
        acc + tbl.foldl (fun acc2 kv => acc2 + ceilDiv (kv.2 * (fb b kv.1).1) (fb b kv.1).2) 0) 0 : ℕ) : ℚ) := by
  unfold buildM2BUChunks
  have hzip : ∀ (xs : List ModItem),
      xs.zip (xs.map (fun b => mergeTableList (cs.map (buildM2CrossChunk S [b])))) =
      xs.map (fun b => (b, mergeTableList (cs.map (buildM2CrossChunk S [b])))) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons b rest ih => simp [ih]
  rw [hzip B, List.foldl_map]
  apply foldl_nat_add_ge B (fun b => (cs.flatten.map (fun u => g b u + g u b)).sum)
  intro b hb
  exact le_trans (hbu_le b hb) (foldl_add_ceilDiv_le _ (fb b) (hfb_pos b hb))

/-! ### Stage-Wise Soundness for Modes `O`, `E`, and `Joint` -/

private theorem mem_mergePrimes_iff (a b : List ℕ) (r : ℕ) :
    r ∈ mergePrimes a b ↔ r ∈ a ∨ r ∈ b := by
  simp only [mergePrimes, List.mem_append, List.mem_filter, Bool.not_eq_true']
  by_cases ha : r ∈ a
  · simp [ha]
  · simp [ha]

private theorem stage_div_split {st : StageData} {rest : List StageData}
    (hpr : ∀ p ∈ (st :: rest).map StageData.p, p.Prime)
    (hnd : ((st :: rest).map StageData.p).Nodup)
    (hsound : checkPoolSound (st :: rest) = true)
    (hsmooth : checkPoolSmooth (st :: rest) = true)
    {I_cur : Finset ℕ} (hsub : I_cur ⊆ poolQFinset (st :: rest)) :
    (∀ q ∈ I_cur.filter (fun q => st.p ∣ q), ∃ it ∈ stageItems st, it.q = q) ∧
    (I_cur.filter (fun q => ¬ (st.p ∣ q)) ⊆ poolQFinset rest) ∧
    (∀ q ∈ I_cur, 3 ≤ q → (st.p ∣ qEff q ↔ st.p ∣ q)) := by
  have hp : st.p.Prime := hpr st.p List.mem_cons_self
  simp only [List.map_cons, List.nodup_cons] at hnd
  have hrest_smooth : ∀ q ∈ poolQFinset rest, IsSmooth (rest.map StageData.p) q := by
    have aux : ∀ (ss : List StageData), (∀ p ∈ ss.map StageData.p, p.Prime) →
        checkPoolSound ss = true → checkPoolSmooth ss = true →
        ∀ q ∈ poolQFinset ss, IsSmooth (ss.map StageData.p) q := by
      intro ss
      induction ss with
      | nil => intro _ _ _ q hq; simp [poolQFinset, poolQList] at hq
      | cons s rs ih =>
          intro hpr_s hsd hsm q hq
          simp only [checkPoolSound, Bool.and_eq_true, List.all_eq_true] at hsd
          simp only [checkPoolSmooth, Bool.and_eq_true, List.all_eq_true] at hsm
          simp only [poolQFinset, poolQList, List.flatMap_cons, List.mem_toFinset,
            List.mem_append, List.mem_map] at hq
          rcases hq with ⟨it, hit, rfl⟩ | hq_rs
          · have hspec : ItemSpec s.p (rs.map StageData.p) it := by
              simp only [stageItems, List.mem_append, List.mem_flatten] at hit
              rcases hit with hb | ⟨c, hc, hu⟩
              · exact checkItem_spec (hpr_s s.p List.mem_cons_self)
                  (fun r hr => hpr_s r (List.mem_cons_of_mem _ hr))
                  (hsd.1.1.2 it hb) (hsm.1.1.2 it hb)
              · exact checkItem_spec (hpr_s s.p List.mem_cons_self)
                  (fun r hr => hpr_s r (List.mem_cons_of_mem _ hr))
                  (hsd.1.2 c hc it hu) (hsm.1.2 c hc it hu)
            refine ⟨by have := hspec.ge3; omega, fun r hr hrd => ?_⟩
            rw [← hspec.mul_eq, hr.dvd_mul] at hrd
            rcases hrd with hrmp | hrpe
            · exact List.mem_cons_of_mem _ (hspec.mp_smooth.2 r hr hrmp)
            · rw [hspec.pe_eq] at hrpe
              have heq := (Nat.prime_dvd_prime_iff_eq hr (hpr_s s.p List.mem_cons_self)).mp
                (hr.dvd_of_dvd_pow hrpe)
              exact heq ▸ List.mem_cons_self
          · have hsm_rs := ih (fun r hr => hpr_s r (List.mem_cons_of_mem _ hr)) hsd.2 hsm.2 q
              (by simpa [poolQFinset, poolQList] using hq_rs)
            exact ⟨hsm_rs.1, fun r hr hrd => List.mem_cons_of_mem _ (hsm_rs.2 r hr hrd)⟩
    simp only [checkPoolSound, Bool.and_eq_true] at hsound
    simp only [checkPoolSmooth, Bool.and_eq_true] at hsmooth
    exact aux rest (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) hsound.2 hsmooth.2
  have hst_items_dvd : ∀ it ∈ stageItems st, st.p ∣ it.q := by
    intro it hit
    simp only [checkPoolSound, Bool.and_eq_true, List.all_eq_true] at hsound
    simp only [checkPoolSmooth, Bool.and_eq_true, List.all_eq_true] at hsmooth
    simp only [stageItems, List.mem_append, List.mem_flatten] at hit
    rcases hit with hb | ⟨c, hc, hu⟩
    · exact (checkItem_spec hp (fun r hr => hpr r (List.mem_cons_of_mem _ hr))
        (hsound.1.1.2 it hb) (hsmooth.1.1.2 it hb)).p_dvd
    · exact (checkItem_spec hp (fun r hr => hpr r (List.mem_cons_of_mem _ hr))
        (hsound.1.2 c hc it hu) (hsmooth.1.2 c hc it hu)).p_dvd
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hq_pool := hsub hq'.1
    simp only [poolQFinset, poolQList, List.flatMap_cons, List.mem_toFinset,
      List.mem_append, List.mem_map] at hq_pool
    rcases hq_pool with ⟨it, hit, rfl⟩ | hq_rest
    · exact ⟨it, hit, rfl⟩
    · have hsm_r := hrest_smooth q (by simpa [poolQFinset, poolQList] using hq_rest)
      exact absurd (hsm_r.2 st.p hp hq'.2) hnd.1
  · intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hq_pool := hsub hq'.1
    simp only [poolQFinset, poolQList, List.flatMap_cons, List.mem_toFinset,
      List.mem_append, List.mem_map] at hq_pool
    rcases hq_pool with ⟨it, hit, rfl⟩ | hq_rest
    · exact absurd (hst_items_dvd it hit) hq'.2
    · simpa [poolQFinset, poolQList] using hq_rest
  · intro q hq hge3
    constructor
    · exact fun h => dvd_trans h (qEff_dvd q)
    · intro hpdvd
      by_cases hp2 : st.p = 2
      · rw [hp2] at hpdvd ⊢
        have hq_pool := hsub hq
        simp only [poolQFinset, poolQList, List.flatMap_cons, List.mem_toFinset,
          List.mem_append, List.mem_map] at hq_pool
        rcases hq_pool with ⟨it, hit, rfl⟩ | hq_rest
        · simp only [checkPoolSound, Bool.and_eq_true, List.all_eq_true] at hsound
          simp only [checkPoolSmooth, Bool.and_eq_true, List.all_eq_true, hp2, beq_self_eq_true,
            ↓reduceIte, List.isEmpty_iff] at hsmooth
          have hrest_nil : rest = [] := hsmooth.1.1.1
          subst hrest_nil
          have hspec : ItemSpec 2 [] it := by
            simp only [stageItems, List.mem_append, List.mem_flatten] at hit
            rcases hit with hb | ⟨c, hc, hu⟩
            · exact checkItem_spec Nat.prime_two (by simp)
                (hp2 ▸ hsound.1.1.2 it hb) (hsmooth.1.1.2 it hb)
            · exact checkItem_spec Nat.prime_two (by simp)
                (hp2 ▸ hsound.1.2 c hc it hu) (hsmooth.1.2 c hc it hu)
          have hmp1 : it.mp = 1 := isSmooth_nil_eq_one hspec.mp_smooth
          have hq_pow : it.q = 2 ^ (it.q.factorization 2) := by
            calc it.q = it.mp * it.pe := hspec.mul_eq.symm
              _ = 1 * 2 ^ (it.q.factorization 2) := by rw [hmp1, hspec.pe_eq]
              _ = 2 ^ (it.q.factorization 2) := one_mul _
          have ha2 : 2 ≤ it.q.factorization 2 := by
            by_contra hlt
            have ha1 : it.q.factorization 2 ≤ 1 := by omega
            have hle2 : 2 ^ (it.q.factorization 2) ≤ 2 := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with h0 | h1
              · simp [h0]
              · simp [h1]
            omega
          have h4dvd : 4 ∣ it.q := by
            rw [hq_pow]
            exact Nat.pow_dvd_pow 2 ha2
          unfold qEff
          simp only [hpdvd, ↓reduceIte]
          obtain ⟨k, hk⟩ := h4dvd
          exact ⟨k, by omega⟩
        · have hsm_r := hrest_smooth q (by simpa [poolQFinset, poolQList] using hq_rest)
          exact absurd (hsm_r.2 2 Nat.prime_two hpdvd) (hp2 ▸ hnd.1)
      · -- st.p is an odd prime
        unfold qEff
        split_ifs with h2q
        · have hcop : Nat.Coprime st.p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
          have h2mul : st.p ∣ 2 * (q / 2) := by rwa [Nat.mul_div_cancel' h2q]
          exact hcop.dvd_of_dvd_mul_left h2mul
        · exact hpdvd

private theorem itemSpec_qEff_two {it : ModItem} (hs : ItemSpec 2 [] it) :
    it.mp = 1 ∧ 2 ≤ it.v2 ∧ it.pe = it.q ∧
    (qEff it.q).factorization 2 = it.v2 - 1 ∧
    2 ^ ((qEff it.q).factorization 2) * 2 = it.pe ∧
    qEff it.q / 2 ^ ((qEff it.q).factorization 2) = 1 ∧
    qEff it.q = it.q / 2 ∧ 2 * (it.q / 2) = it.q := by
  have hmp1 : it.mp = 1 := isSmooth_nil_eq_one hs.mp_smooth
  have hpe_eq_q : it.pe = it.q := by simpa [hmp1] using hs.mul_eq
  have hq_pow : it.q = 2 ^ it.v2 := by rw [← hpe_eq_q, hs.pe_eq, hs.v2_eq]
  have hv2 : 2 ≤ it.v2 := by
    by_contra hlt
    have hv1 : it.v2 ≤ 1 := by omega
    have hle2 : 2 ^ it.v2 ≤ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv1 with h0 | h1
      · simp [h0]
      · simp [h1]
    have := hs.ge3
    omega
  have h2q : 2 ∣ it.q := hs.p_dvd
  have hqeff : qEff it.q = it.q / 2 := by simp [qEff, h2q]
  have h2mul : 2 * (it.q / 2) = it.q := Nat.mul_div_cancel' h2q
  have hpow_sub : 2 ^ (it.v2 - 1) * 2 = 2 ^ it.v2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hqeff_pow : qEff it.q = 2 ^ (it.v2 - 1) := by
    rw [hqeff]
    omega
  have hfac : (qEff it.q).factorization 2 = it.v2 - 1 := by
    rw [hqeff_pow, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  refine ⟨hmp1, hv2, hpe_eq_q, hfac, ?_, ?_, hqeff, h2mul⟩
  · rw [hfac, hpe_eq_q, hq_pow, hpow_sub]
  · rw [hfac, hqeff_pow, Nat.div_self (pow_pos (by omega) _)]

private theorem nuList_eq_of_delta_two_zero (δ : ℕ → ℚ) (hδ2 : δ 2 = 0) :
    ∀ (ps : List ℕ) (m₁ m₂ : ℕ),
      (∀ r ∈ ps, r ≠ 2 → (r ∣ m₁ ↔ r ∣ m₂)) →
      nuList ps δ m₁ = nuList ps δ m₂
  | [], _, _, _ => rfl
  | r :: rs, m₁, m₂, hiff => by
      simp only [nuList]
      have hrest := nuList_eq_of_delta_two_zero δ hδ2 rs m₁ m₂
        (fun x hx hne => hiff x (List.mem_cons_of_mem _ hx) hne)
      rw [hrest]
      by_cases hr2 : r = 2
      · subst hr2; simp [hδ2]
      · simp [hiff r List.mem_cons_self hr2]

private theorem stage_min_le (S denom dp m1N m2N : ℕ) (m1Q m2Q : ℚ)
    (hS : 0 < S) (hden : 0 < denom) (hdp_lt : dp < denom)
    (hm1 : m1Q ≤ (m1N : ℚ) / (S : ℚ))
    (hm2 : m2Q ≤ (m2N : ℚ) / (S : ℚ)) :
    (if (dp : ℚ) / (denom : ℚ) = 0 then m1Q
     else min m1Q (m2Q / (4 * ((dp : ℚ) / (denom : ℚ)) * (1 - (dp : ℚ) / (denom : ℚ))))) ≤
    ((if dp == 0 then m1N else min m1N (ceilDiv (m2N * denom * denom) (4 * dp * (denom - dp))) : ℕ) : ℚ) /
      (S : ℚ) := by
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  have hden_pos : (0 : ℚ) < (denom : ℚ) := by exact_mod_cast hden
  by_cases hdp0 : dp = 0
  · subst hdp0
    simp [hm1]
  · have hdp_pos : 0 < dp := Nat.pos_of_ne_zero hdp0
    have hdpQ_ne : (dp : ℚ) / (denom : ℚ) ≠ 0 := by positivity
    have hbeq : (dp == 0) = false := beq_false_of_ne hdp0
    simp only [hdpQ_ne, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.cast_min]
    have hmin_div : min (m1N : ℚ) (ceilDiv (m2N * denom * denom) (4 * dp * (denom - dp)) : ℚ) / (S : ℚ) =
        min ((m1N : ℚ) / (S : ℚ)) ((ceilDiv (m2N * denom * denom) (4 * dp * (denom - dp)) : ℚ) / (S : ℚ)) := by
      rcases le_total (m1N : ℚ) (ceilDiv (m2N * denom * denom) (4 * dp * (denom - dp)) : ℚ) with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h (le_of_lt hS_pos))]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h (le_of_lt hS_pos))]
    rw [hmin_div]
    apply min_le_min hm1
    have hsub_pos : 0 < denom - dp := by omega
    have h4_pos : 0 < 4 * dp * (denom - dp) := by positivity
    have hsubQ : ((denom - dp : ℕ) : ℚ) = (denom : ℚ) - (dp : ℚ) := Nat.cast_sub (Nat.le_of_lt hdp_lt)
    have hden_eq : 4 * ((dp : ℚ) / (denom : ℚ)) * (1 - (dp : ℚ) / (denom : ℚ)) =
        ((4 * dp * (denom - dp) : ℕ) : ℚ) / ((denom * denom : ℕ) : ℚ) := by
      push_cast; rw [hsubQ]; field_simp
    rw [hden_eq]
    have h4Q_pos : (0 : ℚ) < ((4 * dp * (denom - dp) : ℕ) : ℚ) := by exact_mod_cast h4_pos
    calc m2Q / (((4 * dp * (denom - dp) : ℕ) : ℚ) / ((denom * denom : ℕ) : ℚ))
        ≤ ((m2N : ℚ) / (S : ℚ)) / (((4 * dp * (denom - dp) : ℕ) : ℚ) / ((denom * denom : ℕ) : ℚ)) :=
          div_le_div_of_nonneg_right hm2 (by positivity)
      _ = (((m2N * denom * denom : ℕ) : ℚ) / ((4 * dp * (denom - dp) : ℕ) : ℚ)) / (S : ℚ) := by
          push_cast; field_simp
      _ ≤ (ceilDiv (m2N * denom * denom) (4 * dp * (denom - dp)) : ℚ) / (S : ℚ) :=
          div_le_div_of_nonneg_right (div_le_ceilDiv _ _ h4_pos) (le_of_lt hS_pos)

/-! ### Pointwise Item/Pair Bounds against `nuND` -/

private theorem item_m1O_le {p denom defaultHi : ℕ} {psTail : List ℕ}
    {base dlist : List (ℕ × ℕ)} {it : ModItem}
    (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (hnd : psTail.Nodup) (hs : ItemSpec p psTail it) :
    nuList psTail (deltaOf denom defaultHi base dlist) (it.q / p ^ (it.q.factorization p)) / (it.q : ℚ) ≤
      (1 / (it.q : ℚ)) *
        (((nuND denom defaultHi base dlist false it.mpp).1 : ℚ) /
          ((nuND denom defaultHi base dlist false it.mpp).2 : ℚ)) := by
  rw [← hs.mp_eq, one_div_mul_eq_div]
  have hq_pos : (0 : ℚ) < (it.q : ℚ) := by have := hs.ge3; positivity
  exact div_le_div_of_nonneg_right
    (nuList_le_nuND denom defaultHi base dlist hden hdef hbase hdlist psTail hnd false it.mp it.mpp
      hs.mpp_sub (by simp))
    (le_of_lt hq_pos)

private theorem item_m1E_le {p denom defaultHi : ℕ} {psTail : List ℕ}
    {base dlist : List (ℕ × ℕ)} {it : ModItem}
    (hp : p.Prime) (hp2_tail : p = 2 → psTail = [])
    (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (hnd : psTail.Nodup) (hs : ItemSpec p psTail it) :
    nuList psTail (deltaOf denom defaultHi base dlist)
        (qEff it.q / p ^ ((qEff it.q).factorization p)) / (qEff it.q : ℚ) ≤
      ((if 1 ≤ it.v2 then 2 else 1 : ℕ) : ℚ) / (it.q : ℚ) *
        (((nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).1 : ℚ) /
          ((nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).2 : ℚ)) ∧
    nuList psTail (deltaOf denom defaultHi base dlist)
        (qEff it.q / p ^ ((qEff it.q).factorization p)) / (qEff it.q : ℚ) ≤
      (((nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).1 : ℚ) /
        (((if 1 ≤ it.v2 then it.q / 2 else it.q) *
          (nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).2 : ℕ) : ℚ)) := by
  have hq_pos : 0 < it.q := by have := hs.ge3; omega
  have h2_iff : 2 ∣ it.q ↔ 1 ≤ it.v2 := by
    rw [hs.v2_eq, Nat.prime_two.dvd_iff_one_le_factorization (Nat.ne_of_gt hq_pos)]
  have hqeff_eq : qEff it.q = if 1 ≤ it.v2 then it.q / 2 else it.q := by
    simp only [qEff, h2_iff]
  have hqeff_pos : (0 : ℚ) < (qEff it.q : ℚ) := by
    have := qEff_ge_two hs.ge3; positivity
  have hqeff_div : (1 : ℚ) / (qEff it.q : ℚ) = ((if 1 ≤ it.v2 then 2 else 1 : ℕ) : ℚ) / (it.q : ℚ) := by
    rw [hqeff_eq]
    by_cases hv : 1 ≤ it.v2
    · simp only [hv, ↓reduceIte]
      have h2q : 2 ∣ it.q := h2_iff.mpr hv
      have hmul : 2 * (it.q / 2) = it.q := Nat.mul_div_cancel' h2q
      have hmulQ : (2 : ℚ) * ((it.q / 2 : ℕ) : ℚ) = (it.q : ℚ) := by exact_mod_cast hmul
      have hhalf_pos : (0 : ℚ) < ((it.q / 2 : ℕ) : ℚ) := by
        have h2 := qEff_ge_two hs.ge3
        rw [hqeff_eq] at h2
        simp only [hv, ↓reduceIte] at h2
        positivity
      rw [← hmulQ]; push_cast; field_simp
    · simp [hv]
  have hnu_le : nuList psTail (deltaOf denom defaultHi base dlist)
      (qEff it.q / p ^ ((qEff it.q).factorization p)) ≤
      ((nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).1 : ℚ) /
        ((nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).2 : ℚ) := by
    by_cases hp2 : p = 2
    · subst hp2
      have hnil := hp2_tail rfl
      subst hnil
      have hnd_eq := nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist (it.v2 == 1) it.mpp
      rw [hnd_eq.2]
      simp only [nuList]
      have h1 : ∀ r, 1 ≤ nuFactor denom defaultHi base dlist (it.v2 == 1) r := by
        intro r; unfold nuFactor; split_ifs
        · exact le_rfl
        · obtain ⟨h0, h1⟩ := deltaOf_bounds hden hdef hbase hdlist r
          rw [le_div_iff₀ (by linarith)]; linarith
      simpa using finset_prod_le_list_prod h1 it.mpp ∅ (by simp)
    · obtain ⟨_, _, hdiv, _, h2_qeff, hsub⟩ := itemSpec_qEff_odd hp hp2 hs
      rw [hdiv]
      apply nuList_le_nuND denom defaultHi base dlist hden hdef hbase hdlist psTail hnd _ _ _ hsub
      intro hv1 h2d
      have hv1' : it.v2 = 1 := beq_iff_eq.mp hv1
      have hge2 : 2 ≤ it.v2 := h2_qeff.mp h2d
      omega
  have h1 : nuList psTail (deltaOf denom defaultHi base dlist)
      (qEff it.q / p ^ ((qEff it.q).factorization p)) / (qEff it.q : ℚ) ≤
      (1 / (qEff it.q : ℚ)) *
        (((nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).1 : ℚ) /
          ((nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).2 : ℚ)) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hnu_le (le_of_lt hqeff_pos)
  refine ⟨by rwa [← hqeff_div], ?_⟩
  calc _ ≤ (1 / (qEff it.q : ℚ)) *
            (((nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).1 : ℚ) /
              ((nuND denom defaultHi base dlist (it.v2 == 1) it.mpp).2 : ℚ)) := h1
    _ = _ := by rw [hqeff_eq]; push_cast; ring

private theorem pair_m2O_le {p denom defaultHi : ℕ} {psTail : List ℕ}
    {base dlist : List (ℕ × ℕ)} {it₁ it₂ : ModItem}
    (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (hnd : psTail.Nodup) (hpr : ∀ r ∈ psTail, r.Prime)
    (hs₁ : ItemSpec p psTail it₁) (hs₂ : ItemSpec p psTail it₂) :
    nuList psTail (deltaOf denom defaultHi base dlist)
        (Nat.lcm (it₁.q / p ^ (it₁.q.factorization p)) (it₂.q / p ^ (it₂.q.factorization p))) /
        (((p ^ (it₁.q.factorization p) : ℕ) : ℚ) * ((p ^ (it₂.q.factorization p) : ℕ) : ℚ) *
          (Nat.lcm (it₁.q / p ^ (it₁.q.factorization p)) (it₂.q / p ^ (it₂.q.factorization p)) : ℚ)) ≤
      (1 / ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ)) *
        (((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
          ((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ)) := by
  rw [← hs₁.mp_eq, ← hs₂.mp_eq, ← hs₁.pe_eq, ← hs₂.pe_eq]
  have hden_pos : (0 : ℚ) < ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) := by
    have h1 := hs₁.pe_gt1; have h2 := hs₂.pe_gt1
    have h3 := Nat.lcm_pos hs₁.mp_pos hs₂.mp_pos
    positivity
  have hsub : ∀ r ∈ psTail, r ∣ Nat.lcm it₁.mp it₂.mp → r ∈ mergePrimes it₁.mpp it₂.mpp := by
    intro r hr hrd
    rw [mem_mergePrimes_iff]
    have hrp := hpr r hr
    have hmul : r ∣ it₁.mp * it₂.mp := dvd_trans hrd (Nat.lcm_dvd_mul it₁.mp it₂.mp)
    rcases hrp.dvd_mul.mp hmul with h1 | h2
    · exact Or.inl (hs₁.mpp_sub r hr h1)
    · exact Or.inr (hs₂.mpp_sub r hr h2)
  have hnu := nuList_le_nuND denom defaultHi base dlist hden hdef hbase hdlist psTail hnd false
    (Nat.lcm it₁.mp it₂.mp) (mergePrimes it₁.mpp it₂.mpp) hsub (by simp)
  have hcast : ((it₁.pe : ℚ) * (it₂.pe : ℚ) * (Nat.lcm it₁.mp it₂.mp : ℚ)) =
      ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) := by push_cast; ring
  rw [hcast, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hnu (le_of_lt hden_pos)

private theorem pair_m2E_le {p denom defaultHi : ℕ} {psTail : List ℕ}
    {base dlist : List (ℕ × ℕ)} {it₁ it₂ : ModItem}
    (hp : p.Prime) (hp2_tail : p = 2 → psTail = [])
    (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (hnd : psTail.Nodup) (hpr : ∀ r ∈ psTail, r.Prime)
    (hs₁ : ItemSpec p psTail it₁) (hs₂ : ItemSpec p psTail it₂) :
    nuList psTail (deltaOf denom defaultHi base dlist)
        (Nat.lcm (qEff it₁.q / p ^ ((qEff it₁.q).factorization p))
          (qEff it₂.q / p ^ ((qEff it₂.q).factorization p))) /
        (((p ^ ((qEff it₁.q).factorization p) : ℕ) : ℚ) *
         ((p ^ ((qEff it₂.q).factorization p) : ℕ) : ℚ) *
         (Nat.lcm (qEff it₁.q / p ^ ((qEff it₁.q).factorization p))
          (qEff it₂.q / p ^ ((qEff it₂.q).factorization p)) : ℚ)) ≤
      ((if p == 2 then 4 else if 1 ≤ max it₁.v2 it₂.v2 then 2 else 1 : ℕ) : ℚ) *
        (1 / ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ)) *
        (((nuND denom defaultHi base dlist (max it₁.v2 it₂.v2 == 1)
            (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
          ((nuND denom defaultHi base dlist (max it₁.v2 it₂.v2 == 1)
            (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ)) := by
  have hpe1 := hs₁.pe_gt1; have hpe2 := hs₂.pe_gt1
  have hlcm_pos := Nat.lcm_pos hs₁.mp_pos hs₂.mp_pos
  have hden_pos : (0 : ℚ) < ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) := by positivity
  by_cases hp2 : p = 2
  · subst hp2
    have hnil := hp2_tail rfl
    subst hnil
    obtain ⟨hmp1, _, _, _, hpow1, hdiv1, _, _⟩ := itemSpec_qEff_two hs₁
    obtain ⟨hmp2, _, _, _, hpow2, hdiv2, _, _⟩ := itemSpec_qEff_two hs₂
    rw [hdiv1, hdiv2, hmp1, hmp2]
    simp only [Nat.lcm_self, beq_self_eq_true, ↓reduceIte, nuList, Nat.cast_one, mul_one]
    have hnd_ge1 : (1 : ℚ) ≤
        ((nuND denom defaultHi base dlist (max it₁.v2 it₂.v2 == 1)
            (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
          ((nuND denom defaultHi base dlist (max it₁.v2 it₂.v2 == 1)
            (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ) := by
      rw [(nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist _ _).2]
      have h1 : ∀ r, 1 ≤ nuFactor denom defaultHi base dlist (max it₁.v2 it₂.v2 == 1) r := by
        intro r; unfold nuFactor; split_ifs
        · exact le_rfl
        · obtain ⟨h0, h1⟩ := deltaOf_bounds hden hdef hbase hdlist r
          rw [le_div_iff₀ (by linarith)]; linarith
      simpa using finset_prod_le_list_prod h1 (mergePrimes it₁.mpp it₂.mpp) ∅ (by simp)
    have hmul4 : (((2 ^ ((qEff it₁.q).factorization 2) : ℕ) : ℚ) *
        ((2 ^ ((qEff it₂.q).factorization 2) : ℕ) : ℚ)) * 4 =
        ((it₁.pe * it₂.pe : ℕ) : ℚ) := by
      have h1 : (2 ^ ((qEff it₁.q).factorization 2) * 2) *
          (2 ^ ((qEff it₂.q).factorization 2) * 2) = it₁.pe * it₂.pe := by
        rw [hpow1, hpow2]
      have h1Q : (((2 ^ ((qEff it₁.q).factorization 2) * 2) *
          (2 ^ ((qEff it₂.q).factorization 2) * 2) : ℕ) : ℚ) = ((it₁.pe * it₂.pe : ℕ) : ℚ) := by
        exact_mod_cast h1
      push_cast at h1Q ⊢; linarith
    have heq4 : (1 : ℚ) / (((2 ^ ((qEff it₁.q).factorization 2) : ℕ) : ℚ) *
        ((2 ^ ((qEff it₂.q).factorization 2) : ℕ) : ℚ)) =
        (4 : ℚ) * (1 / ((it₁.pe * it₂.pe : ℕ) : ℚ)) := by
      have hp1 : (0 : ℚ) < ((2 ^ ((qEff it₁.q).factorization 2) : ℕ) : ℚ) := by positivity
      have hp2' : (0 : ℚ) < ((2 ^ ((qEff it₂.q).factorization 2) : ℕ) : ℚ) := by positivity
      have hpe12 : (0 : ℚ) < ((it₁.pe * it₂.pe : ℕ) : ℚ) := by positivity
      rw [← hmul4]; field_simp
    rw [heq4]
    have h4_nn : (0 : ℚ) ≤ (4 : ℚ) * (1 / ((it₁.pe * it₂.pe : ℕ) : ℚ)) := by positivity
    simpa [mul_assoc] using le_mul_of_one_le_right h4_nn hnd_ge1
  · have hp2_beq : (p == 2) = false := beq_false_of_ne hp2
    simp only [hp2_beq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hfac1, _, hdiv1, h2m1, _, hsub1⟩ := itemSpec_qEff_odd hp hp2 hs₁
    obtain ⟨hfac2, _, hdiv2, h2m2, _, hsub2⟩ := itemSpec_qEff_odd hp hp2 hs₂
    rw [hdiv1, hdiv2, hfac1, hfac2, ← hs₁.pe_eq, ← hs₂.pe_eq]
    obtain ⟨hlcm_rel, h2_lcm⟩ := lcm_qEff_rel it₁.mp it₂.mp hs₁.mp_pos hs₂.mp_pos
    have hmv1 : it₁.mp.factorization 2 = it₁.v2 := by
      rw [hs₁.v2_eq, hs₁.mp_eq]; exact factor_div_eq_self_of_ne hp Nat.prime_two (Ne.symm hp2) (by have := hs₁.ge3; omega)
    have hmv2 : it₂.mp.factorization 2 = it₂.v2 := by
      rw [hs₂.v2_eq, hs₂.mp_eq]; exact factor_div_eq_self_of_ne hp Nat.prime_two (Ne.symm hp2) (by have := hs₂.ge3; omega)
    rw [hmv1, hmv2] at h2_lcm
    have hsub : ∀ r ∈ psTail, r ∣ Nat.lcm (qEff it₁.mp) (qEff it₂.mp) →
        r ∈ mergePrimes it₁.mpp it₂.mpp := by
      intro r hr hrd
      rw [mem_mergePrimes_iff]
      have hrp := hpr r hr
      have hmul : r ∣ qEff it₁.mp * qEff it₂.mp :=
        dvd_trans hrd (Nat.lcm_dvd_mul (qEff it₁.mp) (qEff it₂.mp))
      rcases hrp.dvd_mul.mp hmul with h1 | h2
      · exact Or.inl (hsub1 r hr h1)
      · exact Or.inr (hsub2 r hr h2)
    have hnu := nuList_le_nuND denom defaultHi base dlist hden hdef hbase hdlist psTail hnd
      (max it₁.v2 it₂.v2 == 1) (Nat.lcm (qEff it₁.mp) (qEff it₂.mp))
      (mergePrimes it₁.mpp it₂.mpp) hsub (fun h1 h2d => by
        have h1' : max it₁.v2 it₂.v2 = 1 := beq_iff_eq.mp h1
        have h2' : 2 ≤ max it₁.v2 it₂.v2 := h2_lcm.mp h2d
        omega)
    have h2_or : (2 ∣ it₁.mp ∨ 2 ∣ it₂.mp) ↔ 1 ≤ max it₁.v2 it₂.v2 := by
      rw [h2m1, h2m2]; omega
    have hle_pos : 0 < Nat.lcm (qEff it₁.mp) (qEff it₂.mp) := by
      have hq1 : 0 < qEff it₁.mp := by unfold qEff; split_ifs with h; exact Nat.div_pos (Nat.le_of_dvd hs₁.mp_pos h) (by omega); exact hs₁.mp_pos
      have hq2 : 0 < qEff it₂.mp := by unfold qEff; split_ifs with h; exact Nat.div_pos (Nat.le_of_dvd hs₂.mp_pos h) (by omega); exact hs₂.mp_pos
      exact Nat.lcm_pos hq1 hq2
    have hden_eff_pos : (0 : ℚ) < (it₁.pe : ℚ) * (it₂.pe : ℚ) * (Nat.lcm (qEff it₁.mp) (qEff it₂.mp) : ℚ) := by
      positivity
    have hfrac_eq : (1 : ℚ) / ((it₁.pe : ℚ) * (it₂.pe : ℚ) * (Nat.lcm (qEff it₁.mp) (qEff it₂.mp) : ℚ)) =
        ((if 1 ≤ max it₁.v2 it₂.v2 then 2 else 1 : ℕ) : ℚ) *
          (1 / ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ)) := by
      by_cases hv : 1 ≤ max it₁.v2 it₂.v2
      · have h2or : 2 ∣ it₁.mp ∨ 2 ∣ it₂.mp := h2_or.mpr hv
        simp only [h2or, hv, ↓reduceIte] at hlcm_rel ⊢
        have hlQ : (2 : ℚ) * (Nat.lcm (qEff it₁.mp) (qEff it₂.mp) : ℚ) = (Nat.lcm it₁.mp it₂.mp : ℚ) := by
          exact_mod_cast hlcm_rel
        push_cast; rw [← hlQ]; field_simp
      · have h2or : ¬ (2 ∣ it₁.mp ∨ 2 ∣ it₂.mp) := fun h => hv (h2_or.mp h)
        simp only [h2or, hv, ↓reduceIte] at hlcm_rel ⊢
        rw [hlcm_rel]; push_cast; ring
    calc _ = (1 / ((it₁.pe : ℚ) * (it₂.pe : ℚ) * (Nat.lcm (qEff it₁.mp) (qEff it₂.mp) : ℚ))) *
              nuList psTail (deltaOf denom defaultHi base dlist) (Nat.lcm (qEff it₁.mp) (qEff it₂.mp)) := by ring
      _ ≤ (1 / ((it₁.pe : ℚ) * (it₂.pe : ℚ) * (Nat.lcm (qEff it₁.mp) (qEff it₂.mp) : ℚ))) *
              (((nuND denom defaultHi base dlist (max it₁.v2 it₂.v2 == 1)
                (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
              ((nuND denom defaultHi base dlist (max it₁.v2 it₂.v2 == 1)
                (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ)) :=
            mul_le_mul_of_nonneg_left hnu (by positivity)
      _ = _ := by rw [hfrac_eq]

/-! ### Full Stage-Bound & Leaf-Check Soundness Theorems -/

private theorem nuND_skip2_eq_of_delta2_zero {denom defaultHi : ℕ}
    {base dlist : List (ℕ × ℕ)} (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (h2z : lookupD defaultHi base dlist 2 = 0) (skip2 : Bool) (supp : List ℕ) :
    ((nuND denom defaultHi base dlist skip2 supp).1 : ℚ) /
      ((nuND denom defaultHi base dlist skip2 supp).2 : ℚ) =
    ((nuND denom defaultHi base dlist false supp).1 : ℚ) /
      ((nuND denom defaultHi base dlist false supp).2 : ℚ) := by
  rw [(nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist skip2 supp).2,
      (nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist false supp).2]
  congr 1
  apply List.map_congr_left
  intro r _
  unfold nuFactor
  by_cases hr2 : r = 2
  · subst hr2; simp [deltaOf, h2z]
  · simp [beq_false_of_ne hr2]

private theorem stageScaledBound_O_ge {S denom defaultHi : ℕ}
    {base dlist : List (ℕ × ℕ)} {fO fE : List ℕ}
    {st : StageData} {psTail : List ℕ} {I_O_p : Finset ℕ}
    (hS : 0 < S) (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (hnd : psTail.Nodup) (hpr : ∀ r ∈ psTail, r.Prime)
    (hpreagg : checkStagePreagg S st = true)
    (hitems : ∀ it ∈ stageItems st, ItemSpec st.p psTail it)
    (hsub : ∀ q ∈ I_O_p, ∃ it ∈ stageItems st, it.q = q)
    (hfE : ∀ q ∈ fE, q ∉ I_O_p) :
    let δ := deltaOf denom defaultHi base dlist
    let m1 := ∑ q ∈ I_O_p, nuList psTail δ (q / st.p ^ (q.factorization st.p)) / (q : ℚ)
    let m2 := ∑ q₁ ∈ I_O_p, ∑ q₂ ∈ I_O_p,
      nuList psTail δ (Nat.lcm (q₁ / st.p ^ (q₁.factorization st.p)) (q₂ / st.p ^ (q₂.factorization st.p))) /
      (((st.p ^ (q₁.factorization st.p) : ℕ) : ℚ) * ((st.p ^ (q₂.factorization st.p) : ℕ) : ℚ) *
        (Nat.lcm (q₁ / st.p ^ (q₁.factorization st.p)) (q₂ / st.p ^ (q₂.factorization st.p)) : ℚ))
    (if δ st.p = 0 then m1 else min m1 (m2 / (4 * δ st.p * (1 - δ st.p)))) ≤
      (stageScaledBound S denom defaultHi base dlist fO fE .O st : ℚ) / (S : ℚ) := by
  intro δ m1 m2
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  simp only [checkStagePreagg, Bool.and_eq_true, beq_iff_eq] at hpreagg
  rcases hpreagg with ⟨⟨hm1U_eq, hm2UU_eq⟩, hm2BU_eq⟩
  have hδ_lt : ∀ r ∈ psTail, δ r < 1 := fun r _ => (deltaOf_bounds hden hdef hbase hdlist r).2
  have hnu_pos : ∀ supp, 0 < (nuND denom defaultHi base dlist false supp).2 :=
    fun supp => (nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist false supp).1
  -- First moment bound: m1 ≤ (m1_U + m1_B) / S
  let m1_U := st.m1U.foldl (fun acc ((supp, _), s) =>
    let (nn, nd) := nuND denom defaultHi base dlist false supp
    acc + ceilDiv (s * nn) nd) 0
  let m1_B := st.branched.foldl (fun acc b =>
    if fE.contains b.q then acc
    else
      let (nn, nd) := nuND denom defaultHi base dlist false b.mpp
      acc + ceilDiv (S * nn) (b.q * nd)) 0
  have hm1_le : m1 ≤ ((m1_U + m1_B : ℕ) : ℚ) / (S : ℚ) := by
    rw [le_div_iff₀ hS_pos]
    let f1 : ℕ → ℚ := fun q =>
      if fE.contains q then 0
      else (S : ℚ) * (nuList psTail δ (q / st.p ^ (q.factorization st.p)) / (q : ℚ))
    have hmul : m1 * (S : ℚ) = ∑ q ∈ I_O_p, f1 q := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      have hnot : fE.contains q = false :=
        Bool.eq_false_iff.mpr (fun hm => hfE q (List.contains_iff_mem.mp hm) hq)
      simp only [f1, hnot, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hmul]
    have hf1_nn : ∀ it ∈ stageItems st, 0 ≤ f1 it.q := by
      intro it _
      dsimp only [f1]
      split_ifs
      · exact le_rfl
      · have := nuList_nonneg psTail δ (it.q / st.p ^ (it.q.factorization st.p)) hδ_lt
        positivity
    have hlist := sum_finset_le_list_map hsub hf1_nn
    rw [stageItems, list_sum_map_append] at hlist
    have hB_eq : m1_B = st.branched.foldl (fun acc b =>
        acc + if fE.contains b.q then 0
          else
            let p := nuND denom defaultHi base dlist false b.mpp
            ceilDiv (S * p.1) (b.q * p.2)) 0 := by
      dsimp only [m1_B]
      congr 1; funext acc b; split_ifs <;> simp
    have hB_le : (st.branched.map (fun it => f1 it.q)).sum ≤ (m1_B : ℚ) := by
      rw [hB_eq]
      apply foldl_nat_add_ge st.branched (fun it => f1 it.q) (fun b =>
        if fE.contains b.q then 0
        else
          let p := nuND denom defaultHi base dlist false b.mpp
          ceilDiv (S * p.1) (b.q * p.2))
      intro b hb
      have hs := hitems b (List.mem_append_left _ hb)
      dsimp only [f1]
      split_ifs
      · simp
      · have h1 := item_m1O_le hden hdef hbase hdlist hnd hs
        have hpos : 0 < b.q * (nuND denom defaultHi base dlist false b.mpp).2 :=
          mul_pos (by have := hs.ge3; omega) (hnu_pos b.mpp)
        calc (S : ℚ) * (nuList psTail δ (b.q / st.p ^ (b.q.factorization st.p)) / (b.q : ℚ))
            ≤ (S : ℚ) * ((1 / (b.q : ℚ)) *
                (((nuND denom defaultHi base dlist false b.mpp).1 : ℚ) /
                  ((nuND denom defaultHi base dlist false b.mpp).2 : ℚ))) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hS_pos)
          _ = ((S * (nuND denom defaultHi base dlist false b.mpp).1 : ℕ) : ℚ) /
                ((b.q * (nuND denom defaultHi base dlist false b.mpp).2 : ℕ) : ℚ) := by
              push_cast; ring
          _ ≤ (ceilDiv (S * (nuND denom defaultHi base dlist false b.mpp).1)
                (b.q * (nuND denom defaultHi base dlist false b.mpp).2) : ℚ) :=
              div_le_ceilDiv _ _ hpos
    have hU_le : (st.unbranchedChunks.flatten.map (fun it => f1 it.q)).sum ≤ (m1_U : ℚ) := by
      let gU : BucketKey → ℕ × ℕ := fun k => nuND denom defaultHi base dlist false k.1
      have h1 : (st.unbranchedChunks.flatten.map (fun it => f1 it.q)).sum ≤
          evalBuckets (fun k => ((gU k).1 : ℚ) / ((gU k).2 : ℚ)) (buildM1UChunks S st.unbranchedChunks) := by
        rw [evalBuckets_buildM1UChunks]
        have hmap : ∀ (xs : List ModItem), (∀ u ∈ xs, ItemSpec st.p psTail u) →
            (xs.map (fun it => f1 it.q)).sum ≤
            (xs.map (fun u => (ceilDiv S u.q : ℚ) * (((gU (u.mpp, min u.v2 2)).1 : ℚ) /
              ((gU (u.mpp, min u.v2 2)).2 : ℚ)))).sum := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons u rs ih =>
              simp only [List.map_cons, List.sum_cons]
              apply add_le_add _ (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
              have hs := hxs u List.mem_cons_self
              dsimp only [f1, gU]
              split_ifs
              · positivity
              · have h1 := item_m1O_le hden hdef hbase hdlist hnd hs
                have hq_pos : 0 < u.q := by have := hs.ge3; omega
                calc (S : ℚ) * (nuList psTail δ (u.q / st.p ^ (u.q.factorization st.p)) / (u.q : ℚ))
                    ≤ (S : ℚ) * ((1 / (u.q : ℚ)) *
                        (((nuND denom defaultHi base dlist false u.mpp).1 : ℚ) /
                          ((nuND denom defaultHi base dlist false u.mpp).2 : ℚ))) :=
                      mul_le_mul_of_nonneg_left h1 (le_of_lt hS_pos)
                  _ = ((S : ℚ) / (u.q : ℚ)) *
                        (((nuND denom defaultHi base dlist false u.mpp).1 : ℚ) /
                          ((nuND denom defaultHi base dlist false u.mpp).2 : ℚ)) := by ring
                  _ ≤ (ceilDiv S u.q : ℚ) *
                        (((nuND denom defaultHi base dlist false u.mpp).1 : ℚ) /
                          ((nuND denom defaultHi base dlist false u.mpp).2 : ℚ)) :=
                      mul_le_mul_of_nonneg_right (div_le_ceilDiv S u.q hq_pos) (by positivity)
        exact hmap st.unbranchedChunks.flatten (fun u hu => hitems u (List.mem_append_right _ hu))
      rw [← hm1U_eq] at h1
      exact le_trans h1 (foldl_add_ceilDiv_le st.m1U gU (fun kv _ => hnu_pos kv.1.1))
    push_cast
    linarith
  -- Second moment bound: m2 ≤ (m2_UU + m2_BU + m2_BB) / S
  let m2_UU := st.m2UU.foldl (fun acc ((supp, _), s) =>
    let (nn, nd) := nuND denom defaultHi base dlist false supp
    acc + ceilDiv (s * nn) nd) 0
  let m2_BU := (st.branched.zip st.m2BU).foldl (fun acc (b, tbl) =>
    let sb : ℕ := if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0
    let sub := tbl.foldl (fun acc2 ((supp, _), s) =>
      if sb == 2 then acc2
      else
        let (nn, nd) := nuND denom defaultHi base dlist false supp
        acc2 + ceilDiv (s * nn) nd) 0
    acc + sub) 0
  let m2_BB := sumPairs (fun b₁ b₂ mult =>
    let s₁ : ℕ := if fO.contains b₁.q then 1 else if fE.contains b₁.q then 2 else 0
    let s₂ : ℕ := if fO.contains b₂.q then 1 else if fE.contains b₂.q then 2 else 0
    if s₁ == 2 || s₂ == 2 then 0
    else
      let (nn, nd) := nuND denom defaultHi base dlist false (mergePrimes b₁.mpp b₂.mpp)
      ceilDiv (mult * S * nn) (b₁.pe * b₂.pe * natLcm b₁.mp b₂.mp * nd)) st.branched
  have hm2_le : m2 ≤ ((m2_UU + m2_BU + m2_BB : ℕ) : ℚ) / (S : ℚ) := by
    rw [le_div_iff₀ hS_pos]
    let stOf (q : ℕ) : ℕ := if fO.contains q then 1 else if fE.contains q then 2 else 0
    let f2 : ℕ → ℕ → ℚ := fun q₁ q₂ =>
      if stOf q₁ == 2 || stOf q₂ == 2 then 0
      else (S : ℚ) * (nuList psTail δ
        (Nat.lcm (q₁ / st.p ^ (q₁.factorization st.p)) (q₂ / st.p ^ (q₂.factorization st.p))) /
        (((st.p ^ (q₁.factorization st.p) : ℕ) : ℚ) * ((st.p ^ (q₂.factorization st.p) : ℕ) : ℚ) *
          (Nat.lcm (q₁ / st.p ^ (q₁.factorization st.p)) (q₂ / st.p ^ (q₂.factorization st.p)) : ℚ)))
    have hnot2 : ∀ q ∈ I_O_p, (stOf q == 2) = false := by
      intro q hq
      dsimp only [stOf]
      have hnotE : fE.contains q = false :=
        Bool.eq_false_iff.mpr (fun hm => hfE q (List.contains_iff_mem.mp hm) hq)
      simp only [hnotE, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> decide
    have hmul : m2 * (S : ℚ) = ∑ q₁ ∈ I_O_p, ∑ q₂ ∈ I_O_p, f2 q₁ q₂ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q₁ hq₁
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q₂ hq₂
      simp only [f2, hnot2 q₁ hq₁, hnot2 q₂ hq₂, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hmul]
    have hf2_nn : ∀ it₁ ∈ stageItems st, ∀ it₂ ∈ stageItems st, 0 ≤ f2 it₁.q it₂.q := by
      intro it₁ _ it₂ _
      dsimp only [f2]
      split_ifs
      · exact le_rfl
      · have := nuList_nonneg psTail δ
          (Nat.lcm (it₁.q / st.p ^ (it₁.q.factorization st.p)) (it₂.q / st.p ^ (it₂.q.factorization st.p))) hδ_lt
        positivity
    have hlist := sum_finset_sq_le_list_map hsub hf2_nn
    rw [stageItems, list_sum_sq_append] at hlist
    -- Bound each of the 3 parts: UU, BU, BB
    let g2 : ModItem → ModItem → ℚ := fun it₁ it₂ =>
      if stOf it₁.q == 2 || stOf it₂.q == 2 then 0
      else nuList psTail δ (Nat.lcm it₁.mp it₂.mp)
    have hf2_eq_g2 : ∀ it₁ ∈ stageItems st, ∀ it₂ ∈ stageItems st,
        f2 it₁.q it₂.q =
          ((S : ℚ) / ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ)) * g2 it₁ it₂ := by
      intro it₁ hit₁ it₂ hit₂
      have hs₁ := hitems it₁ hit₁; have hs₂ := hitems it₂ hit₂
      dsimp only [f2, g2]
      split_ifs
      · simp
      · rw [← hs₁.mp_eq, ← hs₂.mp_eq, ← hs₁.pe_eq, ← hs₂.pe_eq]
        push_cast; ring
    have hg2_symm : ∀ it₁ it₂, g2 it₁ it₂ = g2 it₂ it₁ := by
      intro it₁ it₂; dsimp only [g2]
      rw [Bool.or_comm, Nat.lcm_comm]
    let fND : BucketKey → ℕ × ℕ := fun k => nuND denom defaultHi base dlist false k.1
    have hg2_le_fND : ∀ it₁ ∈ stageItems st, ∀ it₂ ∈ stageItems st,
        0 ≤ g2 it₁ it₂ ∧ g2 it₁ it₂ ≤ ((fND (pairKey it₁ it₂)).1 : ℚ) / ((fND (pairKey it₁ it₂)).2 : ℚ) := by
      intro it₁ hit₁ it₂ hit₂
      have hs₁ := hitems it₁ hit₁; have hs₂ := hitems it₂ hit₂
      dsimp only [g2, fND, pairKey]
      split_ifs
      · exact ⟨le_rfl, by positivity⟩
      · refine ⟨nuList_nonneg psTail δ _ hδ_lt, ?_⟩
        apply nuList_le_nuND denom defaultHi base dlist hden hdef hbase hdlist psTail hnd false _ _ _ (by simp)
        intro r hr hrd
        rw [mem_mergePrimes_iff]
        have hrp := hpr r hr
        rcases hrp.dvd_mul.mp (dvd_trans hrd (Nat.lcm_dvd_mul it₁.mp it₂.mp)) with h1 | h2
        · exact Or.inl (hs₁.mpp_sub r hr h1)
        · exact Or.inr (hs₂.mpp_sub r hr h2)
    have hU_specs : ∀ u ∈ st.unbranchedChunks.flatten, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768 := by
      intro u hu; have hs := hitems u (List.mem_append_right _ hu)
      exact ⟨by have := hs.pe_gt1; omega, hs.mp_pos, hs.mp_lt⟩
    -- Part 1: UU
    have hUU_le : (st.unbranchedChunks.flatten.map (fun u₁ =>
        (st.unbranchedChunks.flatten.map (fun u₂ => f2 u₁.q u₂.q)).sum)).sum ≤ (m2_UU : ℚ) := by
      have hrew : (st.unbranchedChunks.flatten.map (fun u₁ =>
          (st.unbranchedChunks.flatten.map (fun u₂ => f2 u₁.q u₂.q)).sum)).sum =
          (st.unbranchedChunks.flatten.map (fun u₁ =>
            (st.unbranchedChunks.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g2 u₁ u₂)).sum)).sum := by
        apply congrArg List.sum; apply List.map_congr_left; intro u₁ hu₁
        apply congrArg List.sum; apply List.map_congr_left; intro u₂ hu₂
        exact hf2_eq_g2 u₁ (List.mem_append_right _ hu₁) u₂ (List.mem_append_right _ hu₂)
      rw [hrew]
      have h1 := evalBuckets_buildM2UUChunks_le S
        (fun k => ((fND k).1 : ℚ) / ((fND k).2 : ℚ)) g2 st.unbranchedChunks hU_specs
        (fun a _ b _ => hg2_symm a b)
        (fun a ha b hb => hg2_le_fND a (List.mem_append_right _ ha) b (List.mem_append_right _ hb))
      rw [← hm2UU_eq] at h1
      exact le_trans h1 (foldl_add_ceilDiv_le st.m2UU fND (fun kv _ => hnu_pos kv.1.1))
    -- Part 2: BU
    have hBU_le : (st.branched.map (fun b =>
        (st.unbranchedChunks.flatten.map (fun u => f2 b.q u.q + f2 u.q b.q)).sum)).sum ≤ (m2_BU : ℚ) := by
      let fb : ModItem → BucketKey → ℕ × ℕ := fun b k =>
        if stOf b.q == 2 then (0, 1) else fND k
      have h1 := foldl_zip_bu_ge S st.branched st.unbranchedChunks
        (fun a b => f2 a.q b.q) fb
        (fun b _ kv _ => by dsimp only [fb]; split_ifs; omega; exact hnu_pos kv.1.1)
        (fun b hb => by
          have hs_b := hitems b (List.mem_append_left _ hb)
          have hrew : (st.unbranchedChunks.flatten.map (fun u => f2 b.q u.q + f2 u.q b.q)).sum =
              (st.unbranchedChunks.flatten.map (fun u =>
                ((S : ℚ) / ((b.pe * u.pe * Nat.lcm b.mp u.mp : ℕ) : ℚ)) * g2 b u +
                ((S : ℚ) / ((u.pe * b.pe * Nat.lcm u.mp b.mp : ℕ) : ℚ)) * g2 u b)).sum := by
            apply congrArg List.sum; apply List.map_congr_left; intro u hu
            rw [hf2_eq_g2 b (List.mem_append_left _ hb) u (List.mem_append_right _ hu),
                hf2_eq_g2 u (List.mem_append_right _ hu) b (List.mem_append_left _ hb)]
          rw [hrew]
          apply evalBuckets_buildM2BU_one_le S (fun k => ((fb b k).1 : ℚ) / ((fb b k).2 : ℚ))
            g2 b st.unbranchedChunks ⟨by have := hs_b.pe_gt1; omega, hs_b.mp_pos, hs_b.mp_lt⟩
            hU_specs (fun u _ => hg2_symm b u)
          intro u hu
          have hle := hg2_le_fND b (List.mem_append_left _ hb) u (List.mem_append_right _ hu)
          by_cases hsb2 : (stOf b.q == 2) = true
          · simp only [fb, hsb2, ↓reduceIte]
            have hg0 : g2 b u = 0 := by simp only [g2, hsb2, Bool.true_or, ↓reduceIte]
            rw [hg0]; simp
          · simp only [fb, Bool.eq_false_iff.mpr hsb2, Bool.false_eq_true, ↓reduceIte]
            exact hle)
      have hBU_eq : m2_BU =
          (st.branched.zip (buildM2BUChunks S st.branched st.unbranchedChunks)).foldl
            (fun acc (b, tbl) =>
              acc + tbl.foldl (fun acc2 kv => acc2 + ceilDiv (kv.2 * (fb b kv.1).1) (fb b kv.1).2) 0) 0 := by
        rw [← hm2BU_eq]
        dsimp only [m2_BU, fb, fND, stOf]
        congr 1; funext acc p; rcases p with ⟨b, tbl⟩
        congr 1
        have hfold_eq : ∀ (init : ℕ),
            tbl.foldl (fun acc2 ((supp, _), s) =>
              if (if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) == 2 then acc2
              else
                let p := nuND denom defaultHi base dlist false supp
                acc2 + ceilDiv (s * p.1) p.2) init =
            tbl.foldl (fun acc2 kv =>
              acc2 + ceilDiv (kv.2 * (if (if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) == 2
                then (0, 1) else nuND denom defaultHi base dlist false kv.1.1).1)
                (if (if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) == 2
                then (0, 1) else nuND denom defaultHi base dlist false kv.1.1).2) init := by
          intro init; congr 1; funext a kv
          rcases kv with ⟨⟨supp, mv2c⟩, s⟩
          split_ifs <;> simp [ceilDiv]
        exact hfold_eq 0
      rw [hBU_eq]; exact h1
    -- Part 3: BB
    have hBB_le : (st.branched.map (fun b₁ =>
        (st.branched.map (fun b₂ => f2 b₁.q b₂.q)).sum)).sum ≤ (m2_BB : ℚ) := by
      apply sumPairs_ge
      · intro b hb
        have hs := hitems b (List.mem_append_left _ hb)
        rw [hf2_eq_g2 b (List.mem_append_left _ hb) b (List.mem_append_left _ hb)]
        have hle := hg2_le_fND b (List.mem_append_left _ hb) b (List.mem_append_left _ hb)
        have hlcm_eq : natLcm b.mp b.mp = Nat.lcm b.mp b.mp := natLcm_eq_lcm hs.mp_pos hs.mp_pos hs.mp_lt
        dsimp only [g2] at hle ⊢
        split_ifs with h2
        · simp
        · have h2' : (stOf b.q == 2 || stOf b.q == 2) = false := by
            cases h : (stOf b.q == 2 || stOf b.q == 2) <;> simp_all
          simp only [h2', Bool.false_eq_true, ↓reduceIte, stOf] at hle ⊢
          have hden_pos : 0 < b.pe * b.pe * natLcm b.mp b.mp *
              (nuND denom defaultHi base dlist false (mergePrimes b.mpp b.mpp)).2 := by
            rw [hlcm_eq]
            have h1 := hs.pe_gt1; have h2 := Nat.lcm_pos hs.mp_pos hs.mp_pos
            have h3 := hnu_pos (mergePrimes b.mpp b.mpp)
            positivity
          calc _ ≤ ((S : ℚ) / ((b.pe * b.pe * Nat.lcm b.mp b.mp : ℕ) : ℚ)) *
                (((fND (pairKey b b)).1 : ℚ) / ((fND (pairKey b b)).2 : ℚ)) :=
              mul_le_mul_of_nonneg_left hle.2 (by positivity)
            _ = ((1 * S * (nuND denom defaultHi base dlist false (mergePrimes b.mpp b.mpp)).1 : ℕ) : ℚ) /
                ((b.pe * b.pe * natLcm b.mp b.mp *
                  (nuND denom defaultHi base dlist false (mergePrimes b.mpp b.mpp)).2 : ℕ) : ℚ) := by
              rw [hlcm_eq]; dsimp only [fND, pairKey]; push_cast; ring
            _ ≤ _ := div_le_ceilDiv _ _ hden_pos
      · intro b₁ hb₁ b₂ hb₂
        have hs₁ := hitems b₁ (List.mem_append_left _ hb₁)
        have hs₂ := hitems b₂ (List.mem_append_left _ hb₂)
        rw [hf2_eq_g2 b₁ (List.mem_append_left _ hb₁) b₂ (List.mem_append_left _ hb₂),
            hf2_eq_g2 b₂ (List.mem_append_left _ hb₂) b₁ (List.mem_append_left _ hb₁),
            hg2_symm b₂ b₁]
        have hle := hg2_le_fND b₁ (List.mem_append_left _ hb₁) b₂ (List.mem_append_left _ hb₂)
        have hlcm_eq : natLcm b₁.mp b₂.mp = Nat.lcm b₁.mp b₂.mp := natLcm_eq_lcm hs₁.mp_pos hs₂.mp_pos hs₂.mp_lt
        have hcomm : b₂.pe * b₁.pe * Nat.lcm b₂.mp b₁.mp = b₁.pe * b₂.pe * Nat.lcm b₁.mp b₂.mp := by
          rw [Nat.lcm_comm, mul_comm b₂.pe b₁.pe]
        rw [hcomm]
        dsimp only [g2] at hle ⊢
        split_ifs with h2
        · simp
        · have h2' : (stOf b₁.q == 2 || stOf b₂.q == 2) = false := by
            cases h : (stOf b₁.q == 2 || stOf b₂.q == 2) <;> simp_all
          simp only [h2', Bool.false_eq_true, ↓reduceIte, stOf] at hle ⊢
          have hden_pos : 0 < b₁.pe * b₂.pe * natLcm b₁.mp b₂.mp *
              (nuND denom defaultHi base dlist false (mergePrimes b₁.mpp b₂.mpp)).2 := by
            rw [hlcm_eq]
            have h1 := hs₁.pe_gt1; have h2 := hs₂.pe_gt1; have h3 := Nat.lcm_pos hs₁.mp_pos hs₂.mp_pos
            have h4 := hnu_pos (mergePrimes b₁.mpp b₂.mpp)
            positivity
          calc _ = (((2 * S : ℕ) : ℚ) / ((b₁.pe * b₂.pe * Nat.lcm b₁.mp b₂.mp : ℕ) : ℚ)) *
                nuList psTail δ (Nat.lcm b₁.mp b₂.mp) := by push_cast; ring
            _ ≤ (((2 * S : ℕ) : ℚ) / ((b₁.pe * b₂.pe * Nat.lcm b₁.mp b₂.mp : ℕ) : ℚ)) *
                (((fND (pairKey b₁ b₂)).1 : ℚ) / ((fND (pairKey b₁ b₂)).2 : ℚ)) :=
              mul_le_mul_of_nonneg_left hle.2 (by positivity)
            _ = ((2 * S * (nuND denom defaultHi base dlist false (mergePrimes b₁.mpp b₂.mpp)).1 : ℕ) : ℚ) /
                ((b₁.pe * b₂.pe * natLcm b₁.mp b₂.mp *
                  (nuND denom defaultHi base dlist false (mergePrimes b₁.mpp b₂.mpp)).2 : ℕ) : ℚ) := by
              rw [hlcm_eq]; dsimp only [fND, pairKey]; push_cast; ring
            _ ≤ _ := div_le_ceilDiv _ _ hden_pos
    push_cast
    linarith
  have hdp_lt : lookupD defaultHi base dlist st.p < denom :=
    lookupD_lt_denom hdef hbase hdlist hden st.p
  simpa only [stageScaledBound, δ, deltaOf] using
    stage_min_le S denom (lookupD defaultHi base dlist st.p) (m1_U + m1_B) (m2_UU + m2_BU + m2_BB)
      m1 m2 hS hden hdp_lt hm1_le hm2_le

private theorem stageScaledBound_E_ge {S denom defaultHi : ℕ}
    {base dlist : List (ℕ × ℕ)} {fO fE : List ℕ}
    {st : StageData} {psTail : List ℕ} {I_E_p : Finset ℕ}
    (hp : st.p.Prime) (hp2_tail : st.p = 2 → psTail = [])
    (hS : 0 < S) (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (hnd : psTail.Nodup) (hpr : ∀ r ∈ psTail, r.Prime)
    (hpreagg : checkStagePreagg S st = true)
    (hitems : ∀ it ∈ stageItems st, ItemSpec st.p psTail it)
    (hsub : ∀ q ∈ I_E_p, ∃ it ∈ stageItems st, it.q = q)
    (hfO : ∀ q ∈ fO, q ∉ I_E_p) :
    let δ := deltaOf denom defaultHi base dlist
    let m1 := ∑ q ∈ I_E_p, nuList psTail δ (qEff q / st.p ^ ((qEff q).factorization st.p)) / (qEff q : ℚ)
    let m2 := ∑ q₁ ∈ I_E_p, ∑ q₂ ∈ I_E_p,
      nuList psTail δ (Nat.lcm (qEff q₁ / st.p ^ ((qEff q₁).factorization st.p))
        (qEff q₂ / st.p ^ ((qEff q₂).factorization st.p))) /
      (((st.p ^ ((qEff q₁).factorization st.p) : ℕ) : ℚ) *
       ((st.p ^ ((qEff q₂).factorization st.p) : ℕ) : ℚ) *
       (Nat.lcm (qEff q₁ / st.p ^ ((qEff q₁).factorization st.p))
        (qEff q₂ / st.p ^ ((qEff q₂).factorization st.p)) : ℚ))
    (if δ st.p = 0 then m1 else min m1 (m2 / (4 * δ st.p * (1 - δ st.p)))) ≤
      (stageScaledBound S denom defaultHi base dlist fO fE .E st : ℚ) / (S : ℚ) := by
  intro δ m1 m2
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  simp only [checkStagePreagg, Bool.and_eq_true, beq_iff_eq] at hpreagg
  rcases hpreagg with ⟨⟨hm1U_eq, hm2UU_eq⟩, hm2BU_eq⟩
  have hδ_lt : ∀ r ∈ psTail, δ r < 1 := fun r _ => (deltaOf_bounds hden hdef hbase hdlist r).2
  have hnu_pos : ∀ skip2 supp, 0 < (nuND denom defaultHi base dlist skip2 supp).2 :=
    fun skip2 supp => (nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist skip2 supp).1
  let m1_U := st.m1U.foldl (fun acc ((supp, v2c), s) =>
    let fac := if v2c ≥ 1 then 2 else 1
    let (nn, nd) := nuND denom defaultHi base dlist (v2c == 1) supp
    acc + ceilDiv (fac * s * nn) nd) 0
  let m1_B := st.branched.foldl (fun acc b =>
    if fO.contains b.q then acc
    else
      let qeff := if b.v2 ≥ 1 then b.q / 2 else b.q
      let (nn, nd) := nuND denom defaultHi base dlist (b.v2 == 1) b.mpp
      acc + ceilDiv (S * nn) (qeff * nd)) 0
  have hm1_le : m1 ≤ ((m1_U + m1_B : ℕ) : ℚ) / (S : ℚ) := by
    rw [le_div_iff₀ hS_pos]
    let f1 : ℕ → ℚ := fun q =>
      if fO.contains q then 0
      else (S : ℚ) * (nuList psTail δ (qEff q / st.p ^ ((qEff q).factorization st.p)) / (qEff q : ℚ))
    have hmul : m1 * (S : ℚ) = ∑ q ∈ I_E_p, f1 q := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      have hnot : fO.contains q = false :=
        Bool.eq_false_iff.mpr (fun hm => hfO q (List.contains_iff_mem.mp hm) hq)
      simp only [f1, hnot, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hmul]
    have hf1_nn : ∀ it ∈ stageItems st, 0 ≤ f1 it.q := by
      intro it _
      dsimp only [f1]
      split_ifs
      · exact le_rfl
      · have := nuList_nonneg psTail δ (qEff it.q / st.p ^ ((qEff it.q).factorization st.p)) hδ_lt
        positivity
    have hlist := sum_finset_le_list_map hsub hf1_nn
    rw [stageItems, list_sum_map_append] at hlist
    have hB_eq : m1_B = st.branched.foldl (fun acc b =>
        acc + if fO.contains b.q then 0
          else
            let qeff := if b.v2 ≥ 1 then b.q / 2 else b.q
            let p := nuND denom defaultHi base dlist (b.v2 == 1) b.mpp
            ceilDiv (S * p.1) (qeff * p.2)) 0 := by
      dsimp only [m1_B]
      congr 1; funext acc b; split_ifs <;> simp
    have hB_le : (st.branched.map (fun it => f1 it.q)).sum ≤ (m1_B : ℚ) := by
      rw [hB_eq]
      apply foldl_nat_add_ge st.branched (fun it => f1 it.q) (fun b =>
        if fO.contains b.q then 0
        else
          let qeff := if b.v2 ≥ 1 then b.q / 2 else b.q
          let p := nuND denom defaultHi base dlist (b.v2 == 1) b.mpp
          ceilDiv (S * p.1) (qeff * p.2))
      intro b hb
      have hs := hitems b (List.mem_append_left _ hb)
      by_cases hO : fO.contains b.q = true
      · simp only [f1, hO, ↓reduceIte, Nat.cast_zero, le_rfl]
      · simp only [f1, Bool.eq_false_iff.mpr hO, Bool.false_eq_true, ↓reduceIte]
        have h1 := (item_m1E_le hp hp2_tail hden hdef hbase hdlist hnd hs).2
        have hqeff_pos : 0 < (if b.v2 ≥ 1 then b.q / 2 else b.q) := by
          have := hs.ge3; split_ifs <;> omega
        have hpos : 0 < (if b.v2 ≥ 1 then b.q / 2 else b.q) *
            (nuND denom defaultHi base dlist (b.v2 == 1) b.mpp).2 :=
          mul_pos hqeff_pos (hnu_pos _ _)
        calc (S : ℚ) * (nuList psTail δ (qEff b.q / st.p ^ ((qEff b.q).factorization st.p)) / (qEff b.q : ℚ))
            ≤ (S : ℚ) * (((nuND denom defaultHi base dlist (b.v2 == 1) b.mpp).1 : ℚ) /
                (((if 1 ≤ b.v2 then b.q / 2 else b.q) *
                  (nuND denom defaultHi base dlist (b.v2 == 1) b.mpp).2 : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hS_pos)
          _ = ((S * (nuND denom defaultHi base dlist (b.v2 == 1) b.mpp).1 : ℕ) : ℚ) /
                (((if b.v2 ≥ 1 then b.q / 2 else b.q) *
                  (nuND denom defaultHi base dlist (b.v2 == 1) b.mpp).2 : ℕ) : ℚ) := by
              push_cast; ring
          _ ≤ _ := div_le_ceilDiv _ _ hpos
    have hU_le : (st.unbranchedChunks.flatten.map (fun it => f1 it.q)).sum ≤ (m1_U : ℚ) := by
      let gU : BucketKey → ℕ × ℕ := fun (supp, v2c) =>
        let fac := if v2c ≥ 1 then 2 else 1
        let p := nuND denom defaultHi base dlist (v2c == 1) supp
        (fac * p.1, p.2)
      have h1 : (st.unbranchedChunks.flatten.map (fun it => f1 it.q)).sum ≤
          evalBuckets (fun k => ((gU k).1 : ℚ) / ((gU k).2 : ℚ)) (buildM1UChunks S st.unbranchedChunks) := by
        rw [evalBuckets_buildM1UChunks]
        have hmap : ∀ (xs : List ModItem), (∀ u ∈ xs, ItemSpec st.p psTail u) →
            (xs.map (fun it => f1 it.q)).sum ≤
            (xs.map (fun u => (ceilDiv S u.q : ℚ) * (((gU (u.mpp, min u.v2 2)).1 : ℚ) /
              ((gU (u.mpp, min u.v2 2)).2 : ℚ)))).sum := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons u rs ih =>
              simp only [List.map_cons, List.sum_cons]
              apply add_le_add _ (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
              have hs := hxs u List.mem_cons_self
              by_cases hO : fO.contains u.q = true
              · simp only [f1, hO, ↓reduceIte]; positivity
              · simp only [f1, gU, Bool.eq_false_iff.mpr hO, Bool.false_eq_true, ↓reduceIte]
                have h1 := (item_m1E_le hp hp2_tail hden hdef hbase hdlist hnd hs).1
                have hq_pos : 0 < u.q := by have := hs.ge3; omega
                have hv_iff : (min u.v2 2 ≥ 1) ↔ (1 ≤ u.v2) := by omega
                have hv1_eq : (min u.v2 2 == 1) = (u.v2 == 1) := by
                  by_cases h : u.v2 = 1
                  · simp [h]
                  · have h' : min u.v2 2 ≠ 1 := by omega
                    simp [beq_false_of_ne h, beq_false_of_ne h']
                simp only [hv_iff, hv1_eq]
                calc (S : ℚ) * (nuList psTail δ (qEff u.q / st.p ^ ((qEff u.q).factorization st.p)) / (qEff u.q : ℚ))
                    ≤ (S : ℚ) * (((if 1 ≤ u.v2 then 2 else 1 : ℕ) : ℚ) / (u.q : ℚ) *
                        (((nuND denom defaultHi base dlist (u.v2 == 1) u.mpp).1 : ℚ) /
                          ((nuND denom defaultHi base dlist (u.v2 == 1) u.mpp).2 : ℚ))) :=
                      mul_le_mul_of_nonneg_left h1 (le_of_lt hS_pos)
                  _ = ((S : ℚ) / (u.q : ℚ)) *
                        ((((if 1 ≤ u.v2 then 2 else 1) *
                            (nuND denom defaultHi base dlist (u.v2 == 1) u.mpp).1 : ℕ) : ℚ) /
                          ((nuND denom defaultHi base dlist (u.v2 == 1) u.mpp).2 : ℚ)) := by
                      push_cast; ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_ceilDiv S u.q hq_pos) (by positivity)
        exact hmap st.unbranchedChunks.flatten (fun u hu => hitems u (List.mem_append_right _ hu))
      rw [← hm1U_eq] at h1
      have hfold_eq : m1_U = st.m1U.foldl (fun acc kv =>
          acc + ceilDiv (kv.2 * (gU kv.1).1) (gU kv.1).2) 0 := by
        dsimp only [m1_U, gU]
        congr 1; funext acc kv; rcases kv with ⟨⟨supp, v2c⟩, s⟩
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hfold_eq]
      exact le_trans h1 (foldl_add_ceilDiv_le st.m1U gU (fun kv _ => hnu_pos _ _))
    push_cast
    linarith
  -- Second moment bound for Mode E
  let m2_UU := st.m2UU.foldl (fun acc ((supp, mv2c), s) =>
    let fac := if st.p == 2 then 4 else if mv2c ≥ 1 then 2 else 1
    let (nn, nd) := nuND denom defaultHi base dlist (mv2c == 1) supp
    acc + ceilDiv (fac * s * nn) nd) 0
  let m2_BU := (st.branched.zip st.m2BU).foldl (fun acc (b, tbl) =>
    let sb : ℕ := if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0
    let sub := tbl.foldl (fun acc2 ((supp, mv2c), s) =>
      if sb == 1 then acc2
      else
        let fac := if st.p == 2 then 4 else if mv2c ≥ 1 then 2 else 1
        let (nn, nd) := nuND denom defaultHi base dlist (mv2c == 1) supp
        acc2 + ceilDiv (fac * s * nn) nd) 0
    acc + sub) 0
  let m2_BB := sumPairs (fun b₁ b₂ mult =>
    let s₁ : ℕ := if fO.contains b₁.q then 1 else if fE.contains b₁.q then 2 else 0
    let s₂ : ℕ := if fO.contains b₂.q then 1 else if fE.contains b₂.q then 2 else 0
    let mv2 := max b₁.v2 b₂.v2
    let L := natLcm b₁.mp b₂.mp
    let supp := mergePrimes b₁.mpp b₂.mpp
    if s₁ == 1 || s₂ == 1 then 0
    else
      let fac := if st.p == 2 then 4 else if mv2 ≥ 1 then 2 else 1
      let (nn, nd) := nuND denom defaultHi base dlist (mv2 == 1) supp
      ceilDiv (mult * fac * S * nn) (b₁.pe * b₂.pe * L * nd)) st.branched
  have hm2_le : m2 ≤ ((m2_UU + m2_BU + m2_BB : ℕ) : ℚ) / (S : ℚ) := by
    rw [le_div_iff₀ hS_pos]
    let stOf (q : ℕ) : ℕ := if fO.contains q then 1 else if fE.contains q then 2 else 0
    let f2 : ℕ → ℕ → ℚ := fun q₁ q₂ =>
      if stOf q₁ == 1 || stOf q₂ == 1 then 0
      else (S : ℚ) * (nuList psTail δ
        (Nat.lcm (qEff q₁ / st.p ^ ((qEff q₁).factorization st.p))
          (qEff q₂ / st.p ^ ((qEff q₂).factorization st.p))) /
        (((st.p ^ ((qEff q₁).factorization st.p) : ℕ) : ℚ) *
         ((st.p ^ ((qEff q₂).factorization st.p) : ℕ) : ℚ) *
         (Nat.lcm (qEff q₁ / st.p ^ ((qEff q₁).factorization st.p))
          (qEff q₂ / st.p ^ ((qEff q₂).factorization st.p)) : ℚ)))
    have hnot1 : ∀ q ∈ I_E_p, (stOf q == 1) = false := by
      intro q hq
      dsimp only [stOf]
      have hnotO : fO.contains q = false :=
        Bool.eq_false_iff.mpr (fun hm => hfO q (List.contains_iff_mem.mp hm) hq)
      simp only [hnotO, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> decide
    have hmul : m2 * (S : ℚ) = ∑ q₁ ∈ I_E_p, ∑ q₂ ∈ I_E_p, f2 q₁ q₂ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q₁ hq₁
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q₂ hq₂
      simp only [f2, hnot1 q₁ hq₁, hnot1 q₂ hq₂, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hmul]
    have hf2_nn : ∀ it₁ ∈ stageItems st, ∀ it₂ ∈ stageItems st, 0 ≤ f2 it₁.q it₂.q := by
      intro it₁ _ it₂ _
      dsimp only [f2]
      split_ifs
      · exact le_rfl
      · have := nuList_nonneg psTail δ
          (Nat.lcm (qEff it₁.q / st.p ^ ((qEff it₁.q).factorization st.p))
            (qEff it₂.q / st.p ^ ((qEff it₂.q).factorization st.p))) hδ_lt
        positivity
    have hlist := sum_finset_sq_le_list_map hsub hf2_nn
    rw [stageItems, list_sum_sq_append] at hlist
    let fND : BucketKey → ℕ × ℕ := fun (supp, mv2c) =>
      let fac := if st.p == 2 then 4 else if mv2c ≥ 1 then 2 else 1
      let p := nuND denom defaultHi base dlist (mv2c == 1) supp
      (fac * p.1, p.2)
    let g2 : ModItem → ModItem → ℚ := fun it₁ it₂ =>
      ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) / (S : ℚ) * f2 it₁.q it₂.q
    have hf2_eq_g2 : ∀ it₁ ∈ stageItems st, ∀ it₂ ∈ stageItems st,
        f2 it₁.q it₂.q =
          ((S : ℚ) / ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ)) * g2 it₁ it₂ := by
      intro it₁ hit₁ it₂ hit₂
      have hs₁ := hitems it₁ hit₁; have hs₂ := hitems it₂ hit₂
      have hden_pos : (0 : ℚ) < ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) := by
        have := hs₁.pe_gt1; have := hs₂.pe_gt1; have := Nat.lcm_pos hs₁.mp_pos hs₂.mp_pos; positivity
      dsimp only [g2]
      field_simp
    have hg2_symm : ∀ it₁ it₂, g2 it₁ it₂ = g2 it₂ it₁ := by
      intro it₁ it₂
      dsimp only [g2, f2]
      rw [Bool.or_comm, mul_comm it₁.pe it₂.pe, Nat.lcm_comm it₁.mp it₂.mp,
          Nat.lcm_comm (qEff it₁.q / st.p ^ ((qEff it₁.q).factorization st.p))
            (qEff it₂.q / st.p ^ ((qEff it₂.q).factorization st.p))]
      split_ifs
      · simp
      · ring
    have hg2_le_fND : ∀ it₁ ∈ stageItems st, ∀ it₂ ∈ stageItems st,
        0 ≤ g2 it₁ it₂ ∧ g2 it₁ it₂ ≤ ((fND (pairKey it₁ it₂)).1 : ℚ) / ((fND (pairKey it₁ it₂)).2 : ℚ) := by
      intro it₁ hit₁ it₂ hit₂
      have hs₁ := hitems it₁ hit₁; have hs₂ := hitems it₂ hit₂
      have hden_pos : (0 : ℚ) < ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) := by
        have := hs₁.pe_gt1; have := hs₂.pe_gt1; have := Nat.lcm_pos hs₁.mp_pos hs₂.mp_pos; positivity
      refine ⟨mul_nonneg (by positivity) (hf2_nn it₁ hit₁ it₂ hit₂), ?_⟩
      by_cases h1 : (stOf it₁.q == 1 || stOf it₂.q == 1) = true
      · simp only [g2, f2, h1, ↓reduceIte, mul_zero]; positivity
      · simp only [g2, f2, fND, pairKey, Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        have hpair := pair_m2E_le hp hp2_tail hden hdef hbase hdlist hnd hpr hs₁ hs₂
        have hv_iff : (min (max it₁.v2 it₂.v2) 2 ≥ 1) ↔ (1 ≤ max it₁.v2 it₂.v2) := by omega
        have hv1_eq : (min (max it₁.v2 it₂.v2) 2 == 1) = (max it₁.v2 it₂.v2 == 1) := by
          by_cases h : max it₁.v2 it₂.v2 = 1
          · simp [h]
          · have h' : min (max it₁.v2 it₂.v2) 2 ≠ 1 := by omega
            simp [beq_false_of_ne h, beq_false_of_ne h']
        simp only [hv_iff, hv1_eq]
        have hmul_c : ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) / (S : ℚ) *
            ((S : ℚ) * (nuList psTail δ (Nat.lcm (qEff it₁.q / st.p ^ ((qEff it₁.q).factorization st.p))
              (qEff it₂.q / st.p ^ ((qEff it₂.q).factorization st.p))) /
              (((st.p ^ ((qEff it₁.q).factorization st.p) : ℕ) : ℚ) *
               ((st.p ^ ((qEff it₂.q).factorization st.p) : ℕ) : ℚ) *
               (Nat.lcm (qEff it₁.q / st.p ^ ((qEff it₁.q).factorization st.p))
                (qEff it₂.q / st.p ^ ((qEff it₂.q).factorization st.p)) : ℚ)))) ≤
            ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) *
              (((if st.p == 2 then 4 else if 1 ≤ max it₁.v2 it₂.v2 then 2 else 1 : ℕ) : ℚ) *
                (1 / ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ)) *
                (((nuND denom defaultHi base dlist (max it₁.v2 it₂.v2 == 1)
                    (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
                  ((nuND denom defaultHi base dlist (max it₁.v2 it₂.v2 == 1)
                    (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ))) := by
          have hS_ne : (S : ℚ) ≠ 0 := ne_of_gt hS_pos
          calc _ = ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) *
                (nuList psTail δ (Nat.lcm (qEff it₁.q / st.p ^ ((qEff it₁.q).factorization st.p))
                  (qEff it₂.q / st.p ^ ((qEff it₂.q).factorization st.p))) /
                  (((st.p ^ ((qEff it₁.q).factorization st.p) : ℕ) : ℚ) *
                   ((st.p ^ ((qEff it₂.q).factorization st.p) : ℕ) : ℚ) *
                   (Nat.lcm (qEff it₁.q / st.p ^ ((qEff it₁.q).factorization st.p))
                    (qEff it₂.q / st.p ^ ((qEff it₂.q).factorization st.p)) : ℚ))) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left hpair (le_of_lt hden_pos)
        refine le_trans hmul_c ?_
        have hden_ne : ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) ≠ 0 := ne_of_gt hden_pos
        exact le_of_eq (by
          rw [Nat.cast_mul (if st.p == 2 then 4 else if 1 ≤ max it₁.v2 it₂.v2 then 2 else 1), mul_div_assoc]
          field_simp)
    have hU_specs : ∀ u ∈ st.unbranchedChunks.flatten, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768 := by
      intro u hu; have hs := hitems u (List.mem_append_right _ hu)
      exact ⟨by have := hs.pe_gt1; omega, hs.mp_pos, hs.mp_lt⟩
    -- UU
    have hUU_le : (st.unbranchedChunks.flatten.map (fun u₁ =>
        (st.unbranchedChunks.flatten.map (fun u₂ => f2 u₁.q u₂.q)).sum)).sum ≤ (m2_UU : ℚ) := by
      have hrew : (st.unbranchedChunks.flatten.map (fun u₁ =>
          (st.unbranchedChunks.flatten.map (fun u₂ => f2 u₁.q u₂.q)).sum)).sum =
          (st.unbranchedChunks.flatten.map (fun u₁ =>
            (st.unbranchedChunks.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g2 u₁ u₂)).sum)).sum := by
        apply congrArg List.sum; apply List.map_congr_left; intro u₁ hu₁
        apply congrArg List.sum; apply List.map_congr_left; intro u₂ hu₂
        exact hf2_eq_g2 u₁ (List.mem_append_right _ hu₁) u₂ (List.mem_append_right _ hu₂)
      rw [hrew]
      have h1 := evalBuckets_buildM2UUChunks_le S
        (fun k => ((fND k).1 : ℚ) / ((fND k).2 : ℚ)) g2 st.unbranchedChunks hU_specs
        (fun a _ b _ => hg2_symm a b)
        (fun a ha b hb => hg2_le_fND a (List.mem_append_right _ ha) b (List.mem_append_right _ hb))
      rw [← hm2UU_eq] at h1
      have hfold_eq : m2_UU = st.m2UU.foldl (fun acc kv =>
          acc + ceilDiv (kv.2 * (fND kv.1).1) (fND kv.1).2) 0 := by
        dsimp only [m2_UU, fND]
        congr 1; funext acc kv; rcases kv with ⟨⟨supp, mv2c⟩, s⟩
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hfold_eq]
      exact le_trans h1 (foldl_add_ceilDiv_le st.m2UU fND (fun kv _ => hnu_pos _ _))
    -- BU
    have hBU_le : (st.branched.map (fun b =>
        (st.unbranchedChunks.flatten.map (fun u => f2 b.q u.q + f2 u.q b.q)).sum)).sum ≤ (m2_BU : ℚ) := by
      let fb : ModItem → BucketKey → ℕ × ℕ := fun b k =>
        if stOf b.q == 1 then (0, 1) else fND k
      have h1 := foldl_zip_bu_ge S st.branched st.unbranchedChunks
        (fun a b => f2 a.q b.q) fb
        (fun b _ kv _ => by dsimp only [fb]; split_ifs; omega; exact hnu_pos _ _)
        (fun b hb => by
          have hs_b := hitems b (List.mem_append_left _ hb)
          have hrew : (st.unbranchedChunks.flatten.map (fun u => f2 b.q u.q + f2 u.q b.q)).sum =
              (st.unbranchedChunks.flatten.map (fun u =>
                ((S : ℚ) / ((b.pe * u.pe * Nat.lcm b.mp u.mp : ℕ) : ℚ)) * g2 b u +
                ((S : ℚ) / ((u.pe * b.pe * Nat.lcm u.mp b.mp : ℕ) : ℚ)) * g2 u b)).sum := by
            apply congrArg List.sum; apply List.map_congr_left; intro u hu
            rw [hf2_eq_g2 b (List.mem_append_left _ hb) u (List.mem_append_right _ hu),
                hf2_eq_g2 u (List.mem_append_right _ hu) b (List.mem_append_left _ hb)]
          rw [hrew]
          apply evalBuckets_buildM2BU_one_le S (fun k => ((fb b k).1 : ℚ) / ((fb b k).2 : ℚ))
            g2 b st.unbranchedChunks ⟨by have := hs_b.pe_gt1; omega, hs_b.mp_pos, hs_b.mp_lt⟩
            hU_specs (fun u _ => hg2_symm b u)
          intro u hu
          have hle := hg2_le_fND b (List.mem_append_left _ hb) u (List.mem_append_right _ hu)
          by_cases hsb1 : (stOf b.q == 1) = true
          · simp only [fb, hsb1, ↓reduceIte]
            have hg0 : g2 b u = 0 := by simp only [g2, f2, hsb1, Bool.true_or, ↓reduceIte, mul_zero]
            rw [hg0]; simp
          · simp only [fb, Bool.eq_false_iff.mpr hsb1, Bool.false_eq_true, ↓reduceIte]
            exact hle)
      have hBU_eq : m2_BU =
          (st.branched.zip (buildM2BUChunks S st.branched st.unbranchedChunks)).foldl
            (fun acc (b, tbl) =>
              acc + tbl.foldl (fun acc2 kv => acc2 + ceilDiv (kv.2 * (fb b kv.1).1) (fb b kv.1).2) 0) 0 := by
        rw [← hm2BU_eq]
        dsimp only [m2_BU, fb, fND, stOf]
        congr 1; funext acc p; rcases p with ⟨b, tbl⟩
        congr 1
        congr 1; funext a kv; rcases kv with ⟨⟨supp, mv2c⟩, s⟩
        by_cases h1 : ((if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) == 1) = true
        · simp only [h1, ↓reduceIte, mul_zero, ceilDiv, zero_add]
          exact (add_zero a).symm
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte, Nat.mul_assoc, Nat.mul_left_comm]
      rw [hBU_eq]; exact h1
    -- BB
    have hBB_le : (st.branched.map (fun b₁ =>
        (st.branched.map (fun b₂ => f2 b₁.q b₂.q)).sum)).sum ≤ (m2_BB : ℚ) := by
      apply sumPairs_ge
      · intro b hb
        have hs := hitems b (List.mem_append_left _ hb)
        rw [hf2_eq_g2 b (List.mem_append_left _ hb) b (List.mem_append_left _ hb)]
        have hle := hg2_le_fND b (List.mem_append_left _ hb) b (List.mem_append_left _ hb)
        have hlcm_eq : natLcm b.mp b.mp = Nat.lcm b.mp b.mp := natLcm_eq_lcm hs.mp_pos hs.mp_pos hs.mp_lt
        by_cases h1 : (stOf b.q == 1 || stOf b.q == 1) = true
        · have hg0 : g2 b b = 0 := by simp only [g2, f2, h1, ↓reduceIte, mul_zero]
          rw [hg0, mul_zero]; positivity
        · have h1f : (stOf b.q == 1 || stOf b.q == 1) = false := Bool.eq_false_iff.mpr h1
          dsimp only [stOf] at h1f
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          have hv_iff : (min (max b.v2 b.v2) 2 ≥ 1) ↔ (max b.v2 b.v2 ≥ 1) := by omega
          have hv1_eq : (min (max b.v2 b.v2) 2 == 1) = (max b.v2 b.v2 == 1) := by
            generalize max b.v2 b.v2 = k
            by_cases hk : k = 1
            · subst hk; rfl
            · rw [beq_false_of_ne hk, beq_false_of_ne (by omega)]
          have hden_pos : 0 < b.pe * b.pe * natLcm b.mp b.mp *
              (nuND denom defaultHi base dlist (max b.v2 b.v2 == 1) (mergePrimes b.mpp b.mpp)).2 := by
            rw [hlcm_eq]
            have := hs.pe_gt1; have := Nat.lcm_pos hs.mp_pos hs.mp_pos; have := hnu_pos (max b.v2 b.v2 == 1) (mergePrimes b.mpp b.mpp)
            positivity
          calc _ ≤ ((S : ℚ) / ((b.pe * b.pe * Nat.lcm b.mp b.mp : ℕ) : ℚ)) *
                (((fND (pairKey b b)).1 : ℚ) / ((fND (pairKey b b)).2 : ℚ)) :=
              mul_le_mul_of_nonneg_left hle.2 (by positivity)
            _ = ((1 * (if st.p == 2 then 4 else if max b.v2 b.v2 ≥ 1 then 2 else 1) * S *
                  (nuND denom defaultHi base dlist (max b.v2 b.v2 == 1) (mergePrimes b.mpp b.mpp)).1 : ℕ) : ℚ) /
                ((b.pe * b.pe * natLcm b.mp b.mp *
                  (nuND denom defaultHi base dlist (max b.v2 b.v2 == 1) (mergePrimes b.mpp b.mpp)).2 : ℕ) : ℚ) := by
              rw [hlcm_eq]; dsimp only [fND, pairKey]; simp only [hv_iff, hv1_eq]; push_cast; ring
            _ ≤ _ := div_le_ceilDiv _ _ hden_pos
      · intro b₁ hb₁ b₂ hb₂
        have hs₁ := hitems b₁ (List.mem_append_left _ hb₁)
        have hs₂ := hitems b₂ (List.mem_append_left _ hb₂)
        rw [hf2_eq_g2 b₁ (List.mem_append_left _ hb₁) b₂ (List.mem_append_left _ hb₂),
            hf2_eq_g2 b₂ (List.mem_append_left _ hb₂) b₁ (List.mem_append_left _ hb₁),
            hg2_symm b₂ b₁]
        have hle := hg2_le_fND b₁ (List.mem_append_left _ hb₁) b₂ (List.mem_append_left _ hb₂)
        have hlcm_eq : natLcm b₁.mp b₂.mp = Nat.lcm b₁.mp b₂.mp := natLcm_eq_lcm hs₁.mp_pos hs₂.mp_pos hs₂.mp_lt
        have hcomm : b₂.pe * b₁.pe * Nat.lcm b₂.mp b₁.mp = b₁.pe * b₂.pe * Nat.lcm b₁.mp b₂.mp := by
          rw [Nat.lcm_comm, mul_comm b₂.pe b₁.pe]
        rw [hcomm]
        by_cases h1 : (stOf b₁.q == 1 || stOf b₂.q == 1) = true
        · have hg0 : g2 b₁ b₂ = 0 := by simp only [g2, f2, h1, ↓reduceIte, mul_zero]
          rw [hg0, mul_zero, add_zero]; positivity
        · have h1f : (stOf b₁.q == 1 || stOf b₂.q == 1) = false := Bool.eq_false_iff.mpr h1
          dsimp only [stOf] at h1f
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          have hv_iff : (min (max b₁.v2 b₂.v2) 2 ≥ 1) ↔ (max b₁.v2 b₂.v2 ≥ 1) := by omega
          have hv1_eq : (min (max b₁.v2 b₂.v2) 2 == 1) = (max b₁.v2 b₂.v2 == 1) := by
            generalize max b₁.v2 b₂.v2 = k
            by_cases hk : k = 1
            · subst hk; rfl
            · rw [beq_false_of_ne hk, beq_false_of_ne (by omega)]
          have hden_pos : 0 < b₁.pe * b₂.pe * natLcm b₁.mp b₂.mp *
              (nuND denom defaultHi base dlist (max b₁.v2 b₂.v2 == 1) (mergePrimes b₁.mpp b₂.mpp)).2 := by
            rw [hlcm_eq]
            have := hs₁.pe_gt1; have := hs₂.pe_gt1; have := Nat.lcm_pos hs₁.mp_pos hs₂.mp_pos
            have := hnu_pos (max b₁.v2 b₂.v2 == 1) (mergePrimes b₁.mpp b₂.mpp)
            positivity
          calc _ = (((2 * S : ℕ) : ℚ) / ((b₁.pe * b₂.pe * Nat.lcm b₁.mp b₂.mp : ℕ) : ℚ)) * g2 b₁ b₂ := by push_cast; ring
            _ ≤ (((2 * S : ℕ) : ℚ) / ((b₁.pe * b₂.pe * Nat.lcm b₁.mp b₂.mp : ℕ) : ℚ)) *
                (((fND (pairKey b₁ b₂)).1 : ℚ) / ((fND (pairKey b₁ b₂)).2 : ℚ)) :=
              mul_le_mul_of_nonneg_left hle.2 (by positivity)
            _ = ((2 * (if st.p == 2 then 4 else if max b₁.v2 b₂.v2 ≥ 1 then 2 else 1) * S *
                  (nuND denom defaultHi base dlist (max b₁.v2 b₂.v2 == 1) (mergePrimes b₁.mpp b₂.mpp)).1 : ℕ) : ℚ) /
                ((b₁.pe * b₂.pe * natLcm b₁.mp b₂.mp *
                  (nuND denom defaultHi base dlist (max b₁.v2 b₂.v2 == 1) (mergePrimes b₁.mpp b₂.mpp)).2 : ℕ) : ℚ) := by
              rw [hlcm_eq]; dsimp only [fND, pairKey]; simp only [hv_iff, hv1_eq]; push_cast; ring
            _ ≤ _ := div_le_ceilDiv _ _ hden_pos
    push_cast
    linarith
  have hdp_lt : lookupD defaultHi base dlist st.p < denom :=
    lookupD_lt_denom hdef hbase hdlist hden st.p
  simpa only [stageScaledBound, δ, deltaOf] using
    stage_min_le S denom (lookupD defaultHi base dlist st.p) (m1_U + m1_B) (m2_UU + m2_BU + m2_BB)
      m1 m2 hS hden hdp_lt hm1_le hm2_le

private theorem stageScaledBound_Joint_ge {S denom defaultHi : ℕ}
    {base dlist : List (ℕ × ℕ)} {fO fE : List ℕ}
    {st : StageData} {psTail : List ℕ} {I_O_p I_E_p : Finset ℕ}
    (hp : st.p.Prime) (hp2_tail : st.p = 2 → psTail = [])
    (hS : 0 < S) (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (h2z : lookupD defaultHi base dlist 2 = 0)
    (hnd : psTail.Nodup) (hpr : ∀ r ∈ psTail, r.Prime)
    (hpreagg : checkStagePreagg S st = true)
    (hitems : ∀ it ∈ stageItems st, ItemSpec st.p psTail it)
    (hdisj : Disjoint I_O_p I_E_p)
    (hsubO : ∀ q ∈ I_O_p, ∃ it ∈ stageItems st, it.q = q)
    (hsubE : ∀ q ∈ I_E_p, ∃ it ∈ stageItems st, it.q = q)
    (hfO : ∀ q ∈ fO, q ∉ I_E_p) (hfE : ∀ q ∈ fE, q ∉ I_O_p) :
    let δ := deltaOf denom defaultHi base dlist
    let m1O := ∑ q ∈ I_O_p, nuList psTail δ (q / st.p ^ (q.factorization st.p)) / (q : ℚ)
    let m2O := ∑ q₁ ∈ I_O_p, ∑ q₂ ∈ I_O_p,
      nuList psTail δ (Nat.lcm (q₁ / st.p ^ (q₁.factorization st.p)) (q₂ / st.p ^ (q₂.factorization st.p))) /
      (((st.p ^ (q₁.factorization st.p) : ℕ) : ℚ) * ((st.p ^ (q₂.factorization st.p) : ℕ) : ℚ) *
        (Nat.lcm (q₁ / st.p ^ (q₁.factorization st.p)) (q₂ / st.p ^ (q₂.factorization st.p)) : ℚ))
    let m1E := ∑ q ∈ I_E_p, nuList psTail δ (qEff q / st.p ^ ((qEff q).factorization st.p)) / (qEff q : ℚ)
    let m2E := ∑ q₁ ∈ I_E_p, ∑ q₂ ∈ I_E_p,
      nuList psTail δ (Nat.lcm (qEff q₁ / st.p ^ ((qEff q₁).factorization st.p))
        (qEff q₂ / st.p ^ ((qEff q₂).factorization st.p))) /
      (((st.p ^ ((qEff q₁).factorization st.p) : ℕ) : ℚ) *
       ((st.p ^ ((qEff q₂).factorization st.p) : ℕ) : ℚ) *
       (Nat.lcm (qEff q₁ / st.p ^ ((qEff q₁).factorization st.p))
        (qEff q₂ / st.p ^ ((qEff q₂).factorization st.p)) : ℚ))
    2 * (if δ st.p = 0 then m1O else min m1O (m2O / (4 * δ st.p * (1 - δ st.p)))) +
        (if δ st.p = 0 then m1E else min m1E (m2E / (4 * δ st.p * (1 - δ st.p)))) ≤
      (stageScaledBound S denom defaultHi base dlist fO fE .Joint st : ℚ) / (S : ℚ) := by
  intro δ m1O m2O m1E m2E
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  simp only [checkStagePreagg, Bool.and_eq_true, beq_iff_eq] at hpreagg
  rcases hpreagg with ⟨⟨hm1U_eq, hm2UU_eq⟩, hm2BU_eq⟩
  have hδ_lt : ∀ r ∈ psTail, δ r < 1 := fun r _ => (deltaOf_bounds hden hdef hbase hdlist r).2
  have hnu_pos : ∀ supp, 0 < (nuND denom defaultHi base dlist false supp).2 :=
    fun supp => (nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist false supp).1
  -- Superadditivity of min: 2 * stage_O + stage_E ≤ stage(2*m1O + m1E, 2*m2O + m2E)
  have hsuper :
      2 * (if δ st.p = 0 then m1O else min m1O (m2O / (4 * δ st.p * (1 - δ st.p)))) +
          (if δ st.p = 0 then m1E else min m1E (m2E / (4 * δ st.p * (1 - δ st.p)))) ≤
      (if δ st.p = 0 then 2 * m1O + m1E
       else min (2 * m1O + m1E) ((2 * m2O + m2E) / (4 * δ st.p * (1 - δ st.p)))) := by
    split_ifs
    · exact le_rfl
    · apply le_min
      · linarith [min_le_left m1O (m2O / (4 * δ st.p * (1 - δ st.p))),
                  min_le_left m1E (m2E / (4 * δ st.p * (1 - δ st.p)))]
      · have h1 := min_le_right m1O (m2O / (4 * δ st.p * (1 - δ st.p)))
        have h2 := min_le_right m1E (m2E / (4 * δ st.p * (1 - δ st.p)))
        have heq : (2 * m2O + m2E) / (4 * δ st.p * (1 - δ st.p)) =
            2 * (m2O / (4 * δ st.p * (1 - δ st.p))) + (m2E / (4 * δ st.p * (1 - δ st.p))) := by ring
        linarith
  refine le_trans hsuper ?_
  have hsubU : ∀ q ∈ I_O_p ∪ I_E_p, ∃ it ∈ stageItems st, it.q = q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hO | hE
    · exact hsubO q hO
    · exact hsubE q hE
  -- First moment bound: 2 * m1O + m1E ≤ (m1_U + m1_B) / S
  let m1_U := st.m1U.foldl (fun acc ((supp, _), s) =>
    let (nn, nd) := nuND denom defaultHi base dlist false supp
    acc + ceilDiv (2 * s * nn) nd) 0
  let m1_B := st.branched.foldl (fun acc b =>
    let c1 := if fE.contains b.q && b.v2 == 0 then 1 else 2
    let (nn, nd) := nuND denom defaultHi base dlist false b.mpp
    acc + ceilDiv (c1 * S * nn) (b.q * nd)) 0
  have hm1_le : 2 * m1O + m1E ≤ ((m1_U + m1_B : ℕ) : ℚ) / (S : ℚ) := by
    rw [le_div_iff₀ hS_pos]
    let f1 : ℕ → ℚ := fun q =>
      (if q ∈ I_O_p then 2 * (S : ℚ) * (nuList psTail δ (q / st.p ^ (q.factorization st.p)) / (q : ℚ)) else 0) +
      (if q ∈ I_E_p then (S : ℚ) * (nuList psTail δ (qEff q / st.p ^ ((qEff q).factorization st.p)) / (qEff q : ℚ)) else 0)
    have hmul : (2 * m1O + m1E) * (S : ℚ) = ∑ q ∈ I_O_p ∪ I_E_p, f1 q := by
      rw [Finset.sum_union hdisj]
      have hO_eq : ∑ q ∈ I_O_p, f1 q = 2 * m1O * (S : ℚ) := by
        dsimp only [m1O]
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q hq
        have hnotE : q ∉ I_E_p := Finset.disjoint_left.mp hdisj hq
        simp only [f1, hq, hnotE, ↓reduceIte, add_zero]
        ring
      have hE_eq : ∑ q ∈ I_E_p, f1 q = m1E * (S : ℚ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q hq
        have hnotO : q ∉ I_O_p := Finset.disjoint_right.mp hdisj hq
        simp only [f1, hq, hnotO, ↓reduceIte, zero_add]
        ring
      rw [hO_eq, hE_eq]; ring
    rw [hmul]
    have hf1_nn : ∀ it ∈ stageItems st, 0 ≤ f1 it.q := by
      intro it _
      dsimp only [f1]
      apply add_nonneg
      · split_ifs
        · have := nuList_nonneg psTail δ (it.q / st.p ^ (it.q.factorization st.p)) hδ_lt; positivity
        · exact le_rfl
      · split_ifs
        · have := nuList_nonneg psTail δ (qEff it.q / st.p ^ ((qEff it.q).factorization st.p)) hδ_lt; positivity
        · exact le_rfl
    have hf1_item_le : ∀ it ∈ stageItems st,
        f1 it.q ≤ ((if fE.contains it.q && it.v2 == 0 then 1 else 2 : ℕ) : ℚ) *
          ((S : ℚ) / (it.q : ℚ)) *
          (((nuND denom defaultHi base dlist false it.mpp).1 : ℚ) /
            ((nuND denom defaultHi base dlist false it.mpp).2 : ℚ)) := by
      intro it hit
      have hs := hitems it hit
      have hO1 := item_m1O_le hden hdef hbase hdlist hnd hs
      have hE1 := (item_m1E_le hp hp2_tail hden hdef hbase hdlist hnd hs).1
      rw [nuND_skip2_eq_of_delta2_zero hden hdef hbase hdlist h2z] at hE1
      have hq_pos : (0 : ℚ) < (it.q : ℚ) := by have := hs.ge3; positivity
      have hnu_nn : 0 ≤ ((nuND denom defaultHi base dlist false it.mpp).1 : ℚ) /
          ((nuND denom defaultHi base dlist false it.mpp).2 : ℚ) := by positivity
      dsimp only [f1]
      by_cases hO : it.q ∈ I_O_p
      · have hnotE : it.q ∉ I_E_p := Finset.disjoint_left.mp hdisj hO
        have hnotfE : fE.contains it.q = false :=
          Bool.eq_false_iff.mpr (fun hm => hfE it.q (List.contains_iff_mem.mp hm) hO)
        simp only [hO, hnotE, hnotfE, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
        calc 2 * (S : ℚ) * (nuList psTail δ (it.q / st.p ^ (it.q.factorization st.p)) / (it.q : ℚ))
            ≤ 2 * (S : ℚ) * ((1 / (it.q : ℚ)) *
                (((nuND denom defaultHi base dlist false it.mpp).1 : ℚ) /
                  ((nuND denom defaultHi base dlist false it.mpp).2 : ℚ))) :=
              mul_le_mul_of_nonneg_left hO1 (by positivity)
          _ = _ := by push_cast; ring
      · by_cases hE : it.q ∈ I_E_p
        · simp only [hO, hE, ↓reduceIte, zero_add]
          have hc_ge : ((if 1 ≤ it.v2 then 2 else 1 : ℕ) : ℚ) ≤
              ((if fE.contains it.q && it.v2 == 0 then 1 else 2 : ℕ) : ℚ) := by
            by_cases hv : 1 ≤ it.v2
            · have hv0 : (it.v2 == 0) = false := beq_false_of_ne (by omega)
              simp [hv, hv0]
            · split_ifs <;> norm_num
          calc (S : ℚ) * (nuList psTail δ (qEff it.q / st.p ^ ((qEff it.q).factorization st.p)) / (qEff it.q : ℚ))
              ≤ (S : ℚ) * (((if 1 ≤ it.v2 then 2 else 1 : ℕ) : ℚ) / (it.q : ℚ) *
                  (((nuND denom defaultHi base dlist false it.mpp).1 : ℚ) /
                    ((nuND denom defaultHi base dlist false it.mpp).2 : ℚ))) :=
                mul_le_mul_of_nonneg_left hE1 (le_of_lt hS_pos)
            _ = ((if 1 ≤ it.v2 then 2 else 1 : ℕ) : ℚ) * ((S : ℚ) / (it.q : ℚ)) *
                  (((nuND denom defaultHi base dlist false it.mpp).1 : ℚ) /
                    ((nuND denom defaultHi base dlist false it.mpp).2 : ℚ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_ge (by positivity)) hnu_nn
        · simp only [hO, hE, ↓reduceIte, add_zero]
          positivity
    have hlist := sum_finset_le_list_map hsubU hf1_nn
    rw [stageItems, list_sum_map_append] at hlist
    have hB_le : (st.branched.map (fun it => f1 it.q)).sum ≤ (m1_B : ℚ) := by
      apply foldl_nat_add_ge st.branched (fun it => f1 it.q) (fun b =>
        let c1 := if fE.contains b.q && b.v2 == 0 then 1 else 2
        let p := nuND denom defaultHi base dlist false b.mpp
        ceilDiv (c1 * S * p.1) (b.q * p.2))
      intro b hb
      have hs := hitems b (List.mem_append_left _ hb)
      have hpos : 0 < b.q * (nuND denom defaultHi base dlist false b.mpp).2 :=
        mul_pos (by have := hs.ge3; omega) (hnu_pos b.mpp)
      refine le_trans (hf1_item_le b (List.mem_append_left _ hb)) ?_
      calc _ = (((if fE.contains b.q && b.v2 == 0 then 1 else 2) * S *
                (nuND denom defaultHi base dlist false b.mpp).1 : ℕ) : ℚ) /
              ((b.q * (nuND denom defaultHi base dlist false b.mpp).2 : ℕ) : ℚ) := by
            push_cast; ring
        _ ≤ _ := div_le_ceilDiv _ _ hpos
    have hU_le : (st.unbranchedChunks.flatten.map (fun it => f1 it.q)).sum ≤ (m1_U : ℚ) := by
      let gU : BucketKey → ℕ × ℕ := fun k =>
        let p := nuND denom defaultHi base dlist false k.1
        (2 * p.1, p.2)
      have h1 : (st.unbranchedChunks.flatten.map (fun it => f1 it.q)).sum ≤
          evalBuckets (fun k => ((gU k).1 : ℚ) / ((gU k).2 : ℚ)) (buildM1UChunks S st.unbranchedChunks) := by
        rw [evalBuckets_buildM1UChunks]
        have hmap : ∀ (xs : List ModItem), (∀ u ∈ xs, u ∈ stageItems st) →
            (xs.map (fun it => f1 it.q)).sum ≤
            (xs.map (fun u => (ceilDiv S u.q : ℚ) * (((gU (u.mpp, min u.v2 2)).1 : ℚ) /
              ((gU (u.mpp, min u.v2 2)).2 : ℚ)))).sum := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons u rs ih =>
              simp only [List.map_cons, List.sum_cons]
              apply add_le_add _ (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
              have hu := hxs u List.mem_cons_self
              have hs := hitems u hu
              have hq_pos : 0 < u.q := by have := hs.ge3; omega
              have hc2 : ((if fE.contains u.q && u.v2 == 0 then 1 else 2 : ℕ) : ℚ) ≤ 2 := by
                split_ifs <;> norm_num
              have hnu_nn : 0 ≤ ((nuND denom defaultHi base dlist false u.mpp).1 : ℚ) /
                  ((nuND denom defaultHi base dlist false u.mpp).2 : ℚ) := by positivity
              refine le_trans (hf1_item_le u hu) ?_
              dsimp only [gU]
              calc _ ≤ 2 * ((S : ℚ) / (u.q : ℚ)) *
                    (((nuND denom defaultHi base dlist false u.mpp).1 : ℚ) /
                      ((nuND denom defaultHi base dlist false u.mpp).2 : ℚ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 (by positivity)) hnu_nn
                _ = ((S : ℚ) / (u.q : ℚ)) *
                    (((2 * (nuND denom defaultHi base dlist false u.mpp).1 : ℕ) : ℚ) /
                      ((nuND denom defaultHi base dlist false u.mpp).2 : ℚ)) := by push_cast; ring
                _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_ceilDiv S u.q hq_pos) (by positivity)
        exact hmap st.unbranchedChunks.flatten (fun u hu => List.mem_append_right _ hu)
      rw [← hm1U_eq] at h1
      have hfold_eq : m1_U = st.m1U.foldl (fun acc kv =>
          acc + ceilDiv (kv.2 * (gU kv.1).1) (gU kv.1).2) 0 := by
        dsimp only [m1_U, gU]
        congr 1; funext acc kv; rcases kv with ⟨⟨supp, v2c⟩, s⟩
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hfold_eq]
      exact le_trans h1 (foldl_add_ceilDiv_le st.m1U gU (fun kv _ => hnu_pos _))
    push_cast
    linarith
  -- Second moment bound: 2 * m2O + m2E ≤ (m2_UU + m2_BU + m2_BB) / S
  let m2_UU := st.m2UU.foldl (fun acc ((supp, _), s) =>
    let c2 := if st.p == 2 then 4 else 2
    let (nn, nd) := nuND denom defaultHi base dlist false supp
    acc + ceilDiv (c2 * s * nn) nd) 0
  let m2_BU := (st.branched.zip st.m2BU).foldl (fun acc (b, tbl) =>
    let sb : ℕ := if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0
    let sub := tbl.foldl (fun acc2 ((supp, mv2c), s) =>
      let wO := if sb != 2 then 2 else 0
      let wE := if sb != 1 then (if st.p == 2 then 4 else if mv2c ≥ 1 then 2 else 1) else 0
      let c2 := max wO wE
      if c2 == 0 then acc2
      else
        let (nn, nd) := nuND denom defaultHi base dlist false supp
        acc2 + ceilDiv (c2 * s * nn) nd) 0
    acc + sub) 0
  let m2_BB := sumPairs (fun b₁ b₂ mult =>
    let s₁ : ℕ := if fO.contains b₁.q then 1 else if fE.contains b₁.q then 2 else 0
    let s₂ : ℕ := if fO.contains b₂.q then 1 else if fE.contains b₂.q then 2 else 0
    let mv2 := max b₁.v2 b₂.v2
    let L := natLcm b₁.mp b₂.mp
    let supp := mergePrimes b₁.mpp b₂.mpp
    let canO := (s₁ != 2) && (s₂ != 2)
    let canE := (s₁ != 1) && (s₂ != 1)
    if !canO && !canE then 0
    else
      let wO := if canO then 2 else 0
      let wE := if canE then (if st.p == 2 then 4 else if mv2 ≥ 1 then 2 else 1) else 0
      let c2 := max wO wE
      let (nn, nd) := nuND denom defaultHi base dlist false supp
      ceilDiv (mult * c2 * S * nn) (b₁.pe * b₂.pe * L * nd)) st.branched
  have hm2_le : 2 * m2O + m2E ≤ ((m2_UU + m2_BU + m2_BB : ℕ) : ℚ) / (S : ℚ) := by
    rw [le_div_iff₀ hS_pos]
    let stOf (q : ℕ) : ℕ := if fO.contains q then 1 else if fE.contains q then 2 else 0
    let f2 : ℕ → ℕ → ℚ := fun q₁ q₂ =>
      (if q₁ ∈ I_O_p ∧ q₂ ∈ I_O_p then
        2 * (S : ℚ) * (nuList psTail δ
          (Nat.lcm (q₁ / st.p ^ (q₁.factorization st.p)) (q₂ / st.p ^ (q₂.factorization st.p))) /
          (((st.p ^ (q₁.factorization st.p) : ℕ) : ℚ) * ((st.p ^ (q₂.factorization st.p) : ℕ) : ℚ) *
            (Nat.lcm (q₁ / st.p ^ (q₁.factorization st.p)) (q₂ / st.p ^ (q₂.factorization st.p)) : ℚ)))
       else 0) +
      (if q₁ ∈ I_E_p ∧ q₂ ∈ I_E_p then
        (S : ℚ) * (nuList psTail δ
          (Nat.lcm (qEff q₁ / st.p ^ ((qEff q₁).factorization st.p))
            (qEff q₂ / st.p ^ ((qEff q₂).factorization st.p))) /
          (((st.p ^ ((qEff q₁).factorization st.p) : ℕ) : ℚ) *
           ((st.p ^ ((qEff q₂).factorization st.p) : ℕ) : ℚ) *
           (Nat.lcm (qEff q₁ / st.p ^ ((qEff q₁).factorization st.p))
            (qEff q₂ / st.p ^ ((qEff q₂).factorization st.p)) : ℚ)))
       else 0)
    have hmul : (2 * m2O + m2E) * (S : ℚ) = ∑ q₁ ∈ I_O_p ∪ I_E_p, ∑ q₂ ∈ I_O_p ∪ I_E_p, f2 q₁ q₂ := by
      rw [Finset.sum_union hdisj]
      have hO_eq : ∑ q₁ ∈ I_O_p, ∑ q₂ ∈ I_O_p ∪ I_E_p, f2 q₁ q₂ = 2 * m2O * (S : ℚ) := by
        dsimp only [m2O]
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q₁ hq₁
        have hnotE1 : q₁ ∉ I_E_p := Finset.disjoint_left.mp hdisj hq₁
        rw [Finset.sum_union hdisj]
        have hzero : ∑ q₂ ∈ I_E_p, f2 q₁ q₂ = 0 := Finset.sum_eq_zero (fun q₂ hq₂ => by
          have hnotO2 : q₂ ∉ I_O_p := Finset.disjoint_right.mp hdisj hq₂
          simp [f2, hnotE1, hnotO2])
        rw [hzero, add_zero, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q₂ hq₂
        simp only [f2, hq₁, hq₂, hnotE1, and_self, false_and, ↓reduceIte, add_zero]
        ring
      have hE_eq : ∑ q₁ ∈ I_E_p, ∑ q₂ ∈ I_O_p ∪ I_E_p, f2 q₁ q₂ = m2E * (S : ℚ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q₁ hq₁
        have hnotO1 : q₁ ∉ I_O_p := Finset.disjoint_right.mp hdisj hq₁
        rw [Finset.sum_union hdisj]
        have hzero : ∑ q₂ ∈ I_O_p, f2 q₁ q₂ = 0 := Finset.sum_eq_zero (fun q₂ hq₂ => by
          have hnotE2 : q₂ ∉ I_E_p := Finset.disjoint_left.mp hdisj hq₂
          simp [f2, hnotO1, hnotE2])
        rw [hzero, zero_add, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q₂ hq₂
        simp only [f2, hq₁, hq₂, hnotO1, and_self, false_and, ↓reduceIte, zero_add]
        ring
      rw [hO_eq, hE_eq]; ring
    rw [hmul]
    have hf2_nn : ∀ it₁ ∈ stageItems st, ∀ it₂ ∈ stageItems st, 0 ≤ f2 it₁.q it₂.q := by
      intro it₁ _ it₂ _
      dsimp only [f2]
      apply add_nonneg
      · split_ifs
        · have := nuList_nonneg psTail δ (Nat.lcm (it₁.q / st.p ^ (it₁.q.factorization st.p))
            (it₂.q / st.p ^ (it₂.q.factorization st.p))) hδ_lt; positivity
        · exact le_rfl
      · split_ifs
        · have := nuList_nonneg psTail δ (Nat.lcm (qEff it₁.q / st.p ^ ((qEff it₁.q).factorization st.p))
            (qEff it₂.q / st.p ^ ((qEff it₂.q).factorization st.p))) hδ_lt; positivity
        · exact le_rfl
    have hlist := sum_finset_sq_le_list_map hsubU hf2_nn
    rw [stageItems, list_sum_sq_append] at hlist
    let g2 : ModItem → ModItem → ℚ := fun it₁ it₂ =>
      ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) / (S : ℚ) * f2 it₁.q it₂.q
    have hf2_eq_g2 : ∀ it₁ ∈ stageItems st, ∀ it₂ ∈ stageItems st,
        f2 it₁.q it₂.q =
          ((S : ℚ) / ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ)) * g2 it₁ it₂ := by
      intro it₁ hit₁ it₂ hit₂
      have hs₁ := hitems it₁ hit₁; have hs₂ := hitems it₂ hit₂
      have hden_pos : (0 : ℚ) < ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) := by
        have := hs₁.pe_gt1; have := hs₂.pe_gt1; have := Nat.lcm_pos hs₁.mp_pos hs₂.mp_pos; positivity
      dsimp only [g2]
      field_simp
    have hg2_symm : ∀ it₁ it₂, g2 it₁ it₂ = g2 it₂ it₁ := by
      intro it₁ it₂
      dsimp only [g2, f2]
      rw [mul_comm it₁.pe it₂.pe, Nat.lcm_comm it₁.mp it₂.mp]
      congr 1
      have h1 : (it₁.q ∈ I_O_p ∧ it₂.q ∈ I_O_p) ↔ (it₂.q ∈ I_O_p ∧ it₁.q ∈ I_O_p) := and_comm
      have h2 : (it₁.q ∈ I_E_p ∧ it₂.q ∈ I_E_p) ↔ (it₂.q ∈ I_E_p ∧ it₁.q ∈ I_E_p) := and_comm
      congr 1
      · split_ifs with hA hB hB
        · rw [Nat.lcm_comm]; ring
        · exact absurd (h1.mp hA) hB
        · exact absurd (h1.mpr hB) hA
        · rfl
      · split_ifs with hA hB hB
        · rw [Nat.lcm_comm]; ring
        · exact absurd (h2.mp hA) hB
        · exact absurd (h2.mpr hB) hA
        · rfl
    -- Pointwise joint bound for any pair (it₁, it₂) with any valid (canO, canE)
    have hg2_bound : ∀ it₁ ∈ stageItems st, ∀ it₂ ∈ stageItems st,
        ∀ (canO canE : Bool),
          (it₁.q ∈ I_O_p ∧ it₂.q ∈ I_O_p → canO = true) →
          (it₁.q ∈ I_E_p ∧ it₂.q ∈ I_E_p → canE = true) →
          let wO : ℕ := if canO then 2 else 0
          let wE : ℕ := if canE then (if st.p == 2 then 4 else if 1 ≤ max it₁.v2 it₂.v2 then 2 else 1) else 0
          let c2 : ℕ := max wO wE
          g2 it₁ it₂ ≤ (c2 : ℚ) *
            (((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
              ((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ)) := by
      intro it₁ hit₁ it₂ hit₂ canO canE hcanO hcanE wO wE c2
      have hs₁ := hitems it₁ hit₁; have hs₂ := hitems it₂ hit₂
      have hden_pos : (0 : ℚ) < ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) := by
        have := hs₁.pe_gt1; have := hs₂.pe_gt1; have := Nat.lcm_pos hs₁.mp_pos hs₂.mp_pos; positivity
      have hden_ne : ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) ≠ 0 := ne_of_gt hden_pos
      have hS_ne : (S : ℚ) ≠ 0 := ne_of_gt hS_pos
      have hnu_nn : 0 ≤ ((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
          ((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ) := by positivity
      dsimp only [g2, f2]
      by_cases hO : it₁.q ∈ I_O_p ∧ it₂.q ∈ I_O_p
      · have hnotE : ¬ (it₁.q ∈ I_E_p ∧ it₂.q ∈ I_E_p) := fun hE =>
          Finset.disjoint_left.mp hdisj hO.1 hE.1
        have hcO : canO = true := hcanO hO
        have h2le : (2 : ℚ) ≤ (c2 : ℚ) := by
          have : 2 ≤ c2 := by dsimp only [c2, wO]; rw [hcO]; exact le_max_left _ _
          exact_mod_cast this
        simp only [hO, hnotE, ↓reduceIte, add_zero]
        have hpair := pair_m2O_le hden hdef hbase hdlist hnd hpr hs₁ hs₂
        calc ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) / (S : ℚ) *
              (2 * (S : ℚ) * _)
            = 2 * ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) * _ := by field_simp; ring
          _ ≤ 2 * ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) *
              ((1 / ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ)) *
                (((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
                  ((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ))) :=
              mul_le_mul_of_nonneg_left hpair (by positivity)
          _ = 2 * (((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
                ((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ)) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right h2le hnu_nn
      · by_cases hE : it₁.q ∈ I_E_p ∧ it₂.q ∈ I_E_p
        · have hcE : canE = true := hcanE hE
          have hfle : ((if st.p == 2 then 4 else if 1 ≤ max it₁.v2 it₂.v2 then 2 else 1 : ℕ) : ℚ) ≤ (c2 : ℚ) := by
            have : (if st.p == 2 then 4 else if 1 ≤ max it₁.v2 it₂.v2 then 2 else 1) ≤ c2 := by
              dsimp only [c2, wE]; rw [hcE]; exact le_max_right _ _
            exact_mod_cast this
          simp only [hO, hE, ↓reduceIte, zero_add]
          have hpair := pair_m2E_le hp hp2_tail hden hdef hbase hdlist hnd hpr hs₁ hs₂
          rw [nuND_skip2_eq_of_delta2_zero hden hdef hbase hdlist h2z] at hpair
          calc ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) / (S : ℚ) * ((S : ℚ) * _)
              = ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) * _ := by field_simp; ring
            _ ≤ ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ) *
                (((if st.p == 2 then 4 else if 1 ≤ max it₁.v2 it₂.v2 then 2 else 1 : ℕ) : ℚ) *
                  (1 / ((it₁.pe * it₂.pe * Nat.lcm it₁.mp it₂.mp : ℕ) : ℚ)) *
                  (((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
                    ((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ))) :=
                mul_le_mul_of_nonneg_left hpair (le_of_lt hden_pos)
            _ = ((if st.p == 2 then 4 else if 1 ≤ max it₁.v2 it₂.v2 then 2 else 1 : ℕ) : ℚ) *
                  (((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).1 : ℚ) /
                    ((nuND denom defaultHi base dlist false (mergePrimes it₁.mpp it₂.mpp)).2 : ℚ)) := by
                field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_right hfle hnu_nn
        · simp only [hO, hE, ↓reduceIte, add_zero, mul_zero]
          positivity
    have hnot2 : ∀ q ∈ I_O_p, (stOf q != 2) = true := by
      intro q hq; dsimp only [stOf]
      have hnotE : fE.contains q = false :=
        Bool.eq_false_iff.mpr (fun hm => hfE q (List.contains_iff_mem.mp hm) hq)
      simp only [hnotE, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> decide
    have hnot1 : ∀ q ∈ I_E_p, (stOf q != 1) = true := by
      intro q hq; dsimp only [stOf]
      have hnotO : fO.contains q = false :=
        Bool.eq_false_iff.mpr (fun hm => hfO q (List.contains_iff_mem.mp hm) hq)
      simp only [hnotO, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> decide
    have hU_specs : ∀ u ∈ st.unbranchedChunks.flatten, 0 < u.pe ∧ 0 < u.mp ∧ u.mp < 32768 := by
      intro u hu; have hs := hitems u (List.mem_append_right _ hu)
      exact ⟨by have := hs.pe_gt1; omega, hs.mp_pos, hs.mp_lt⟩
    -- UU
    let fUU : BucketKey → ℕ × ℕ := fun (supp, _) =>
      let c2 := if st.p == 2 then 4 else 2
      let p := nuND denom defaultHi base dlist false supp
      (c2 * p.1, p.2)
    have hUU_le : (st.unbranchedChunks.flatten.map (fun u₁ =>
        (st.unbranchedChunks.flatten.map (fun u₂ => f2 u₁.q u₂.q)).sum)).sum ≤ (m2_UU : ℚ) := by
      have hrew : (st.unbranchedChunks.flatten.map (fun u₁ =>
          (st.unbranchedChunks.flatten.map (fun u₂ => f2 u₁.q u₂.q)).sum)).sum =
          (st.unbranchedChunks.flatten.map (fun u₁ =>
            (st.unbranchedChunks.flatten.map (fun u₂ =>
              ((S : ℚ) / ((u₁.pe * u₂.pe * Nat.lcm u₁.mp u₂.mp : ℕ) : ℚ)) * g2 u₁ u₂)).sum)).sum := by
        apply congrArg List.sum; apply List.map_congr_left; intro u₁ hu₁
        apply congrArg List.sum; apply List.map_congr_left; intro u₂ hu₂
        exact hf2_eq_g2 u₁ (List.mem_append_right _ hu₁) u₂ (List.mem_append_right _ hu₂)
      rw [hrew]
      have h1 := evalBuckets_buildM2UUChunks_le S
        (fun k => ((fUU k).1 : ℚ) / ((fUU k).2 : ℚ)) g2 st.unbranchedChunks hU_specs
        (fun a _ b _ => hg2_symm a b)
        (fun a ha b hb => by
          refine ⟨mul_nonneg (by positivity) (hf2_nn a (List.mem_append_right _ ha) b (List.mem_append_right _ hb)), ?_⟩
          have hbnd := hg2_bound a (List.mem_append_right _ ha) b (List.mem_append_right _ hb)
            true true (fun _ => rfl) (fun _ => rfl)
          have hmax : max 2 (if st.p == 2 then 4 else if 1 ≤ max a.v2 b.v2 then 2 else 1) =
              if st.p == 2 then 4 else 2 := by
            split_ifs <;> omega
          dsimp only at hbnd
          simp only [↓reduceIte, hmax] at hbnd
          dsimp only [fUU, pairKey]
          exact le_trans hbnd (by rw [Nat.cast_mul, mul_div_assoc]))
      rw [← hm2UU_eq] at h1
      have hfold_eq : m2_UU = st.m2UU.foldl (fun acc kv =>
          acc + ceilDiv (kv.2 * (fUU kv.1).1) (fUU kv.1).2) 0 := by
        dsimp only [m2_UU, fUU]
        congr 1; funext acc kv; rcases kv with ⟨⟨supp, mv2c⟩, s⟩
        simp only [Nat.mul_assoc, Nat.mul_left_comm]
      rw [hfold_eq]
      exact le_trans h1 (foldl_add_ceilDiv_le st.m2UU fUU (fun kv _ => hnu_pos _))
    -- BU
    have hBU_le : (st.branched.map (fun b =>
        (st.unbranchedChunks.flatten.map (fun u => f2 b.q u.q + f2 u.q b.q)).sum)).sum ≤ (m2_BU : ℚ) := by
      let fb : ModItem → BucketKey → ℕ × ℕ := fun b (supp, mv2c) =>
        let sb := stOf b.q
        let wO := if sb != 2 then 2 else 0
        let wE := if sb != 1 then (if st.p == 2 then 4 else if mv2c ≥ 1 then 2 else 1) else 0
        let c2 := max wO wE
        if c2 == 0 then (0, 1)
        else
          let p := nuND denom defaultHi base dlist false supp
          (c2 * p.1, p.2)
      have h1 := foldl_zip_bu_ge S st.branched st.unbranchedChunks
        (fun a b => f2 a.q b.q) fb
        (fun b _ kv _ => by
          dsimp only [fb]
          set c2 := max (if stOf b.q != 2 then 2 else 0)
            (if stOf b.q != 1 then if st.p == 2 then 4 else if kv.1.2 ≥ 1 then 2 else 1 else 0)
          by_cases hc0 : (c2 == 0) = true
          · simp only [hc0, ↓reduceIte]; omega
          · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte]; exact hnu_pos _)
        (fun b hb => by
          have hs_b := hitems b (List.mem_append_left _ hb)
          have hrew : (st.unbranchedChunks.flatten.map (fun u => f2 b.q u.q + f2 u.q b.q)).sum =
              (st.unbranchedChunks.flatten.map (fun u =>
                ((S : ℚ) / ((b.pe * u.pe * Nat.lcm b.mp u.mp : ℕ) : ℚ)) * g2 b u +
                ((S : ℚ) / ((u.pe * b.pe * Nat.lcm u.mp b.mp : ℕ) : ℚ)) * g2 u b)).sum := by
            apply congrArg List.sum; apply List.map_congr_left; intro u hu
            rw [hf2_eq_g2 b (List.mem_append_left _ hb) u (List.mem_append_right _ hu),
                hf2_eq_g2 u (List.mem_append_right _ hu) b (List.mem_append_left _ hb)]
          rw [hrew]
          apply evalBuckets_buildM2BU_one_le S (fun k => ((fb b k).1 : ℚ) / ((fb b k).2 : ℚ))
            g2 b st.unbranchedChunks ⟨by have := hs_b.pe_gt1; omega, hs_b.mp_pos, hs_b.mp_lt⟩
            hU_specs (fun u _ => hg2_symm b u)
          intro u hu
          refine ⟨mul_nonneg (by positivity) (hf2_nn b (List.mem_append_left _ hb) u (List.mem_append_right _ hu)), ?_⟩
          have hbnd := hg2_bound b (List.mem_append_left _ hb) u (List.mem_append_right _ hu)
            (stOf b.q != 2) (stOf b.q != 1) (fun hO => hnot2 b.q hO.1) (fun hE => hnot1 b.q hE.1)
          have hv_iff : (min (max b.v2 u.v2) 2 ≥ 1) ↔ (1 ≤ max b.v2 u.v2) := by omega
          dsimp only [fb, pairKey]
          simp only [hv_iff]
          dsimp only at hbnd
          set c2 := max (if stOf b.q != 2 then 2 else 0)
            (if stOf b.q != 1 then if st.p == 2 then 4 else if 1 ≤ max b.v2 u.v2 then 2 else 1 else 0)
          change g2 b u ≤ (c2 : ℚ) *
            (((nuND denom defaultHi base dlist false (mergePrimes b.mpp u.mpp)).1 : ℚ) /
              ((nuND denom defaultHi base dlist false (mergePrimes b.mpp u.mpp)).2 : ℚ)) at hbnd
          by_cases hc0 : (c2 == 0) = true
          · simp only [hc0, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_div]
            have h0 : c2 = 0 := beq_iff_eq.mp hc0
            rw [h0, Nat.cast_zero, zero_mul] at hbnd
            exact hbnd
          · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte]
            exact le_trans hbnd (by rw [Nat.cast_mul, mul_div_assoc]))
      have hBU_eq : m2_BU =
          (st.branched.zip (buildM2BUChunks S st.branched st.unbranchedChunks)).foldl
            (fun acc (b, tbl) =>
              acc + tbl.foldl (fun acc2 kv => acc2 + ceilDiv (kv.2 * (fb b kv.1).1) (fb b kv.1).2) 0) 0 := by
        rw [← hm2BU_eq]
        dsimp only [m2_BU, fb, stOf]
        congr 1; funext acc p; rcases p with ⟨b, tbl⟩
        congr 1; congr 1; funext a kv; rcases kv with ⟨⟨supp, mv2c⟩, s⟩
        set c2 := max (if (if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) != 2 then 2 else 0)
          (if (if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) != 1 then
            if st.p == 2 then 4 else if mv2c ≥ 1 then 2 else 1 else 0)
        by_cases hc0 : (c2 == 0) = true
        · simp only [hc0, ↓reduceIte, mul_zero, ceilDiv, zero_add]
          exact (add_zero a).symm
        · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte, Nat.mul_assoc, Nat.mul_left_comm]
      rw [hBU_eq]; exact h1
    -- BB
    have hBB_le : (st.branched.map (fun b₁ =>
        (st.branched.map (fun b₂ => f2 b₁.q b₂.q)).sum)).sum ≤ (m2_BB : ℚ) := by
      apply sumPairs_ge
      · intro b hb
        have hs := hitems b (List.mem_append_left _ hb)
        rw [hf2_eq_g2 b (List.mem_append_left _ hb) b (List.mem_append_left _ hb)]
        have hlcm_eq : natLcm b.mp b.mp = Nat.lcm b.mp b.mp := natLcm_eq_lcm hs.mp_pos hs.mp_pos hs.mp_lt
        have hbnd := hg2_bound b (List.mem_append_left _ hb) b (List.mem_append_left _ hb)
          ((stOf b.q != 2) && (stOf b.q != 2)) ((stOf b.q != 1) && (stOf b.q != 1))
          (fun hO => by simp [hnot2 b.q hO.1]) (fun hE => by simp [hnot1 b.q hE.1])
        dsimp only [stOf] at hbnd ⊢
        set canO := ((if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) != 2) &&
            ((if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) != 2)
        set canE := ((if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) != 1) &&
            ((if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0) != 1)
        by_cases hboth : (!canO && !canE) = true
        · have ⟨hcO, hcE⟩ : canO = false ∧ canE = false := by
            cases h1 : canO <;> cases h2 : canE <;> simp [h1, h2] at hboth ⊢
          simp only [hcO, hcE, Bool.false_eq_true, ↓reduceIte, max_self, Nat.cast_zero, zero_mul] at hbnd
          have hg_nn : 0 ≤ g2 b b := mul_nonneg (by positivity) (hf2_nn b (List.mem_append_left _ hb) b (List.mem_append_left _ hb))
          have hg0 : g2 b b = 0 := le_antisymm hbnd hg_nn
          rw [hg0, mul_zero]; positivity
        · have hbf : (!canO && !canE) = false := Bool.eq_false_iff.mpr hboth
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          set c2 := max (if canO then 2 else 0)
            (if canE then if st.p == 2 then 4 else if 1 ≤ max b.v2 b.v2 then 2 else 1 else 0)
          have hden_pos : 0 < b.pe * b.pe * natLcm b.mp b.mp *
              (nuND denom defaultHi base dlist false (mergePrimes b.mpp b.mpp)).2 := by
            rw [hlcm_eq]; have := hs.pe_gt1; have := Nat.lcm_pos hs.mp_pos hs.mp_pos
            have := hnu_pos (mergePrimes b.mpp b.mpp); positivity
          calc _ ≤ ((S : ℚ) / ((b.pe * b.pe * Nat.lcm b.mp b.mp : ℕ) : ℚ)) *
                ((c2 : ℚ) * (((nuND denom defaultHi base dlist false (mergePrimes b.mpp b.mpp)).1 : ℚ) /
                  ((nuND denom defaultHi base dlist false (mergePrimes b.mpp b.mpp)).2 : ℚ))) :=
              mul_le_mul_of_nonneg_left hbnd (by positivity)
            _ = ((1 * c2 * S * (nuND denom defaultHi base dlist false (mergePrimes b.mpp b.mpp)).1 : ℕ) : ℚ) /
                ((b.pe * b.pe * natLcm b.mp b.mp *
                  (nuND denom defaultHi base dlist false (mergePrimes b.mpp b.mpp)).2 : ℕ) : ℚ) := by
              rw [hlcm_eq]; push_cast; ring
            _ ≤ _ := div_le_ceilDiv _ _ hden_pos
      · intro b₁ hb₁ b₂ hb₂
        have hs₁ := hitems b₁ (List.mem_append_left _ hb₁)
        have hs₂ := hitems b₂ (List.mem_append_left _ hb₂)
        rw [hf2_eq_g2 b₁ (List.mem_append_left _ hb₁) b₂ (List.mem_append_left _ hb₂),
            hf2_eq_g2 b₂ (List.mem_append_left _ hb₂) b₁ (List.mem_append_left _ hb₁),
            hg2_symm b₂ b₁]
        have hlcm_eq : natLcm b₁.mp b₂.mp = Nat.lcm b₁.mp b₂.mp := natLcm_eq_lcm hs₁.mp_pos hs₂.mp_pos hs₂.mp_lt
        have hcomm : b₂.pe * b₁.pe * Nat.lcm b₂.mp b₁.mp = b₁.pe * b₂.pe * Nat.lcm b₁.mp b₂.mp := by
          rw [Nat.lcm_comm, mul_comm b₂.pe b₁.pe]
        rw [hcomm]
        have hbnd := hg2_bound b₁ (List.mem_append_left _ hb₁) b₂ (List.mem_append_left _ hb₂)
          ((stOf b₁.q != 2) && (stOf b₂.q != 2)) ((stOf b₁.q != 1) && (stOf b₂.q != 1))
          (fun hO => by simp [hnot2 b₁.q hO.1, hnot2 b₂.q hO.2])
          (fun hE => by simp [hnot1 b₁.q hE.1, hnot1 b₂.q hE.2])
        dsimp only [stOf] at hbnd ⊢
        set canO := ((if fO.contains b₁.q then 1 else if fE.contains b₁.q then 2 else 0) != 2) &&
            ((if fO.contains b₂.q then 1 else if fE.contains b₂.q then 2 else 0) != 2)
        set canE := ((if fO.contains b₁.q then 1 else if fE.contains b₁.q then 2 else 0) != 1) &&
            ((if fO.contains b₂.q then 1 else if fE.contains b₂.q then 2 else 0) != 1)
        by_cases hboth : (!canO && !canE) = true
        · have ⟨hcO, hcE⟩ : canO = false ∧ canE = false := by
            cases h1 : canO <;> cases h2 : canE <;> simp [h1, h2] at hboth ⊢
          simp only [hcO, hcE, Bool.false_eq_true, ↓reduceIte, max_self, Nat.cast_zero, zero_mul] at hbnd
          have hg_nn : 0 ≤ g2 b₁ b₂ := mul_nonneg (by positivity) (hf2_nn b₁ (List.mem_append_left _ hb₁) b₂ (List.mem_append_left _ hb₂))
          have hg0 : g2 b₁ b₂ = 0 := le_antisymm hbnd hg_nn
          rw [hg0, mul_zero, add_zero]; positivity
        · have hbf : (!canO && !canE) = false := Bool.eq_false_iff.mpr hboth
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          set c2 := max (if canO then 2 else 0)
            (if canE then if st.p == 2 then 4 else if 1 ≤ max b₁.v2 b₂.v2 then 2 else 1 else 0)
          have hden_pos : 0 < b₁.pe * b₂.pe * natLcm b₁.mp b₂.mp *
              (nuND denom defaultHi base dlist false (mergePrimes b₁.mpp b₂.mpp)).2 := by
            rw [hlcm_eq]; have := hs₁.pe_gt1; have := hs₂.pe_gt1; have := Nat.lcm_pos hs₁.mp_pos hs₂.mp_pos
            have := hnu_pos (mergePrimes b₁.mpp b₂.mpp); positivity
          calc _ = (((2 * S : ℕ) : ℚ) / ((b₁.pe * b₂.pe * Nat.lcm b₁.mp b₂.mp : ℕ) : ℚ)) * g2 b₁ b₂ := by push_cast; ring
            _ ≤ (((2 * S : ℕ) : ℚ) / ((b₁.pe * b₂.pe * Nat.lcm b₁.mp b₂.mp : ℕ) : ℚ)) *
                ((c2 : ℚ) * (((nuND denom defaultHi base dlist false (mergePrimes b₁.mpp b₂.mpp)).1 : ℚ) /
                  ((nuND denom defaultHi base dlist false (mergePrimes b₁.mpp b₂.mpp)).2 : ℚ))) :=
              mul_le_mul_of_nonneg_left hbnd (by positivity)
            _ = ((2 * c2 * S * (nuND denom defaultHi base dlist false (mergePrimes b₁.mpp b₂.mpp)).1 : ℕ) : ℚ) /
                ((b₁.pe * b₂.pe * natLcm b₁.mp b₂.mp *
                  (nuND denom defaultHi base dlist false (mergePrimes b₁.mpp b₂.mpp)).2 : ℕ) : ℚ) := by
              rw [hlcm_eq]; push_cast; ring
            _ ≤ _ := div_le_ceilDiv _ _ hden_pos
    push_cast
    linarith
  have hdp_lt : lookupD defaultHi base dlist st.p < denom :=
    lookupD_lt_denom hdef hbase hdlist hden st.p
  simpa only [stageScaledBound, δ, deltaOf] using
    stage_min_le S denom (lookupD defaultHi base dlist st.p) (m1_U + m1_B) (m2_UU + m2_BU + m2_BB)
      (2 * m1O + m1E) (2 * m2O + m2E) hS hden hdp_lt hm1_le hm2_le

/-! ### Full Multi-Stage & `BBTree` Soundness -/

private theorem stages_foldl_eq (S denom defaultHi : ℕ) (base dlist : List (ℕ × ℕ))
    (fO fE : List ℕ) (mode : LeafMode) :
    ∀ (stages : List StageData) (init : ℕ),
      stages.foldl (fun acc st => acc + stageScaledBound S denom defaultHi base dlist fO fE mode st) init =
      init + (stages.map (stageScaledBound S denom defaultHi base dlist fO fE mode)).sum := by
  intro stages
  induction stages with
  | nil => intro init; simp
  | cons st rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega

private theorem bbmstBound_stages_le (S denom defaultHi : ℕ) (base dlist : List (ℕ × ℕ))
    (fO fE : List ℕ) (mode : LeafMode)
    (hS : 0 < S) (hden : 0 < denom) (hdef : defaultHi < denom)
    (hbase : base.all (fun kv => kv.2 < denom) = true)
    (hdlist : dlist.all (fun kv => kv.2 < denom) = true)
    (h2z : mode = .Joint → lookupD defaultHi base dlist 2 = 0) :
    ∀ (stages : List StageData) (I_O I_E : Finset ℕ),
      (∀ p ∈ stages.map StageData.p, p.Prime) →
      (stages.map StageData.p).Nodup →
      checkPoolSound stages = true →
      checkPoolSmooth stages = true →
      stages.all (checkStagePreagg S) = true →
      Disjoint I_O I_E →
      I_O ⊆ poolQFinset stages →
      I_E ⊆ poolQFinset stages →
      (∀ q ∈ I_E, 3 ≤ q) →
      (∀ q ∈ fO, q ∉ I_E) →
      (∀ q ∈ fE, q ∉ I_O) →
      let δ := deltaOf denom defaultHi base dlist
      let ps := stages.map StageData.p
      let tot := (stages.map (stageScaledBound S denom defaultHi base dlist fO fE mode)).sum
      match mode with
      | .O => bbmstBound id δ ps I_O ≤ (tot : ℚ) / (S : ℚ)
      | .E => bbmstBound qEff δ ps I_E ≤ (tot : ℚ) / (S : ℚ)
      | .Joint => 2 * bbmstBound id δ ps I_O + bbmstBound qEff δ ps I_E ≤ (tot : ℚ) / (S : ℚ)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      cases mode <;> simp [bbmstBound]
  | st :: rest, I_O, I_E, hpr, hnd, hsound, hsmooth, hpreagg, hdisj, hsubO, hsubE, hge3E, hfO, hfE => by
      have hp : st.p.Prime := hpr st.p List.mem_cons_self
      have hpr_rest : ∀ r ∈ rest.map StageData.p, r.Prime := fun r hr => hpr r (List.mem_cons_of_mem _ hr)
      have hnd_rest : (rest.map StageData.p).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
      have hsound' := hsound; simp only [checkPoolSound, Bool.and_eq_true, List.all_eq_true] at hsound'
      have hsmooth' := hsmooth; simp only [checkPoolSmooth, Bool.and_eq_true, List.all_eq_true] at hsmooth'
      have hpreagg' := hpreagg; simp only [List.all_cons, Bool.and_eq_true] at hpreagg'
      have hp2_tail : st.p = 2 → rest.map StageData.p = [] := by
        intro hp2
        have h := hsmooth'.1.1.1
        simp only [hp2, beq_self_eq_true, ↓reduceIte, List.isEmpty_iff] at h
        simp [h]
      have hitems : ∀ it ∈ stageItems st, ItemSpec st.p (rest.map StageData.p) it := by
        intro it hit
        simp only [stageItems, List.mem_append, List.mem_flatten] at hit
        rcases hit with hb | ⟨c, hc, hu⟩
        · exact checkItem_spec hp hpr_rest (hsound'.1.1.2 it hb) (hsmooth'.1.1.2 it hb)
        · exact checkItem_spec hp hpr_rest (hsound'.1.2 c hc it hu) (hsmooth'.1.2 c hc it hu)
      obtain ⟨hO_p_sub, hO_next_sub, _⟩ := stage_div_split hpr hnd hsound hsmooth hsubO
      obtain ⟨hE_p_sub, hE_next_sub, hE_dvd_iff⟩ := stage_div_split hpr hnd hsound hsmooth hsubE
      have hE_filt_eq : I_E.filter (fun q => st.p ∣ qEff q) = I_E.filter (fun q => st.p ∣ q) := by
        ext q; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hq, hd⟩; exact ⟨hq, (hE_dvd_iff q hq (hge3E q hq)).mp hd⟩
        · rintro ⟨hq, hd⟩; exact ⟨hq, (hE_dvd_iff q hq (hge3E q hq)).mpr hd⟩
      have hE_nfilt_eq : I_E.filter (fun q => ¬ (st.p ∣ qEff q)) = I_E.filter (fun q => ¬ (st.p ∣ q)) := by
        ext q; simp only [Finset.mem_filter]; constructor
        · rintro ⟨hq, hd⟩; exact ⟨hq, fun h => hd ((hE_dvd_iff q hq (hge3E q hq)).mpr h)⟩
        · rintro ⟨hq, hd⟩; exact ⟨hq, fun h => hd ((hE_dvd_iff q hq (hge3E q hq)).mp h)⟩
      have hdisj_p : Disjoint (I_O.filter (fun q => st.p ∣ q)) (I_E.filter (fun q => st.p ∣ q)) :=
        Finset.disjoint_filter_filter hdisj
      have hdisj_next : Disjoint (I_O.filter (fun q => ¬ (st.p ∣ q))) (I_E.filter (fun q => ¬ (st.p ∣ q))) :=
        Finset.disjoint_filter_filter hdisj
      have ih := bbmstBound_stages_le S denom defaultHi base dlist fO fE mode
        hS hden hdef hbase hdlist h2z rest
        (I_O.filter (fun q => ¬ (st.p ∣ q))) (I_E.filter (fun q => ¬ (st.p ∣ q)))
        hpr_rest hnd_rest hsound'.2 hsmooth'.2 hpreagg'.2 hdisj_next hO_next_sub hE_next_sub
        (fun q hq => hge3E q (Finset.mem_filter.mp hq).1)
        (fun q hq hm => hfO q hq (Finset.mem_filter.mp hm).1)
        (fun q hq hm => hfE q hq (Finset.mem_filter.mp hm).1)
      cases mode with
      | O =>
          have hst := stageScaledBound_O_ge (fO := fO) (fE := fE) (I_O_p := I_O.filter (fun q => st.p ∣ q))
            hS hden hdef hbase hdlist hnd_rest hpr_rest hpreagg'.1 hitems hO_p_sub
            (fun q hq hm => hfE q hq (Finset.mem_filter.mp hm).1)
          simp only [List.map_cons, List.sum_cons, bbmstBound, id_eq, Nat.cast_add, add_div] at hst ih ⊢
          linarith
      | E =>
          have hst := stageScaledBound_E_ge (fO := fO) (fE := fE) (I_E_p := I_E.filter (fun q => st.p ∣ q))
            hp hp2_tail hS hden hdef hbase hdlist hnd_rest hpr_rest hpreagg'.1 hitems hE_p_sub
            (fun q hq hm => hfO q hq (Finset.mem_filter.mp hm).1)
          simp only [List.map_cons, List.sum_cons, bbmstBound, hE_filt_eq, hE_nfilt_eq,
            Nat.cast_add, add_div] at hst ih ⊢
          linarith
      | Joint =>
          have hst := stageScaledBound_Joint_ge (fO := fO) (fE := fE)
            (I_O_p := I_O.filter (fun q => st.p ∣ q)) (I_E_p := I_E.filter (fun q => st.p ∣ q))
            hp hp2_tail hS hden hdef hbase hdlist (h2z rfl) hnd_rest hpr_rest hpreagg'.1 hitems
            hdisj_p hO_p_sub hE_p_sub
            (fun q hq hm => hfO q hq (Finset.mem_filter.mp hm).1)
            (fun q hq hm => hfE q hq (Finset.mem_filter.mp hm).1)
          simp only [List.map_cons, List.sum_cons, bbmstBound, id_eq, hE_filt_eq, hE_nfilt_eq,
            Nat.cast_add, add_div] at hst ih ⊢
          linarith

/-- **Master Parity-Conserved BBMST Leaf Soundness Theorem**:
If a leaf check `checkLeaf` passes with `tailScaled` bounding `∑_{q ∈ (Q_O ∪ Q_E) \ pool} 1/q`,
then no `ParitySplit` respecting `(fO, fE)` can exist. -/
theorem not_exists_paritySplit_of_checkLeaf
    (sp : ParitySplit) (S denom defaultHi : ℕ) (base : List (ℕ × ℕ))
    (stages : List StageData) (tailScaled : ℕ)
    (fO fE : List ℕ) (mode : LeafMode) (dlist : List (ℕ × ℕ))
    (hS : 0 < S)
    (hpr : ∀ p ∈ stages.map StageData.p, p.Prime)
    (hnd : (stages.map StageData.p).Nodup)
    (hsound : checkPoolSound stages = true)
    (hsmooth : checkPoolSmooth stages = true)
    (hpreagg : stages.all (checkStagePreagg S) = true)
    (hsp_smooth : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth (stages.map StageData.p) q)
    (htail : ∑ q ∈ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages, (1 : ℚ) / (q : ℚ) ≤
      (tailScaled : ℚ) / (S : ℚ))
    (hfO : ∀ q ∈ fO, q ∉ sp.Q_E)
    (hfE : ∀ q ∈ fE, q ∉ sp.Q_O)
    (hleaf : checkLeaf S denom defaultHi base stages tailScaled fO fE mode dlist = true) :
    False := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨⟨⟨⟨hden, hdef⟩, hbase⟩, hdlist⟩, h2z_raw⟩, hlt_raw⟩
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  let δ := deltaOf denom defaultHi base dlist
  let ps := stages.map StageData.p
  have hδ : ∀ p ∈ ps, 0 ≤ δ p ∧ δ p < 1 := fun p _ => deltaOf_bounds hden hdef hbase hdlist p
  let I_O_fin := sp.Q_O ∩ poolQFinset stages
  let I_E_fin := sp.Q_E ∩ poolQFinset stages
  have hO_bb := bbmst_covering_lower_bound sp.Q_O I_O_fin Finset.inter_subset_left id sp.r_O sp.cover_O
    ps hpr hnd (fun q hq => ⟨hsp_smooth q (Finset.mem_union_left _ hq), by dsimp only [id]; have := (sp.ge3_O q hq).1; omega⟩)
    δ hδ
  have hE_bb := bbmst_covering_lower_bound sp.Q_E I_E_fin Finset.inter_subset_left qEff sp.r_E sp.cover_E
    ps hpr hnd (fun q hq => ⟨isSmooth_qEff (sp.ge3_E q hq).1 (hsp_smooth q (Finset.mem_union_right _ hq)),
      qEff_ge_two (sp.ge3_E q hq).1⟩)
    δ hδ
  have hnu_max := nuMaxList_le_nuND denom defaultHi base dlist hden hdef hbase hdlist ps hnd
  have hnu_pos := (nuND_pos_and_eq denom defaultHi base dlist hden hdef hbase hdlist false ps).1
  have hnu_nn : 0 ≤ nuMaxList ps δ := by
    have aux : ∀ qs, (∀ p ∈ qs, δ p < 1) → 0 ≤ nuMaxList qs δ := by
      intro qs; induction qs with
      | nil => intro _; simp [nuMaxList]
      | cons p rs ih =>
          intro h; simp only [nuMaxList]
          have h1d : 0 < 1 - δ p := by linarith [h p List.mem_cons_self]
          exact mul_nonneg (by positivity) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
    exact aux ps (fun p hp => (hδ p hp).2)
  have hO_tail_sub : sp.Q_O \ I_O_fin ⊆ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages := by
    intro q hq
    simp only [Finset.mem_sdiff, Finset.mem_inter, I_O_fin, Finset.mem_union] at hq ⊢
    exact ⟨Or.inl hq.1, fun hp => hq.2 ⟨hq.1, hp⟩⟩
  have hE_tail_sub : sp.Q_E \ I_E_fin ⊆ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages := by
    intro q hq
    simp only [Finset.mem_sdiff, Finset.mem_inter, I_E_fin, Finset.mem_union] at hq ⊢
    exact ⟨Or.inr hq.1, fun hp => hq.2 ⟨hq.1, hp⟩⟩
  have hE_inv_le : ∀ q ∈ sp.Q_E, (1 : ℚ) / (qEff q : ℚ) ≤ 2 * ((1 : ℚ) / (q : ℚ)) := by
    intro q hq
    have hq_pos : (0 : ℚ) < (q : ℚ) := by have := (sp.ge3_E q hq).1; positivity
    have hqe_pos : (0 : ℚ) < (qEff q : ℚ) := by have := qEff_ge_two (sp.ge3_E q hq).1; positivity
    have hle : (q : ℚ) ≤ 2 * (qEff q : ℚ) := by exact_mod_cast le_two_mul_qEff q
    rw [mul_one_div, div_le_div_iff₀ hqe_pos hq_pos]; linarith
  have htail_O : ∑ q ∈ sp.Q_O \ I_O_fin, (1 : ℚ) / (q : ℚ) ≤ (tailScaled : ℚ) / (S : ℚ) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hO_tail_sub (fun _ _ _ => by positivity)) htail
  have htail_E : ∑ q ∈ sp.Q_E \ I_E_fin, (1 : ℚ) / (qEff q : ℚ) ≤ 2 * ((tailScaled : ℚ) / (S : ℚ)) := by
    calc ∑ q ∈ sp.Q_E \ I_E_fin, (1 : ℚ) / (qEff q : ℚ)
        ≤ ∑ q ∈ sp.Q_E \ I_E_fin, 2 * ((1 : ℚ) / (q : ℚ)) :=
          Finset.sum_le_sum (fun q hq => hE_inv_le q (Finset.mem_sdiff.mp hq).1)
      _ = 2 * ∑ q ∈ sp.Q_E \ I_E_fin, (1 : ℚ) / (q : ℚ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((tailScaled : ℚ) / (S : ℚ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hE_tail_sub (fun _ _ _ => by positivity)) htail
  have htail_Joint :
      2 * (∑ q ∈ sp.Q_O \ I_O_fin, (1 : ℚ) / (q : ℚ)) +
        (∑ q ∈ sp.Q_E \ I_E_fin, (1 : ℚ) / (qEff q : ℚ)) ≤ 2 * ((tailScaled : ℚ) / (S : ℚ)) := by
    have hdisj_t : Disjoint (sp.Q_O \ I_O_fin) (sp.Q_E \ I_E_fin) :=
      sp.disj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hunion_sub : (sp.Q_O \ I_O_fin) ∪ (sp.Q_E \ I_E_fin) ⊆ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages :=
      Finset.union_subset hO_tail_sub hE_tail_sub
    calc 2 * (∑ q ∈ sp.Q_O \ I_O_fin, (1 : ℚ) / (q : ℚ)) +
          (∑ q ∈ sp.Q_E \ I_E_fin, (1 : ℚ) / (qEff q : ℚ))
        ≤ 2 * (∑ q ∈ sp.Q_O \ I_O_fin, (1 : ℚ) / (q : ℚ)) +
          2 * (∑ q ∈ sp.Q_E \ I_E_fin, (1 : ℚ) / (q : ℚ)) := by
            apply add_le_add le_rfl
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum (fun q hq => hE_inv_le q (Finset.mem_sdiff.mp hq).1)
      _ = 2 * ∑ q ∈ (sp.Q_O \ I_O_fin) ∪ (sp.Q_E \ I_E_fin), (1 : ℚ) / (q : ℚ) := by
            rw [Finset.sum_union hdisj_t]; ring
      _ ≤ 2 * ((tailScaled : ℚ) / (S : ℚ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun _ _ _ => by positivity)) htail
  have hstages := bbmstBound_stages_le S denom defaultHi base dlist fO fE mode
    hS hden hdef hbase hdlist (fun hm => by subst hm; exact beq_iff_eq.mp h2z_raw)
    stages I_O_fin I_E_fin hpr hnd hsound hsmooth hpreagg
    (sp.disj.mono Finset.inter_subset_left Finset.inter_subset_left)
    Finset.inter_subset_right Finset.inter_subset_right
    (fun q hq => (sp.ge3_E q (Finset.mem_inter.mp hq).1).1)
    (fun q hq hm => hfO q hq (Finset.mem_inter.mp hm).1)
    (fun q hq hm => hfE q hq (Finset.mem_inter.mp hm).1)
  rw [stages_foldl_eq, Nat.zero_add] at hlt_raw
  set tot := (stages.map (stageScaledBound S denom defaultHi base dlist fO fE mode)).sum
  set nuN := (nuND denom defaultHi base dlist false ps).1
  set nuD := (nuND denom defaultHi base dlist false ps).2
  cases mode with
  | O =>
      simp only [decide_eq_true_eq] at hlt_raw
      have hltQ : ((tot + ceilDiv (nuN * tailScaled) nuD : ℕ) : ℚ) < (S : ℚ) := by exact_mod_cast hlt_raw
      have htail_bound : nuMaxList ps δ * ∑ q ∈ sp.Q_O \ I_O_fin, (1 : ℚ) / (q : ℚ) ≤
          (ceilDiv (nuN * tailScaled) nuD : ℚ) / (S : ℚ) := by
        calc _ ≤ ((nuN : ℚ) / (nuD : ℚ)) * ((tailScaled : ℚ) / (S : ℚ)) :=
              mul_le_mul hnu_max htail_O (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          _ = (((nuN * tailScaled : ℕ) : ℚ) / (nuD : ℚ)) / (S : ℚ) := by push_cast; ring
          _ ≤ (ceilDiv (nuN * tailScaled) nuD : ℚ) / (S : ℚ) :=
              div_le_div_of_nonneg_right (div_le_ceilDiv _ _ hnu_pos) (le_of_lt hS_pos)
      have h1 : (1 : ℚ) ≤ ((tot + ceilDiv (nuN * tailScaled) nuD : ℕ) : ℚ) / (S : ℚ) := by
        simp only [Nat.cast_add, add_div]; simp only [id_eq] at hO_bb; linarith
      have h2 : ((tot + ceilDiv (nuN * tailScaled) nuD : ℕ) : ℚ) / (S : ℚ) < 1 := by
        rw [div_lt_one hS_pos]; exact hltQ
      linarith
  | E =>
      simp only [decide_eq_true_eq] at hlt_raw
      have hltQ : ((tot + ceilDiv (2 * nuN * tailScaled) nuD : ℕ) : ℚ) < (S : ℚ) := by exact_mod_cast hlt_raw
      have htail_bound : nuMaxList ps δ * ∑ q ∈ sp.Q_E \ I_E_fin, (1 : ℚ) / (qEff q : ℚ) ≤
          (ceilDiv (2 * nuN * tailScaled) nuD : ℚ) / (S : ℚ) := by
        calc _ ≤ ((nuN : ℚ) / (nuD : ℚ)) * (2 * ((tailScaled : ℚ) / (S : ℚ))) :=
              mul_le_mul hnu_max htail_E (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
          _ = (((2 * nuN * tailScaled : ℕ) : ℚ) / (nuD : ℚ)) / (S : ℚ) := by push_cast; ring
          _ ≤ (ceilDiv (2 * nuN * tailScaled) nuD : ℚ) / (S : ℚ) :=
              div_le_div_of_nonneg_right (div_le_ceilDiv _ _ hnu_pos) (le_of_lt hS_pos)
      have h1 : (1 : ℚ) ≤ ((tot + ceilDiv (2 * nuN * tailScaled) nuD : ℕ) : ℚ) / (S : ℚ) := by
        simp only [Nat.cast_add, add_div]; linarith
      have h2 : ((tot + ceilDiv (2 * nuN * tailScaled) nuD : ℕ) : ℚ) / (S : ℚ) < 1 := by
        rw [div_lt_one hS_pos]; exact hltQ
      linarith
  | Joint =>
      simp only [decide_eq_true_eq] at hlt_raw
      have hltQ : ((tot + ceilDiv (2 * nuN * tailScaled) nuD : ℕ) : ℚ) < 3 * (S : ℚ) := by
        have hnat : ((tot + ceilDiv (2 * nuN * tailScaled) nuD : ℕ) : ℚ) < ((3 * S : ℕ) : ℚ) := by
          exact_mod_cast hlt_raw
        simpa [Nat.cast_mul] using hnat
      have htail_bound : nuMaxList ps δ *
          (2 * (∑ q ∈ sp.Q_O \ I_O_fin, (1 : ℚ) / (q : ℚ)) +
            (∑ q ∈ sp.Q_E \ I_E_fin, (1 : ℚ) / (qEff q : ℚ))) ≤
          (ceilDiv (2 * nuN * tailScaled) nuD : ℚ) / (S : ℚ) := by
        calc _ ≤ ((nuN : ℚ) / (nuD : ℚ)) * (2 * ((tailScaled : ℚ) / (S : ℚ))) :=
              mul_le_mul hnu_max htail_Joint
                (add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => by positivity)))
                  (Finset.sum_nonneg (fun _ _ => by positivity)))
                (by positivity)
          _ = (((2 * nuN * tailScaled : ℕ) : ℚ) / (nuD : ℚ)) / (S : ℚ) := by push_cast; ring
          _ ≤ (ceilDiv (2 * nuN * tailScaled) nuD : ℚ) / (S : ℚ) :=
              div_le_div_of_nonneg_right (div_le_ceilDiv _ _ hnu_pos) (le_of_lt hS_pos)
      have h3 : (3 : ℚ) ≤ ((tot + ceilDiv (2 * nuN * tailScaled) nuD : ℕ) : ℚ) / (S : ℚ) := by
        simp only [Nat.cast_add, add_div]; simp only [id_eq] at hO_bb
        have hcomb : 3 ≤ 2 * bbmstBound id δ ps I_O_fin + bbmstBound qEff δ ps I_E_fin +
            nuMaxList ps δ * (2 * (∑ q ∈ sp.Q_O \ I_O_fin, (1 : ℚ) / (q : ℚ)) +
              (∑ q ∈ sp.Q_E \ I_E_fin, (1 : ℚ) / (qEff q : ℚ))) := by linarith
        linarith
      have h2 : ((tot + ceilDiv (2 * nuN * tailScaled) nuD : ℕ) : ℚ) / (S : ℚ) < 3 := by
        rw [div_lt_iff₀ hS_pos]; exact hltQ
      linarith

/-- **Master Branch-and-Bound Tree Soundness Theorem**:
If `checkBBTree S denom defaultHi base stages tailScaled fO fE tree = true`, then NO
`ParitySplit` with `ps`-smooth moduli and tail `≤ tailScaled / S` can exist! -/
theorem not_exists_paritySplit_of_bbTree
    (sp : ParitySplit) (S denom defaultHi : ℕ) (base : List (ℕ × ℕ))
    (stages : List StageData) (tailScaled : ℕ)
    (hS : 0 < S)
    (hpr : ∀ p ∈ stages.map StageData.p, p.Prime)
    (hnd : (stages.map StageData.p).Nodup)
    (hsound : checkPoolSound stages = true)
    (hsmooth : checkPoolSmooth stages = true)
    (hpreagg : stages.all (checkStagePreagg S) = true)
    (hsp_smooth : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth (stages.map StageData.p) q)
    (htail : ∑ q ∈ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages, (1 : ℚ) / (q : ℚ) ≤
      (tailScaled : ℚ) / (S : ℚ)) :
    ∀ (tree : BBTree) (fO fE : List ℕ),
      (∀ q ∈ fO, q ∉ sp.Q_E) →
      (∀ q ∈ fE, q ∉ sp.Q_O) →
      checkBBTree S denom defaultHi base stages tailScaled fO fE tree = true →
      False
  | .leaf mode dlist, fO, fE, hfO, hfE, htree =>
      not_exists_paritySplit_of_checkLeaf sp S denom defaultHi base stages tailScaled fO fE
        mode dlist hS hpr hnd hsound hsmooth hpreagg hsp_smooth htail hfO hfE htree
  | .branch q ifNotO ifO, fO, fE, hfO, hfE, htree => by
      simp only [checkBBTree, Bool.and_eq_true] at htree
      by_cases hqO : q ∈ sp.Q_O
      · have hqNotE : q ∉ sp.Q_E := Finset.disjoint_left.mp sp.disj hqO
        exact not_exists_paritySplit_of_bbTree sp S denom defaultHi base stages tailScaled
          hS hpr hnd hsound hsmooth hpreagg hsp_smooth htail ifO (q :: fO) fE
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact hqNotE; exact hfO x h)
          hfE htree.2
      · exact not_exists_paritySplit_of_bbTree sp S denom defaultHi base stages tailScaled
          hS hpr hnd hsound hsmooth hpreagg hsp_smooth htail ifNotO fO (q :: fE)
          hfO
          (fun x hx => by rcases List.mem_cons.mp hx with rfl | h; exact hqO; exact hfE x h)
          htree.1

/-! ## Section 5: Smooth Euler-Product Bounds, Witness Tail Lemmas, & Dirichlet `χ₃` -/

/-- Exact Euler product `∏_{p ∈ ps} p / (p - 1)` in `ℚ`. -/
def eulerProd : List ℕ → ℚ
  | [] => 1
  | p :: ps => ((p : ℚ) / ((p : ℚ) - 1)) * eulerProd ps

theorem eulerProd_pos : ∀ (ps : List ℕ), (∀ p ∈ ps, 2 ≤ p) → 0 < eulerProd ps
  | [], _ => by simp [eulerProd]
  | p :: ps, hp => by
      simp only [eulerProd]
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp p List.mem_cons_self
      have hrest := eulerProd_pos ps (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      have h1 : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
      exact mul_pos h1 hrest

private theorem geom_sum_lt (p N : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hid : (1 - 1 / (p : ℚ)) * ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k) =
      1 - (1 : ℚ) / ((p : ℚ) ^ N) := by
    induction N with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        field_simp
        ring
  have h1p : (0 : ℚ) < 1 - 1 / (p : ℚ) := by
    rw [sub_pos, div_lt_one hp_pos]; linarith
  have hlt1 : 1 - (1 : ℚ) / ((p : ℚ) ^ N) < 1 := by
    have : (0 : ℚ) < (1 : ℚ) / ((p : ℚ) ^ N) := by positivity
    linarith
  have hmul : (1 - 1 / (p : ℚ)) * ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k) <
      (1 - 1 / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [hid]
    have h1 : (1 - 1 / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) = 1 := by field_simp
    linarith
  exact lt_of_mul_lt_mul_left hmul (le_of_lt h1p)

private theorem sum_inv_smooth_bounded : ∀ (ps : List ℕ) (N : ℕ) (F : Finset ℕ),
    (∀ p ∈ ps, p.Prime) → ps.Nodup →
    (∀ x ∈ F, IsSmooth ps x ∧ ∀ p ∈ ps, x.factorization p < N) →
    ∑ x ∈ F, (1 : ℚ) / (x : ℚ) ≤ ∏ p ∈ ps.toFinset, ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k)
  | [], _, F, _, _, hF => by
      simp only [List.toFinset_nil, Finset.prod_empty]
      have hsub : F ⊆ {1} := fun x hx => Finset.mem_singleton.mpr (isSmooth_nil_eq_one (hF x hx).1)
      calc ∑ x ∈ F, (1 : ℚ) / (x : ℚ)
          ≤ ∑ x ∈ ({1} : Finset ℕ), (1 : ℚ) / (x : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 1 := by simp
  | p :: ps, N, F, hpr, hnd, hF => by
      rw [List.nodup_cons] at hnd
      have hp : p.Prime := hpr p List.mem_cons_self
      have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
      have hnot : p ∉ ps.toFinset := by simpa using hnd.1
      rw [List.toFinset_cons, Finset.prod_insert hnot]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => x.factorization p) (t := Finset.range N)
        (fun x hx => Finset.mem_range.mpr ((hF x hx).2 p List.mem_cons_self))]
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      let Fk := F.filter (fun x => x.factorization p = k)
      let Gk := Fk.image (fun x => x / p ^ k)
      have hinj : Set.InjOn (fun x => x / p ^ k) (Fk : Set ℕ) := by
        intro x hx y hy hxy
        have hx' := Finset.mem_filter.mp hx
        have hy' := Finset.mem_filter.mp hy
        have hmul_x := (factor_out_prime hp (hF x hx'.1).1.1).1
        have hmul_y := (factor_out_prime hp (hF y hy'.1).1.1).1
        rw [hx'.2] at hmul_x; rw [hy'.2] at hmul_y
        dsimp only at hxy
        rw [← hmul_x, ← hmul_y, hxy]
      have hGk_spec : ∀ y ∈ Gk, IsSmooth ps y ∧ ∀ q ∈ ps, y.factorization q < N := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hx' := Finset.mem_filter.mp hx
        rw [← hx'.2]
        refine ⟨isSmooth_div_prime hp (hF x hx'.1).1, fun q hq => ?_⟩
        have hqpr := hps_pr q hq
        have hne : q ≠ p := fun heq => hnd.1 (heq ▸ hq)
        rw [factor_div_eq_self_of_ne hp hqpr hne (hF x hx'.1).1.1]
        exact (hF x hx'.1).2 q (List.mem_cons_of_mem _ hq)
      have hih := sum_inv_smooth_bounded ps N Gk hps_pr hnd.2 hGk_spec
      have hrew : ∑ x ∈ Fk, (1 : ℚ) / (x : ℚ) =
          ((1 : ℚ) / ((p : ℚ) ^ k)) * ∑ y ∈ Gk, (1 : ℚ) / (y : ℚ) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hmul := (factor_out_prime hp (hF x hx'.1).1.1).1
        rw [hx'.2] at hmul
        have hcast : ((p : ℚ) ^ k) * ((x / p ^ k : ℕ) : ℚ) = (x : ℚ) := by exact_mod_cast hmul
        rw [← hcast]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hih (by positivity)

/-- **Finite Smooth Euler-Product Upper Bound** (`≤`, holds for all `ps` including `[]`). -/
theorem sum_inv_smooth_le_eulerProd (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (F : Finset ℕ) (hF : ∀ x ∈ F, IsSmooth ps x) :
    ∑ x ∈ F, (1 : ℚ) / (x : ℚ) ≤ eulerProd ps := by
  let N := 1 + F.sup (fun x => ps.foldl (fun m p => max m (x.factorization p)) 0)
  have hlt : ∀ x ∈ F, ∀ p ∈ ps, x.factorization p < N := by
    intro x hx p hp
    have h1 : x.factorization p ≤ ps.foldl (fun m q => max m (x.factorization q)) 0 := by
      have aux : ∀ (qs : List ℕ) (init : ℕ),
          (p ∈ qs → x.factorization p ≤ qs.foldl (fun m q => max m (x.factorization q)) init) ∧
          init ≤ qs.foldl (fun m q => max m (x.factorization q)) init := by
        intro qs
        induction qs with
        | nil => intro init; exact ⟨fun h => absurd h (List.not_mem_nil), le_rfl⟩
        | cons q rs ih =>
            intro init
            simp only [List.foldl_cons]
            have hih := ih (max init (x.factorization q))
            refine ⟨fun hmem => ?_, le_trans (le_max_left _ _) hih.2⟩
            rcases List.mem_cons.mp hmem with rfl | hrs
            · exact le_trans (le_max_right _ _) hih.2
            · exact hih.1 hrs
      exact (aux ps 0).1 hp
    have h2 : ps.foldl (fun m q => max m (x.factorization q)) 0 ≤
        F.sup (fun y => ps.foldl (fun m q => max m (y.factorization q)) 0) :=
      Finset.le_sup (f := fun y => ps.foldl (fun m q => max m (y.factorization q)) 0) hx
    dsimp only [N]; omega
  refine le_trans (sum_inv_smooth_bounded ps N F hpr hnd (fun x hx => ⟨hF x hx, hlt x hx⟩)) ?_
  have aux : ∀ (qs : List ℕ), (∀ p ∈ qs, p.Prime) → qs.Nodup →
      ∏ p ∈ qs.toFinset, ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k) ≤ eulerProd qs := by
    intro qs
    induction qs with
    | nil => intro _ _; simp [eulerProd]
    | cons p rs ih =>
        intro hqpr hqnd
        rw [List.nodup_cons] at hqnd
        have hnot : p ∉ rs.toFinset := by simpa using hqnd.1
        rw [List.toFinset_cons, Finset.prod_insert hnot, eulerProd]
        have h1 := le_of_lt (geom_sum_lt p N (hqpr p List.mem_cons_self).two_le)
        have h2 := ih (fun q hq => hqpr q (List.mem_cons_of_mem _ hq)) hqnd.2
        have h1_nn : 0 ≤ ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        have h2_nn : 0 ≤ ∏ q ∈ rs.toFinset, ∑ k ∈ Finset.range N, (1 : ℚ) / ((q : ℚ) ^ k) :=
          Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
        exact mul_le_mul h1 h2 h2_nn (by linarith)
  exact aux ps hpr hnd

/-- Bound on the subset of `(r :: ps)`-smooth integers divisible by `r`:
`∑_{x ∈ F, r ∣ x} 1/x ≤ (1 / (r - 1)) * eulerProd ps`. -/
theorem sum_inv_divisible_by_prime_le (r : ℕ) (ps : List ℕ)
    (hr : r.Prime) (hpr : ∀ p ∈ ps, p.Prime) (hnd : (r :: ps).Nodup)
    (F : Finset ℕ) (hF : ∀ x ∈ F, IsSmooth (r :: ps) x ∧ r ∣ x) :
    ∑ x ∈ F, (1 : ℚ) / (x : ℚ) ≤ (1 / ((r : ℚ) - 1)) * eulerProd ps := by
  rw [List.nodup_cons] at hnd
  let N := 1 + F.sup (fun x => x.factorization r)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => x.factorization r) (t := Finset.Ico 1 N)
    (fun x hx => by
      rw [Finset.mem_Ico]
      refine ⟨(hr.dvd_iff_one_le_factorization (Nat.ne_of_gt (hF x hx).1.1)).mp (hF x hx).2, ?_⟩
      have hle : x.factorization r ≤ F.sup (fun y => y.factorization r) :=
        Finset.le_sup (f := fun y => y.factorization r) hx
      dsimp only [N]; omega)]
  have hterm : ∀ k ∈ Finset.Ico 1 N,
      ∑ x ∈ F.filter (fun x => x.factorization r = k), (1 : ℚ) / (x : ℚ) ≤
        ((1 : ℚ) / ((r : ℚ) ^ k)) * eulerProd ps := by
    intro k _
    let Fk := F.filter (fun x => x.factorization r = k)
    let Gk := Fk.image (fun x => x / r ^ k)
    have hinj : Set.InjOn (fun x => x / r ^ k) (Fk : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      have hmx := (factor_out_prime hr (hF x hx'.1).1.1).1
      have hmy := (factor_out_prime hr (hF y hy'.1).1.1).1
      rw [hx'.2] at hmx; rw [hy'.2] at hmy; dsimp only at hxy; rw [← hmx, ← hmy, hxy]
    have hGk : ∀ y ∈ Gk, IsSmooth ps y := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hx' := Finset.mem_filter.mp hx
      rw [← hx'.2]
      exact isSmooth_div_prime hr (hF x hx'.1).1
    have hrew : ∑ x ∈ Fk, (1 : ℚ) / (x : ℚ) =
        ((1 : ℚ) / ((r : ℚ) ^ k)) * ∑ y ∈ Gk, (1 : ℚ) / (y : ℚ) := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have hmx := (factor_out_prime hr (hF x hx'.1).1.1).1
      rw [hx'.2] at hmx
      have hcast : ((r : ℚ) ^ k) * ((x / r ^ k : ℕ) : ℚ) = (x : ℚ) := by exact_mod_cast hmx
      rw [← hcast]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (sum_inv_smooth_le_eulerProd ps hpr hnd.2 Gk hGk) (by positivity)
  calc _ ≤ ∑ k ∈ Finset.Ico 1 N, ((1 : ℚ) / ((r : ℚ) ^ k)) * eulerProd ps :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.Ico 1 N, (1 : ℚ) / ((r : ℚ) ^ k)) * eulerProd ps := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / ((r : ℚ) - 1)) * eulerProd ps := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (eulerProd_pos ps (fun q hq => (hpr q hq).two_le)))
        have hsplit : ∑ k ∈ Finset.range N, (1 : ℚ) / ((r : ℚ) ^ k) =
            1 + ∑ k ∈ Finset.Ico 1 N, (1 : ℚ) / ((r : ℚ) ^ k) := by
          have hN1 : 1 ≤ N := by dsimp only [N]; omega
          have h01 : Finset.Ico 0 1 = {0} := by decide
          rw [← Nat.Ico_zero_eq_range,
            ← Finset.sum_Ico_consecutive (f := fun k => (1 : ℚ) / ((r : ℚ) ^ k)) (by omega) hN1,
            h01]
          simp
        have hlt := geom_sum_lt r N hr.two_le
        have hr1 : (r : ℚ) - 1 ≠ 0 := by
          have : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr.two_le
          linarith
        have heq : (r : ℚ) / ((r : ℚ) - 1) - 1 = 1 / ((r : ℚ) - 1) := by field_simp; ring
        linarith

/-! ### Chunked Witness-Table Soundness Lemmas -/

private theorem checkChunkSorted_sound : ∀ (c : List (ℕ × ℕ)) (prev nxt : Option ℕ),
    checkChunkSorted prev c = some nxt →
    (c.map Prod.fst).Pairwise (· < ·) ∧
    (∀ p, prev = some p → ∀ x ∈ c.map Prod.fst, p < x) ∧
    (∀ x ∈ c.map Prod.fst, ∀ m, nxt = some m → x ≤ m) ∧
    (∀ p, prev = some p → ∃ m, nxt = some m ∧ p ≤ m)
  | [], prev, nxt, h => by
      simp only [checkChunkSorted, Option.some.injEq] at h
      subst h
      refine ⟨List.Pairwise.nil, by simp, by simp, fun p hp => ⟨p, hp, le_rfl⟩⟩
  | (a, _) :: rest, prev, nxt, h => by
      simp only [checkChunkSorted] at h
      cases prev with
      | none =>
          dsimp only at h
          obtain ⟨hpw, hgt, hle, hpr⟩ := checkChunkSorted_sound rest (some a) nxt h
          refine ⟨List.pairwise_cons.mpr ⟨hgt a rfl, hpw⟩, by simp, ?_, by simp⟩
          intro x hx m hm
          rcases List.mem_cons.mp hx with rfl | hrest
          · obtain ⟨m', hm', ham⟩ := hpr x rfl
            rw [hm] at hm'; injection hm' with heq; omega
          · exact hle x hrest m hm
      | some p =>
          dsimp only at h
          split_ifs at h with hpa
          · obtain ⟨hpw, hgt, hle, hpr⟩ := checkChunkSorted_sound rest (some a) nxt h
            refine ⟨List.pairwise_cons.mpr ⟨hgt a rfl, hpw⟩, ?_, ?_, ?_⟩
            · intro p' hp' x hx
              injection hp' with heq; subst heq
              rcases List.mem_cons.mp hx with rfl | hrest
              · exact hpa
              · exact lt_trans hpa (hgt a rfl x hrest)
            · intro x hx m hm
              rcases List.mem_cons.mp hx with rfl | hrest
              · obtain ⟨m', hm', ham⟩ := hpr x rfl
                rw [hm] at hm'; injection hm' with heq; omega
              · exact hle x hrest m hm
            · intro p' hp'
              injection hp' with heq; subst heq
              obtain ⟨m', hm', ham⟩ := hpr a rfl
              exact ⟨m', hm', le_trans (Nat.le_of_lt hpa) ham⟩

theorem isChunkedStrictlySorted_nodup (ws : List (List (ℕ × ℕ)))
    (h : isChunkedStrictlySorted ws = true) :
    (ws.flatten.map Prod.fst).Nodup := by
  have haux : ∀ (cs : List (List (ℕ × ℕ))) (prev : Option ℕ),
      isChunkedStrictlySorted.go prev cs = true →
      (cs.flatten.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p, prev = some p → ∀ x ∈ cs.flatten.map Prod.fst, p < x) := by
    intro cs
    induction cs with
    | nil => intro prev _; exact ⟨List.Pairwise.nil, by simp⟩
    | cons c rest ih =>
        intro prev hgo
        simp only [isChunkedStrictlySorted.go] at hgo
        cases hchk : checkChunkSorted prev c with
        | none => simp [hchk] at hgo
        | some nxt =>
            rw [hchk] at hgo
            obtain ⟨hpw_c, hgt_c, hle_c, hpr_c⟩ := checkChunkSorted_sound c prev nxt hchk
            obtain ⟨hpw_r, hgt_r⟩ := ih nxt hgo
            simp only [List.flatten_cons, List.map_append]
            refine ⟨List.pairwise_append.mpr ⟨hpw_c, hpw_r, fun x hx y hy => ?_⟩, ?_⟩
            · cases nxt with
              | none =>
                  -- If nxt = none, then c must be empty so x ∈ c is impossible
                  cases c with
                  | nil => simp at hx
                  | cons hd tl =>
                      simp only [checkChunkSorted] at hchk
                      cases prev with
                      | none =>
                          dsimp only at hchk
                          obtain ⟨m', hm', _⟩ := (checkChunkSorted_sound tl (some hd.1) none hchk).2.2.2 hd.1 rfl
                          cases hm'
                      | some p =>
                          dsimp only at hchk
                          split_ifs at hchk
                          · obtain ⟨m', hm', _⟩ := (checkChunkSorted_sound tl (some hd.1) none hchk).2.2.2 hd.1 rfl
                            cases hm'
              | some m =>
                  exact lt_of_le_of_lt (hle_c x hx m rfl) (hgt_r m rfl y hy)
            · intro p hp x hx
              rcases List.mem_append.mp hx with hxc | hxr
              · exact hgt_c p hp x hxc
              · obtain ⟨m, hm, hpm⟩ := hpr_c p hp
                exact lt_of_le_of_lt hpm (hgt_r m hm x hxr)
  exact (haux ws none h).1.imp Nat.ne_of_lt

private theorem checkChunkContig_sound : ∀ (c : List (ℕ × ℕ)) (exp nxt : ℕ),
    checkChunkContig exp c = some nxt →
    exp ≤ nxt ∧ ∀ q, exp ≤ q → q < nxt → ∃ d, (q, d) ∈ c
  | [], exp, nxt, h => by
      simp only [checkChunkContig, Option.some.injEq] at h
      subst h
      exact ⟨le_rfl, fun _ h1 h2 => by omega⟩
  | (a, d) :: rest, exp, nxt, h => by
      simp only [checkChunkContig] at h
      split_ifs at h with ha
      · have hae : a = exp := beq_iff_eq.mp ha
        subst hae
        obtain ⟨hle, hcov⟩ := checkChunkContig_sound rest (a + 1) nxt h
        refine ⟨by omega, fun q h1 h2 => ?_⟩
        by_cases hqa : q = a
        · subst hqa; exact ⟨d, List.mem_cons_self⟩
        · obtain ⟨d', hd'⟩ := hcov q (by omega) h2
          exact ⟨d', List.mem_cons_of_mem _ hd'⟩

theorem isChunkedContigRange_sound (lo hi : ℕ) (ws : List (List (ℕ × ℕ)))
    (h : isChunkedContigRange lo hi ws = true) :
    ∀ q, lo ≤ q → q ≤ hi → ∃ d, (q, d) ∈ ws.flatten := by
  have haux : ∀ (cs : List (List (ℕ × ℕ))) (exp : ℕ),
      isChunkedContigRange.go hi exp cs = true →
      ∀ q, exp ≤ q → q ≤ hi → ∃ d, (q, d) ∈ cs.flatten := by
    intro cs
    induction cs with
    | nil =>
        intro exp hgo q h1 h2
        simp only [isChunkedContigRange.go, beq_iff_eq] at hgo
        omega
    | cons c rest ih =>
        intro exp hgo q h1 h2
        simp only [isChunkedContigRange.go] at hgo
        cases hchk : checkChunkContig exp c with
        | none => simp [hchk] at hgo
        | some nxt =>
            rw [hchk] at hgo
            obtain ⟨_, hcov⟩ := checkChunkContig_sound c exp nxt hchk
            simp only [List.flatten_cons, List.mem_append]
            by_cases hqn : q < nxt
            · obtain ⟨d, hd⟩ := hcov q h1 hqn
              exact ⟨d, Or.inl hd⟩
            · obtain ⟨d, hd⟩ := ih nxt hgo q (by omega) h2
              exact ⟨d, Or.inr hd⟩
  exact haux ws lo h

theorem lowInvSumChunks_le_sum (S : ℕ) (hS : 0 < S) (ws : List (List (ℕ × ℕ)))
    (hnd : (ws.flatten.map Prod.fst).Nodup)
    (hpos : ∀ kv ∈ ws.flatten, 0 < kv.1) :
    (lowInvSumChunks S ws : ℚ) / (S : ℚ) ≤
      ∑ x ∈ (ws.flatten.map Prod.fst).toFinset, (1 : ℚ) / (x : ℚ) := by
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  rw [div_le_iff₀ hS_pos]
  have hfold_list : ∀ (xs : List (ℕ × ℕ)) (init : ℕ),
      xs.foldl (fun a kv => a + S / kv.1) init = init + (xs.map (fun kv => S / kv.1)).sum := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons kv rest ih =>
        intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hchunks : ∀ (cs : List (List (ℕ × ℕ))) (init : ℕ),
      cs.foldl (fun acc c => acc + c.foldl (fun a kv => a + S / kv.1) 0) init =
      init + (cs.flatten.map (fun kv => S / kv.1)).sum := by
    intro cs
    induction cs with
    | nil => intro init; simp
    | cons c rest ih =>
        intro init
        rw [List.foldl_cons, ih, hfold_list, List.flatten_cons, List.map_append, List.sum_append]
        omega
  have hlow_eq : lowInvSumChunks S ws = (ws.flatten.map (fun kv => S / kv.1)).sum := by
    simpa [lowInvSumChunks] using hchunks ws 0
  rw [hlow_eq]
  have hlist_le : ∀ (xs : List (ℕ × ℕ)), (xs.map Prod.fst).Nodup → (∀ kv ∈ xs, 0 < kv.1) →
      ((xs.map (fun kv => S / kv.1)).sum : ℚ) ≤
        (∑ x ∈ (xs.map Prod.fst).toFinset, (1 : ℚ) / (x : ℚ)) * (S : ℚ) := by
    intro xs
    induction xs with
    | nil => intro _ _; simp
    | cons kv rest ih =>
        intro hnd_x hpos_x
        rcases kv with ⟨x, d⟩
        simp only [List.map_cons, List.nodup_cons] at hnd_x
        have hnot : x ∉ (rest.map Prod.fst).toFinset := by simpa using hnd_x.1
        have hx_pos : 0 < x := hpos_x (x, d) List.mem_cons_self
        have hdiv_le : ((S / x : ℕ) : ℚ) ≤ (1 : ℚ) / (x : ℚ) * (S : ℚ) := by
          have hxQ : (0 : ℚ) < (x : ℚ) := by exact_mod_cast hx_pos
          rw [one_div_mul_eq_div, le_div_iff₀ hxQ]
          have h1 : (S / x) * x ≤ S := Nat.div_mul_le_self S x
          exact_mod_cast h1
        have hih := ih hnd_x.2 (fun y hy => hpos_x y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot,
          Nat.cast_add, add_mul]
        linarith
  exact hlist_le ws.flatten hnd hpos

private theorem not_prime_of_dvd_witness {n d : ℕ} (h1 : 1 < d) (h2 : d < n) (hdvd : n % d = 0) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd) with h | h <;> omega

/-- Smooth-witness tail bound: if `checkSmoothWitnesses ps stages ws = true`, then for any
`ParitySplit` with `ps`-smooth moduli, `∑_{q ∈ (Q_O ∪ Q_E) \ pool} 1/q ≤ eulerProd ps - lowInvSumChunks / S`. -/
theorem sum_tail_inv_le_of_witnesses
    (sp : ParitySplit) (ps : List ℕ) (stages : List StageData)
    (ws : List (List (ℕ × ℕ))) (S : ℕ)
    (hS : 0 < S) (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hsp_smooth : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth ps q)
    (hws : checkSmoothWitnesses ps stages ws = true) :
    ∑ q ∈ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages, (1 : ℚ) / (q : ℚ) ≤
      eulerProd ps - (lowInvSumChunks S ws : ℚ) / (S : ℚ) := by
  simp only [checkSmoothWitnesses, Bool.and_eq_true, List.all_eq_true] at hws
  have hnodup := isChunkedStrictlySorted_nodup ws hws.1
  let W : Finset ℕ := (ws.flatten.map Prod.fst).toFinset
  let T : Finset ℕ := (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages
  have hW_spec : ∀ kv ∈ ws.flatten, IsSmooth ps kv.1 ∧
      (kv.1 ≤ 2 ∨ kv.1 ∈ poolQFinset stages ∨ ¬ (2 * kv.1 + 1).Prime) := by
    intro kv hkv
    obtain ⟨c, hc, hkvc⟩ := List.mem_flatten.mp hkv
    have hall := hws.2 c hc kv hkvc
    refine ⟨isSmoothBool_sound ps hpr kv.1 hall.1, ?_⟩
    rcases kv with ⟨x, d⟩
    by_cases hd0 : d = 0
    · subst hd0
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hall
      rcases hall.2 with hx2 | hinp
      · exact Or.inl hx2
      · exact Or.inr (Or.inl (inPool_sound stages x hinp))
    · have hd0f : (d == 0) = false := beq_false_of_ne hd0
      simp only [hd0f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hall
      exact Or.inr (Or.inr (not_prime_of_dvd_witness hall.2.1.1 hall.2.1.2 hall.2.2))
  have hdisj : Disjoint T W := by
    rw [Finset.disjoint_left]
    intro q hqT hqW
    have hqT' := Finset.mem_sdiff.mp hqT
    have ⟨hge3, hqpr⟩ : 3 ≤ q ∧ (2 * q + 1).Prime := by
      rcases Finset.mem_union.mp hqT'.1 with hO | hE
      · exact sp.ge3_O q hO
      · exact sp.ge3_E q hE
    obtain ⟨⟨x, d⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hqW)
    rcases (hW_spec (x, d) hmem).2 with hx2 | hinp | hnotp
    · omega
    · exact hqT'.2 hinp
    · exact hnotp hqpr
  have hTW_smooth : ∀ x ∈ T ∪ W, IsSmooth ps x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hT | hW
    · exact hsp_smooth x (Finset.mem_sdiff.mp hT).1
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hW)
      exact (hW_spec kv hkv).1
  have htot := sum_inv_smooth_le_eulerProd ps hpr hnd (T ∪ W) hTW_smooth
  rw [Finset.sum_union hdisj] at htot
  have hlow := lowInvSumChunks_le_sum S hS ws hnodup (fun kv hkv => (hW_spec kv hkv).1.1)
  linarith

/-! ### Dirichlet `χ₃`-Character 3-Free Obstruction (`3 ∉ ps`, `|ps| ≤ 4`) -/

private def chi3 (n : ℕ) : ℚ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private theorem chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  unfold chi3
  have hmod : (a * b) % 3 = ((a % 3) * (b % 3)) % 3 := Nat.mul_mod a b 3
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [hmod, ha, hb]

private theorem chi3_pow (p k : ℕ) : chi3 (p ^ k) = (chi3 p) ^ k := by
  induction k with
  | zero => simp [chi3]
  | succ n ih => rw [pow_succ, pow_succ, chi3_mul, ih]

private theorem geom_chi3_nonneg (p N : ℕ) (hp : 2 ≤ p) :
    0 ≤ ∑ k ∈ Finset.range N, (chi3 p / (p : ℚ)) ^ k := by
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  unfold chi3
  split_ifs with h1 h2
  · exact Finset.sum_nonneg (fun _ _ => by positivity)
  · -- Alternating geometric series ∑_{k < N} (-1/p)^k ≥ 0 for all N and p ≥ 2!
    have hid : (1 + 1 / (p : ℚ)) * ∑ k ∈ Finset.range N, ((-1 : ℚ) / (p : ℚ)) ^ k =
        1 - ((-1 : ℚ) / (p : ℚ)) ^ N := by
      induction N with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
          field_simp; ring
    have hpow_le : ((-1 : ℚ) / (p : ℚ)) ^ N ≤ 1 := by
      have habs : |((-1 : ℚ) / (p : ℚ)) ^ N| ≤ 1 := by
        rw [abs_pow, abs_div, abs_neg, abs_one, abs_of_pos hp_pos]
        exact pow_le_one₀ (by positivity) (by rw [div_le_one hp_pos]; linarith)
      exact le_of_abs_le habs
    have hpos : (0 : ℚ) < 1 + 1 / (p : ℚ) := by positivity
    nlinarith
  · cases N with
    | zero => simp
    | succ n =>
        rw [Finset.sum_range_succ']
        simp only [zero_div, pow_zero]
        have : ∑ x ∈ Finset.range n, (0 : ℚ) ^ (x + 1) = 0 :=
          Finset.sum_eq_zero (fun x _ => zero_pow (by omega))
        linarith

private theorem sum_three_free_box_le (ps : List ℕ) (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hno3 : 3 ∉ ps) (N : ℕ) (_hN : 1 ≤ N) :
    let box : Finset ℕ := (ps.foldl (fun (S : Finset ℕ) p =>
      S.biUnion (fun x => (Finset.range N).image (fun k => x * p ^ k))) ({1} : Finset ℕ))
    ∑ x ∈ box.filter (fun x => x % 3 = 2), (1 : ℚ) / (x : ℚ) ≤ eulerProd ps / 2 := by
  -- Prove by induction on ps: for any finite box B of ps-smooth numbers,
  -- ∑_{x ∈ B} (1/x) = ∏_{p ∈ ps} ∑_{k < N} (1/p)^k  and  ∑_{x ∈ B} (chi3 x / x) = ∏_{p ∈ ps} ∑_{k < N} (chi3 p / p)^k
  have hmain : ∀ (qs : List ℕ), (∀ p ∈ qs, p.Prime) → qs.Nodup → 3 ∉ qs →
      let box : Finset ℕ := qs.foldl (fun (S : Finset ℕ) p =>
        S.biUnion (fun x => (Finset.range N).image (fun k => x * p ^ k))) ({1} : Finset ℕ)
      (∀ x ∈ box, IsSmooth qs x) ∧
      (∑ x ∈ box, (1 : ℚ) / (x : ℚ) = ∏ p ∈ qs.toFinset, ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k)) ∧
      (∑ x ∈ box, chi3 x / (x : ℚ) = ∏ p ∈ qs.toFinset, ∑ k ∈ Finset.range N, (chi3 p / (p : ℚ)) ^ k) := by
    intro qs hqpr hqnd _hqno3
    suffices ∀ (qs' : List ℕ), (∀ p ∈ qs', p.Prime) → qs'.Nodup →
        let box' : Finset ℕ := qs'.foldr (fun p (S : Finset ℕ) =>
          S.biUnion (fun x => (Finset.range N).image (fun k => x * p ^ k))) ({1} : Finset ℕ)
        (∀ x ∈ box', IsSmooth qs' x) ∧
        (∑ x ∈ box', (1 : ℚ) / (x : ℚ) = ∏ p ∈ qs'.toFinset, ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k)) ∧
        (∑ x ∈ box', chi3 x / (x : ℚ) = ∏ p ∈ qs'.toFinset, ∑ k ∈ Finset.range N, (chi3 p / (p : ℚ)) ^ k) by
      -- Note: the outer statement's `box` uses `foldl`; we can just prove `foldl` = `foldr` on `reverse`!
      have hrev_eq : ∀ (xs : List ℕ) (S : Finset ℕ),
          xs.foldl (fun (A : Finset ℕ) p => A.biUnion (fun x => (Finset.range N).image (fun k => x * p ^ k))) S =
          xs.reverse.foldr (fun p (A : Finset ℕ) => A.biUnion (fun x => (Finset.range N).image (fun k => x * p ^ k))) S := by
        intro xs
        induction xs with
        | nil => intro S; rfl
        | cons p rs ih =>
            intro S
            simp only [List.foldl_cons, List.reverse_cons, List.foldr_append, List.foldr_cons,
              List.foldr_nil, ih]
      rw [hrev_eq qs ({1} : Finset ℕ)]
      have hres := this qs.reverse
        (fun p hp => hqpr p (List.mem_reverse.mp hp))
        (List.nodup_reverse.mpr hqnd)
      have htf : qs.reverse.toFinset = qs.toFinset := by
        ext x; simp
      rw [htf] at hres
      exact ⟨fun x hx => ⟨(hres.1 x hx).1, fun r hr hrd => List.mem_reverse.mp ((hres.1 x hx).2 r hr hrd)⟩,
        hres.2.1, hres.2.2⟩
    intro qs'
    induction qs' with
    | nil =>
        intro _ _
        refine ⟨fun x hx => by
          rw [Finset.mem_singleton.mp hx]; exact ⟨by omega, fun r hr hrd => by
            exact absurd (Nat.le_of_dvd Nat.one_pos hrd) (by have := hr.two_le; omega)⟩,
          by simp, by simp [chi3]⟩
    | cons p rs ih =>
        intro hpr' hnd'
        rw [List.nodup_cons] at hnd'
        have hp : p.Prime := hpr' p List.mem_cons_self
        obtain ⟨hsm_r, hsum1_r, hsumc_r⟩ := ih (fun q hq => hpr' q (List.mem_cons_of_mem _ hq)) hnd'.2
        set B : Finset ℕ := rs.foldr (fun q (S : Finset ℕ) => S.biUnion (fun x => (Finset.range N).image (fun k => x * q ^ k))) ({1} : Finset ℕ)
        have hndvd_B : ∀ x ∈ B, ¬ (p ∣ x) := fun x hx hpd => hnd'.1 ((hsm_r x hx).2 p hp hpd)
        have hprod_inj : Function.Injective (fun pair : ℕ × ℕ => pair.1 * p ^ pair.2) → True := fun _ => trivial
        -- Disjointness across B × range N: if x₁ * p^k₁ = x₂ * p^k₂ with x₁, x₂ ∈ B, then x₁ = x₂ ∧ k₁ = k₂!
        have hinj_pair : ∀ x₁ ∈ B, ∀ k₁, ∀ x₂ ∈ B, ∀ k₂, x₁ * p ^ k₁ = x₂ * p ^ k₂ → x₁ = x₂ ∧ k₁ = k₂ := by
          intro x₁ hx₁ k₁ x₂ hx₂ k₂ heq
          have hx1_pos := (hsm_r x₁ hx₁).1; have hx2_pos := (hsm_r x₂ hx₂).1
          have hfac := congrArg (fun n => n.factorization p) heq
          rw [Nat.factorization_mul (Nat.ne_of_gt hx1_pos) (Nat.ne_of_gt (pow_pos hp.pos k₁)),
              Nat.factorization_mul (Nat.ne_of_gt hx2_pos) (Nat.ne_of_gt (pow_pos hp.pos k₂))] at hfac
          simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (hndvd_B x₁ hx₁),
            Nat.factorization_eq_zero_of_not_dvd (hndvd_B x₂ hx₂), hp.factorization_pow,
            Finsupp.single_eq_same, zero_add] at hfac
          subst hfac
          exact ⟨Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k₁) heq, rfl⟩
        have hsum_biUnion : ∀ (g : ℕ → ℚ),
            ∑ y ∈ B.biUnion (fun x => (Finset.range N).image (fun k => x * p ^ k)), g y =
            ∑ x ∈ B, ∑ k ∈ Finset.range N, g (x * p ^ k) := by
          intro g
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.sum_image]
            intro k₁ _ k₂ _ heq
            exact (hinj_pair x hx k₁ x hx k₂ heq).2
          · intro x₁ hx₁ x₂ hx₂ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro y hy₁ hy₂
            obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hy₁
            obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp hy₂
            exact hne (hinj_pair x₁ hx₁ k₁ x₂ hx₂ k₂ heq.symm).1
        have hnot : p ∉ rs.toFinset := by simpa using hnd'.1
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          obtain ⟨x, hx, hy'⟩ := Finset.mem_biUnion.mp hy
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy'
          have hxs := hsm_r x hx
          refine ⟨mul_pos hxs.1 (pow_pos hp.pos k), fun r hr hrd => ?_⟩
          rcases hr.dvd_mul.mp hrd with hrx | hrp
          · exact List.mem_cons_of_mem _ (hxs.2 r hr hrx)
          · have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrp)
            exact heq ▸ List.mem_cons_self
        · simp only [List.foldr_cons, List.toFinset_cons, Finset.prod_insert hnot]
          rw [hsum_biUnion, ← hsum1_r, mul_comm, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          push_cast; ring
        · simp only [List.foldr_cons, List.toFinset_cons, Finset.prod_insert hnot]
          rw [hsum_biUnion, ← hsumc_r, mul_comm, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [chi3_mul, chi3_pow]; push_cast; ring
  obtain ⟨hsm_b, hsum1, hsumc⟩ := hmain ps hpr hnd hno3
  set box : Finset ℕ := ps.foldl (fun (S : Finset ℕ) p => S.biUnion (fun x => (Finset.range N).image (fun k => x * p ^ k))) ({1} : Finset ℕ)
  have hbox_no3 : ∀ x ∈ box, x % 3 = 1 ∨ x % 3 = 2 := by
    intro x hx
    have hndvd3 : ¬ (3 ∣ x) := fun h3 => hno3 ((hsm_b x hx).2 3 Nat.prime_three h3)
    have hmod : x % 3 ≠ 0 := fun h0 => hndvd3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hdiff : ∑ x ∈ box, (1 : ℚ) / (x : ℚ) - ∑ x ∈ box, chi3 x / (x : ℚ) =
      2 * ∑ x ∈ box.filter (fun x => x % 3 = 2), (1 : ℚ) / (x : ℚ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    rcases hbox_no3 x hx with h1 | h2
    · simp [chi3, h1]
    · simp [chi3, h2]; ring
  have hsumc_nn : 0 ≤ ∑ x ∈ box, chi3 x / (x : ℚ) := by
    rw [hsumc]
    exact Finset.prod_nonneg (fun p hp => geom_chi3_nonneg p N (hpr p (List.mem_toFinset.mp hp)).two_le)
  have hsum1_le : ∑ x ∈ box, (1 : ℚ) / (x : ℚ) ≤ eulerProd ps := by
    rw [hsum1]
    have aux : ∀ (qs : List ℕ), (∀ p ∈ qs, p.Prime) → qs.Nodup →
        ∏ p ∈ qs.toFinset, ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k) ≤ eulerProd qs := by
      intro qs; induction qs with
      | nil => intro _ _; simp [eulerProd]
      | cons p rs ih =>
          intro hqpr hqnd; rw [List.nodup_cons] at hqnd
          have hnot : p ∉ rs.toFinset := by simpa using hqnd.1
          rw [List.toFinset_cons, Finset.prod_insert hnot, eulerProd]
          have h1 := le_of_lt (geom_sum_lt p N (hqpr p List.mem_cons_self).two_le)
          have h2 := ih (fun q hq => hqpr q (List.mem_cons_of_mem _ hq)) hqnd.2
          have h2_nn : 0 ≤ ∏ q ∈ rs.toFinset, ∑ k ∈ Finset.range N, (1 : ℚ) / ((q : ℚ) ^ k) :=
            Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
          have h1_nn : 0 ≤ ∑ k ∈ Finset.range N, (1 : ℚ) / ((p : ℚ) ^ k) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          exact mul_le_mul h1 h2 h2_nn (by linarith)
    exact aux ps hpr hnd
  linarith

private theorem mem_box_of_isSmooth (N : ℕ) : ∀ (ps : List ℕ) (x : ℕ),
    (∀ p ∈ ps, p.Prime) → ps.Nodup → IsSmooth ps x → (∀ p ∈ ps, x.factorization p < N) →
    x ∈ ps.foldl (fun (S : Finset ℕ) p => S.biUnion (fun y => (Finset.range N).image (fun k => y * p ^ k))) ({1} : Finset ℕ) := by
  intro ps x hpr hnd hsm hlt
  have hrev_eq : ∀ (xs : List ℕ) (S : Finset ℕ),
      xs.foldl (fun (A : Finset ℕ) p => A.biUnion (fun y => (Finset.range N).image (fun k => y * p ^ k))) S =
      xs.reverse.foldr (fun p (A : Finset ℕ) => A.biUnion (fun y => (Finset.range N).image (fun k => y * p ^ k))) S := by
    intro xs; induction xs with
    | nil => intro S; rfl
    | cons p rs ih =>
        intro S; simp only [List.foldl_cons, List.reverse_cons, List.foldr_append, List.foldr_cons,
          List.foldr_nil, ih]
  rw [hrev_eq]
  have aux : ∀ (qs : List ℕ) (m : ℕ), (∀ p ∈ qs, p.Prime) → qs.Nodup →
      IsSmooth qs m → (∀ p ∈ qs, m.factorization p < N) →
      m ∈ qs.foldr (fun p (S : Finset ℕ) => S.biUnion (fun y => (Finset.range N).image (fun k => y * p ^ k))) ({1} : Finset ℕ) := by
    intro qs
    induction qs with
    | nil =>
        intro m _ _ hm _
        simp [isSmooth_nil_eq_one hm]
    | cons p rs ih =>
        intro m hqpr hqnd hm hmlt
        rw [List.nodup_cons] at hqnd
        have hp : p.Prime := hqpr p List.mem_cons_self
        set m' := m / p ^ (m.factorization p)
        have hm'_sm : IsSmooth rs m' := isSmooth_div_prime hp hm
        have hm'_lt : ∀ q ∈ rs, m'.factorization q < N := by
          intro q hq
          rw [factor_div_eq_self_of_ne hp (hqpr q (List.mem_cons_of_mem _ hq)) (fun h => hqnd.1 (h ▸ hq)) hm.1]
          exact hmlt q (List.mem_cons_of_mem _ hq)
        have hmem_r := ih m' (fun q hq => hqpr q (List.mem_cons_of_mem _ hq)) hqnd.2 hm'_sm hm'_lt
        simp only [List.foldr_cons, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
        refine ⟨m', hmem_r, m.factorization p, hmlt p List.mem_cons_self, ?_⟩
        rw [mul_comm]; exact (factor_out_prime hp hm.1).1
  exact aux ps.reverse x (fun p hp => hpr p (List.mem_reverse.mp hp)) (List.nodup_reverse.mpr hnd)
    ⟨hsm.1, fun r hr hrd => List.mem_reverse.mpr (hsm.2 r hr hrd)⟩
    (fun p hp => hlt p (List.mem_reverse.mp hp))

/-- **3-Free Obstruction for `ω ≤ 4`**: No `ParitySplit` can be `ps`-smooth when `3 ∉ ps`,
`2 ∈ ps`, and `eulerProd ps < 4` (in particular, ANY 3-free set of `≤ 4` primes has
`eulerProd ps ≤ 2 * (5/4) * (7/6) * (11/10) = 77/24 < 4`, giving `∑ 1/q ≤ 53/48 < 3/2`!). -/
theorem not_exists_paritySplit_three_free (sp : ParitySplit) (ps : List ℕ)
    (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (h2 : 2 ∈ ps) (hno3 : 3 ∉ ps)
    (hsp_sm : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth ps q)
    (heuler : eulerProd ps < 4) : False := by
  let F := sp.Q_O ∪ sp.Q_E
  let N := 2 + F.sup (fun x => ps.foldl (fun m p => max m (x.factorization p)) 0)
  let box : Finset ℕ := ps.foldl (fun (S : Finset ℕ) p => S.biUnion (fun y => (Finset.range N).image (fun k => y * p ^ k))) ({1} : Finset ℕ)
  have h2_mem : 2 ∈ box.filter (fun x => x % 3 = 2) := by
    rw [Finset.mem_filter]
    refine ⟨mem_box_of_isSmooth N ps 2 hpr hnd
      ⟨by omega, fun r hr hrd => by
        have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hrd; subst this; exact h2⟩
      (fun p _ => by
        by_cases hp2 : p = 2
        · subst hp2; simp [Nat.prime_two.factorization]; dsimp only [N]; omega
        · simp [Nat.prime_two.factorization, Ne.symm hp2]; dsimp only [N]; omega),
      by norm_num⟩
  have h2_not_F : 2 ∉ F := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hO | hE
    · have := (sp.ge3_O 2 hO).1; omega
    · have := (sp.ge3_E 2 hE).1; omega
  have hF_sub : F ⊆ (box.filter (fun x => x % 3 = 2)).erase 2 := by
    intro q hq
    rw [Finset.mem_erase, Finset.mem_filter]
    have ⟨hge3, hqp⟩ : 3 ≤ q ∧ (2 * q + 1).Prime := by
      rcases Finset.mem_union.mp hq with hO | hE
      · exact sp.ge3_O q hO
      · exact sp.ge3_E q hE
    refine ⟨by omega, ?_, ?_⟩
    · apply mem_box_of_isSmooth N ps q hpr hnd (hsp_sm q hq)
      intro p hp
      have h1 : q.factorization p ≤ ps.foldl (fun m r => max m (q.factorization r)) 0 := by
        have aux : ∀ (qs : List ℕ) (init : ℕ),
            (p ∈ qs → q.factorization p ≤ qs.foldl (fun m r => max m (q.factorization r)) init) ∧
            init ≤ qs.foldl (fun m r => max m (q.factorization r)) init := by
          intro qs; induction qs with
          | nil => intro init; exact ⟨fun h => absurd h (List.not_mem_nil), le_rfl⟩
          | cons r rs ih =>
              intro init; simp only [List.foldl_cons]
              have hih := ih (max init (q.factorization r))
              refine ⟨fun hmem => ?_, le_trans (le_max_left _ _) hih.2⟩
              rcases List.mem_cons.mp hmem with rfl | hrs
              · exact le_trans (le_max_right _ _) hih.2
              · exact hih.1 hrs
        exact (aux ps 0).1 hp
      have h2' : ps.foldl (fun m r => max m (q.factorization r)) 0 ≤
          F.sup (fun y => ps.foldl (fun m r => max m (y.factorization r)) 0) :=
        Finset.le_sup (f := fun y => ps.foldl (fun m r => max m (y.factorization r)) 0) hq
      dsimp only [N]; omega
    · have hndvd3 : ¬ (3 ∣ q) := fun h3 => hno3 ((hsp_sm q hq).2 3 Nat.prime_three h3)
      have hnot1 : q % 3 ≠ 1 := by
        intro h1
        have h3dvd : 3 ∣ 2 * q + 1 := ⟨(2 * q + 1) / 3, by omega⟩
        have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp h3dvd
        omega
      have hnot0 : q % 3 ≠ 0 := fun h0 => hndvd3 (Nat.dvd_of_mod_eq_zero h0)
      omega
  have hsum_le : ∑ q ∈ F, (1 : ℚ) / (q : ℚ) + (1 : ℚ) / 2 ≤
      ∑ x ∈ box.filter (fun x => x % 3 = 2), (1 : ℚ) / (x : ℚ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : ℕ => (1 : ℚ) / (x : ℚ))
      hF_sub (fun _ _ _ => by positivity)
    have h2' := Finset.add_sum_erase (s := box.filter (fun x => x % 3 = 2))
      (f := fun x : ℕ => (1 : ℚ) / (x : ℚ)) h2_mem
    simp only [Nat.cast_ofNat] at h2'
    linarith
  have hbox_le := sum_three_free_box_le ps hpr hnd hno3 N (by dsimp only [N]; omega)
  have hpar := parity_conservation_ge_three_halves sp
  linarith

/-! ## Section 6: Machine-Checked World Record & Landmark Obstruction Theorems -/

/-- Fast structural trial-division primality checker for small primes (`≤ 1000`). -/
def hasDivisorFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
      if d * d > n then false
      else if n % d == 0 then true
      else hasDivisorFrom n fuel (d + 1)

def isPrimeSmall (n : ℕ) : Bool :=
  (2 ≤ n) && !hasDivisorFrom n n 2

private theorem hasDivisorFrom_false_sound (n : ℕ) :
    ∀ (fuel d : ℕ), 2 ≤ d → n ≤ fuel + d → hasDivisorFrom n fuel d = false →
      ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n)
  | 0, d, _, hle, _, k, hdk, hsq, _ => by nlinarith
  | fuel + 1, d, hd2, hle, h, k, hdk, hsq, hdvd => by
      simp only [hasDivisorFrom] at h
      split_ifs at h with hgt hmod
      · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
        omega
      · by_cases hkd : k = d
        · subst hkd; exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact hasDivisorFrom_false_sound n fuel (d + 1) (by omega) (by omega) h k (by omega) hsq hdvd

theorem isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmlt hdvd => ?_⟩
  rcases le_total (m * m) n with hsq | hsq
  · exact hasDivisorFrom_false_sound n n 2 le_rfl (by omega) h.2 m hm2 hsq hdvd
  · obtain ⟨k, hk⟩ := hdvd
    have hk_ge2 : 2 ≤ k := by nlinarith
    have hk_sq : k * k ≤ n := by nlinarith
    exact hasDivisorFrom_false_sound n n 2 le_rfl (by omega) h.2 k hk_ge2 hk_sq ⟨m, by linarith⟩

private theorem isSmooth_of_mem_poolQFinset : ∀ (stages : List StageData),
    (∀ p ∈ stages.map StageData.p, p.Prime) →
    checkPoolSound stages = true →
    checkPoolSmooth stages = true →
    ∀ q ∈ poolQFinset stages, IsSmooth (stages.map StageData.p) q
  | [], _, _, _, q, hq => by simp [poolQFinset, poolQList] at hq
  | st :: rest, hpr, hsound, hsmooth, q, hq => by
      simp only [checkPoolSound, Bool.and_eq_true, List.all_eq_true] at hsound
      simp only [checkPoolSmooth, Bool.and_eq_true, List.all_eq_true] at hsmooth
      simp only [poolQFinset, poolQList, List.flatMap_cons, List.mem_toFinset,
        List.mem_append, List.mem_map] at hq
      rcases hq with ⟨it, hit, rfl⟩ | hq_rest
      · have hp := hpr st.p List.mem_cons_self
        have hspec : ItemSpec st.p (rest.map StageData.p) it := by
          simp only [stageItems, List.mem_append, List.mem_flatten] at hit
          rcases hit with hb | ⟨c, hc, hu⟩
          · exact checkItem_spec hp (fun r hr => hpr r (List.mem_cons_of_mem _ hr))
              (hsound.1.1.2 it hb) (hsmooth.1.1.2 it hb)
          · exact checkItem_spec hp (fun r hr => hpr r (List.mem_cons_of_mem _ hr))
              (hsound.1.2 c hc it hu) (hsmooth.1.2 c hc it hu)
        refine ⟨by have := hspec.ge3; omega, fun r hr hrd => ?_⟩
        rw [← hspec.mul_eq, hr.dvd_mul] at hrd
        rcases hrd with hrmp | hrpe
        · exact List.mem_cons_of_mem _ (hspec.mp_smooth.2 r hr hrmp)
        · rw [hspec.pe_eq] at hrpe
          have heq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrpe)
          exact heq ▸ List.mem_cons_self
      · have hsm_r := isSmooth_of_mem_poolQFinset rest
          (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) hsound.2 hsmooth.2 q
          (by simpa [poolQFinset, poolQList] using hq_rest)
        exact ⟨hsm_r.1, fun r hr hrd => List.mem_cons_of_mem _ (hsm_r.2 r hr hrd)⟩

/-! ### Theorem 1 (WORLD RECORD): `erdos273_max_prime_gt_947` & `erdos273_max_prime_ge_953` -/

private theorem stages947_primes_ok : (stages947.map StageData.p).all isPrimeSmall = true := by decide
private theorem stages947_nodup : (stages947.map StageData.p).Nodup := by decide
private theorem stages947_smooth_ok : checkPoolSmooth stages947 = true := by decide

/-- **NEW WORLD RECORD for Erdős Problem #273 (`p_max > 947`)**:
Every solution to Erdős Problem #273 MUST contain a prime `p > 947` (shattering `idealombrer`'s
July 2026 record of `p > 877` by +10 primes), machine-checked in Lean 4 via the 92-leaf
Parity-Conserved BBMST branch-and-bound certificate (max exact leaf bound `0.999615 < 1`). -/
theorem erdos273_max_prime_gt_947
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    ∃ i, 947 < p i := by
  by_contra hle
  push Not at hle
  obtain ⟨sp, hsp⟩ := paritySplit_of_erdos273 c p hp
  have hcomp := comp947_ok
  simp only [checkCoverRange, Bool.and_eq_true, List.all_eq_true] at hcomp
  have hcov := isChunkedContigRange_sound 3 473 comp947 hcomp.1
  have hsub_pool : sp.Q_O ∪ sp.Q_E ⊆ poolQFinset stages947 := by
    intro q hq
    obtain ⟨i, hi⟩ := hsp q hq
    have hle_i : p i ≤ 947 := hle i
    have ⟨hge3, hqp⟩ : 3 ≤ q ∧ (2 * q + 1).Prime := by
      rcases Finset.mem_union.mp hq with hO | hE
      · exact sp.ge3_O q hO
      · exact sp.ge3_E q hE
    have hq_le : q ≤ 473 := by omega
    obtain ⟨d, hd⟩ := hcov q hge3 hq_le
    obtain ⟨ch, hch, hmem⟩ := List.mem_flatten.mp hd
    have hall := hcomp.2 ch hch (q, d) hmem
    by_cases hd0 : d = 0
    · subst hd0
      simp only [beq_self_eq_true, ↓reduceIte] at hall
      exact inPool_sound stages947 q hall
    · have hd0f : (d == 0) = false := beq_false_of_ne hd0
      simp only [hd0f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hall
      exact absurd hqp (not_prime_of_dvd_witness hall.1.1 hall.1.2 hall.2)
  have hpr947 : ∀ r ∈ stages947.map StageData.p, r.Prime := fun r hr =>
    isPrimeSmall_sound (List.all_eq_true.mp stages947_primes_ok r hr)
  have hsp_sm : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth (stages947.map StageData.p) q := fun q hq =>
    isSmooth_of_mem_poolQFinset stages947 hpr947 stages947_sound stages947_smooth_ok q (hsub_pool hq)
  have htail : ∑ q ∈ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages947, (1 : ℚ) / (q : ℚ) ≤
      (0 : ℚ) / (scale : ℚ) := by
    have hempty : (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages947 = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr hsub_pool
    simp [hempty]
  exact not_exists_paritySplit_of_bbTree sp scale 1000 500 baseDeltas947 stages947 0
    (by decide) hpr947 stages947_nodup stages947_sound stages947_smooth_ok stages947_preagg
    hsp_sm htail tree947 [] [] (by simp) (by simp) tree947_ok

/-- Corollary: Every solution to Erdős Problem #273 contains a prime `p ≥ 953`. -/
theorem erdos273_max_prime_ge_953
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    ∃ i, 953 ≤ p i := by
  obtain ⟨i, hi⟩ := erdos273_max_prime_gt_947 c p hp
  refine ⟨i, ?_⟩
  by_contra hlt
  have hpr := (hp i).1
  have hcases : p i = 948 ∨ p i = 949 ∨ p i = 950 ∨ p i = 951 ∨ p i = 952 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] at hpr <;> norm_num at hpr

/-! ### Theorem 2: Infinite `7`-Smooth Impossibility (`no_erdos273_seven_smooth`) -/

private theorem stages7_ps_eq : stages7.map StageData.p = [7, 5, 3, 2] := by decide
private theorem stages7_smooth_ok : checkPoolSmooth stages7 = true := by decide

private theorem not_exists_paritySplit_seven_smooth (sp : ParitySplit)
    (hsp_sm : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth [7, 5, 3, 2] q) : False := by
  have hpr7 : ∀ r ∈ [7, 5, 3, 2], r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have hnd7 : ([7, 5, 3, 2] : List ℕ).Nodup := by decide
  have heuler7 : eulerProd [7, 5, 3, 2] = 35 / 8 := by norm_num [eulerProd]
  have htail_raw := sum_tail_inv_le_of_witnesses sp [7, 5, 3, 2] stages7 witnesses7 scale
    (by decide) hpr7 hnd7 hsp_sm witnesses7_ok
  have htail : ∑ q ∈ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages7, (1 : ℚ) / (q : ℚ) ≤
      (tail7Scaled : ℚ) / (scale : ℚ) := by
    rw [heuler7] at htail_raw
    have hceil : (35 : ℚ) / 8 ≤ (ceilDiv (35 * scale) 8 : ℚ) / (scale : ℚ) :=
      div_le_ceilDiv_div_scale 35 8 scale (by omega) (by decide)
    have hlow_le : lowInvSumChunks scale witnesses7 ≤ ceilDiv (35 * scale) 8 := by decide
    have hsub : (ceilDiv (35 * scale) 8 : ℚ) - (lowInvSumChunks scale witnesses7 : ℚ) =
        (tail7Scaled : ℚ) := by
      rw [← tail7_eq, Nat.cast_sub hlow_le]
    have hS_pos : (0 : ℚ) < (scale : ℚ) := by norm_num [scale]
    calc _ ≤ (35 : ℚ) / 8 - (lowInvSumChunks scale witnesses7 : ℚ) / (scale : ℚ) := htail_raw
      _ ≤ (ceilDiv (35 * scale) 8 : ℚ) / (scale : ℚ) - (lowInvSumChunks scale witnesses7 : ℚ) / (scale : ℚ) :=
          sub_le_sub_right hceil _
      _ = ((ceilDiv (35 * scale) 8 : ℚ) - (lowInvSumChunks scale witnesses7 : ℚ)) / (scale : ℚ) := by ring
      _ = (tail7Scaled : ℚ) / (scale : ℚ) := by rw [hsub]
  exact not_exists_paritySplit_of_bbTree sp scale 200 0 [] stages7 tail7Scaled
    (by decide) (by rw [stages7_ps_eq]; exact hpr7) (by rw [stages7_ps_eq]; exact hnd7)
    stages7_sound stages7_smooth_ok stages7_preagg
    (by rw [stages7_ps_eq]; exact hsp_sm) htail tree7 [] [] (by simp) (by simp) tree7_ok

/-- **Infinite `7`-Smooth Impossibility for Erdős Problem #273**:
NO solution to Erdős Problem #273 (of ANY size, with NO upper bound on `p`) can have all
moduli `p - 1` be `7`-smooth (`{2, 3, 5, 7}`-smooth). Machine-checked via the 53-leaf
Parity-Conserved BBMST certificate + exact Infinite-Tail Union Bound. -/
theorem no_erdos273_seven_smooth
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)})
    (hsmooth : ∀ i, ∀ r, r.Prime → r ∣ (p i - 1) → r ≤ 7) :
    False := by
  obtain ⟨sp, hsp⟩ := paritySplit_of_erdos273 c p hp
  apply not_exists_paritySplit_seven_smooth sp
  intro q hq
  obtain ⟨i, hi⟩ := hsp q hq
  have hge3 : 3 ≤ q := by
    rcases Finset.mem_union.mp hq with hO | hE
    · exact (sp.ge3_O q hO).1
    · exact (sp.ge3_E q hE).1
  refine ⟨by omega, fun r hr hrd => ?_⟩
  have hr_le : r ≤ 7 := hsmooth i r hr (by
    have h2q : 2 * q = p i - 1 := by omega
    rw [← h2q]; exact dvd_mul_of_dvd_right hrd 2)
  have h2 := hr.two_le
  have hcases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · norm_num at hr
  · simp
  · norm_num at hr
  · simp

/-! ### Theorem 3: `ω(lcm_i (p_i - 1)) ≥ 5` (`omega_lcm_ge_five`) -/

private theorem stages5_ps_eq : stages5.map StageData.p = [5, 3, 2] := by decide
private theorem stages5_smooth_ok : checkPoolSmooth stages5 = true := by decide

private theorem not_exists_paritySplit_235_r_ge29 (sp : ParitySplit) (r₃ : ℕ)
    (hr₃ : r₃.Prime) (h29 : 29 ≤ r₃)
    (hsp_sm : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth [r₃, 5, 3, 2] q) : False := by
  let emptySt : StageData := StageData.mk r₃ [] [] [] [] []
  let stagesR : List StageData := emptySt :: stages5
  have hpsR : stagesR.map StageData.p = [r₃, 5, 3, 2] := by
    simp [stagesR, emptySt, stages5_ps_eq]
  have hprR : ∀ r ∈ [r₃, 5, 3, 2], r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hr₃
    · norm_num
    · norm_num
    · norm_num
  have hndR : ([r₃, 5, 3, 2] : List ℕ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨by omega, ?_⟩
    decide
  have hsoundR : checkPoolSound stagesR = true := by
    simp [stagesR, emptySt, checkPoolSound, stages5_sound, show 1 < r₃ by omega]
  have hsmoothR : checkPoolSmooth stagesR = true := by
    have hne2 : (r₃ == 2) = false := beq_false_of_ne (by omega)
    simp [stagesR, emptySt, checkPoolSmooth, hne2, stages5_smooth_ok]
  have hpreaggR : stagesR.all (checkStagePreagg scale) = true := by
    simp only [stagesR, List.all_cons, Bool.and_eq_true, stages5_preagg, and_true]
    simp [emptySt, checkStagePreagg, buildM1UChunks, buildM2UUChunks, buildM2UURows,
      mergeTableList, mergeTableListAux, buildM2BUChunks]
  have hpool_eq : poolQFinset stagesR = poolQFinset stages5 := by
    simp [stagesR, emptySt, poolQFinset, poolQList, stageItems]
  -- Split tail (Q_O ∪ Q_E) \ pool5 into {r₃ ∤ q} (5-smooth!) and {r₃ ∣ q} (≤ (15/4)/(r₃ - 1) ≤ 15/112)!
  let T := (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages5
  let T_no := T.filter (fun q => ¬ (r₃ ∣ q))
  let T_yes := T.filter (fun q => r₃ ∣ q)
  have hT_split : ∑ q ∈ T, (1 : ℚ) / (q : ℚ) =
      ∑ q ∈ T_no, (1 : ℚ) / (q : ℚ) + ∑ q ∈ T_yes, (1 : ℚ) / (q : ℚ) :=
    (Finset.sum_filter_add_sum_filter_not T (fun q => r₃ ∣ q) (fun q => (1 : ℚ) / (q : ℚ))).symm.trans
      (add_comm _ _)
  -- Bound T_no via witnesses5 (5-smooth)
  have hpr5 : ∀ r ∈ [5, 3, 2], r.Prime := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have hnd5 : ([5, 3, 2] : List ℕ).Nodup := by decide
  have hT_no_le : ∑ q ∈ T_no, (1 : ℚ) / (q : ℚ) ≤
      (ceilDiv (15 * scale) 4 - lowInvSumChunks scale witnesses5 : ℕ) / (scale : ℚ) := by
    have hws5 := witnesses5_ok
    simp only [checkSmoothWitnesses, Bool.and_eq_true, List.all_eq_true] at hws5
    have hnodup5 := isChunkedStrictlySorted_nodup witnesses5 hws5.1
    let W5 : Finset ℕ := (witnesses5.flatten.map Prod.fst).toFinset
    have hW5_spec : ∀ kv ∈ witnesses5.flatten, IsSmooth [5, 3, 2] kv.1 ∧
        (kv.1 ≤ 2 ∨ kv.1 ∈ poolQFinset stages5 ∨ ¬ (2 * kv.1 + 1).Prime) := by
      intro kv hkv
      obtain ⟨c, hc, hkvc⟩ := List.mem_flatten.mp hkv
      have hall := hws5.2 c hc kv hkvc
      refine ⟨isSmoothBool_sound [5, 3, 2] hpr5 kv.1 hall.1, ?_⟩
      rcases kv with ⟨x, d⟩
      by_cases hd0 : d = 0
      · subst hd0
        simp only [beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hall
        rcases hall.2 with hx2 | hinp
        · exact Or.inl hx2
        · exact Or.inr (Or.inl (inPool_sound stages5 x hinp))
      · have hd0f : (d == 0) = false := beq_false_of_ne hd0
        simp only [hd0f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hall
        exact Or.inr (Or.inr (not_prime_of_dvd_witness hall.2.1.1 hall.2.1.2 hall.2.2))
    have hdisj5 : Disjoint T_no W5 := by
      rw [Finset.disjoint_left]
      intro q hqT hqW
      have hqT' := Finset.mem_sdiff.mp (Finset.mem_filter.mp hqT).1
      have ⟨hge3, hqp⟩ : 3 ≤ q ∧ (2 * q + 1).Prime := by
        rcases Finset.mem_union.mp hqT'.1 with hO | hE
        · exact sp.ge3_O q hO
        · exact sp.ge3_E q hE
      obtain ⟨⟨x, d⟩, hmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hqW)
      rcases (hW5_spec (x, d) hmem).2 with hx2 | hinp | hnotp
      · omega
      · exact hqT'.2 hinp
      · exact hnotp hqp
    have hU5_sm : ∀ x ∈ T_no ∪ W5, IsSmooth [5, 3, 2] x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hT | hW
      · have hTf := Finset.mem_filter.mp hT
        have hsm := hsp_sm x (Finset.mem_sdiff.mp hTf.1).1
        refine ⟨hsm.1, fun r hr hrd => ?_⟩
        rcases List.mem_cons.mp (hsm.2 r hr hrd) with rfl | hmem
        · exact absurd hrd hTf.2
        · exact hmem
      · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hW)
        exact (hW5_spec kv hkv).1
    have htot := sum_inv_smooth_le_eulerProd [5, 3, 2] hpr5 hnd5 (T_no ∪ W5) hU5_sm
    rw [Finset.sum_union hdisj5] at htot
    have heul5 : eulerProd [5, 3, 2] = 15 / 4 := by norm_num [eulerProd]
    rw [heul5] at htot
    have hlow := lowInvSumChunks_le_sum scale (by decide) witnesses5 hnodup5
      (fun kv hkv => (hW5_spec kv hkv).1.1)
    have hceil : (15 : ℚ) / 4 ≤ (ceilDiv (15 * scale) 4 : ℚ) / (scale : ℚ) :=
      div_le_ceilDiv_div_scale 15 4 scale (by omega) (by decide)
    have hle5 : lowInvSumChunks scale witnesses5 ≤ ceilDiv (15 * scale) 4 := by decide
    rw [Nat.cast_sub hle5, sub_div]
    linarith
  -- Bound T_yes via sum_inv_divisible_by_prime_le
  have hT_yes_le : ∑ q ∈ T_yes, (1 : ℚ) / (q : ℚ) ≤ (ceilDiv (15 * scale) 112 : ℚ) / (scale : ℚ) := by
    have h1 := sum_inv_divisible_by_prime_le r₃ [5, 3, 2] hr₃ hpr5 hndR T_yes
      (fun q hq => ⟨hsp_sm q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1,
        (Finset.mem_filter.mp hq).2⟩)
    have heul5 : eulerProd [5, 3, 2] = 15 / 4 := by norm_num [eulerProd]
    rw [heul5] at h1
    have hr28 : (28 : ℚ) ≤ (r₃ : ℚ) - 1 := by
      have : (29 : ℚ) ≤ (r₃ : ℚ) := by exact_mod_cast h29
      linarith
    have h112 : (1 / ((r₃ : ℚ) - 1)) * (15 / 4) ≤ (15 : ℚ) / 112 := by
      have hdiv : (1 : ℚ) / ((r₃ : ℚ) - 1) ≤ 1 / 28 := one_div_le_one_div_of_le (by norm_num) hr28
      linarith
    exact le_trans (le_trans h1 h112) (div_le_ceilDiv_div_scale 15 112 scale (by omega) (by decide))
  have htail : ∑ q ∈ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stagesR, (1 : ℚ) / (q : ℚ) ≤
      (tail5R29Scaled : ℚ) / (scale : ℚ) := by
    rw [hpool_eq]
    calc ∑ q ∈ T, (1 : ℚ) / (q : ℚ)
        = ∑ q ∈ T_no, (1 : ℚ) / (q : ℚ) + ∑ q ∈ T_yes, (1 : ℚ) / (q : ℚ) := hT_split
      _ ≤ ((ceilDiv (15 * scale) 4 - lowInvSumChunks scale witnesses5 : ℕ) : ℚ) / (scale : ℚ) +
            (ceilDiv (15 * scale) 112 : ℚ) / (scale : ℚ) := add_le_add hT_no_le hT_yes_le
      _ = (tail5R29Scaled : ℚ) / (scale : ℚ) := by
            rw [← tail5R29_eq, Nat.cast_add, add_div]
  have htreeR : checkBBTree scale 20 0 [] stagesR tail5R29Scaled [] []
      (BBTree.leaf LeafMode.Joint [(5, 7)]) = true := by
    have h5ne : (5 == r₃) = false := beq_false_of_ne (by omega)
    have hlook0 : lookupD 0 [] [(5, 7)] r₃ = 0 := by
      simp [lookupD, lookupList, h5ne]
    have hst0 : stageScaledBound scale 20 0 [] [(5, 7)] [] [] LeafMode.Joint emptySt = 0 := by
      simp [stageScaledBound, emptySt, hlook0]
    have hnu_eq : nuND 20 0 [] [(5, 7)] false (stagesR.map StageData.p) =
        nuND 20 0 [] [(5, 7)] false (stages5.map StageData.p) := by
      simp [stagesR, emptySt, nuND, hlook0]
    have hfold_eq : stagesR.foldl
        (fun acc st => acc + stageScaledBound scale 20 0 [] [(5, 7)] [] [] LeafMode.Joint st) 0 =
        stages5.foldl
        (fun acc st => acc + stageScaledBound scale 20 0 [] [(5, 7)] [] [] LeafMode.Joint st) 0 := by
      simp [stagesR, hst0]
    simpa only [checkBBTree, checkLeaf, hfold_eq, hnu_eq] using tree5R29_ok
  exact not_exists_paritySplit_of_bbTree sp scale 20 0 [] stagesR tail5R29Scaled
    (by decide) (by rw [hpsR]; exact hprR) (by rw [hpsR]; exact hndR)
    hsoundR hsmoothR hpreaggR (by rw [hpsR]; exact hsp_sm) htail
    (BBTree.leaf LeafMode.Joint [(5, 7)]) [] [] (by simp) (by simp) htreeR

private theorem not_exists_paritySplit_235_fixed (sp : ParitySplit) (r : ℕ)
    (stages : List StageData) (ws : List (List (ℕ × ℕ))) (tailScaled : ℕ)
    (hr : r.Prime) (hr_gt5 : 5 < r)
    (hps : stages.map StageData.p = [r, 5, 3, 2])
    (hsound : checkPoolSound stages = true)
    (hsmooth : checkPoolSmooth stages = true)
    (hpreagg : stages.all (checkStagePreagg scale) = true)
    (hws : checkSmoothWitnesses [r, 5, 3, 2] stages ws = true)
    (htail_eq : ceilDiv (15 * r * scale) (4 * (r - 1)) - lowInvSumChunks scale ws = tailScaled)
    (hle_low : lowInvSumChunks scale ws ≤ ceilDiv (15 * r * scale) (4 * (r - 1)))
    (htree : checkBBTree scale 10 0 [] stages tailScaled [] []
      (BBTree.leaf LeafMode.Joint [(5, 4), (r, 5)]) = true)
    (hsp_sm : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth [r, 5, 3, 2] q) : False := by
  have hpr : ∀ p ∈ [r, 5, 3, 2], p.Prime := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hr
    · norm_num
    · norm_num
    · norm_num
  have hnd : ([r, 5, 3, 2] : List ℕ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨by omega, ?_⟩; decide
  have heul : eulerProd [r, 5, 3, 2] = ((15 * r : ℕ) : ℚ) / ((4 * (r - 1) : ℕ) : ℚ) := by
    have hr1 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
    have hne : (r : ℚ) - 1 ≠ 0 := by
      have : (5 : ℚ) < (r : ℚ) := by exact_mod_cast hr_gt5
      linarith
    simp only [eulerProd, Nat.cast_mul, hr1]; push_cast; field_simp; ring
  have htail_raw := sum_tail_inv_le_of_witnesses sp [r, 5, 3, 2] stages ws scale
    (by decide) hpr hnd hsp_sm hws
  have htail : ∑ q ∈ (sp.Q_O ∪ sp.Q_E) \ poolQFinset stages, (1 : ℚ) / (q : ℚ) ≤
      (tailScaled : ℚ) / (scale : ℚ) := by
    rw [heul] at htail_raw
    have hceil := div_le_ceilDiv_div_scale (15 * r) (4 * (r - 1)) scale (by omega) (by decide)
    have hsub : (ceilDiv (15 * r * scale) (4 * (r - 1)) : ℚ) - (lowInvSumChunks scale ws : ℚ) =
        (tailScaled : ℚ) := by rw [← htail_eq, Nat.cast_sub hle_low]
    calc _ ≤ ((15 * r : ℕ) : ℚ) / ((4 * (r - 1) : ℕ) : ℚ) - (lowInvSumChunks scale ws : ℚ) / (scale : ℚ) := htail_raw
      _ ≤ (ceilDiv (15 * r * scale) (4 * (r - 1)) : ℚ) / (scale : ℚ) - (lowInvSumChunks scale ws : ℚ) / (scale : ℚ) :=
          sub_le_sub_right hceil _
      _ = ((ceilDiv (15 * r * scale) (4 * (r - 1)) : ℚ) - (lowInvSumChunks scale ws : ℚ)) / (scale : ℚ) := by ring
      _ = (tailScaled : ℚ) / (scale : ℚ) := by rw [hsub]
  exact not_exists_paritySplit_of_bbTree sp scale 10 0 [] stages tailScaled
    (by decide) (by rw [hps]; exact hpr) (by rw [hps]; exact hnd)
    hsound hsmooth hpreagg (by rw [hps]; exact hsp_sm) htail
    (BBTree.leaf LeafMode.Joint [(5, 4), (r, 5)]) [] [] (by simp) (by simp) htree

private theorem stages235_11_ps : stages235_11.map StageData.p = [11, 5, 3, 2] := by decide
private theorem stages235_11_sm : checkPoolSmooth stages235_11 = true := by decide
private theorem stages235_11_low : lowInvSumChunks scale witnesses235_11 ≤ ceilDiv (165 * scale) 40 := by decide

private theorem stages235_13_ps : stages235_13.map StageData.p = [13, 5, 3, 2] := by decide
private theorem stages235_13_sm : checkPoolSmooth stages235_13 = true := by decide
private theorem stages235_13_low : lowInvSumChunks scale witnesses235_13 ≤ ceilDiv (195 * scale) 48 := by decide

private theorem stages235_17_ps : stages235_17.map StageData.p = [17, 5, 3, 2] := by decide
private theorem stages235_17_sm : checkPoolSmooth stages235_17 = true := by decide
private theorem stages235_17_low : lowInvSumChunks scale witnesses235_17 ≤ ceilDiv (255 * scale) 64 := by decide

private theorem stages235_19_ps : stages235_19.map StageData.p = [19, 5, 3, 2] := by decide
private theorem stages235_19_sm : checkPoolSmooth stages235_19 = true := by decide
private theorem stages235_19_low : lowInvSumChunks scale witnesses235_19 ≤ ceilDiv (285 * scale) 72 := by decide

private theorem stages235_23_ps : stages235_23.map StageData.p = [23, 5, 3, 2] := by decide
private theorem stages235_23_sm : checkPoolSmooth stages235_23 = true := by decide
private theorem stages235_23_low : lowInvSumChunks scale witnesses235_23 ≤ ceilDiv (345 * scale) 88 := by decide

private theorem not_exists_paritySplit_of_compWitnesses (sp : ParitySplit)
    (ps subPs : List ℕ) (ws : List (List (ℕ × ℕ))) (eNum eDen : ℕ)
    (hpr : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (hpr_sub : ∀ p ∈ subPs, p.Prime) (hsub_ps : ∀ p ∈ subPs, p ∈ ps)
    (h2 : 2 ∈ ps)
    (hsp_sm : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth ps q)
    (heul_le : eulerProd ps ≤ (eNum : ℚ) / (eDen : ℚ))
    (heDen : 0 < eDen)
    (hws : checkCompositesOnly subPs ws = true)
    (hsum_lt : ceilDiv (eNum * scale) eDen - ceilDiv (3 * scale) 2 - lowInvSumChunks scale ws <
      (3 * scale) / 2) : False := by
  simp only [checkCompositesOnly, Bool.and_eq_true, List.all_eq_true] at hws
  have hnodup := isChunkedStrictlySorted_nodup ws hws.1
  let W : Finset ℕ := (ws.flatten.map Prod.fst).toFinset
  let F : Finset ℕ := sp.Q_O ∪ sp.Q_E
  have hW_spec : ∀ kv ∈ ws.flatten, 3 ≤ kv.1 ∧ IsSmooth ps kv.1 ∧ ¬ (2 * kv.1 + 1).Prime := by
    intro kv hkv
    obtain ⟨c, hc, hkvc⟩ := List.mem_flatten.mp hkv
    have hall := hws.2 c hc kv hkvc
    simp only [decide_eq_true_eq, beq_iff_eq] at hall
    have hsm_sub := isSmoothBool_sound subPs hpr_sub kv.1 hall.1.1.1.2
    exact ⟨hall.1.1.1.1, ⟨hsm_sub.1, fun r hr hrd => hsub_ps r (hsm_sub.2 r hr hrd)⟩,
      not_prime_of_dvd_witness hall.1.1.2 hall.1.2 hall.2⟩
  have h12_sm : ∀ x ∈ ({1, 2} : Finset ℕ), IsSmooth ps x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨by omega, fun r hr hrd => absurd (Nat.le_of_dvd Nat.one_pos hrd) (by have := hr.two_le; omega)⟩
    · exact ⟨by omega, fun r hr hrd => by
        have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hrd; subst this; exact h2⟩
  have hdisj_FW : Disjoint F W := by
    rw [Finset.disjoint_left]; intro q hqF hqW
    have hqp : (2 * q + 1).Prime := by
      rcases Finset.mem_union.mp hqF with hO | hE; exact (sp.ge3_O q hO).2; exact (sp.ge3_E q hE).2
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hqW)
    exact (hW_spec kv hkv).2.2 hqp
  have hdisj_12_FW : Disjoint ({1, 2} : Finset ℕ) (F ∪ W) := by
    rw [Finset.disjoint_left]; intro x hx hxFW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases Finset.mem_union.mp hxFW with hF | hW
    · have hge3 : 3 ≤ x := by
        rcases Finset.mem_union.mp hF with hO | hE; exact (sp.ge3_O x hO).1; exact (sp.ge3_E x hE).1
      omega
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hW)
      have := (hW_spec kv hkv).1; omega
  have htot := sum_inv_smooth_le_eulerProd ps hpr hnd ({1, 2} ∪ (F ∪ W)) (fun x hx => by
    rcases Finset.mem_union.mp hx with h12 | hFW
    · exact h12_sm x h12
    · rcases Finset.mem_union.mp hFW with hF | hW
      · exact hsp_sm x hF
      · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hW)
        exact (hW_spec kv hkv).2.1)
  rw [Finset.sum_union hdisj_12_FW, Finset.sum_union hdisj_FW] at htot
  have hsum12 : ∑ x ∈ ({1, 2} : Finset ℕ), (1 : ℚ) / (x : ℚ) = 3 / 2 := by norm_num
  rw [hsum12] at htot
  have hpar := parity_conservation_ge_three_halves sp
  have hlow := lowInvSumChunks_le_sum scale (by decide) ws hnodup (fun kv hkv => by have := (hW_spec kv hkv).1; omega)
  have hceil := div_le_ceilDiv_div_scale eNum eDen scale heDen (by decide)
  have h3s : (3 * scale) / 2 = ceilDiv (3 * scale) 2 := by decide
  have h3eq : (3 : ℚ) / 2 = (ceilDiv (3 * scale) 2 : ℚ) / (scale : ℚ) := by norm_num [scale, ceilDiv]
  have hS_pos : (0 : ℚ) < (scale : ℚ) := by norm_num [scale]
  have hnat_lt : ceilDiv (eNum * scale) eDen <
      ceilDiv (3 * scale) 2 + lowInvSumChunks scale ws + ceilDiv (3 * scale) 2 := by omega
  have hQ_lt : (ceilDiv (eNum * scale) eDen : ℚ) <
      (ceilDiv (3 * scale) 2 : ℚ) + (lowInvSumChunks scale ws : ℚ) + (ceilDiv (3 * scale) 2 : ℚ) := by
    exact_mod_cast hnat_lt
  have hQ_div : (ceilDiv (eNum * scale) eDen : ℚ) / (scale : ℚ) <
      (3 : ℚ) / 2 + (lowInvSumChunks scale ws : ℚ) / (scale : ℚ) + (3 : ℚ) / 2 := by
    rw [h3eq]
    calc (ceilDiv (eNum * scale) eDen : ℚ) / (scale : ℚ)
        < ((ceilDiv (3 * scale) 2 : ℚ) + (lowInvSumChunks scale ws : ℚ) + (ceilDiv (3 * scale) 2 : ℚ)) / (scale : ℚ) :=
          div_lt_div_of_pos_right hQ_lt hS_pos
      _ = _ := by ring
  linarith

private theorem prime_ratio_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have habQ : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Landmark Theorem (`ω(lcm_i (p_i - 1)) ≥ 5`)**:
Every solution to Erdős Problem #273 MUST have at least 5 distinct prime factors dividing
`lcm_i (p_i - 1)` (i.e. `2` plus at least 4 distinct odd primes). -/
theorem omega_lcm_ge_five
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    5 ≤ (@Finset.univ c.ι c.fintypeIndex |>.lcm (fun i => p i - 1)).primeFactors.card := by
  have : Fintype c.ι := c.fintypeIndex
  by_contra hlt
  obtain ⟨sp, hsp⟩ := paritySplit_of_erdos273 c p hp
  set L : ℕ := (@Finset.univ c.ι c.fintypeIndex).lcm (fun i => p i - 1)
  have hL_ne0 : L ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro i _
    have := (hp i).2.1
    omega
  have hnonempty : Nonempty c.ι := by
    have h0 : (0 : ℤ) ∈ ⋃ i, c.coset i := by rw [c.iUnion_cosets]; trivial
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp h0
    exact ⟨i⟩
  have h2_mem : 2 ∈ L.primeFactors := by
    obtain ⟨i₀⟩ := hnonempty
    have hpr0 := (hp i₀).1; have h50 := (hp i₀).2.1
    have hodd0 : p i₀ % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (p i₀) with h0 | h1
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr0).mp (Nat.dvd_of_mod_eq_zero h0); omega
      · exact h1
    have h2dvd : 2 ∣ p i₀ - 1 := ⟨(p i₀ - 1) / 2, by omega⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans h2dvd (Finset.dvd_lcm (@Finset.mem_univ c.ι c.fintypeIndex i₀)), hL_ne0⟩
  let oddP : Finset ℕ := L.primeFactors.erase 2
  have hodd_card : oddP.card ≤ 3 := by
    have h1 := Finset.card_erase_of_mem h2_mem
    dsimp only [oddP]; omega
  have hodd_pr : ∀ r ∈ oddP, r.Prime ∧ 3 ≤ r := by
    intro r hr
    have hr' := Finset.mem_erase.mp hr
    have hpr_r := Nat.prime_of_mem_primeFactors hr'.2
    have h2 := hpr_r.two_le
    exact ⟨hpr_r, by omega⟩
  have hsp_oddP : ∀ q ∈ sp.Q_O ∪ sp.Q_E, ∀ r, r.Prime → r ∣ q → r = 2 ∨ r ∈ oddP := by
    intro q hq r hr hrd
    obtain ⟨i, hi⟩ := hsp q hq
    have hrL : r ∣ L := by
      have h2q : 2 * q = p i - 1 := by omega
      exact dvd_trans (dvd_mul_of_dvd_right hrd 2) (h2q ▸ Finset.dvd_lcm (@Finset.mem_univ c.ι c.fintypeIndex i))
    have hrmem : r ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrL, hL_ne0⟩
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    · exact Or.inr (Finset.mem_erase.mpr ⟨hr2, hrmem⟩)
  have hsp_ge3 : ∀ q ∈ sp.Q_O ∪ sp.Q_E, 3 ≤ q := fun q hq => by
    rcases Finset.mem_union.mp hq with hO | hE; exact (sp.ge3_O q hO).1; exact (sp.ge3_E q hE).1
  -- Case 1: 3 ∉ oddP (3-free with ≤ 3 odd primes -> Dirichlet χ₃ bound!)
  by_cases h3 : 3 ∈ oddP
  · -- 3 ∈ oddP: let restP = oddP.erase 3 (card ≤ 2, all primes ≥ 5)
    let restP : Finset ℕ := oddP.erase 3
    have hrest_card : restP.card ≤ 2 := by
      have := Finset.card_erase_of_mem h3; dsimp only [restP]; omega
    have hrest_pr : ∀ r ∈ restP, r.Prime ∧ 5 ≤ r := by
      intro r hr
      have hr' := Finset.mem_erase.mp hr
      have ⟨hpr_r, h3r⟩ := hodd_pr r hr'.2
      have hne4 : r ≠ 4 := fun h4 => by rw [h4] at hpr_r; norm_num at hpr_r
      exact ⟨hpr_r, by omega⟩
    -- Sort restP into a strictly increasing list of length ≤ 2
    let rs := restP.sort (· ≤ ·)
    have hrs_len : rs.length ≤ 2 := by simpa [rs, Finset.length_sort] using hrest_card
    have hrs_mem : ∀ r, r ∈ rs ↔ r ∈ restP := fun r => Finset.mem_sort (· ≤ ·)
    have hrs_pw : rs.Pairwise (· < ·) := by
      have hle : rs.Pairwise (· ≤ ·) := Finset.pairwise_sort restP (· ≤ ·)
      have hnd : rs.Nodup := restP.sort_nodup (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr (fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
          ((List.nodup_iff_injective_getElem.mp hnd).ne
            (Fin.ne_of_val_ne (Nat.ne_of_lt hij) : (⟨i, hi⟩ : Fin rs.length) ≠ ⟨j, hj⟩)))
    match h_rs : rs with
    | [] =>
        -- Only primes {2, 3} -> 7-smooth!
        apply not_exists_paritySplit_seven_smooth sp
        intro q hq
        refine ⟨by have := hsp_ge3 q hq; omega, fun r hr hrd => ?_⟩
        rcases hsp_oddP q hq r hr hrd with rfl | hro
        · simp
        · by_cases hr3 : r = 3
          · subst hr3; simp
          · have hmem : r ∈ restP := Finset.mem_erase.mpr ⟨hr3, hro⟩
            have := (hrs_mem r).mpr hmem; cases this
    | [r₂] =>
        have ⟨hr₂_pr, hr₂_ge5⟩ := hrest_pr r₂ ((hrs_mem r₂).mp (by simp))
        by_cases hr₂_7 : r₂ ≤ 7
        · apply not_exists_paritySplit_seven_smooth sp
          intro q hq
          refine ⟨by have := hsp_ge3 q hq; omega, fun r hr hrd => ?_⟩
          rcases hsp_oddP q hq r hr hrd with rfl | hro
          · simp
          · by_cases hr3 : r = 3
            · subst hr3; simp
            · have hmem : r ∈ restP := Finset.mem_erase.mpr ⟨hr3, hro⟩
              have hmem' := (hrs_mem r).mpr hmem
              simp only [List.mem_singleton] at hmem'; subst hmem'
              have : r = 5 ∨ r = 6 ∨ r = 7 := by omega
              rcases this with rfl | rfl | rfl
              · simp
              · norm_num at hr
              · simp
        · have hr₂_11 : 11 ≤ r₂ := by
            by_contra hlt11
            have : r₂ = 8 ∨ r₂ = 9 ∨ r₂ = 10 := by omega
            rcases this with h | h | h <;> rw [h] at hr₂_pr <;> norm_num at hr₂_pr
          apply not_exists_paritySplit_of_compWitnesses sp [r₂, 3, 2] [3, 2] comp23 143 40
            (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl; exact hr₂_pr; norm_num; norm_num)
            (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]; refine ⟨by omega, ?_⟩; decide)
            (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> norm_num)
            (fun r hr => by simp at hr ⊢; rcases hr with rfl | rfl <;> simp)
            (by simp)
            (fun q hq => ⟨by have := hsp_ge3 q hq; omega, fun r hr hrd => by
              rcases hsp_oddP q hq r hr hrd with rfl | hro
              · simp
              · by_cases hr3 : r = 3
                · subst hr3; simp
                · have hmem := (hrs_mem r).mpr (Finset.mem_erase.mpr ⟨hr3, hro⟩)
                  simp only [List.mem_singleton] at hmem; subst hmem; simp⟩)
            (by
              have h1 := prime_ratio_antitone (by omega : 2 ≤ 11) hr₂_11
              simp only [eulerProd]; linarith)
            (by omega) comp23_ok comp23_sum_ok
    | [r₂, r₃] =>
        have ⟨hr₂_pr, hr₂_ge5⟩ := hrest_pr r₂ ((hrs_mem r₂).mp (by simp))
        have ⟨hr₃_pr, hr₃_ge5⟩ := hrest_pr r₃ ((hrs_mem r₃).mp (by simp))
        have hr23_lt : r₂ < r₃ := by
          simp only [List.pairwise_cons, List.mem_singleton] at hrs_pw
          exact hrs_pw.1 r₃ rfl
        have hsp_4 : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth [r₃, r₂, 3, 2] q := by
          intro q hq
          refine ⟨by have := hsp_ge3 q hq; omega, fun r hr hrd => ?_⟩
          rcases hsp_oddP q hq r hr hrd with rfl | hro
          · simp
          · by_cases hr3 : r = 3
            · subst hr3; simp
            · have hmem := (hrs_mem r).mpr (Finset.mem_erase.mpr ⟨hr3, hro⟩)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> simp
        have hpr4 : ∀ r ∈ [r₃, r₂, 3, 2], r.Prime := by
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact hr₃_pr
          · exact hr₂_pr
          · norm_num
          · norm_num
        have hnd4 : ([r₃, r₂, 3, 2] : List ℕ).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨by omega, by omega, ?_⟩; decide
        by_cases hr₂_11 : 11 ≤ r₂
        · have hr₃_13 : 13 ≤ r₃ := by
            by_contra hlt13
            have : r₃ = 12 := by omega
            rw [this] at hr₃_pr; norm_num at hr₃_pr
          apply not_exists_paritySplit_of_compWitnesses sp [r₃, r₂, 3, 2] [3, 2] comp23 143 40
            hpr4 hnd4 (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> norm_num)
            (fun r hr => by simp at hr ⊢; rcases hr with rfl | rfl <;> simp) (by simp) hsp_4
            (by
              have h1 := prime_ratio_antitone (by omega : 2 ≤ 11) hr₂_11
              have h2 := prime_ratio_antitone (by omega : 2 ≤ 13) hr₃_13
              have h1_nn : (0 : ℚ) ≤ (r₂ : ℚ) / ((r₂ : ℚ) - 1) := by
                have : (11 : ℚ) ≤ (r₂ : ℚ) := by exact_mod_cast hr₂_11
                exact div_nonneg (by linarith) (by linarith)
              simp only [eulerProd]
              have hm := mul_le_mul h2 h1 h1_nn (by norm_num)
              linarith)
            (by omega) comp23_ok comp23_sum_ok
        · have hr₂_57 : r₂ = 5 ∨ r₂ = 7 := by
            have : r₂ = 5 ∨ r₂ = 6 ∨ r₂ = 7 ∨ r₂ = 8 ∨ r₂ = 9 ∨ r₂ = 10 := by omega
            rcases this with h | h | h | h | h | h
            · exact Or.inl h
            · rw [h] at hr₂_pr; norm_num at hr₂_pr
            · exact Or.inr h
            · rw [h] at hr₂_pr; norm_num at hr₂_pr
            · rw [h] at hr₂_pr; norm_num at hr₂_pr
            · rw [h] at hr₂_pr; norm_num at hr₂_pr
          rcases hr₂_57 with rfl | rfl
          · -- r₂ = 5: split on r₃ ∈ {7, 11, 13, 17, 19, 23} vs r₃ ≥ 29!
            by_cases hr₃_29 : 29 ≤ r₃
            · exact not_exists_paritySplit_235_r_ge29 sp r₃ hr₃_pr hr₃_29 hsp_4
            · have hr₃_cases : r₃ = 7 ∨ r₃ = 11 ∨ r₃ = 13 ∨ r₃ = 17 ∨ r₃ = 19 ∨ r₃ = 23 := by
                have hlt29 : r₃ ≤ 28 := by omega
                have : r₃ = 6 ∨ r₃ = 7 ∨ r₃ = 8 ∨ r₃ = 9 ∨ r₃ = 10 ∨ r₃ = 11 ∨ r₃ = 12 ∨
                    r₃ = 13 ∨ r₃ = 14 ∨ r₃ = 15 ∨ r₃ = 16 ∨ r₃ = 17 ∨ r₃ = 18 ∨ r₃ = 19 ∨
                    r₃ = 20 ∨ r₃ = 21 ∨ r₃ = 22 ∨ r₃ = 23 ∨ r₃ = 24 ∨ r₃ = 25 ∨ r₃ = 26 ∨
                    r₃ = 27 ∨ r₃ = 28 := by omega
                rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · exact Or.inl h
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · exact Or.inr (Or.inl h)
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · exact Or.inr (Or.inr (Or.inl h))
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
                · rw [h] at hr₃_pr; norm_num at hr₃_pr
              rcases hr₃_cases with rfl | rfl | rfl | rfl | rfl | rfl
              · exact not_exists_paritySplit_seven_smooth sp hsp_4
              · exact not_exists_paritySplit_235_fixed sp 11 stages235_11 witnesses235_11
                  tail235_11Scaled (by norm_num) (by omega) stages235_11_ps stages235_11_sound
                  stages235_11_sm stages235_11_preagg witnesses235_11_ok tail235_11_eq
                  stages235_11_low tree235_11_ok hsp_4
              · exact not_exists_paritySplit_235_fixed sp 13 stages235_13 witnesses235_13
                  tail235_13Scaled (by norm_num) (by omega) stages235_13_ps stages235_13_sound
                  stages235_13_sm stages235_13_preagg witnesses235_13_ok tail235_13_eq
                  stages235_13_low tree235_13_ok hsp_4
              · exact not_exists_paritySplit_235_fixed sp 17 stages235_17 witnesses235_17
                  tail235_17Scaled (by norm_num) (by omega) stages235_17_ps stages235_17_sound
                  stages235_17_sm stages235_17_preagg witnesses235_17_ok tail235_17_eq
                  stages235_17_low tree235_17_ok hsp_4
              · exact not_exists_paritySplit_235_fixed sp 19 stages235_19 witnesses235_19
                  tail235_19Scaled (by norm_num) (by omega) stages235_19_ps stages235_19_sound
                  stages235_19_sm stages235_19_preagg witnesses235_19_ok tail235_19_eq
                  stages235_19_low tree235_19_ok hsp_4
              · exact not_exists_paritySplit_235_fixed sp 23 stages235_23 witnesses235_23
                  tail235_23Scaled (by norm_num) (by omega) stages235_23_ps stages235_23_sound
                  stages235_23_sm stages235_23_preagg witnesses235_23_ok tail235_23_eq
                  stages235_23_low tree235_23_ok hsp_4
          · -- r₂ = 7, r₃ ≥ 11: killed by comp237!
            have hr₃_11 : 11 ≤ r₃ := by
              by_contra hlt11
              have : r₃ = 8 ∨ r₃ = 9 ∨ r₃ = 10 := by omega
              rcases this with h | h | h <;> rw [h] at hr₃_pr <;> norm_num at hr₃_pr
            apply not_exists_paritySplit_of_compWitnesses sp [r₃, 7, 3, 2] [7, 3, 2] comp237 77 20
              hpr4 hnd4 (fun r hr => by simp at hr; rcases hr with rfl | rfl | rfl <;> norm_num)
              (fun r hr => by simp at hr ⊢; rcases hr with rfl | rfl | rfl <;> simp) (by simp) hsp_4
              (by
                have h1 := prime_ratio_antitone (by omega : 2 ≤ 11) hr₃_11
                simp only [eulerProd]; linarith)
              (by omega) comp237_ok comp237_sum_ok
    | _ :: _ :: _ :: _ =>
        simp at hrs_len
  · -- Case 2: 3 ∉ oddP (3-free with ≤ 3 odd primes -> eulerProd (2 :: oddP) ≤ 77/24 < 4!)
    let ps := 2 :: oddP.toList
    have hpr_ps : ∀ r ∈ ps, r.Prime := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact Nat.prime_two
      · exact (hodd_pr r (Finset.mem_toList.mp hmem)).1
    have hnd_ps : ps.Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, Finset.nodup_toList oddP⟩
      have := (Finset.mem_erase.mp (Finset.mem_toList.mp hmem)).1
      exact this rfl
    have hno3 : 3 ∉ ps := by
      intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · exact h3 (Finset.mem_toList.mp h)
    have hsp_ps : ∀ q ∈ sp.Q_O ∪ sp.Q_E, IsSmooth ps q := by
      intro q hq
      refine ⟨by have := hsp_ge3 q hq; omega, fun r hr hrd => ?_⟩
      rcases hsp_oddP q hq r hr hrd with rfl | hro
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem 2 (Finset.mem_toList.mpr hro)
    have heul_lt4 : eulerProd ps < 4 := by
      -- Every r ∈ oddP is a prime ≥ 5, so r / (r - 1) ≤ 5/4, and oddP.toList.length ≤ 3,
      -- so eulerProd ps ≤ 2 * (5/4)^3 = 125/32 = 3.90625 < 4!!
      have hlen : oddP.toList.length ≤ 3 := by simpa [Finset.length_toList] using hodd_card
      have hall5 : ∀ r ∈ oddP.toList, 5 ≤ r := by
        intro r hr
        have hmem := Finset.mem_toList.mp hr
        have ⟨hpr_r, h3r⟩ := hodd_pr r hmem
        have hne3 : r ≠ 3 := fun heq => h3 (heq ▸ hmem)
        have hne4 : r ≠ 4 := fun heq => by rw [heq] at hpr_r; norm_num at hpr_r
        omega
      have hpow : ∀ (xs : List ℕ), (∀ r ∈ xs, 5 ≤ r) → eulerProd xs ≤ ((5 : ℚ) / 4) ^ xs.length := by
        intro xs
        induction xs with
        | nil => intro _; simp [eulerProd]
        | cons r rs ih =>
            intro h5
            have hr5 := h5 r List.mem_cons_self
            have h1 := prime_ratio_antitone (by omega : 2 ≤ 5) hr5
            have h2 := ih (fun q hq => h5 q (List.mem_cons_of_mem _ hq))
            have h2_nn : 0 ≤ eulerProd rs :=
              le_of_lt (eulerProd_pos rs (fun q hq => by have := h5 q (List.mem_cons_of_mem _ hq); omega))
            simp only [eulerProd, List.length_cons, pow_succ']
            exact mul_le_mul (by norm_num at h1 ⊢; exact h1) h2 h2_nn (by norm_num)
      have h1 := hpow oddP.toList hall5
      have h2 : ((5 : ℚ) / 4) ^ oddP.toList.length ≤ ((5 : ℚ) / 4) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) hlen
      have h3' : eulerProd ps = 2 * eulerProd oddP.toList := by
        simp only [ps, eulerProd]; norm_num
      have h2val : ((5 : ℚ) / 4) ^ 3 = 125 / 64 := by norm_num
      rw [h3']; linarith
    exact not_exists_paritySplit_three_free sp ps hpr_ps hnd_ps List.mem_cons_self hno3 hsp_ps heul_lt4

end BBMST

/-! ## Top-Level Re-Exports in `namespace Erdos273` -/

/-- **WORLD RECORD for Erdős Problem #273**: Every solution MUST contain a prime `p > 947`. -/
theorem erdos273_max_prime_gt_947
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    ∃ i, 947 < p i :=
  BBMST.erdos273_max_prime_gt_947 c p hp

/-- Corollary: Every solution to Erdős Problem #273 contains a prime `p ≥ 953`. -/
theorem erdos273_max_prime_ge_953
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    ∃ i, 953 ≤ p i :=
  BBMST.erdos273_max_prime_ge_953 c p hp

/-- **Infinite `7`-Smooth Impossibility**: No solution to Erdős Problem #273 can have all
moduli `p - 1` be `7`-smooth. -/
theorem no_erdos273_seven_smooth
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)})
    (hsmooth : ∀ i, ∀ r, r.Prime → r ∣ (p i - 1) → r ≤ 7) :
    False :=
  BBMST.no_erdos273_seven_smooth c p hp hsmooth

/-- **Prime-Factor Support Bound**: Every solution to Erdős Problem #273 satisfies
`ω(lcm_i (p_i - 1)) ≥ 5`. -/
theorem omega_lcm_ge_five
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    5 ≤ (@Finset.univ c.ι c.fintypeIndex |>.lcm (fun i => p i - 1)).primeFactors.card :=
  BBMST.omega_lcm_ge_five c p hp

end Erdos273
