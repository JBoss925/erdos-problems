module

public import Erdos195.Basic
public import Erdos195.UpperBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — Cross-Domain Langlands Bridge Theorems (Corridors II, III, IV, VI)

This module formalizes four clean, rock-solid cross-domain theorems from the Erdős #195
Living Knowledge Graph:

1. **Coset-Bias Contraction & Linear-Rank Equidistribution / Superlinear Blow-Up Dichotomy**
   (`additive-energy-self-similar-density-increment`, Corridor III):
   - `coset_bias_contraction_nat`: For every bijection `f : ℕ ≃ ℤ`, `q ≥ 1`, `c < q`, `c ≤ r`,
     and coset restriction `g` of `f` to `qℤ + c`:
     `rankGrowth g ((r - c) / q) + 1 ≤ coverPrefixCosetCount f q c r`.
   - `coset_bias_contraction_freq`: Any persistent mod-`q` downward bias `≤ (1 - δ)/q` along
     linear-rank windows strictly contracts the frequent linear-rank constant `C ↦ (1 - δ)C + ε`.
   - `linear_rank_equidistribution_or_blowup_dichotomy`: Exact three-way dichotomy between
     `Erdos195Answer 4`, universal superlinear blow-up (`T_f(r)/r → ∞`), and simultaneous
     mod-`q` equidistribution of near-extremal tight covering prefixes.

2. **Mirsky-Layer 4-AP-Freeness & 2D Poset Embedding**
   (`poset-dimension-erdos-szekeres-4ap`, Corridor VI):
   - `mirskyHeight f x` and `mirskyDepth f x`: Exact longest increasing/decreasing subsequence
     lengths ending at `x` in `f`.
   - `mirsky_pair_injective`: `x ↦ (mirskyHeight f x, mirskyDepth f x)` is injective on `ℤ`.
   - `mirskyHeight_layer_fourAPFree` & `mirskyDepth_layer_fourAPFree`: When `¬ HasMonotoneAP f 4`,
     every height layer `A_r = {x | mirskyHeight f x = r}` and every dual depth layer
     `B_s = {x | mirskyDepth f x = s}` is 4-AP-free as a subset of `ℤ`.

3. **2-adic Valuation Zig-Zag Dichotomy & 3-adic Selective Kill**
   (`padic-valuation-triangle-4ap`, Corridor IV):
   - `two_adic_ball_convex_no_3AP`: Any 2-adic ball-convex order on `ℤ` avoids monotone 3-APs.
   - `two_adic_valuation_zigzag_4AP` & `no_nonconst_monotone_v2_on_4AP`: On every 4-AP
     `(a, a+d, a+2d, a+3d)` (`d ≠ 0`), the 2-adic valuation tuple `(v₂(a), v₂(a+d), v₂(a+2d), v₂(a+3d))`
     is either constant, low–high–low–high, or high–low–high–low; hence no 4-AP ever has a
     non-constant monotone 2-adic valuation profile.
   - `three_adic_ball_convex_no_4AP` & `exists_three_adic_ball_convex_with_3AP`: Every 3-adic
     ball-convex strict order avoids monotone 4-APs, yet the 3-adic lexicographic order IS
     3-adic ball-convex and DOES contain the monotone 3-AP `(0, 1, 2)`.

4. **Scale-Invariant `3x ≺ 2x` Rigidity Theorem**
   (`scale-invariant-affine-semigroup-orders`, Corridor III):
   - `scaleInvariant_zero_min` & `scaleInvariant_orbit_strictMono`: Every `m`-scale-invariant
     bijection `f : ℕ ≃ ℤ` (`|m| ≥ 2`) has `0` as absolute minimum and `f.symm x < f.symm (m * x)`
     for all `x ≠ 0`.
   - `scaleInvariant_two_three_lt_two` & `scaleInvariant_two_pow_chain`: Every 2-scale-invariant
     4-AP-free bijection obeys `f.symm 0 < f.symm x < f.symm (2 * x)`, `f.symm (3 * x) < f.symm (2 * x)`,
     and `f.symm (3 ^ n * x) < f.symm (2 ^ n * x)` for all `x ≠ 0` and `n ≥ 1`.
-/

@[expose] public section

namespace Erdos195

/-! ## Section 1: Coset-Bias Contraction & Equidistribution / Blow-Up Dichotomy -/

/-- The covering prefix `P(f, r) = {f 0, ..., f (rankGrowth f r)}` of radius `r`. -/
def coverPrefix (f : ℕ ≃ ℤ) (r : ℕ) : Finset ℤ :=
  (Finset.range (rankGrowth f r + 1)).image f

theorem mem_coverPrefix_iff (f : ℕ ≃ ℤ) (r : ℕ) (x : ℤ) :
    x ∈ coverPrefix f r ↔ f.symm x ≤ rankGrowth f r := by
  unfold coverPrefix
  rw [Finset.mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [Finset.mem_range] at hn
    rw [f.symm_apply_apply]
    omega
  · intro hle
    exact ⟨f.symm x, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), f.apply_symm_apply x⟩

theorem card_coverPrefix (f : ℕ ≃ ℤ) (r : ℕ) :
    (coverPrefix f r).card = rankGrowth f r + 1 := by
  unfold coverPrefix
  rw [Finset.card_image_of_injective _ f.injective, Finset.card_range]

/-- Number of elements of the covering prefix `P(f, r)` in the residue class `c mod q`. -/
def coverPrefixCosetCount (f : ℕ ≃ ℤ) (q c r : ℕ) : ℕ :=
  ((coverPrefix f r).filter (fun x => x % (q : ℤ) = (c : ℤ))).card

/-- The residue-class counts in `P(f, r)` partition `P(f, r)` and sum to `rankGrowth f r + 1`. -/
theorem sum_coverPrefixCosetCount (f : ℕ ≃ ℤ) {q : ℕ} (hq : 0 < q) (r : ℕ) :
    ∑ c ∈ Finset.range q, coverPrefixCosetCount f q c r = rankGrowth f r + 1 := by
  have hsum :
      ∑ c ∈ Finset.range q,
        ((coverPrefix f r).filter (fun x => (x % (q : ℤ)).toNat = c)).card =
      (coverPrefix f r).card := by
    rw [← Finset.card_eq_sum_card_fiberwise]
    intro x _
    dsimp only
    rw [Finset.mem_coe, Finset.mem_range]
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hnn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (ne_of_gt hqZ)
    have hlt : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x hqZ
    omega
  rw [← card_coverPrefix f r, ← hsum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_range] at hc
  unfold coverPrefixCosetCount
  congr 1
  ext x
  simp only [Finset.mem_filter]
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hnn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (ne_of_gt hqZ)
  constructor <;> rintro ⟨hx, hmod⟩ <;> exact ⟨hx, by omega⟩

/-- **Exact Coset-Bias Contraction Lemma (Finite `ℕ` Form)**: For any bijection `f : ℕ ≃ ℤ`,
modulus `q ≥ 1`, residue `c < q`, radius `r ≥ c`, and coset restriction `g` of `f` to `qℤ + c`:
`rankGrowth g ((r - c) / q) + 1 ≤ #(P(f, r) ∩ (qℤ + c))`. -/
theorem coset_bias_contraction_nat {f g : ℕ ≃ ℤ} {q c r : ℕ}
    (hq : 0 < q) (hcq : c < q) (hcr : c ≤ r)
    (hiso : ∀ x y : ℤ, g.symm x < g.symm y ↔
      f.symm ((q : ℤ) * x + (c : ℤ)) < f.symm ((q : ℤ) * y + (c : ℤ))) :
    rankGrowth g ((r - c) / q) + 1 ≤ coverPrefixCosetCount f q c r := by
  set r' : ℕ := (r - c) / q
  set I : Finset ℤ := Finset.Icc (-(r' : ℤ)) (r' : ℤ)
  have hI_ne : I.Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by linarith [Nat.cast_nonneg (α := ℤ) r'], by exact_mod_cast Nat.zero_le r'⟩⟩
  obtain ⟨m₀, hm₀I, hm₀max⟩ := Finset.exists_max_image I (fun m => g.symm m) hI_ne
  have hrank_eq : rankGrowth g r' = g.symm m₀ := by
    apply le_antisymm
    · exact Finset.sup_le hm₀max
    · exact le_rankGrowth_of_mem_Icc g (Finset.mem_Icc.mp hm₀I)
  have hm₀_bd : -(r' : ℤ) ≤ m₀ ∧ m₀ ≤ (r' : ℤ) := Finset.mem_Icc.mp hm₀I
  have hqr_nat : q * r' ≤ r - c := Nat.mul_div_le (r - c) q
  have hqr_int : (q : ℤ) * (r' : ℤ) ≤ (r : ℤ) - (c : ℤ) := by omega
  have hqm₀_bd : -(r : ℤ) ≤ (q : ℤ) * m₀ + (c : ℤ) ∧ (q : ℤ) * m₀ + (c : ℤ) ≤ (r : ℤ) := by
    constructor <;> nlinarith
  have hm₀_rank : f.symm ((q : ℤ) * m₀ + (c : ℤ)) ≤ rankGrowth f r :=
    le_rankGrowth_of_mem_Icc f hqm₀_bd
  let φ : ℕ → ℤ := fun k => (q : ℤ) * g k + (c : ℤ)
  have hφ_inj : Function.Injective φ := by
    intro k₁ k₂ h
    have hqZ : (q : ℤ) ≠ 0 := by omega
    have h1 : (q : ℤ) * g k₁ = (q : ℤ) * g k₂ := add_right_cancel h
    exact g.injective (mul_left_cancel₀ hqZ h1)
  have hsub : (Finset.range (g.symm m₀ + 1)).image φ ⊆
      (coverPrefix f r).filter (fun x => x % (q : ℤ) = (c : ℤ)) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, mem_coverPrefix_iff]
    constructor
    · have hgk_le : g.symm (g k) ≤ g.symm m₀ := by
        rw [g.symm_apply_apply]
        omega
      rcases eq_or_lt_of_le hgk_le with heq | hlt
      · have hgm : g k = m₀ := g.symm.injective heq
        simpa [φ, hgm] using hm₀_rank
      · have hflt : f.symm (φ k) < f.symm ((q : ℤ) * m₀ + (c : ℤ)) := (hiso (g k) m₀).mp hlt
        exact le_trans (le_of_lt hflt) hm₀_rank
    · dsimp only [φ]
      have hmod : ((q : ℤ) * g k + (c : ℤ)) % (q : ℤ) = (c : ℤ) % (q : ℤ) := by
        rw [Int.mul_add_emod_self_left]
      rw [hmod, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hcq)]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_range, ← hrank_eq] at hcard
  exact hcard

/-- Frequent linear rank bound: `T_f(r) ≤ C * r` holds for arbitrarily large `r`. -/
def FrequentlyLinearRank (f : ℕ ≃ ℤ) (C : ℝ) : Prop :=
  ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ (rankGrowth f r : ℝ) ≤ C * (r : ℝ)

theorem two_le_of_frequentlyLinearRank {f : ℕ ≃ ℤ} {C : ℝ}
    (h : FrequentlyLinearRank f C) : 2 ≤ C := by
  obtain ⟨r, hr1, hbd⟩ := h 1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h2r : (2 : ℝ) * (r : ℝ) ≤ (rankGrowth f r : ℝ) := by
    exact_mod_cast two_mul_le_rankGrowth f r
  nlinarith

private theorem pigeonhole_frequent {q : ℕ} (_hq : 0 < q) {P : ℕ → ℕ → Prop}
    (h : ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ ∃ c : ℕ, c < q ∧ P c r) :
    ∃ c : ℕ, c < q ∧ ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ P c r := by
  by_contra hno
  push Not at hno
  choose M hM using hno
  let N₀ : ℕ := (Finset.range q).sup (fun c => if hc : c < q then M c hc else 0)
  obtain ⟨r, hrN, c, hcq, hP⟩ := h N₀
  have hMc_le : M c hcq ≤ N₀ := by
    have hmem : c ∈ Finset.range q := Finset.mem_range.mpr hcq
    have hle := Finset.le_sup (f := fun c => if hc : c < q then M c hc else 0) hmem
    simpa [hcq] using hle
  exact hM c hcq r (le_trans hMc_le hrN) hP

/-- **Asymptotic Coset-Bias Contraction Theorem**: If a 4-AP-free bijection `f` has frequent
linear rank `≤ C * r` AND on those windows some residue class mod `q` has share `≤ (1 - δ) / q`,
then for every `ε > 0`, some coset restriction `g` of `f` (still 4-AP-free!) satisfies
`FrequentlyLinearRank g ((1 - δ) * C + ε)`. -/
theorem coset_bias_contraction_freq {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {q : ℕ} (hq : 2 ≤ q) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hbias : ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ (rankGrowth f r : ℝ) ≤ C * (r : ℝ) ∧
      ∃ c : ℕ, c < q ∧
        (coverPrefixCosetCount f q c r : ℝ) ≤
          ((1 - δ) / (q : ℝ)) * ((rankGrowth f r : ℝ) + 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ g : ℕ ≃ ℤ, ¬ HasMonotoneAP g 4 ∧
      FrequentlyLinearRank g ((1 - δ) * C + ε) := by
  have hfreq_c : ∃ c : ℕ, c < q ∧ ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧
      (rankGrowth f r : ℝ) ≤ C * (r : ℝ) ∧
      (coverPrefixCosetCount f q c r : ℝ) ≤
        ((1 - δ) / (q : ℝ)) * ((rankGrowth f r : ℝ) + 1) := by
    refine pigeonhole_frequent (by omega : 0 < q) ?_
    intro N
    obtain ⟨r, hrN, hrC, c, hcq, hcB⟩ := hbias N
    exact ⟨r, hrN, c, hcq, hrC, hcB⟩
  obtain ⟨c, hcq, hc_freq⟩ := hfreq_c
  obtain ⟨g, hg_no, hiso⟩ :=
    exists_equiv_avoiding_of_coset (by omega : 2 ≤ 4) hno (by omega : (q : ℤ) ≠ 0) (c : ℤ)
  have h1mδ_pos : 0 < 1 - δ := by
    obtain ⟨r, hrc, _, hcB⟩ := hc_freq c
    have hnat := coset_bias_contraction_nat (by omega : 0 < q) hcq hrc hiso
    have h1 : (1 : ℝ) ≤ (coverPrefixCosetCount f q c r : ℝ) := by
      exact_mod_cast (show 1 ≤ coverPrefixCosetCount f q c r by omega)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hpos_rhs : (0 : ℝ) < (rankGrowth f r : ℝ) + 1 := by positivity
    by_contra hle
    push Not at hle
    have hnonpos : ((1 - δ) / (q : ℝ)) * ((rankGrowth f r : ℝ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hle (le_of_lt hq_pos))
        (le_of_lt hpos_rhs)
    linarith
  intro ε hε
  refine ⟨g, hg_no, fun N' => ?_⟩
  let B : ℝ := (1 - δ) * (2 * C) + (1 - δ) / (q : ℝ)
  obtain ⟨K, hK⟩ := exists_nat_gt (B / ε)
  let N₀ : ℕ := q * max N' K + c + q
  obtain ⟨r, hrN₀, hrC, hcB⟩ := hc_freq N₀
  have hcr : c ≤ r := by omega
  let r' : ℕ := (r - c) / q
  have hr'_ge_max : max N' K ≤ r' := by
    have h1 : q * max N' K ≤ r - c := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by rw [Nat.mul_comm]; exact h1)
  have hr'_ge_N' : N' ≤ r' := le_trans (le_max_left _ _) hr'_ge_max
  have hr'_ge_K : K ≤ r' := le_trans (le_max_right _ _) hr'_ge_max
  refine ⟨r', hr'_ge_N', ?_⟩
  have hnat := coset_bias_contraction_nat (by omega : 0 < q) hcq hcr hiso
  have hnatR : (rankGrowth g r' : ℝ) + 1 ≤ (coverPrefixCosetCount f q c r : ℝ) := by
    exact_mod_cast hnat
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hr_le : (r : ℝ) ≤ (q : ℝ) * (r' : ℝ) + 2 * (q : ℝ) := by
    have hdiv : r - c < q * r' + q := by
      have hmod := Nat.mod_lt (r - c) (by omega : 0 < q)
      have heq := Nat.div_add_mod (r - c) q
      change r - c < q * ((r - c) / q) + q
      omega
    have hr_nat : r ≤ q * r' + 2 * q := by dsimp only [r'] at hdiv ⊢; omega
    exact_mod_cast hr_nat
  have hstep1 : ((1 - δ) / (q : ℝ)) * ((rankGrowth f r : ℝ) + 1) ≤
      ((1 - δ) / (q : ℝ)) * (C * ((q : ℝ) * (r' : ℝ) + 2 * (q : ℝ)) + 1) := by
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (le_of_lt h1mδ_pos) (le_of_lt hq_pos))
    nlinarith
  have hstep2 : ((1 - δ) / (q : ℝ)) * (C * ((q : ℝ) * (r' : ℝ) + 2 * (q : ℝ)) + 1) =
      (1 - δ) * C * (r' : ℝ) + B := by
    dsimp only [B]
    field_simp
    ring
  have hBK : B ≤ ε * (r' : ℝ) := by
    have hKr' : (K : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_ge_K
    have hB_lt : B / ε < (r' : ℝ) := lt_of_lt_of_le hK hKr'
    have hmul : B / ε * ε < (r' : ℝ) * ε := mul_lt_mul_of_pos_right hB_lt hε
    rw [div_mul_cancel₀ B (ne_of_gt hε)] at hmul
    linarith
  linarith

/-- Set of achievable frequent linear rank constants across all 4-AP-free bijections `ℕ ≃ ℤ`. -/
def TauInfSet : Set ℝ :=
  {C : ℝ | ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 ∧ FrequentlyLinearRank f C}

theorem tauInfSet_bddBelow : BddBelow TauInfSet :=
  ⟨2, fun _ ⟨_, _, hfreq⟩ => two_le_of_frequentlyLinearRank hfreq⟩

/-- **Three-Way Linear-Rank Equidistribution vs. Superlinear Blow-Up Dichotomy**:
For Erdős Problem #195, strictly one of three regimes holds:
1. `Erdos195Answer 4` (no 4-AP-free bijection exists);
2. Universal superlinear rank explosion: every 4-AP-free bijection satisfies `T_f(r)/r → ∞`;
3. `τ* = sInf TauInfSet ∈ [2, ∞)` is finite, and for every `q ≥ 2` and `δ > 0`, there exists a
   near-extremal 4-AP-free bijection whose tight covering windows `(rankGrowth f r ≤ (τ* + δ/2) * r)`
   eventually exhibit simultaneous mod-`q` equidistribution
   `#(P(f, r) ∩ (qℤ + c)) > ((1 - δ)/q) * (T_f(r) + 1)` for ALL `c < q`. -/
theorem linear_rank_equidistribution_or_blowup_dichotomy :
    Erdos195Answer 4 ∨
    (∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 →
      ∀ C : ℝ, ∃ N : ℕ, ∀ r : ℕ, N ≤ r → C * (r : ℝ) < (rankGrowth f r : ℝ)) ∨
    (TauInfSet.Nonempty ∧ 2 ≤ sInf TauInfSet ∧
      ∀ q : ℕ, 2 ≤ q → ∀ δ : ℝ, 0 < δ →
        ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 ∧
          FrequentlyLinearRank f (sInf TauInfSet + δ / 2) ∧
          ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
            (rankGrowth f r : ℝ) ≤ (sInf TauInfSet + δ / 2) * (r : ℝ) →
            ∀ c : ℕ, c < q →
              ((1 - δ) / (q : ℝ)) * ((rankGrowth f r : ℝ) + 1) <
                (coverPrefixCosetCount f q c r : ℝ)) := by
  by_cases h4 : Erdos195Answer 4
  · exact Or.inl h4
  · by_cases hne : TauInfSet.Nonempty
    · right; right
      have hτ_ge2 : 2 ≤ sInf TauInfSet :=
        le_csInf hne (fun _ ⟨_, _, hf⟩ => two_le_of_frequentlyLinearRank hf)
      refine ⟨hne, hτ_ge2, fun q hq δ hδ => ?_⟩
      set τ : ℝ := sInf TauInfSet
      have hlt : τ < τ + δ / 2 := by linarith
      obtain ⟨C, hC_mem, hC_lt⟩ := exists_lt_of_csInf_lt hne hlt
      obtain ⟨f, hf_no, hf_freq⟩ := hC_mem
      have hf_freq' : FrequentlyLinearRank f (τ + δ / 2) := fun N => by
        obtain ⟨r, hrN, hrC⟩ := hf_freq N
        exact ⟨r, hrN, le_trans hrC (mul_le_mul_of_nonneg_right (le_of_lt hC_lt) (Nat.cast_nonneg r))⟩
      refine ⟨f, hf_no, hf_freq', ?_⟩
      by_cases hδ1 : δ < 1
      · by_contra hbad
        push Not at hbad
        have hC_pos : 0 < τ + δ / 2 := by linarith
        obtain ⟨g, hg_no, hg_freq⟩ :=
          coset_bias_contraction_freq hf_no hq hC_pos hδ
            (fun N => by
              obtain ⟨r, hrN, hr_bd, c, hcq, hc_le⟩ := hbad N
              exact ⟨r, hrN, hr_bd, c, hcq, hc_le⟩)
            (δ / 2) (by linarith)
        have hmem : (1 - δ) * (τ + δ / 2) + δ / 2 ∈ TauInfSet := ⟨g, hg_no, hg_freq⟩
        have hτ_le : τ ≤ (1 - δ) * (τ + δ / 2) + δ / 2 := csInf_le tauInfSet_bddBelow hmem
        have hstrict : (1 - δ) * (τ + δ / 2) + δ / 2 < τ := by nlinarith
        linarith
      · refine ⟨q, fun r hrq _ c hcq => ?_⟩
        obtain ⟨g, _, hiso⟩ :=
          exists_equiv_avoiding_of_coset (by omega : 2 ≤ 4) hf_no (by omega : (q : ℤ) ≠ 0) (c : ℤ)
        have hnat := coset_bias_contraction_nat (by omega : 0 < q) hcq (by omega : c ≤ r) hiso
        have hpos_lhs : (1 : ℝ) ≤ (coverPrefixCosetCount f q c r : ℝ) := by
          exact_mod_cast (show 1 ≤ coverPrefixCosetCount f q c r by omega)
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
        have hnonpos : ((1 - δ) / (q : ℝ)) * ((rankGrowth f r : ℝ) + 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hq_pos))
            (by positivity)
        linarith
    · right; left
      intro f hf_no C
      by_contra hnot
      push Not at hnot
      exact hne ⟨C, f, hf_no, hnot⟩

/-! ## Section 2: Mirsky-Layer 4-AP-Freeness & 2D Poset Embedding -/

/-- Longest strictly increasing subsequence of `f` ending at index `n` (well-founded recursion
on `n : ℕ`). -/
def mirskyHeightAt (f : ℕ ≃ ℤ) (n : ℕ) : ℕ :=
  1 + ((Finset.range n).filter (fun m => f m < f n)).sup
    (fun m => if _ : m < n then mirskyHeightAt f m else 0)
termination_by n

/-- Mirsky height `h_f(x)` in the 2D permutation poset `P_f = (ℤ, ≤_ℤ ∩ ≺_f)`. -/
def mirskyHeight (f : ℕ ≃ ℤ) (x : ℤ) : ℕ :=
  mirskyHeightAt f (f.symm x)

/-- Dual Mirsky depth `d_f(x)` (longest strictly decreasing subsequence of `f` ending at `x`). -/
def mirskyDepth (f : ℕ ≃ ℤ) (x : ℤ) : ℕ :=
  mirskyHeight (f.trans (Equiv.neg ℤ)) (-x)

theorem one_le_mirskyHeightAt (f : ℕ ≃ ℤ) (n : ℕ) : 1 ≤ mirskyHeightAt f n := by
  rw [mirskyHeightAt]
  omega

theorem one_le_mirskyHeight (f : ℕ ≃ ℤ) (x : ℤ) : 1 ≤ mirskyHeight f x :=
  one_le_mirskyHeightAt f (f.symm x)

theorem one_le_mirskyDepth (f : ℕ ≃ ℤ) (x : ℤ) : 1 ≤ mirskyDepth f x :=
  one_le_mirskyHeight _ _

theorem mirskyHeightAt_lt_of_lt (f : ℕ ≃ ℤ) {m n : ℕ} (hmn : m < n) (hf : f m < f n) :
    mirskyHeightAt f m < mirskyHeightAt f n := by
  conv_rhs => rw [mirskyHeightAt]
  have hmem : m ∈ (Finset.range n).filter (fun k => f k < f n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmn, hf⟩
  have hle := Finset.le_sup
    (f := fun k => if _ : k < n then mirskyHeightAt f k else 0) hmem
  simp only [hmn, ↓reduceDIte] at hle
  omega

/-- Strict monotonicity of `mirskyHeight` along comparable pairs in `P_f`. -/
theorem mirskyHeight_lt_of_lt_of_rank_lt (f : ℕ ≃ ℤ) {x y : ℤ}
    (hr : f.symm x < f.symm y) (hxy : x < y) :
    mirskyHeight f x < mirskyHeight f y := by
  unfold mirskyHeight
  apply mirskyHeightAt_lt_of_lt f hr
  simpa using hxy

/-- Strict monotonicity of `mirskyDepth` along decreasing arrival pairs (`x ≺_f y` with `y < x`). -/
theorem mirskyDepth_lt_of_gt_of_rank_lt (f : ℕ ≃ ℤ) {x y : ℤ}
    (hr : f.symm x < f.symm y) (hyx : y < x) :
    mirskyDepth f x < mirskyDepth f y := by
  unfold mirskyDepth
  have hr' : (f.trans (Equiv.neg ℤ)).symm (-x) < (f.trans (Equiv.neg ℤ)).symm (-y) := by
    simpa using hr
  exact mirskyHeight_lt_of_lt_of_rank_lt (f.trans (Equiv.neg ℤ)) hr' (by omega)

/-- **2D Mirsky–Erdős–Szekeres Embedding Injectivity**: `Φ_f(x) = (h_f(x), d_f(x))` is always
injective on `ℤ`. -/
theorem mirsky_pair_injective (f : ℕ ≃ ℤ) :
    Function.Injective (fun x : ℤ => (mirskyHeight f x, mirskyDepth f x)) := by
  intro x y h
  have hh : mirskyHeight f x = mirskyHeight f y := congrArg Prod.fst h
  have hd : mirskyDepth f x = mirskyDepth f y := congrArg Prod.snd h
  by_contra hne
  have hr_ne : f.symm x ≠ f.symm y := fun heq => hne (f.symm.injective heq)
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · rcases lt_or_gt_of_ne hne with hxy | hyx
    · have := mirskyHeight_lt_of_lt_of_rank_lt f hlt hxy; omega
    · have := mirskyDepth_lt_of_gt_of_rank_lt f hlt hyx; omega
  · rcases lt_or_gt_of_ne hne with hxy | hyx
    · have := mirskyDepth_lt_of_gt_of_rank_lt f hgt hxy; omega
    · have := mirskyHeight_lt_of_lt_of_rank_lt f hgt hyx; omega

/-- Every Mirsky height layer `A_r = {x | h_f(x) = r}` is strictly decreasing in arrival order:
if `x < y` lie in the same height layer, then `f.symm y < f.symm x`. -/
theorem mirskyHeight_layer_decreasing (f : ℕ ≃ ℤ) {r : ℕ} {x y : ℤ}
    (hx : mirskyHeight f x = r) (hy : mirskyHeight f y = r) (hxy : x < y) :
    f.symm y < f.symm x := by
  have hne : f.symm x ≠ f.symm y := fun h => by
    have := f.symm.injective h; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := mirskyHeight_lt_of_lt_of_rank_lt f hlt hxy
    omega
  · exact hgt

/-- Every dual Mirsky depth layer `B_s = {x | d_f(x) = s}` is strictly increasing in arrival
order: if `x < y` lie in the same depth layer, then `f.symm x < f.symm y`. -/
theorem mirskyDepth_layer_increasing (f : ℕ ≃ ℤ) {s : ℕ} {x y : ℤ}
    (hx : mirskyDepth f x = s) (hy : mirskyDepth f y = s) (hxy : x < y) :
    f.symm x < f.symm y := by
  have hne : f.symm x ≠ f.symm y := fun h => by
    have := f.symm.injective h; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · have := mirskyDepth_lt_of_gt_of_rank_lt f hgt hxy
    omega

/-- **Mirsky-Layer 4-AP-Freeness (Height Layers)**: If `f : ℕ ≃ ℤ` avoids monotone 4-APs,
then every Mirsky height layer `A_r = {x : ℤ | mirskyHeight f x = r}` contains NO 4-term
arithmetic progression `(a, a + d, a + 2d, a + 3d)` (`d ≠ 0`). -/
theorem mirskyHeight_layer_fourAPFree {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (r : ℕ) :
    ∀ a d : ℤ, d ≠ 0 →
      ¬ (mirskyHeight f a = r ∧ mirskyHeight f (a + d) = r ∧
         mirskyHeight f (a + 2 * d) = r ∧ mirskyHeight f (a + 3 * d) = r) := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  apply hno
  rw [hasMonotoneAP_four_iff]
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine ⟨a, d, hd, ?_, ?_, ?_⟩
    · exact mirskyHeight_layer_decreasing f h1 h0 (by omega)
    · exact mirskyHeight_layer_decreasing f h2 h1 (by omega)
    · exact mirskyHeight_layer_decreasing f h3 h2 (by omega)
  · refine ⟨a + 3 * d, -d, by omega, ?_, ?_, ?_⟩
    · have e1 : a + 3 * d + -d = a + 2 * d := by ring
      rw [e1]
      exact mirskyHeight_layer_decreasing f h2 h3 (by omega)
    · have e1 : a + 3 * d + -d = a + 2 * d := by ring
      have e2 : a + 3 * d + 2 * -d = a + d := by ring
      rw [e1, e2]
      exact mirskyHeight_layer_decreasing f h1 h2 (by omega)
    · have e2 : a + 3 * d + 2 * -d = a + d := by ring
      have e3 : a + 3 * d + 3 * -d = a := by ring
      rw [e2, e3]
      exact mirskyHeight_layer_decreasing f h0 h1 (by omega)

/-- **Mirsky-Layer 4-AP-Freeness (Dual Depth Layers)**: If `f : ℕ ≃ ℤ` avoids monotone 4-APs,
then every dual depth layer `B_s = {x : ℤ | mirskyDepth f x = s}` contains NO 4-term
arithmetic progression `(a, a + d, a + 2d, a + 3d)` (`d ≠ 0`). -/
theorem mirskyDepth_layer_fourAPFree {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (s : ℕ) :
    ∀ a d : ℤ, d ≠ 0 →
      ¬ (mirskyDepth f a = s ∧ mirskyDepth f (a + d) = s ∧
         mirskyDepth f (a + 2 * d) = s ∧ mirskyDepth f (a + 3 * d) = s) := by
  intro a d hd ⟨h0, h1, h2, h3⟩
  have hno_neg : ¬ HasMonotoneAP (f.trans (Equiv.neg ℤ)) 4 := by
    rwa [hasMonotoneAP_equiv_neg_iff]
  have e1 : -(a + d) = -a + (-d) := by ring
  have e2 : -(a + 2 * d) = -a + 2 * (-d) := by ring
  have e3 : -(a + 3 * d) = -a + 3 * (-d) := by ring
  unfold mirskyDepth at h0 h1 h2 h3
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  exact mirskyHeight_layer_fourAPFree hno_neg s (-a) (-d) (by omega) ⟨h0, h1, h2, h3⟩

/-! ## Section 3: 2-adic Valuation Zig-Zag Dichotomy & 3-adic Selective Kill -/

/-- Exact divisibility by `p ^ padicValInt p z`. -/
theorem pow_padicValInt_dvd (p : ℕ) (z : ℤ) : ((p : ℤ) ^ padicValInt p z) ∣ z :=
  padicValInt_dvd z

/-- Non-divisibility by `p ^ (padicValInt p z + 1)` for `1 < p` and `z ≠ 0`. -/
theorem not_pow_succ_padicValInt_dvd {p : ℕ} (hp : 1 < p) {z : ℤ} (hz : z ≠ 0) :
    ¬ ((p : ℤ) ^ (padicValInt p z + 1)) ∣ z := by
  rw [padicValInt_dvd_iff_of_ne_one (by omega)]
  simp [hz]

/-- Exact characterization of `padicValInt p z` via power divisibility (`1 < p`, `z ≠ 0`). -/
theorem padicValInt_eq_of_dvd_not_dvd {p k : ℕ} (hp : 1 < p) {z : ℤ} (hz : z ≠ 0)
    (hdvd : ((p : ℤ) ^ k) ∣ z) (hndvd : ¬ ((p : ℤ) ^ (k + 1)) ∣ z) :
    padicValInt p z = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : padicValInt p z + 1 ≤ k := by omega
    have hpow : ((p : ℤ) ^ (padicValInt p z + 1)) ∣ ((p : ℤ) ^ k) := pow_dvd_pow _ hstep
    exact not_pow_succ_padicValInt_dvd hp hz (dvd_trans hpow hdvd)
  · have hstep : k + 1 ≤ padicValInt p z := by omega
    have hpow : ((p : ℤ) ^ (k + 1)) ∣ ((p : ℤ) ^ padicValInt p z) := pow_dvd_pow _ hstep
    exact hndvd (dvd_trans hpow (pow_padicValInt_dvd p z))

/-- Extended `p`-adic valuation `ℤ → ℕ∞` with `v_p(0) = ⊤`. -/
def extPadicVal (p : ℕ) (z : ℤ) : ℕ∞ :=
  if z = 0 then ⊤ else (padicValInt p z : ℕ∞)

theorem le_extPadicVal_iff_pow_dvd {p k : ℕ} (hp : 1 < p) (z : ℤ) :
    (k : ℕ∞) ≤ extPadicVal p z ↔ ((p : ℤ) ^ k) ∣ z := by
  by_cases hz : z = 0
  · subst hz
    simp [extPadicVal]
  · simp only [extPadicVal, hz, ↓reduceIte, Nat.cast_le]
    constructor
    · intro hle
      exact dvd_trans (pow_dvd_pow _ hle) (pow_padicValInt_dvd p z)
    · intro hdvd
      by_contra hlt
      push Not at hlt
      have hstep : padicValInt p z + 1 ≤ k := by omega
      exact not_pow_succ_padicValInt_dvd hp hz (dvd_trans (pow_dvd_pow _ hstep) hdvd)

theorem extPadicVal_eq_coe_iff {p k : ℕ} (hp : 1 < p) (z : ℤ) :
    extPadicVal p z = (k : ℕ∞) ↔ ((p : ℤ) ^ k) ∣ z ∧ ¬ ((p : ℤ) ^ (k + 1)) ∣ z := by
  constructor
  · intro h
    have h1 : (k : ℕ∞) ≤ extPadicVal p z := by rw [h]
    have h2 : ¬ ((k + 1 : ℕ) : ℕ∞) ≤ extPadicVal p z := by
      rw [h]
      exact_mod_cast (show ¬ (k + 1 ≤ k) by omega)
    exact ⟨(le_extPadicVal_iff_pow_dvd hp z).mp h1,
      fun hd => h2 ((le_extPadicVal_iff_pow_dvd hp z).mpr hd)⟩
  · rintro ⟨hdvd, hndvd⟩
    have hz : z ≠ 0 := by rintro rfl; exact hndvd (dvd_zero _)
    simp only [extPadicVal, hz, ↓reduceIte]
    exact congrArg Nat.cast (padicValInt_eq_of_dvd_not_dvd hp hz hdvd hndvd)

/-- A relation `lt` on `ℤ` is `p`-adic ball-convex if every coset `c + p^k ℤ` is an `lt`-interval. -/
def PadicBallConvex (p : ℕ) (lt : ℤ → ℤ → Prop) : Prop :=
  ∀ c : ℤ, ∀ k : ℕ, ∀ x y z : ℤ,
    ((p : ℤ) ^ k) ∣ (x - c) → ((p : ℤ) ^ k) ∣ (z - c) → lt x y → lt y z →
    ((p : ℤ) ^ k) ∣ (y - c)

/-- **2-adic Ball-Convexity Kill**: Every 2-adic ball-convex relation on `ℤ` avoids all
monotone 3-term arithmetic progressions. -/
theorem two_adic_ball_convex_no_3AP {lt : ℤ → ℤ → Prop} (hconv : PadicBallConvex 2 lt) :
    ∀ a d : ℤ, d ≠ 0 → ¬ (lt a (a + d) ∧ lt (a + d) (a + 2 * d)) := by
  intro a d hd ⟨h1, h2⟩
  set v : ℕ := padicValInt 2 d
  have hdvd_d : ((2 : ℤ) ^ v) ∣ d := pow_padicValInt_dvd 2 d
  have hndvd_d : ¬ ((2 : ℤ) ^ (v + 1)) ∣ d := not_pow_succ_padicValInt_dvd (p := 2) (by omega) hd
  have hxa : ((2 : ℤ) ^ (v + 1)) ∣ (a - a) := by simp
  have hza : ((2 : ℤ) ^ (v + 1)) ∣ ((a + 2 * d) - a) := by
    rcases hdvd_d with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [pow_succ']
    linarith
  have hya := hconv a (v + 1) a (a + d) (a + 2 * d) hxa hza h1 h2
  have hsub : (a + d) - a = d := by ring
  rw [hsub] at hya
  exact hndvd_d hya

/-- **Exact 2-adic Valuation Zig-Zag Dichotomy for 4-APs**: On every 4-AP `(a, a+d, a+2d, a+3d)`
with `d ≠ 0` and `v = padicValInt 2 d`, the extended 2-adic valuation profile
`(v₂(a), v₂(a+d), v₂(a+2d), v₂(a+3d))` takes strictly one of three forms:
1. Constant `(r, r, r, r)` with `r < v`;
2. Low–High–Low–High: `v₂(a) = v₂(a+2d) = v`, and of `{a+d, a+3d}` one has `v₂ = v + 1` and
   the other has `v₂ ≥ v + 2`;
3. High–Low–High–Low: `v₂(a+d) = v₂(a+3d) = v`, and of `{a, a+2d}` one has `v₂ = v + 1` and
   the other has `v₂ ≥ v + 2`. -/
theorem two_adic_valuation_zigzag_4AP (a d : ℤ) (hd : d ≠ 0) :
    let v := padicValInt 2 d
    let v₂ := extPadicVal 2
    (∃ r : ℕ, r < v ∧
      v₂ a = r ∧ v₂ (a + d) = r ∧ v₂ (a + 2 * d) = r ∧ v₂ (a + 3 * d) = r) ∨
    (v₂ a = v ∧ v₂ (a + 2 * d) = v ∧
      ((v₂ (a + d) = (v + 1 : ℕ) ∧ ((v + 2 : ℕ) : ℕ∞) ≤ v₂ (a + 3 * d)) ∨
       (((v + 2 : ℕ) : ℕ∞) ≤ v₂ (a + d) ∧ v₂ (a + 3 * d) = (v + 1 : ℕ)))) ∨
    (v₂ (a + d) = v ∧ v₂ (a + 3 * d) = v ∧
      ((v₂ a = (v + 1 : ℕ) ∧ ((v + 2 : ℕ) : ℕ∞) ≤ v₂ (a + 2 * d)) ∨
       (((v + 2 : ℕ) : ℕ∞) ≤ v₂ a ∧ v₂ (a + 2 * d) = (v + 1 : ℕ)))) := by
  dsimp only
  set v : ℕ := padicValInt 2 d
  set v₂ := extPadicVal 2
  have hp2 : (1 : ℕ) < 2 := by omega
  have hdvd_d : ((2 : ℤ) ^ v) ∣ d := pow_padicValInt_dvd 2 d
  have hndvd_d : ¬ ((2 : ℤ) ^ (v + 1)) ∣ d := not_pow_succ_padicValInt_dvd hp2 hd
  obtain ⟨u, hu⟩ := hdvd_d
  have hu_odd : u % 2 ≠ 0 := by
    intro heven
    apply hndvd_d
    refine ⟨u / 2, ?_⟩
    have hu_eq : u = 2 * (u / 2) := by omega
    calc d = (2 : ℤ) ^ v * u := hu
      _ = (2 : ℤ) ^ v * (2 * (u / 2)) := congrArg ((2 : ℤ) ^ v * ·) hu_eq
      _ = (2 : ℤ) ^ (v + 1) * (u / 2) := by rw [pow_succ]; ring
  by_cases ha_dvd : ((2 : ℤ) ^ v) ∣ a
  · obtain ⟨s, hs⟩ := ha_dvd
    have hpow_ne : (2 : ℤ) ^ v ≠ 0 := by positivity
    have hdvd_shift : ∀ (m : ℤ) (k : ℕ),
        ((2 : ℤ) ^ (v + k)) ∣ ((2 : ℤ) ^ v * m) ↔ ((2 : ℤ) ^ k) ∣ m := fun m k => by
      rw [pow_add]
      exact mul_dvd_mul_iff_left hpow_ne
    have hval_odd : ∀ m : ℤ, m % 2 ≠ 0 → v₂ ((2 : ℤ) ^ v * m) = (v : ℕ∞) := fun m hm => by
      rw [extPadicVal_eq_coe_iff hp2]
      simp only [Nat.cast_ofNat]
      refine ⟨dvd_mul_right _ _, ?_⟩
      rw [hdvd_shift m 1, pow_one]
      rintro ⟨t, ht⟩
      omega
    have hval_even_pair : ∀ m : ℤ, m % 2 = 0 →
        (v₂ ((2 : ℤ) ^ v * m) = ((v + 1 : ℕ) : ℕ∞) ∧
          ((v + 2 : ℕ) : ℕ∞) ≤ v₂ ((2 : ℤ) ^ v * (m + 2 * u))) ∨
        (((v + 2 : ℕ) : ℕ∞) ≤ v₂ ((2 : ℤ) ^ v * m) ∧
          v₂ ((2 : ℤ) ^ v * (m + 2 * u)) = ((v + 1 : ℕ) : ℕ∞)) := fun m hm => by
      by_cases hm4 : m % 4 = 0
      · right
        constructor
        · rw [le_extPadicVal_iff_pow_dvd hp2]
          simp only [Nat.cast_ofNat]
          rw [hdvd_shift m 2]
          have hpow4 : (2 : ℤ) ^ 2 = 4 := by norm_num
          rw [hpow4]
          exact ⟨m / 4, by omega⟩
        · rw [extPadicVal_eq_coe_iff hp2]
          simp only [Nat.cast_ofNat, Nat.add_assoc]
          rw [hdvd_shift (m + 2 * u) 1, hdvd_shift (m + 2 * u) 2]
          refine ⟨⟨(m + 2 * u) / 2, by omega⟩, ?_⟩
          rintro ⟨t, ht⟩
          have hpow4 : (2 : ℤ) ^ 2 = 4 := by norm_num
          rw [hpow4] at ht
          omega
      · left
        constructor
        · rw [extPadicVal_eq_coe_iff hp2]
          simp only [Nat.cast_ofNat, Nat.add_assoc]
          rw [hdvd_shift m 1, hdvd_shift m 2]
          refine ⟨⟨m / 2, by omega⟩, ?_⟩
          rintro ⟨t, ht⟩
          have hpow4 : (2 : ℤ) ^ 2 = 4 := by norm_num
          rw [hpow4] at ht
          omega
        · rw [le_extPadicVal_iff_pow_dvd hp2]
          simp only [Nat.cast_ofNat]
          rw [hdvd_shift (m + 2 * u) 2]
          have hpow4 : (2 : ℤ) ^ 2 = 4 := by norm_num
          rw [hpow4]
          exact ⟨(m + 2 * u) / 4, by omega⟩
    have e1 : a + d = (2 : ℤ) ^ v * (s + u) := by rw [hs, hu]; ring
    have e2 : a + 2 * d = (2 : ℤ) ^ v * (s + 2 * u) := by rw [hs, hu]; ring
    have e3 : a + 3 * d = (2 : ℤ) ^ v * ((s + u) + 2 * u) := by rw [hs, hu]; ring
    by_cases hs_odd : s % 2 ≠ 0
    · -- Case 2: Low-High-Low-High
      right; left
      refine ⟨?_, ?_, ?_⟩
      · rw [hs]; exact hval_odd s hs_odd
      · rw [e2]; exact hval_odd (s + 2 * u) (by omega)
      · rw [e1, e3]; exact hval_even_pair (s + u) (by omega)
    · -- Case 3: High-Low-High-Low
      right; right
      push Not at hs_odd
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; exact hval_odd (s + u) (by omega)
      · rw [e3]; exact hval_odd ((s + u) + 2 * u) (by omega)
      · rw [e2, hs]; exact hval_even_pair s hs_odd
  · -- Case 1: Constant (r, r, r, r) with r < v
    left
    have ha_ne : a ≠ 0 := by rintro rfl; exact ha_dvd (dvd_zero _)
    set r : ℕ := padicValInt 2 a
    have hr_lt : r < v := by
      by_contra hge
      push Not at hge
      exact ha_dvd (dvd_trans (pow_dvd_pow _ hge) (pow_padicValInt_dvd 2 a))
    have hdvd_a : ((2 : ℤ) ^ r) ∣ a := pow_padicValInt_dvd 2 a
    have hndvd_a : ¬ ((2 : ℤ) ^ (r + 1)) ∣ a := not_pow_succ_padicValInt_dvd hp2 ha_ne
    have hdvd_d_succ : ((2 : ℤ) ^ (r + 1)) ∣ d :=
      dvd_trans (pow_dvd_pow _ (by omega : r + 1 ≤ v)) ⟨u, hu⟩
    have hconst : ∀ c : ℤ, v₂ (a + c * d) = (r : ℕ∞) := fun c => by
      rw [extPadicVal_eq_coe_iff hp2]
      refine ⟨dvd_add hdvd_a (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (le_of_lt hr_lt)) ⟨u, hu⟩) c), ?_⟩
      intro hdvd_sum
      have hcd : ((2 : ℤ) ^ (r + 1)) ∣ (c * d) := dvd_mul_of_dvd_right hdvd_d_succ c
      have ha' : ((2 : ℤ) ^ (r + 1)) ∣ a := by
        have := dvd_sub hdvd_sum hcd
        simpa using this
      exact hndvd_a ha'
    refine ⟨r, hr_lt, ?_, ?_, ?_, ?_⟩
    · simpa using hconst 0
    · simpa using hconst 1
    · exact hconst 2
    · exact hconst 3

/-- **No Non-Constant Monotone 2-adic Valuation Profile on Any 4-AP**: If `v₂` is monotone
(non-decreasing or non-increasing) across a 4-AP `(a, a+d, a+2d, a+3d)` (`d ≠ 0`), then all
four terms must have the exact same 2-adic valuation. -/
theorem no_nonconst_monotone_v2_on_4AP {a d : ℤ} (hd : d ≠ 0) :
    let v₂ := extPadicVal 2
    ((v₂ a ≤ v₂ (a + d) ∧ v₂ (a + d) ≤ v₂ (a + 2 * d) ∧ v₂ (a + 2 * d) ≤ v₂ (a + 3 * d)) ∨
     (v₂ (a + 3 * d) ≤ v₂ (a + 2 * d) ∧ v₂ (a + 2 * d) ≤ v₂ (a + d) ∧ v₂ (a + d) ≤ v₂ a)) →
    v₂ a = v₂ (a + d) ∧ v₂ (a + d) = v₂ (a + 2 * d) ∧ v₂ (a + 2 * d) = v₂ (a + 3 * d) := by
  dsimp only
  intro hmono
  set v : ℕ := padicValInt 2 d
  have hlt1 : (v : ℕ∞) < ((v + 1 : ℕ) : ℕ∞) := by exact_mod_cast (Nat.lt_succ_self v)
  have hlt2 : (v : ℕ∞) < ((v + 2 : ℕ) : ℕ∞) := by exact_mod_cast (show v < v + 2 by omega)
  rcases two_adic_valuation_zigzag_4AP a d hd with
    ⟨r, _, h0, h1, h2, h3⟩ | ⟨h0, h2, h13⟩ | ⟨h1, h3, h02⟩
  · exact ⟨h0.trans h1.symm, h1.trans h2.symm, h2.trans h3.symm⟩
  · exfalso
    have h1_gt : (v : ℕ∞) < extPadicVal 2 (a + d) := by
      rcases h13 with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact hlt1
      · exact lt_of_lt_of_le hlt2 h1
    have h3_gt : (v : ℕ∞) < extPadicVal 2 (a + 3 * d) := by
      rcases h13 with ⟨_, h3⟩ | ⟨_, h3⟩
      · exact lt_of_lt_of_le hlt2 h3
      · rw [h3]; exact hlt1
    rcases hmono with ⟨_, hm2, _⟩ | ⟨hm1, _, _⟩
    · rw [h2] at hm2; exact not_lt_of_ge hm2 h1_gt
    · rw [h2] at hm1; exact not_lt_of_ge hm1 h3_gt
  · exfalso
    have h0_gt : (v : ℕ∞) < extPadicVal 2 a := by
      rcases h02 with ⟨h0, _⟩ | ⟨h0, _⟩
      · rw [h0]; exact hlt1
      · exact lt_of_lt_of_le hlt2 h0
    have h2_gt : (v : ℕ∞) < extPadicVal 2 (a + 2 * d) := by
      rcases h02 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact lt_of_lt_of_le hlt2 h2
      · rw [h2]; exact hlt1
    rcases hmono with ⟨hm1, _, _⟩ | ⟨_, hm2, _⟩
    · rw [h1] at hm1; exact not_lt_of_ge hm1 h0_gt
    · rw [h1] at hm2; exact not_lt_of_ge hm2 h2_gt

/-- **3-adic Ball-Convexity Selective Kill (Part 1: No 4-APs)**: Every transitive 3-adic
ball-convex relation on `ℤ` avoids all monotone 4-term arithmetic progressions. -/
theorem three_adic_ball_convex_no_4AP {lt : ℤ → ℤ → Prop}
    (htrans : ∀ x y z : ℤ, lt x y → lt y z → lt x z)
    (hconv : PadicBallConvex 3 lt) :
    ∀ a d : ℤ, d ≠ 0 →
      ¬ (lt a (a + d) ∧ lt (a + d) (a + 2 * d) ∧ lt (a + 2 * d) (a + 3 * d)) := by
  intro a d hd ⟨h1, h2, h3⟩
  set w : ℕ := padicValInt 3 d
  have hdvd_d : ((3 : ℤ) ^ w) ∣ d := pow_padicValInt_dvd 3 d
  have hndvd_d : ¬ ((3 : ℤ) ^ (w + 1)) ∣ d := not_pow_succ_padicValInt_dvd (p := 3) (by omega) hd
  have hxa : ((3 : ℤ) ^ (w + 1)) ∣ (a - a) := by simp
  have hza : ((3 : ℤ) ^ (w + 1)) ∣ ((a + 3 * d) - a) := by
    rcases hdvd_d with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [pow_succ']
    linarith
  have h13 : lt (a + d) (a + 3 * d) := htrans _ _ _ h2 h3
  have hya := hconv a (w + 1) a (a + d) (a + 3 * d) hxa hza h1 h13
  have hsub : (a + d) - a = d := by ring
  rw [hsub] at hya
  exact hndvd_d hya

/-- The explicit 3-adic lexicographic strict order on `ℤ`: compare `x` and `y` at their first
differing base-3 digit `k = padicValInt 3 (y - x)`. -/
def lt3Adic (x y : ℤ) : Prop :=
  x ≠ y ∧ (x / (3 : ℤ) ^ padicValInt 3 (y - x)) % 3 < (y / (3 : ℤ) ^ padicValInt 3 (y - x)) % 3

private theorem lt3Adic_digit_eq_of_dvd {x y : ℤ} {k : ℕ} (h : ((3 : ℤ) ^ (k + 1)) ∣ (y - x)) :
    (x / (3 : ℤ) ^ k) % 3 = (y / (3 : ℤ) ^ k) % 3 := by
  rcases h with ⟨q, hq⟩
  have hy : y = x + (3 : ℤ) ^ k * (3 * q) := by
    rw [pow_succ] at hq
    linarith
  have hpos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
  rw [hy, Int.add_mul_ediv_left _ _ (ne_of_gt hpos)]
  omega

private theorem lt3Adic_trans_and_val {x y z : ℤ} (hxy : lt3Adic x y) (hyz : lt3Adic y z) :
    lt3Adic x z ∧ padicValInt 3 (z - x) = min (padicValInt 3 (y - x)) (padicValInt 3 (z - y)) := by
  have hp3 : (1 : ℕ) < 3 := by omega
  set k₁ := padicValInt 3 (y - x)
  set k₂ := padicValInt 3 (z - y)
  have hxy_ne : y - x ≠ 0 := sub_ne_zero.mpr hxy.1.symm
  have hyz_ne : z - y ≠ 0 := sub_ne_zero.mpr hyz.1.symm
  have hdvd1 : ((3 : ℤ) ^ k₁) ∣ (y - x) := pow_padicValInt_dvd 3 (y - x)
  have hndvd1 : ¬ ((3 : ℤ) ^ (k₁ + 1)) ∣ (y - x) := not_pow_succ_padicValInt_dvd hp3 hxy_ne
  have hdvd2 : ((3 : ℤ) ^ k₂) ∣ (z - y) := pow_padicValInt_dvd 3 (z - y)
  have hndvd2 : ¬ ((3 : ℤ) ^ (k₂ + 1)) ∣ (z - y) := not_pow_succ_padicValInt_dvd hp3 hyz_ne
  have hzx : z - x = (z - y) + (y - x) := by ring
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hdvd2' : ((3 : ℤ) ^ (k₁ + 1)) ∣ (z - y) :=
      dvd_trans (pow_dvd_pow _ (by omega : k₁ + 1 ≤ k₂)) hdvd2
    have hdvd_zx : ((3 : ℤ) ^ k₁) ∣ (z - x) := by
      rw [hzx]
      exact dvd_add (dvd_trans (pow_dvd_pow _ (le_of_lt hlt)) hdvd2) hdvd1
    have hndvd_zx : ¬ ((3 : ℤ) ^ (k₁ + 1)) ∣ (z - x) := by
      intro h
      rw [hzx] at h
      exact hndvd1 (by simpa using dvd_sub h hdvd2')
    have hne_zx : z - x ≠ 0 := by rintro h; rw [h] at hndvd_zx; exact hndvd_zx (dvd_zero _)
    have hval : padicValInt 3 (z - x) = k₁ :=
      padicValInt_eq_of_dvd_not_dvd hp3 hne_zx hdvd_zx hndvd_zx
    have hdig : (y / (3 : ℤ) ^ k₁) % 3 = (z / (3 : ℤ) ^ k₁) % 3 :=
      lt3Adic_digit_eq_of_dvd hdvd2'
    refine ⟨⟨sub_ne_zero.mp hne_zx |>.symm, ?_⟩, ?_⟩
    · rw [hval, ← hdig]; exact hxy.2
    · rw [hval, min_eq_left (le_of_lt hlt)]
  · have hxy_d : (x / (3 : ℤ) ^ k₁) % 3 < (y / (3 : ℤ) ^ k₁) % 3 := hxy.2
    have hyz_d : (y / (3 : ℤ) ^ k₂) % 3 < (z / (3 : ℤ) ^ k₂) % 3 := hyz.2
    rw [← heq] at hyz_d hdvd2 hndvd2 ⊢
    have hdvd_zx : ((3 : ℤ) ^ k₁) ∣ (z - x) := by
      rw [hzx]; exact dvd_add hdvd2 hdvd1
    have hndvd_zx : ¬ ((3 : ℤ) ^ (k₁ + 1)) ∣ (z - x) := by
      intro h
      have heq_d := lt3Adic_digit_eq_of_dvd h
      omega
    have hne_zx : z - x ≠ 0 := by rintro h; rw [h] at hndvd_zx; exact hndvd_zx (dvd_zero _)
    have hval : padicValInt 3 (z - x) = k₁ :=
      padicValInt_eq_of_dvd_not_dvd hp3 hne_zx hdvd_zx hndvd_zx
    refine ⟨⟨sub_ne_zero.mp hne_zx |>.symm, ?_⟩, ?_⟩
    · rw [hval]; omega
    · rw [hval, min_self]
  · have hdvd1' : ((3 : ℤ) ^ (k₂ + 1)) ∣ (y - x) :=
      dvd_trans (pow_dvd_pow _ (by omega : k₂ + 1 ≤ k₁)) hdvd1
    have hdvd_zx : ((3 : ℤ) ^ k₂) ∣ (z - x) := by
      rw [hzx]
      exact dvd_add hdvd2 (dvd_trans (pow_dvd_pow _ (le_of_lt hgt)) hdvd1)
    have hndvd_zx : ¬ ((3 : ℤ) ^ (k₂ + 1)) ∣ (z - x) := by
      intro h
      rw [hzx] at h
      exact hndvd2 (by simpa using dvd_sub h hdvd1')
    have hne_zx : z - x ≠ 0 := by rintro h; rw [h] at hndvd_zx; exact hndvd_zx (dvd_zero _)
    have hval : padicValInt 3 (z - x) = k₂ :=
      padicValInt_eq_of_dvd_not_dvd hp3 hne_zx hdvd_zx hndvd_zx
    have hdig : (x / (3 : ℤ) ^ k₂) % 3 = (y / (3 : ℤ) ^ k₂) % 3 :=
      lt3Adic_digit_eq_of_dvd hdvd1'
    refine ⟨⟨sub_ne_zero.mp hne_zx |>.symm, ?_⟩, ?_⟩
    · rw [hval, hdig]; exact hyz.2
    · rw [hval, min_eq_right (le_of_lt hgt)]

/-- **3-adic Ball-Convexity Selective Kill (Part 2: Witness with 3-APs)**:
The 3-adic lexicographic order `lt3Adic` on `ℤ` is transitive, irreflexive, 3-adic ball-convex,
avoids ALL monotone 4-APs, and DOES contain the monotone 3-AP `(0, 1, 2)`. -/
theorem exists_three_adic_ball_convex_with_3AP :
    (∀ x : ℤ, ¬ lt3Adic x x) ∧
    (∀ x y z : ℤ, lt3Adic x y → lt3Adic y z → lt3Adic x z) ∧
    PadicBallConvex 3 lt3Adic ∧
    (∀ a d : ℤ, d ≠ 0 →
      ¬ (lt3Adic a (a + d) ∧ lt3Adic (a + d) (a + 2 * d) ∧ lt3Adic (a + 2 * d) (a + 3 * d))) ∧
    (lt3Adic 0 1 ∧ lt3Adic 1 2) := by
  have hirr : ∀ x : ℤ, ¬ lt3Adic x x := fun x h => h.1 rfl
  have htrans : ∀ x y z : ℤ, lt3Adic x y → lt3Adic y z → lt3Adic x z :=
    fun _ _ _ h1 h2 => (lt3Adic_trans_and_val h1 h2).1
  have hconv : PadicBallConvex 3 lt3Adic := by
    intro c k x y z hxc hzc hxy hyz
    have hval_eq := (lt3Adic_trans_and_val hxy hyz).2
    have hzx_dvd : ((3 : ℤ) ^ k) ∣ (z - x) := by
      have h1 : z - x = (z - c) - (x - c) := by ring
      rw [h1]
      exact dvd_sub hzc hxc
    have hzx_ne : z - x ≠ 0 := sub_ne_zero.mpr (htrans _ _ _ hxy hyz).1.symm
    have hk_le : k ≤ padicValInt 3 (z - x) := by
      have := (le_extPadicVal_iff_pow_dvd (by omega : 1 < 3) (z - x)).mpr hzx_dvd
      simpa [extPadicVal, hzx_ne] using this
    rw [hval_eq] at hk_le
    have hk_le1 : k ≤ padicValInt 3 (y - x) := le_trans hk_le (min_le_left _ _)
    have hyx_dvd : ((3 : ℤ) ^ k) ∣ (y - x) :=
      dvd_trans (pow_dvd_pow _ hk_le1) (pow_padicValInt_dvd 3 (y - x))
    have h2 : y - c = (y - x) + (x - c) := by ring
    rw [h2]
    exact dvd_add hyx_dvd hxc
  have hno4 := three_adic_ball_convex_no_4AP htrans hconv
  have h01 : lt3Adic 0 1 := by
    refine ⟨by omega, ?_⟩
    have hv : padicValInt 3 (1 - 0) = 0 := by norm_num
    rw [hv]
    norm_num
  have h12 : lt3Adic 1 2 := by
    refine ⟨by omega, ?_⟩
    have hv : padicValInt 3 (2 - 1) = 0 := by norm_num
    rw [hv]
    norm_num
  exact ⟨hirr, htrans, hconv, hno4, h01, h12⟩

/-! ## Section 4: Scale-Invariant `3x ≺ 2x` Rigidity Theorem -/

/-- A bijection `f : ℕ ≃ ℤ` is `m`-scale-invariant if `x ≺_f y ↔ m*x ≺_f m*y` for all `x, y`. -/
def ScaleInvariant (f : ℕ ≃ ℤ) (m : ℤ) : Prop :=
  ∀ x y : ℤ, f.symm x < f.symm y ↔ f.symm (m * x) < f.symm (m * y)

/-- **Absolute Minimum Rigidity**: In any `m`-scale-invariant bijection `f : ℕ ≃ ℤ` (`|m| ≥ 2`),
`0` is the unique minimum element (`f.symm 0 < f.symm x` for all `x ≠ 0`). -/
theorem scaleInvariant_zero_min {f : ℕ ≃ ℤ} {m : ℤ} (hm : 1 < m.natAbs)
    (hinv : ScaleInvariant f m) :
    ∀ x : ℤ, x ≠ 0 → f.symm 0 < f.symm x := by
  intro x hx
  by_contra hle
  push Not at hle
  have hlt : f.symm x < f.symm 0 := by
    have hne : f.symm x ≠ f.symm 0 := fun h => hx (f.symm.injective h)
    omega
  have hpow_lt : ∀ k : ℕ, f.symm (m ^ k * x) < f.symm 0 := by
    intro k
    induction k with
    | zero => simpa using hlt
    | succ k ih =>
      have hstep := (hinv (m ^ k * x) 0).mp ih
      have heq : m * (m ^ k * x) = m ^ (k + 1) * x := by ring
      simpa [heq] using hstep
  have hφ_inj : Function.Injective (fun k : ℕ => f.symm (m ^ k * x)) := by
    intro k₁ k₂ h
    have hmul : m ^ k₁ * x = m ^ k₂ * x := f.symm.injective h
    have hpow : m ^ k₁ = m ^ k₂ := mul_right_cancel₀ hx hmul
    have habs : m.natAbs ^ k₁ = m.natAbs ^ k₂ := by
      have := congrArg Int.natAbs hpow
      simpa [Int.natAbs_pow] using this
    exact Nat.pow_right_injective hm habs
  have hsub : (Finset.range (f.symm 0 + 1)).image (fun k => f.symm (m ^ k * x)) ⊆
      Finset.range (f.symm 0) := by
    intro n hn
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (hpow_lt k)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_range, Finset.card_range] at hcard
  omega

/-- **Orbit Monotonicity Rigidity**: In any `m`-scale-invariant bijection `f : ℕ ≃ ℤ` (`|m| ≥ 2`),
every nonzero orbit increases strictly: `f.symm x < f.symm (m * x)` for all `x ≠ 0`. -/
theorem scaleInvariant_orbit_strictMono {f : ℕ ≃ ℤ} {m : ℤ} (hm : 1 < m.natAbs)
    (hinv : ScaleInvariant f m) :
    ∀ x : ℤ, x ≠ 0 → f.symm x < f.symm (m * x) := by
  intro x hx
  have hne : m * x ≠ x := by
    intro h
    have h1 : (m - 1) * x = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hm1 | hx0
    · have : m = 1 := by omega
      subst this
      simp at hm
    · exact hx hx0
  by_contra hle
  push Not at hle
  have hlt : f.symm (m * x) < f.symm x := by
    have hneq : f.symm (m * x) ≠ f.symm x := fun h => hne (f.symm.injective h)
    omega
  have hdesc : ∀ k : ℕ, f.symm (m ^ (k + 1) * x) < f.symm (m ^ k * x) := by
    intro k
    induction k with
    | zero => simpa using hlt
    | succ k ih =>
      have hstep := (hinv (m ^ (k + 1) * x) (m ^ k * x)).mp ih
      have e1 : m * (m ^ (k + 1) * x) = m ^ (k + 2) * x := by ring
      have e2 : m * (m ^ k * x) = m ^ (k + 1) * x := by ring
      simpa [e1, e2] using hstep
  have hbound : ∀ k : ℕ, f.symm (m ^ k * x) + k ≤ f.symm x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hdesc k
      omega
  have hcontra := hbound (f.symm x + 1)
  omega

/-- **Scale-Invariant `3x ≺ 2x` Rigidity Theorem**: Every 2-scale-invariant 4-AP-free bijection
`f : ℕ ≃ ℤ` satisfies `f.symm 0 < f.symm x < f.symm (2 * x)` AND `f.symm (3 * x) < f.symm (2 * x)`
for every `x ≠ 0`. -/
theorem scaleInvariant_two_three_lt_two {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (hinv : ScaleInvariant f 2) :
    ∀ x : ℤ, x ≠ 0 →
      f.symm 0 < f.symm x ∧ f.symm x < f.symm (2 * x) ∧ f.symm (3 * x) < f.symm (2 * x) := by
  intro x hx
  have h0x : f.symm 0 < f.symm x := scaleInvariant_zero_min (by decide) hinv x hx
  have hx2x : f.symm x < f.symm (2 * x) := scaleInvariant_orbit_strictMono (by decide) hinv x hx
  refine ⟨h0x, hx2x, ?_⟩
  by_contra hle
  push Not at hle
  have hne : 3 * x ≠ 2 * x := by omega
  have h2x3x : f.symm (2 * x) < f.symm (3 * x) := by
    have hneq : f.symm (3 * x) ≠ f.symm (2 * x) := fun h => hne (f.symm.injective h)
    omega
  apply hno
  rw [hasMonotoneAP_four_iff]
  refine ⟨0, x, hx, ?_, ?_, ?_⟩
  · simpa using h0x
  · simpa using hx2x
  · simpa using h2x3x

/-- Iterated `3^n * x ≺ 2^n * x` chain forced by 2-scale-invariant 4-AP avoidance. -/
theorem scaleInvariant_two_pow_chain {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (hinv : ScaleInvariant f 2) {x : ℤ} (hx : x ≠ 0) :
    ∀ n : ℕ, 1 ≤ n → f.symm ((3 : ℤ) ^ n * x) < f.symm ((2 : ℤ) ^ n * x) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa using (scaleInvariant_two_three_lt_two hno hinv x hx).2.2
    | succ m =>
      have hprev := ih (by omega)
      have hscale : f.symm (2 * ((3 : ℤ) ^ (m + 1) * x)) < f.symm (2 * ((2 : ℤ) ^ (m + 1) * x)) :=
        (hinv _ _).mp hprev
      have hy_ne : (3 : ℤ) ^ (m + 1) * x ≠ 0 := mul_ne_zero (pow_ne_zero _ (by omega)) hx
      have h32 := (scaleInvariant_two_three_lt_two hno hinv ((3 : ℤ) ^ (m + 1) * x) hy_ne).2.2
      have hlt := lt_trans h32 hscale
      have eL : 3 * ((3 : ℤ) ^ (m + 1) * x) = (3 : ℤ) ^ (m + 2) * x := by ring
      have eR : 2 * ((2 : ℤ) ^ (m + 1) * x) = (2 : ℤ) ^ (m + 2) * x := by ring
      simpa [eL, eR] using hlt

/-- **Simultaneous Fixed-Point Collision**: No bijection `f : ℕ ≃ ℤ` can be simultaneously
invariant under `x ↦ 2 * x` (fixing `0`) and `x ↦ 2 * x + 1` (fixing `-1`). -/
theorem no_simultaneous_two_affine_invariance (f : ℕ ≃ ℤ)
    (h0 : ScaleInvariant f 2)
    (h1 : ∀ x y : ℤ, f.symm x < f.symm y ↔ f.symm (2 * x + 1) < f.symm (2 * y + 1)) :
    False := by
  have h0_lt : f.symm 0 < f.symm (-1) := scaleInvariant_zero_min (by decide) h0 (-1) (by omega)
  let g : ℕ ≃ ℤ := f.trans (Equiv.addRight 1)
  have hg_inv : ScaleInvariant g 2 := fun x y => by
    have hgx : g.symm x = f.symm (x - 1) := by simp [g]; rfl
    have hgy : g.symm y = f.symm (y - 1) := by simp [g]; rfl
    have hg2x : g.symm (2 * x) = f.symm (2 * (x - 1) + 1) := by
      simp only [g, Equiv.symm_trans_apply, Equiv.addRight_symm, Equiv.coe_addRight]
      congr 1; ring
    have hg2y : g.symm (2 * y) = f.symm (2 * (y - 1) + 1) := by
      simp only [g, Equiv.symm_trans_apply, Equiv.addRight_symm, Equiv.coe_addRight]
      congr 1; ring
    rw [hgx, hgy, hg2x, hg2y]
    exact h1 (x - 1) (y - 1)
  have hm1_lt : g.symm 0 < g.symm 1 := scaleInvariant_zero_min (by decide) hg_inv 1 (by omega)
  have hg0 : g.symm 0 = f.symm (-1) := by simp [g]
  have hg1 : g.symm 1 = f.symm 0 := by simp [g]
  rw [hg0, hg1] at hm1_lt
  omega

end Erdos195
