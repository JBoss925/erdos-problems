module

public import Erdos195.RootTrailingDistance
public import Erdos195.RankVariation
public import Erdos195.LanglandsBridges
public import Erdos195.BoundedRatioAndBase3
public import Erdos195.LinearCoverCross
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

private theorem sum_blocks (c : ℕ → ℕ) (a W M : ℕ) :
    (∑ j ∈ Finset.range M, ∑ k ∈ Finset.Ico (a + j * W) (a + (j + 1) * W), c k) =
      ∑ k ∈ Finset.Ico a (a + M * W), c k := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    exact Finset.sum_Ico_consecutive c (by omega) (by rw [Nat.succ_mul]; omega)

/-- Uniform version of `rank_variation`: every sufficiently long translated
interval `[a, a + n]` contains a point with rank exceeding `C * n`. -/
theorem rank_variation_uniform (p : ℕ → ℕ) (inj : Function.Injective p) (avoid : AvoidsFour p)
    (hd : ∀ x y : ℕ, x ≤ y + 8 * ((p x - p y) + (p y - p x))) (C : ℕ) :
    ∃ W₀ : ℕ, 0 < W₀ ∧ ∀ a n : ℕ, W₀ ≤ n →
      ∃ x : ℕ, a ≤ x ∧ x ≤ a + n ∧ C * n < p x := by
  obtain ⟨g, inv, cost⟩ := rank_cost p hd
  obtain ⟨W, hW, avg⟩ := crossing_average (32 * (C + 1) + 1) (by omega)
  refine ⟨2 * W, by omega, ?_⟩
  intro a n hn
  by_contra! hle
  let T := C * n + 1
  let M := n / W
  let c (k : ℕ) := ∑ t ∈ Finset.range T, edgeCost g k t
  have hM2 : 2 ≤ M := by
    exact (Nat.le_div_iff_mul_le hW).mpr (by linarith)
  have hMW_le : M * W ≤ n := Nat.div_mul_le_self n W
  have hn_lt : n < (M + 1) * W := by
    have h1 := Nat.div_add_mod n W
    have h2 := Nat.mod_lt n hW
    change W * M + n % W = n at h1
    rw [Nat.add_mul, one_mul]
    nlinarith
  have hn_le_2MW : n ≤ 2 * (M * W) := by
    rw [Nat.add_mul, one_mul] at hn_lt
    nlinarith
  have hblock (j : ℕ) (hj : j ∈ Finset.range M) :
      W * (32 * (C + 1) + 1) ≤ 2 * ∑ k ∈ Finset.Ico (a + j * W) (a + (j + 1) * W), c k := by
    have hjM : j < M := Finset.mem_range.mp hj
    have hstep : a + j * W + W = a + (j + 1) * W := by rw [Nat.succ_mul]; omega
    have hfit : a + (j + 1) * W ≤ a + n := by
      have := Nat.mul_le_mul_right W (show j + 1 ≤ M by omega)
      omega
    have h := avg p inj avoid T c (fun _ _ _ hc => crossings_cost inv hc) (a + j * W) (by
      intro x hx1 hx2
      have := hle x (by omega) (by omega)
      unfold T
      omega)
    rwa [hstep] at h
  have hsum :
      M * (W * (32 * (C + 1) + 1)) ≤ 2 * ∑ k ∈ Finset.Ico a (a + M * W), c k := by
    calc
      M * (W * (32 * (C + 1) + 1))
          = ∑ _j ∈ Finset.range M, W * (32 * (C + 1) + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range M, 2 * ∑ k ∈ Finset.Ico (a + j * W) (a + (j + 1) * W), c k :=
            Finset.sum_le_sum hblock
      _ = 2 * ∑ j ∈ Finset.range M, ∑ k ∈ Finset.Ico (a + j * W) (a + (j + 1) * W), c k := by
            rw [Finset.mul_sum]
      _ = 2 * ∑ k ∈ Finset.Ico a (a + M * W), c k := by rw [sum_blocks]
  have hbound : M * (W * (32 * (C + 1) + 1)) ≤ 2 * (8 * T) :=
    hsum.trans (Nat.mul_le_mul_left 2 (cost T a (a + M * W)))
  unfold T at hbound
  nlinarith

private theorem trailing_ray_avoids {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (s : ℤ) :
    AvoidsFour (fun i => f.symm (s + 2 * i)) := by
  intro a d hd h
  apply hno
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  dsimp only at h
  rcases h with h | h
  · refine ⟨s + 2 * a, 2 * d, by omega, ?_⟩
    intro j hj
    convert h j hj using 2 <;> push_cast <;> ring
  · refine ⟨s + 2 * (a + 3 * (d : ℤ)), -(2 * (d : ℤ)), by omega, ?_⟩
    intro j hj
    have e : ((2 - j : ℕ) : ℤ) = 2 - j := by omega
    convert h (2 - j) (by omega) using 2 <;>
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, e] <;> ring

private theorem trailing_ray_lipschitz {f : ℕ ≃ ℤ} {a T s : ℤ}
    (dist : ∀ b c : ℤ, b % 2 ≠ a % 2 → c % 2 ≠ a % 2 →
      T < |b| → T < |c| → f.symm b < f.symm c →
      |c - b| ≤ 16 * ((f.symm c : ℤ) - f.symm b - 1))
    (hs_par : s % 2 ≠ a % 2) (hs_gt : T < s) (hs_nn : 0 ≤ s) :
    let p := fun i : ℕ => f.symm (s + 2 * (i : ℤ))
    Function.Injective p ∧ ∀ x y : ℕ, x ≤ y + 8 * ((p x - p y) + (p y - p x)) := by
  dsimp only
  let b (n : ℕ) : ℤ := s + 2 * (n : ℤ)
  let p (n : ℕ) : ℕ := f.symm (b n)
  have spec (n : ℕ) : b n % 2 ≠ a % 2 ∧ T < |b n| := by
    unfold b
    rw [abs_of_nonneg (by omega)]
    omega
  have inj : Function.Injective p := by
    intro x y h
    have : b x = b y := f.symm.injective h
    unfold b at this
    omega
  refine ⟨inj, fun x y => ?_⟩
  have one (j k : ℕ) (h : p j < p k) : |b k - b j| ≤ 16 * ((p k : ℤ) - p j - 1) :=
    dist _ _ (spec j).1 (spec k).1 (spec j).2 (spec k).2 h
  rcases lt_trichotomy (p x) (p y) with h | h | h
  · have hh := one _ _ h
    unfold b at hh
    rw [abs_eq_max_neg] at hh
    have hsub : x ≤ y + 8 * (p y - p x) := by
      have hz : (x : ℤ) ≤ (y : ℤ) + 8 * ((p y : ℤ) - (p x : ℤ)) := by omega
      have hcast : (x : ℤ) ≤ ((y + 8 * (p y - p x) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h.le]
        simpa using hz
      exact_mod_cast hcast
    exact hsub.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.le_add_left _ _)) y)
  · have := inj h; omega
  · have hh := one _ _ h
    unfold b at hh
    rw [abs_eq_max_neg] at hh
    have hsub : x ≤ y + 8 * (p x - p y) := by
      have hz : (x : ℤ) ≤ (y : ℤ) + 8 * ((p x : ℤ) - (p y : ℤ)) := by omega
      have hcast : (x : ℤ) ≤ ((y + 8 * (p x - p y) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h.le]
        simpa using hz
      exact_mod_cast hcast
    exact hsub.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.le_add_right _ _)) y)

/-- Without `WeightedCrossGap P Q` for any rational `P/Q < √2`, every
sufficiently long late positive interval `[u, u + L]` contains an integer
whose rank exceeds `C * L`. -/
theorem everywhere_superlinear_interval_of_no_crossGap {f : ℕ ≃ ℤ}
    (hno : ¬ HasMonotoneAP f 4) {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ T₀ : ℕ, ∀ C : ℕ, ∃ W₀ : ℕ, 0 < W₀ ∧ ∀ u L : ℕ, T₀ ≤ u → W₀ ≤ L →
      ∃ x : ℤ, (u : ℤ) ≤ x ∧ x ≤ (u : ℤ) + L ∧ C * L < f.symm x := by
  obtain ⟨a, T, hT, dist⟩ := root_trailing_distance hno hQ hPQ miss
  let s : ℤ := 2 * (T.toNat + 2) + (a + 1) % 2
  have hs_nn : 0 ≤ s := by unfold s; omega
  have hs_par : s % 2 ≠ a % 2 := by unfold s; omega
  have hs_gt : T < s := by unfold s; omega
  obtain ⟨inj, hd⟩ := trailing_ray_lipschitz dist hs_par hs_gt hs_nn
  refine ⟨s.toNat, fun C => ?_⟩
  obtain ⟨W₁, hW₁, unif⟩ := rank_variation_uniform (fun i => f.symm (s + 2 * (i : ℤ)))
    inj (trailing_ray_avoids hno s) hd (4 * C + 1)
  refine ⟨4 * W₁ + 4, by omega, fun u L hu hL => ?_⟩
  let a₀ := (u - s.toNat + 1) / 2
  let n := (L - 2) / 2
  have hn : W₁ ≤ n := by unfold n; omega
  obtain ⟨i, hi1, hi2, hrank⟩ := unif a₀ n hn
  refine ⟨s + 2 * (i : ℤ), ?_, ?_, ?_⟩
  · have : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs_nn
    unfold a₀ at hi1
    omega
  · have : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs_nn
    unfold a₀ n at hi2
    omega
  · have hCL : C * L ≤ (4 * C + 1) * n := by
      have hLn : L ≤ 4 * n := by unfold n; omega
      nlinarith
    exact lt_of_le_of_lt hCL hrank

/-- Without `WeightedCrossGap P Q` for any rational `P/Q < √2`, the cover-time
function diverges superlinearly *everywhere* (`lim_{r → ∞} rankGrowth f r / r = ∞`). -/
theorem everywhere_superlinear_cover_of_no_crossGap {f : ℕ ≃ ℤ}
    (hno : ¬ HasMonotoneAP f 4) {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) (C : ℕ) :
    ∃ R₀ : ℕ, ∀ r : ℕ, R₀ ≤ r → C * r < rankGrowth f r := by
  obtain ⟨T₀, hInt⟩ := everywhere_superlinear_interval_of_no_crossGap hno hQ hPQ miss
  obtain ⟨W₀, _, hW⟩ := hInt (2 * C + 1)
  refine ⟨2 * (T₀ + W₀ + 1), fun r hr => ?_⟩
  obtain ⟨x, hx1, hx2, hrank⟩ := hW T₀ (r - T₀) le_rfl (by omega)
  have hmem : -(r : ℤ) ≤ x ∧ x ≤ (r : ℤ) := by omega
  have hCr : C * r ≤ (2 * C + 1) * (r - T₀) := by
    have : r ≤ 2 * (r - T₀) := by omega
    nlinarith
  exact lt_of_le_of_lt hCr (hrank.trans_le (le_rankGrowth_of_mem_Icc f hmem))

/-- Failure of `WeightedCrossGap P Q` for any rational `P/Q < √2` rules out
`FrequentlyLinearRank f C` for every real constant `C`. -/
theorem not_frequentlyLinearRank_of_no_crossGap {f : ℕ ≃ ℤ}
    (hno : ¬ HasMonotoneAP f 4) {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) (C : ℝ) :
    ¬ FrequentlyLinearRank f C := by
  intro hfreq
  let Cnat : ℕ := Nat.ceil (max C 0) + 1
  obtain ⟨R₀, hR₀⟩ := everywhere_superlinear_cover_of_no_crossGap hno hQ hPQ miss Cnat
  obtain ⟨r, hr, hle⟩ := hfreq (max R₀ 1)
  have hgt : ((Cnat * r : ℕ) : ℝ) < (rankGrowth f r : ℝ) := by
    exact_mod_cast hR₀ r (le_trans (le_max_left _ _) hr)
  push_cast at hgt
  have hC_lt : C < (Cnat : ℝ) := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
    have h3 : (Cnat : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by simp [Cnat]
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast (show 0 < r from lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hr))
  nlinarith

/-- Contrapositively, `FrequentlyLinearRank f C` forces `WeightedCrossGap P Q`
for every rational `P/Q < √2`, every prefix `N`, and every slack `K`. -/
theorem frequentlyLinearRank_forces_weighted_crossGap {f : ℕ ≃ ℤ}
    (hno : ¬ HasMonotoneAP f 4) {C : ℝ} (hfreq : FrequentlyLinearRank f C)
    {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (N K : ℕ) :
    ∃ n : ℕ, WeightedCrossGap f N K n P Q := by
  by_contra miss
  exact not_frequentlyLinearRank_of_no_crossGap hno hQ hPQ miss C hfreq

/-- Rank-growth monotonicity under restriction to an affine coset `mℤ + r`. -/
theorem coset_rankGrowth_le {f g : ℕ ≃ ℤ} {m r : ℤ} (hm : m ≠ 0)
    (iso : ∀ x y : ℤ, g.symm x < g.symm y ↔ f.symm (m * x + r) < f.symm (m * y + r))
    (R : ℕ) :
    rankGrowth g R ≤ rankGrowth f (m.natAbs * R + r.natAbs) := by
  have hstep (z : ℤ) : g.symm z ≤ f.symm (m * z + r) := by
    have hcard : (Finset.range (g.symm z)).card ≤ (Finset.range (f.symm (m * z + r))).card := by
      apply Finset.card_le_card_of_injOn (fun i => f.symm (m * g i + r))
      · intro i hi
        have hlt : g.symm (g i) < g.symm z := by
          rw [g.symm_apply_apply]; exact Finset.mem_range.mp hi
        exact Finset.mem_range.mpr ((iso _ _).mp hlt)
      · intro i₁ _ i₂ _ heq
        have h1 := f.symm.injective heq
        exact g.injective (mul_left_cancel₀ hm (add_right_cancel h1))
    simpa only [Finset.card_range] using hcard
  unfold rankGrowth
  apply Finset.sup_le
  intro z hz
  have hz' := Finset.mem_Icc.mp hz
  have hbound : |m * z + r| ≤ ((m.natAbs * R + r.natAbs : ℕ) : ℤ) := by
    have h1 := abs_add_le (m * z) r
    rw [abs_mul] at h1
    have hz_abs : |z| ≤ (R : ℤ) := abs_le.mpr hz'
    have hmul := mul_le_mul_of_nonneg_left hz_abs (abs_nonneg m)
    push_cast
    linarith
  exact (hstep z).trans (le_rankGrowth_of_mem_Icc f (abs_le.mp hbound))

/-- `FrequentlyLinearRank` is hereditary on every affine coset `mℤ + r` (`m ≠ 0`). -/
theorem frequentlyLinearRank_coset {f g : ℕ ≃ ℤ} {m r : ℤ} (hm : m ≠ 0)
    (iso : ∀ x y : ℤ, g.symm x < g.symm y ↔ f.symm (m * x + r) < f.symm (m * y + r))
    {C : ℝ} (hfreq : FrequentlyLinearRank f C) :
    FrequentlyLinearRank g (C * (m.natAbs : ℝ) + 1) := by
  have hC2 : 2 ≤ C := two_le_of_frequentlyLinearRank hfreq
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  intro N'
  obtain ⟨K, hK⟩ := exists_nat_gt (C * ((m.natAbs + r.natAbs : ℕ) : ℝ))
  let N : ℕ := m.natAbs * max N' K + r.natAbs + m.natAbs
  obtain ⟨R, hRN, hRC⟩ := hfreq N
  let R' : ℕ := (R - r.natAbs) / m.natAbs
  have hmax_le : max N' K ≤ R' :=
    (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [Nat.mul_comm]; omega)
  have hN'_le : N' ≤ R' := le_trans (le_max_left _ _) hmax_le
  have hK_le : K ≤ R' := le_trans (le_max_right _ _) hmax_le
  have hR_lo : m.natAbs * R' + r.natAbs ≤ R := by
    have := Nat.mul_div_le (R - r.natAbs) m.natAbs
    change m.natAbs * R' ≤ R - r.natAbs at this
    omega
  have hR_hi : R ≤ m.natAbs * R' + m.natAbs + r.natAbs := by
    have h1 := Nat.div_add_mod (R - r.natAbs) m.natAbs
    have h2 := Nat.mod_lt (R - r.natAbs) hm_pos
    change m.natAbs * R' + (R - r.natAbs) % m.natAbs = R - r.natAbs at h1
    omega
  refine ⟨R', hN'_le, ?_⟩
  have h1 : rankGrowth g R' ≤ rankGrowth f R :=
    (coset_rankGrowth_le hm iso R').trans (rankGrowth_mono f hR_lo)
  have h1R : (rankGrowth g R' : ℝ) ≤ (rankGrowth f R : ℝ) := by exact_mod_cast h1
  have hR_hiR : (R : ℝ) ≤ (m.natAbs : ℝ) * (R' : ℝ) + ((m.natAbs + r.natAbs : ℕ) : ℝ) := by
    have : R ≤ m.natAbs * R' + (m.natAbs + r.natAbs) := by omega
    exact_mod_cast this
  have hKR' : (K : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hK_le
  nlinarith

/-- Lift joint gaps through any nonconstant affine embedding, accounting
for the shift in magnitudes and the change in prefix ranks. -/
theorem lift_coset_crossGap {f g : ℕ ≃ ℤ} {m r : ℤ} (hm : m ≠ 0)
    (iso : ∀ x y, g.symm x < g.symm y ↔ f.symm (m*x+r) < f.symm (m*y+r))
    {P Q : ℕ} (gaps : ∀ T H, ∃ n, WeightedCrossGap g T H n P Q) (N K : ℕ) :
    ∃ n : ℕ, ∃ a b x y : ℤ,
      (2 * m) ∣ a - r ∧ (2 * m) ∣ b - (m + r) ∧
      (2 * m) ∣ x - r ∧ (2 * m) ∣ y - (m + r) ∧
      N < f.symm a ∧ N < f.symm b ∧
      f.symm a ≤ n ∧ f.symm b ≤ n ∧ n < f.symm x ∧ n < f.symm y ∧
      (P : ℤ) * max |x| |y| + K < (Q : ℤ) * min |a| |b| := by
  let R₀ := (Finset.range (N + 1)).sup (fun i => (f i).natAbs)
  let T := rankGrowth g (R₀ + r.natAbs)
  have hm1 : 1 ≤ |m| := abs_pos.mpr hm
  have late (z : ℤ) (hz : T < g.symm z) : N < f.symm (m * z + r) := by
    by_contra! he
    have hmax : (f (f.symm (m * z + r))).natAbs ≤ R₀ :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hmax
    have hbound : |m * z + r| ≤ (R₀ : ℤ) := by rw [← Int.natCast_natAbs]; omega
    have h := abs_sub (m * z + r) r
    rw [add_sub_cancel_right, abs_mul] at h
    have hsmall : |z| ≤ ((R₀ + r.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_add, Int.natCast_natAbs]
      linarith [mul_le_mul_of_nonneg_right hm1 (abs_nonneg z)]
    exact (not_le.mpr hz) (le_rankGrowth_of_mem_Icc g (abs_le.mp hsmall))
  obtain ⟨n', a', b', x', y', hab, hxy, haT, hbT, han, hbn, hnx, hny, gap⟩ :=
    gaps T (K + (P + Q) * r.natAbs)
  let a₀ : ℤ := if a' % 2 = 0 then a' else b'
  let b₀ : ℤ := if a' % 2 = 0 then b' else a'
  let x₀ : ℤ := if x' % 2 = 0 then x' else y'
  let y₀ : ℤ := if x' % 2 = 0 then y' else x'
  have hord_ab : a₀ % 2 = 0 ∧ b₀ % 2 = 1 ∧ T < g.symm a₀ ∧ T < g.symm b₀ ∧
      g.symm a₀ ≤ n' ∧ g.symm b₀ ≤ n' ∧ min |a₀| |b₀| = min |a'| |b'| := by
    unfold a₀ b₀
    split
    · exact ⟨by assumption, by omega, haT, hbT, han, hbn, rfl⟩
    · exact ⟨by omega, by omega, hbT, haT, hbn, han, min_comm _ _⟩
  have hord_xy : x₀ % 2 = 0 ∧ y₀ % 2 = 1 ∧ n' < g.symm x₀ ∧ n' < g.symm y₀ ∧
      max |x₀| |y₀| = max |x'| |y'| := by
    unfold x₀ y₀
    split
    · exact ⟨by assumption, by omega, hnx, hny, rfl⟩
    · exact ⟨by omega, by omega, hny, hnx, max_comm _ _⟩
  have hdiv0 (z : ℤ) (hz : z % 2 = 0) : (2 * m) ∣ (m * z + r) - r :=
    ⟨z / 2, by
      have hz' : z = 2 * (z / 2) := by omega
      calc (m * z + r) - r = m * z := by ring
        _ = m * (2 * (z / 2)) := congrArg (m * ·) hz'
        _ = (2 * m) * (z / 2) := by ring⟩
  have hdiv1 (z : ℤ) (hz : z % 2 = 1) : (2 * m) ∣ (m * z + r) - (m + r) :=
    ⟨z / 2, by
      have hz' : z - 1 = 2 * (z / 2) := by omega
      calc (m * z + r) - (m + r) = m * (z - 1) := by ring
        _ = m * (2 * (z / 2)) := congrArg (m * ·) hz'
        _ = (2 * m) * (z / 2) := by ring⟩
  let cut := f.symm (m * g n' + r)
  have hle_cut (z : ℤ) (hz : g.symm z ≤ n') : f.symm (m * z + r) ≤ cut :=
    le_of_not_gt fun h => by
      have := (iso _ _).mpr h
      rw [g.symm_apply_apply] at this
      omega
  have hgt_cut (z : ℤ) (hz : n' < g.symm z) : cut < f.symm (m * z + r) :=
    (iso _ _).mp (by simpa using hz)
  have hlo (u : ℤ) : |m| * |u| - |r| ≤ |m * u + r| := by
    have h := abs_sub (m * u + r) r
    rw [add_sub_cancel_right, abs_mul] at h
    linarith
  have hhi (v : ℤ) : |m * v + r| ≤ |m| * |v| + |r| := by
    have h := abs_add_le (m * v) r
    rw [abs_mul] at h
    linarith
  have hmin_lo : |m| * min |a₀| |b₀| - |r| ≤ min |m * a₀ + r| |m * b₀ + r| := by
    apply le_min
    · have := mul_le_mul_of_nonneg_left (min_le_left |a₀| |b₀|) (abs_nonneg m)
      linarith [hlo a₀]
    · have := mul_le_mul_of_nonneg_left (min_le_right |a₀| |b₀|) (abs_nonneg m)
      linarith [hlo b₀]
  have hmax_hi : max |m * x₀ + r| |m * y₀ + r| ≤ |m| * max |x₀| |y₀| + |r| := by
    apply max_le
    · have := mul_le_mul_of_nonneg_left (le_max_left |x₀| |y₀|) (abs_nonneg m)
      linarith [hhi x₀]
    · have := mul_le_mul_of_nonneg_left (le_max_right |x₀| |y₀|) (abs_nonneg m)
      linarith [hhi y₀]
  have hgap_final : (P : ℤ) * max |m * x₀ + r| |m * y₀ + r| + K <
      (Q : ℤ) * min |m * a₀ + r| |m * b₀ + r| := by
    rw [hord_ab.2.2.2.2.2.2] at hmin_lo
    rw [hord_xy.2.2.2.2] at hmax_hi
    push_cast at gap
    have hdiff : ((K : ℤ) + ((P : ℤ) + Q) * |r|) <
        (Q : ℤ) * min |a'| |b'| - (P : ℤ) * max |x'| |y'| := by linarith
    have hscaled : 1 * ((K : ℤ) + ((P : ℤ) + Q) * |r|) ≤
        |m| * ((K : ℤ) + ((P : ℤ) + Q) * |r|) :=
      mul_le_mul_of_nonneg_right hm1 (by
        have hPnn : (0 : ℤ) ≤ P := Nat.cast_nonneg P
        have hQnn : (0 : ℤ) ≤ Q := Nat.cast_nonneg Q
        have hKnn : (0 : ℤ) ≤ K := Nat.cast_nonneg K
        nlinarith [abs_nonneg r])
    have hmul := mul_lt_mul_of_pos_left hdiff (by linarith : (0 : ℤ) < |m|)
    have hPmul := mul_le_mul_of_nonneg_left hmax_hi (Nat.cast_nonneg (α := ℤ) P)
    have hQmul := mul_le_mul_of_nonneg_left hmin_lo (Nat.cast_nonneg (α := ℤ) Q)
    linarith
  exact ⟨cut, m * a₀ + r, m * b₀ + r, m * x₀ + r, m * y₀ + r,
    hdiv0 a₀ hord_ab.1, hdiv1 b₀ hord_ab.2.1, hdiv0 x₀ hord_xy.1, hdiv1 y₀ hord_xy.2.1,
    late a₀ hord_ab.2.2.1, late b₀ hord_ab.2.2.2.1,
    hle_cut a₀ hord_ab.2.2.2.2.1, hle_cut b₀ hord_ab.2.2.2.2.2.1,
    hgt_cut x₀ hord_xy.2.2.1, hgt_cut y₀ hord_xy.2.2.2.1, hgap_final⟩

/-- Under `FrequentlyLinearRank f C` (far weaker than a uniform linear cover bound),
every affine coset `mℤ + r` (`m ≠ 0`) admits joint cross-child separation below `√2`
in original magnitudes and ranks. -/
theorem frequentlyLinearRank_forces_coset_crossGap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hfreq : FrequentlyLinearRank f C)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ)
    {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (N K : ℕ) :
    ∃ n : ℕ, ∃ a b x y : ℤ,
      (2 * m) ∣ a - r ∧ (2 * m) ∣ b - (m + r) ∧
      (2 * m) ∣ x - r ∧ (2 * m) ∣ y - (m + r) ∧
      N < f.symm a ∧ N < f.symm b ∧
      f.symm a ≤ n ∧ f.symm b ≤ n ∧ n < f.symm x ∧ n < f.symm y ∧
      (P : ℤ) * max |x| |y| + K < (Q : ℤ) * min |a| |b| := by
  obtain ⟨g, hg, iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hm r
  have hgfreq := frequentlyLinearRank_coset hm iso hfreq
  exact lift_coset_crossGap hm iso
    (frequentlyLinearRank_forces_weighted_crossGap hg hgfreq hQ hPQ) N K

/-- Every bounded-ratio listing automatically has linear cover time `rankGrowth`. -/
theorem boundedRatio_linear_cover {f : ℕ ≃ ℤ} {C K : ℝ} (hbr : BoundedRatio f C K) :
    ∃ C' D' : ℕ, ∀ r : ℕ, rankGrowth f r ≤ C' * r + D' := by
  let C₀ : ℕ := Nat.ceil (max C 0) + 1
  let K₀ : ℕ := Nat.ceil (max K 0) + 1
  refine ⟨2 * C₀, 2 * K₀, fun r => ?_⟩
  let M : ℕ := C₀ * r + K₀
  have hne : (Finset.Icc (-(r : ℤ)) (r : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_max_image (Finset.Icc (-(r : ℤ)) (r : ℤ)) f.symm hne
  have hrank_eq : rankGrowth f r = f.symm x₀ :=
    le_antisymm (Finset.sup_le hx₀_max) (le_rankGrowth_of_mem_Icc f (Finset.mem_Icc.mp hx₀))
  have hbound (z : ℤ) (hz : f.symm z ≤ rankGrowth f r) : |z| ≤ (M : ℤ) := by
    by_contra! hgt
    have hx₀_bd : |x₀| ≤ (r : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hx₀)
    have hx₀R : |(x₀ : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hx₀_bd
    have hzR : (M : ℝ) < |(z : ℝ)| := by exact_mod_cast hgt
    have hC_le : C ≤ (Nat.ceil (max C 0) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    have hK_le : K ≤ (Nat.ceil (max K 0) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
    have hC0 : (C₀ : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by simp [C₀]
    have hK0 : (K₀ : ℝ) = (Nat.ceil (max K 0) : ℝ) + 1 := by simp [K₀]
    have hMR : (M : ℝ) = (C₀ : ℝ) * (r : ℝ) + (K₀ : ℝ) := by simp [M]
    have hlt : f.symm x₀ < f.symm z := by
      apply hbr x₀ z
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hceil_nn : (0 : ℝ) ≤ (Nat.ceil (max C 0) : ℝ) := Nat.cast_nonneg _
      nlinarith [abs_nonneg (x₀ : ℝ)]
    omega
  have hcard : (Finset.range (rankGrowth f r + 1)).card ≤
      (Finset.Icc (-(M : ℤ)) (M : ℤ)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hfi : f.symm (f i) ≤ rankGrowth f r := by
        rw [f.symm_apply_apply]; exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact Finset.mem_Icc.mpr (abs_le.mp (hbound (f i) hfi))
    · exact f.injective.injOn
  rw [Finset.card_range, Int.card_Icc] at hcard
  unfold M at hcard
  rw [Nat.mul_assoc]
  omega

/-- Every 4-AP-free bounded-ratio listing exhibits joint cross-child separation
below `√2` in every affine coset `mℤ + r`, with arbitrary prefix and slack. -/
theorem boundedRatio_forces_coset_crossGap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C K : ℝ} (hbr : BoundedRatio f C K) {m : ℤ} (hm : m ≠ 0) (r : ℤ)
    {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (N K' : ℕ) :
    ∃ n : ℕ, ∃ a b x y : ℤ,
      (2 * m) ∣ a - r ∧ (2 * m) ∣ b - (m + r) ∧
      (2 * m) ∣ x - r ∧ (2 * m) ∣ y - (m + r) ∧
      N < f.symm a ∧ N < f.symm b ∧
      f.symm a ≤ n ∧ f.symm b ≤ n ∧ n < f.symm x ∧ n < f.symm y ∧
      (P : ℤ) * max |x| |y| + K' < (Q : ℤ) * min |a| |b| := by
  obtain ⟨C', D', hlin⟩ := boundedRatio_linear_cover hbr
  exact linear_cover_forces_coset_crossGap hno hlin hm r hQ hPQ N K'

/-- Upgraded three-way trichotomy for Erdős Problem #195: in the finite
`liminf` linear-rank regime, the near-extremal 4-AP-free bijections are
simultaneously mod-`q` equidistributed AND satisfy joint cross-child
separation below `√2` in every affine coset `mℤ + r`. -/
theorem master_linear_rank_trichotomy :
    Erdos195Answer 4 ∨
    (∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 →
      ∀ C : ℝ, ∃ N : ℕ, ∀ r : ℕ, N ≤ r → C * (r : ℝ) < (rankGrowth f r : ℝ)) ∨
    (TauInfSet.Nonempty ∧ 2 ≤ sInf TauInfSet ∧
      ∀ q : ℕ, 2 ≤ q → ∀ δ : ℝ, 0 < δ →
        ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 ∧
          FrequentlyLinearRank f (sInf TauInfSet + δ / 2) ∧
          (∃ N : ℕ, ∀ r : ℕ, N ≤ r →
            (rankGrowth f r : ℝ) ≤ (sInf TauInfSet + δ / 2) * (r : ℝ) →
            ∀ c : ℕ, c < q →
              ((1 - δ) / (q : ℝ)) * ((rankGrowth f r : ℝ) + 1) <
                (coverPrefixCosetCount f q c r : ℝ)) ∧
          (∀ m : ℤ, m ≠ 0 → ∀ r : ℤ, ∀ P Q : ℕ, 0 < Q → P ^ 2 < 2 * Q ^ 2 →
            ∀ N K : ℕ, ∃ n : ℕ, ∃ a b x y : ℤ,
              (2 * m) ∣ a - r ∧ (2 * m) ∣ b - (m + r) ∧
              (2 * m) ∣ x - r ∧ (2 * m) ∣ y - (m + r) ∧
              N < f.symm a ∧ N < f.symm b ∧
              f.symm a ≤ n ∧ f.symm b ≤ n ∧ n < f.symm x ∧ n < f.symm y ∧
              (P : ℤ) * max |x| |y| + K < (Q : ℤ) * min |a| |b|)) := by
  rcases linear_rank_equidistribution_or_blowup_dichotomy with h4 | hblow | ⟨hne, hτ, hfam⟩
  · exact Or.inl h4
  · exact Or.inr (Or.inl hblow)
  · refine Or.inr (Or.inr ⟨hne, hτ, fun q hq δ hδ => ?_⟩)
    obtain ⟨f, hf_no, hf_freq, hequi⟩ := hfam q hq δ hδ
    exact ⟨f, hf_no, hf_freq, hequi, fun m hm r P Q hQ hPQ N K =>
      frequentlyLinearRank_forces_coset_crossGap hf_no hf_freq hm r hQ hPQ N K⟩

end Erdos195
