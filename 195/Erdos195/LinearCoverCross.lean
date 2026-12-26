module

public import Erdos195.StrongSolidDouble
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Without WeightedCrossGap P Q for any rational P/Q < sqrt(2), trailing
centers attain arbitrarily high linear rank ratios relative to their magnitude. -/
theorem superlinear_trailing_rank {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ C D T : ℕ, ∃ b : ℤ, b % 2 ≠ a % 2 ∧ (T : ℤ) < |b| ∧
      PrefixSymmetric f a b ∧ C * b.natAbs + D < f.symm b := by
  obtain ⟨a, solid⟩ := strong_solid_prefix hno hQ hPQ miss
  refine ⟨a, ?_⟩
  intro C D T
  obtain ⟨b, hb, hT, hsymm, hball⟩ := solid (2 * C + 1) (2 * D + T + 10)
  let m := C * b.natAbs + D + 1
  have hcard : (Finset.range m).card ≤ (Finset.range (f.symm b)).card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ => f.symm (2 * (k : ℤ) + a % 2))
    · intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hpar : (2 * (k : ℤ) + a % 2) % 2 = a % 2 := by omega
      have hnonneg : 0 ≤ 2 * (k : ℤ) + a % 2 := by omega
      have habs : |2 * (k : ℤ) + a % 2| ≤ ((2 * C + 1 : ℕ) : ℤ) * |b| + ↑(2 * D + T + 10) := by
        rw [abs_of_nonneg hnonneg, ← Int.natCast_natAbs b]
        have hk_le : k ≤ C * b.natAbs + D := by unfold m at hk_lt; omega
        have ha2 : a % 2 ≤ 1 := by omega
        push_cast
        have hmul : 2 * (k : ℤ) ≤ 2 * ((C : ℤ) * b.natAbs + D) := by omega
        linarith [ha2, abs_nonneg b, show (b.natAbs : ℤ) = |b| from Int.natCast_natAbs b]
      exact Finset.mem_range.mpr (hball _ hpar habs)
    · intro k₁ _ k₂ _ heq
      have hval := f.symm.injective heq
      omega
  rw [Finset.card_range, Finset.card_range] at hcard
  exact ⟨b, hb, by omega, hsymm, by unfold m at hcard; omega⟩

/-- Failure of WeightedCrossGap P Q for any rational P/Q < sqrt(2) forces
superlinear cover time (rankGrowth). -/
theorem superlinear_cover_of_no_crossGap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) (C D : ℕ) :
    ∃ r : ℕ, C * r + D < rankGrowth f r := by
  obtain ⟨_, tr⟩ := superlinear_trailing_rank hno hQ hPQ miss
  obtain ⟨b, _, _, _, hrank⟩ := tr C D 0
  refine ⟨b.natAbs, ?_⟩
  have hmem : -(b.natAbs : ℤ) ≤ b ∧ b ≤ (b.natAbs : ℤ) := by
    rw [Int.natCast_natAbs, ← abs_le]
  exact hrank.trans_le (le_rankGrowth_of_mem_Icc f hmem)

/-- Under any linear cover-time bound, WeightedCrossGap P Q holds
unconditionally for every rational P/Q < sqrt(2), prefix, and slack. -/
theorem linear_cover_forces_weighted_crossGap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C D : ℕ} (hlin : ∀ r : ℕ, rankGrowth f r ≤ C * r + D)
    {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (N K : ℕ) :
    ∃ n : ℕ, WeightedCrossGap f N K n P Q := by
  by_contra miss
  obtain ⟨r, hr⟩ := superlinear_cover_of_no_crossGap hno hQ hPQ miss C D
  exact (hr.trans_le (hlin r)).false

/-- Linear cover time is hereditary on every affine coset m*Z + r (m ≠ 0). -/
theorem coset_linear_cover {f g : ℕ ≃ ℤ} {m r : ℤ} (hm : m ≠ 0)
    (iso : ∀ x y : ℤ, g.symm x < g.symm y ↔ f.symm (m * x + r) < f.symm (m * y + r))
    {C D : ℕ} (hlin : ∀ R : ℕ, rankGrowth f R ≤ C * R + D) (R : ℕ) :
    rankGrowth g R ≤ (C * m.natAbs) * R + (C * r.natAbs + D) := by
  have hstep (z : ℤ) : g.symm z ≤ f.symm (m * z + r) := by
    have hcard : (Finset.range (g.symm z)).card ≤ (Finset.range (f.symm (m * z + r))).card := by
      apply Finset.card_le_card_of_injOn (fun i => f.symm (m * g i + r))
      · intro i hi
        have hlt : g.symm (g i) < g.symm z := by
          rw [g.symm_apply_apply]; exact Finset.mem_range.mp hi
        exact Finset.mem_range.mpr ((iso _ _).mp hlt)
      · intro i₁ _ i₂ _ heq
        have h1 := f.symm.injective heq
        have h2 := mul_left_cancel₀ hm (add_right_cancel h1)
        exact g.injective h2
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
  have hmem : -((m.natAbs * R + r.natAbs : ℕ) : ℤ) ≤ m * z + r ∧
      m * z + r ≤ ((m.natAbs * R + r.natAbs : ℕ) : ℤ) := abs_le.mp hbound
  have h1 := (hstep z).trans ((le_rankGrowth_of_mem_Icc f hmem).trans (hlin _))
  calc
    g.symm z ≤ C * (m.natAbs * R + r.natAbs) + D := h1
    _ = C * m.natAbs * R + (C * r.natAbs + D) := by ring

/-- Under any linear cover-time bound on f, every affine coset m*Z + r (m ≠ 0)
admits joint cross-child separation at every rational factor P/Q < sqrt(2)
with arbitrary prefix and additive slack, in original magnitudes and ranks. -/
theorem linear_cover_forces_coset_crossGap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C D : ℕ} (hlin : ∀ R : ℕ, rankGrowth f R ≤ C * R + D)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ)
    {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (N K : ℕ) :
    ∃ n : ℕ, ∃ a b x y : ℤ,
      (2 * m) ∣ a - r ∧ (2 * m) ∣ b - (m + r) ∧
      (2 * m) ∣ x - r ∧ (2 * m) ∣ y - (m + r) ∧
      N < f.symm a ∧ N < f.symm b ∧
      f.symm a ≤ n ∧ f.symm b ≤ n ∧ n < f.symm x ∧ n < f.symm y ∧
      (P : ℤ) * max |x| |y| + K < (Q : ℤ) * min |a| |b| := by
  obtain ⟨g, hg, iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hm r
  have hglin := coset_linear_cover hm iso hlin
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
    linear_cover_forces_weighted_crossGap hg hglin hQ hPQ T (K + (P + Q) * r.natAbs)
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

end Erdos195
