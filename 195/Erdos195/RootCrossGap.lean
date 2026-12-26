module

public import Erdos195.FullReflection
public import Erdos195.ParitySeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Both parities have an outer point before the cut and an inner one
after it, with weighted ratio P/Q and additive slack K. -/
def WeightedCrossGap (f : ℕ ≃ ℤ) (N K n P Q : ℕ) : Prop :=
  ∃ a b x y : ℤ, a % 2 ≠ b % 2 ∧ x % 2 ≠ y % 2 ∧ N < f.symm a ∧ N < f.symm b ∧
    f.symm a ≤ n ∧ f.symm b ≤ n ∧ n < f.symm x ∧ n < f.symm y ∧
    (P : ℤ) * max |x| |y| + K < (Q : ℤ) * min |a| |b|

theorem weightedCrossGap_mono {f : ℕ ≃ ℤ} {N K n P Q P' Q' : ℕ}
    (hQ : 0 < Q) (hQ' : 0 < Q') (hratio : (P' : ℤ) * Q ≤ (P : ℤ) * Q')
    (h : WeightedCrossGap f N (Q * K) n P Q) :
    WeightedCrossGap f N K n P' Q' := by
  obtain ⟨a, b, x, y, hab, hxy, ha, hb, han, hbn, hnx, hny, gap⟩ := h
  refine ⟨a, b, x, y, hab, hxy, ha, hb, han, hbn, hnx, hny, ?_⟩
  have hmx : 0 ≤ max |x| |y| := le_trans (abs_nonneg x) (le_max_left _ _)
  have hQpos : (0 : ℤ) < Q := by omega
  have hQ'pos : (1 : ℤ) ≤ Q' := by omega
  have hmul : (P : ℤ) * max |x| |y| * Q' + ((Q : ℤ) * K) * Q' < (Q : ℤ) * min |a| |b| * Q' := by
    push_cast at gap
    nlinarith
  have hle : (P' : ℤ) * Q * max |x| |y| ≤ (P : ℤ) * Q' * max |x| |y| :=
    mul_le_mul_of_nonneg_right hratio hmx
  have hK : (K : ℤ) ≤ (K : ℤ) * Q' := by nlinarith
  nlinarith

theorem crossGap_iff_weighted (f : ℕ ≃ ℤ) (N K n : ℕ) :
    CrossGap f N K n ↔ WeightedCrossGap f N K n 11 10 := by
  rfl

private theorem root_ratio_bounds {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) :
    (P : ℤ) < 2 * Q ∧ 5 * (P : ℤ) < 8 * Q ∧ 2 * (P : ℤ) < 3 * Q ∧ 11 * (P : ℤ) < 16 * Q := by
  have hp2 : (P : ℤ) ^ 2 < 2 * (Q : ℤ) ^ 2 := by exact_mod_cast hPQ
  have hq : (0 : ℤ) < Q := by omega
  have hp : (0 : ℤ) ≤ P := Nat.cast_nonneg P
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem parity_round {num den r : ℤ} (hden : 0 < den) :
    ∃ x : ℤ, x % 2 = r % 2 ∧ num - den < den * x ∧ den * x ≤ num + 2 * den := by
  let t := num / den
  let x := t + (r - t) % 2
  have ht : den * t ≤ num ∧ num < den * t + den := by
    have h1 := Int.mul_ediv_add_emod num den
    have h2 := Int.emod_nonneg num hden.ne'
    have h3 := Int.emod_lt_of_pos num hden
    exact ⟨by linarith, by linarith⟩
  have hx : x % 2 = r % 2 ∧ t ≤ x ∧ x ≤ t + 1 := by unfold x; omega
  refine ⟨x, hx.1, ?_, ?_⟩ <;> nlinarith

/-- A sufficiently large point whose predecessors are below 3/2 of its
magnitude leaves a missing midpoint of each parity, bounding WeightedCrossGap. -/
theorem cross_midpoints_weighted {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N P Q : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) {a c : ℤ}
    (ha : 2 * L + 4 < |a|) (hc : L < |c|) (hp : a % 2 ≠ c % 2) (hca : f.symm c < f.symm a)
    (prev : ∀ z, f.symm z < f.symm a → 2 * |z| < 3 * |a| - 2) :
    (Q : ℤ) * min |a| |c| ≤ (P : ℤ) * ((|a| + 2) / 2) + K := by
  have half (r : ℤ) := parity_half hno late ha r (by omega) (fun z _ hz =>
    lt_of_le_of_ne (le_of_not_gt fun h => hz.not_gt (prev _ h))
      (f.symm.injective.ne (by rintro rfl; omega)))
  obtain ⟨x, hx, ux, ax⟩ := half a
  obtain ⟨y, hy, uy, ay⟩ := half c
  by_contra! h
  have hmax : max |x| |y| ≤ (|a| + 2) / 2 := by omega
  have hmul := mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg (α := ℤ) P)
  exact miss ⟨f.symm a, a, c, x, y, hp, by omega, hN _ (by omega), hN _ hc,
    le_rfl, hca.le, ax, ay, by linarith⟩

private theorem cross_midpoints_2 {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N P Q : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) {a c : ℤ}
    (ha : 2 * L + 4 < |a|) (hc : L < |c|) (hp : a % 2 ≠ c % 2) (hca : f.symm c < f.symm a)
    (prev : ∀ z, f.symm z < f.symm a → 2 * |z| < 3 * |a| - 2) :
    2 * (Q : ℤ) * min |a| |c| ≤ (P : ℤ) * |a| + 2 * P + 2 * L := by
  have h := cross_midpoints_weighted hno late hN hL miss ha hc hp hca prev
  have h2 : 2 * ((|a| + 2) / 2) ≤ |a| + 2 := by omega
  have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℤ) P)
  linarith

private theorem scale_monoms {pZ qZ L absp : ℤ} (hq : 0 < qZ) (hqp : qZ < pZ)
    (hL0 : 0 ≤ L) (hP0 : 100 * pZ ^ 2 * qZ * (L + 10) < absp) :
    let M := pZ ^ 2 * qZ
    0 < pZ ∧ 1 ≤ pZ ^ 2 ∧ 1 ≤ M ∧ pZ ≤ M ∧ pZ ^ 2 ≤ M ∧ pZ * qZ ≤ M ∧
    qZ * L ≤ M * L ∧ pZ * L ≤ M * L ∧ pZ * qZ * L ≤ M * L ∧
    100 * (L + 10) < absp ∧ 100 * M < absp ∧
    20 * (pZ ^ 2 + pZ * qZ + pZ * L + qZ * L) < absp ∧
    40 * pZ * qZ + 8 * qZ * L < absp ∧
    40 * pZ ^ 2 * qZ < 3 * pZ * absp := by
  intro M
  have hp : 0 < pZ := by linarith
  have hp_ge : 1 ≤ pZ := by linarith
  have hq_ge : 1 ≤ qZ := by linarith
  have hp2 : 1 ≤ pZ ^ 2 := by nlinarith only [hp_ge]
  have hp_p2 : pZ ≤ pZ ^ 2 := by nlinarith only [hp_ge]
  have hq_p2 : qZ ≤ pZ ^ 2 := by linarith
  have hM1 : 1 ≤ M := mul_le_mul hp2 hq_ge (by linarith) (by linarith)
  have hp2M : pZ ^ 2 ≤ M := by
    have := mul_le_mul_of_nonneg_left hq_ge (by linarith : 0 ≤ pZ ^ 2)
    change pZ ^ 2 * 1 ≤ M at this; linarith
  have hpM : pZ ≤ M := hp_p2.trans hp2M
  have hpqM : pZ * qZ ≤ M := mul_le_mul_of_nonneg_right hp_p2 hq.le
  have hqM : qZ ≤ M := (by linarith : qZ ≤ pZ).trans hpM
  have hqLM : qZ * L ≤ M * L := mul_le_mul_of_nonneg_right hqM hL0
  have hpLM : pZ * L ≤ M * L := mul_le_mul_of_nonneg_right hpM hL0
  have hpqLM : pZ * qZ * L ≤ M * L := mul_le_mul_of_nonneg_right hpqM hL0
  have hM_mul : 100 * M * L + 1000 * M < absp := by
    have : 100 * pZ ^ 2 * qZ * (L + 10) = 100 * M * L + 1000 * M := by unfold M; ring
    linarith
  have h100L : 100 * (L + 10) < absp := by
    have := mul_le_mul_of_nonneg_right hM1 (by linarith : 0 ≤ L + 10)
    have heq : 100 * pZ ^ 2 * qZ * (L + 10) = 100 * M * (L + 10) := by unfold M; ring
    linarith
  have h100M : 100 * M < absp := by
    have : 0 ≤ M * L := mul_nonneg (by linarith) hL0
    linarith
  have h20 : 20 * (pZ ^ 2 + pZ * qZ + pZ * L + qZ * L) < absp := by linarith
  have h40 : 40 * pZ * qZ + 8 * qZ * L < absp := by linarith
  have h40p : 40 * pZ ^ 2 * qZ < 3 * pZ * absp := by
    have h1 : absp ≤ 3 * pZ * absp := by nlinarith only [hp_ge, h100M, hM1]
    have hM_eq : pZ ^ 2 * qZ = M := rfl
    linarith
  exact ⟨hp, hp2, hM1, hpM, hp2M, hpqM, hqLM, hpLM, hpqLM, h100L, h100M, h20, h40, h40p⟩

private theorem root_lead_finish {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N P Q : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) (hQ : 0 < Q) (hPQ1 : 4 * Q ≤ 3 * P) (hPQ2 : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) {b p : ℤ}
    (hP : 100 * (P : ℤ) ^ 2 * (Q : ℤ) * (L + 10) < |p|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ |p|)
    (hp : p % 2 ≠ b % 2)
    (big : 2 * (Q : ℤ) * |p| ≤ (P : ℤ) * |b| + 2 * P + 2 * L)
    {a y : ℤ} (ha : 0 ≤ a ∧ a ≤ 1 ∧ a % 2 = b % 2)
    (hy_lo : ((P : ℤ) ^ 2 + 2 * (Q : ℤ) ^ 2) * |p| - 8 * (P : ℤ) * Q < 8 * (P : ℤ) * Q * y)
    (hy_hi : 8 * (P : ℤ) * Q * y ≤ ((P : ℤ) ^ 2 + 2 * (Q : ℤ) ^ 2) * |p| + 16 * (P : ℤ) * Q)
    (hy_par : y % 2 = p % 2)
    (er : |2 * y - a| = 2 * y - a) (ev : |3 * y - 2 * a| = 3 * y - 2 * a)
    (vr : f.symm (3 * y - 2 * a) < f.symm (2 * y - a)) : False := by
  classical
  let pZ : ℤ := P
  let qZ : ℤ := Q
  have hq : 0 < qZ := Nat.cast_pos.mpr hQ
  have hlt1 : 4 * qZ ≤ 3 * pZ := show (4 : ℤ) * Q ≤ 3 * P by exact_mod_cast hPQ1
  have hlt2 : pZ ^ 2 < 2 * qZ ^ 2 := show (P : ℤ) ^ 2 < 2 * (Q : ℤ) ^ 2 by exact_mod_cast hPQ2
  have hgap : 1 ≤ 2 * qZ ^ 2 - pZ ^ 2 := by linarith
  have hqp : qZ < pZ := by nlinarith only [hq, hlt1]
  have hp2q : pZ < 2 * qZ := by nlinarith only [hq, hlt2]
  have h2q3p : 2 * qZ ^ 2 < 3 * pZ ^ 2 := by nlinarith only [hq, hlt1]
  have hL0 : 0 ≤ L := by linarith [Nat.cast_nonneg (α := ℤ) K, hL]
  have hP0 : 100 * pZ ^ 2 * qZ * (L + 10) < |p| := hP
  have hKL : (K : ℤ) ≤ L := hL
  obtain ⟨hp_pos, hp2_ge, hM1, hpM, hp2M, hpqM, hqLM, hpLM, hpqLM, hL_p, h100M, h20, h40, h3p_big⟩ :=
    scale_monoms hq hqp hL0 hP0
  have hpb_lt : |p| < |b| := by
    have hbig' : 2 * qZ * |p| ≤ pZ * |b| + 2 * pZ + 2 * L := big
    have hdiff : |p| ≤ (2 * qZ - pZ) * |p| := by nlinarith only [hp2q, abs_nonneg p]
    have hsm : 2 * pZ + 2 * L < |p| := by linarith
    nlinarith only [hbig', hdiff, hsm, hp_pos]
  have hvr_cond : (3 * pZ ^ 2 + 2 * qZ ^ 2) * |p| < 4 * pZ ^ 2 * (3 * y - 2 * a) := by
    have hcoeff : 3 * pZ ≤ 3 * pZ ^ 3 - 6 * pZ ^ 2 * qZ + 6 * pZ * qZ ^ 2 - 4 * qZ ^ 3 := by
      have hid : 3 * pZ ^ 3 - 6 * pZ ^ 2 * qZ + 6 * pZ * qZ ^ 2 - 4 * qZ ^ 3 =
          3 * pZ * (pZ - qZ) ^ 2 + qZ ^ 2 * (3 * pZ - 4 * qZ) := by ring
      rw [hid]
      have h1 : 1 ≤ (pZ - qZ) ^ 2 := by nlinarith only [hqp]
      have h2 : 0 ≤ qZ ^ 2 * (3 * pZ - 4 * qZ) := mul_nonneg (sq_nonneg qZ) (by linarith)
      nlinarith only [hp_pos, h1, h2]
    have h1 : 3 * pZ * ((pZ ^ 2 + 2 * qZ ^ 2) * |p| - 8 * pZ * qZ) < 3 * pZ * (8 * pZ * qZ * y) :=
      mul_lt_mul_of_pos_left hy_lo (by linarith)
    have h2 : 0 ≤ (3 * pZ ^ 3 - 6 * pZ ^ 2 * qZ + 6 * pZ * qZ ^ 2 - 4 * qZ ^ 3 - 3 * pZ) * |p| :=
      mul_nonneg (by linarith) (abs_nonneg p)
    have h4 : 16 * pZ ^ 2 * qZ * a ≤ 16 * pZ ^ 2 * qZ := by
      have : 0 ≤ 16 * pZ ^ 2 * qZ := mul_nonneg (by linarith) hq.le
      nlinarith only [ha.2.1, this]
    have h5 : 0 < 2 * qZ := by linarith
    have h6 : 2 * qZ * ((3 * pZ ^ 2 + 2 * qZ ^ 2) * |p|) < 2 * qZ * (4 * pZ ^ 2 * (3 * y - 2 * a)) := by
      linarith [show 3 * pZ * (8 * pZ * qZ * y) - 16 * pZ ^ 2 * qZ * a = 2 * qZ * (4 * pZ ^ 2 * (3 * y - 2 * a)) by ring,
        show 2 * qZ * ((3 * pZ ^ 2 + 2 * qZ ^ 2) * |p|) =
          3 * pZ * ((pZ ^ 2 + 2 * qZ ^ 2) * |p|) -
          (3 * pZ ^ 3 - 6 * pZ ^ 2 * qZ + 6 * pZ * qZ ^ 2 - 4 * qZ ^ 3) * |p| by ring,
        show 3 * pZ * ((pZ ^ 2 + 2 * qZ ^ 2) * |p| - 8 * pZ * qZ) =
          3 * pZ * ((pZ ^ 2 + 2 * qZ ^ 2) * |p|) - 24 * pZ ^ 2 * qZ by ring]
    exact lt_of_mul_lt_mul_left h6 h5.le
  let D (i : ℕ) := (f i) % 2 = p % 2 ∧ (3 * pZ ^ 2 + 2 * qZ ^ 2) * |p| < 4 * pZ ^ 2 * |f i|
  have hex : ∃ i, D i := by
    refine ⟨f.symm (3 * y - 2 * a), ?_⟩
    unfold D
    rw [f.apply_symm_apply, ev]
    exact ⟨by omega, hvr_cond⟩
  let s := f (Nat.find hex)
  have hs : s % 2 = p % 2 ∧ (3 * pZ ^ 2 + 2 * qZ ^ 2) * |p| < 4 * pZ ^ 2 * |s| := Nat.find_spec hex
  have hs_gt_p : |p| < |s| := by
    have h1 : 4 * pZ ^ 2 * |p| < (3 * pZ ^ 2 + 2 * qZ ^ 2) * |p| := by
      have hp_ab : 0 < |p| := by linarith
      have : 4 * pZ ^ 2 < 3 * pZ ^ 2 + 2 * qZ ^ 2 := by linarith
      exact mul_lt_mul_of_pos_right this hp_ab
    have h2 : 4 * pZ ^ 2 * |p| < 4 * pZ ^ 2 * |s| := lt_trans h1 hs.2
    exact lt_of_mul_lt_mul_left h2 (by nlinarith only [hp2_ge])
  have sr : f.symm s < f.symm (2 * y - a) := by
    unfold s; rw [f.symm_apply_apply]
    refine lt_of_le_of_lt (Nat.find_min' hex ?_) vr
    unfold D; rw [f.apply_symm_apply, ev]
    exact ⟨by omega, hvr_cond⟩
  have bs : f.symm b < f.symm s :=
    lt_of_le_of_ne (le_of_not_gt fun sb => by have := hprev _ sb; linarith)
      (f.symm.injective.ne (by intro e; exact hp (by rw [← hs.1, ← e])))
  have after (x : ℤ) (hx : x % 2 = p % 2)
      (h : (3 * pZ ^ 2 + 2 * qZ ^ 2) * |p| < 4 * pZ ^ 2 * |x|) : f.symm s ≤ f.symm x := by
    unfold s; rw [f.symm_apply_apply]
    exact Nat.find_min' hex (by unfold D; rw [f.apply_symm_apply]; exact ⟨hx, h⟩)
  have h2y_gap : pZ * (2 * y - a) + K < qZ * |p| := by
    have h1 : |p| ≤ (2 * qZ ^ 2 - pZ ^ 2) * |p| := by nlinarith only [hgap, abs_nonneg p]
    have h2 : 16 * pZ * qZ + 4 * qZ * L < |p| := by linarith
    have h3 : 0 ≤ 4 * qZ * pZ * a := mul_nonneg (mul_nonneg (by linarith) hp_pos.le) ha.1
    have h4 : 4 * qZ * (pZ * (2 * y - a) + K) < 4 * qZ * (qZ * |p|) := by
      nlinarith only [hy_hi, h1, h2, h3, hKL, hq]
    exact lt_of_mul_lt_mul_left h4 (by linarith)
  have inner : ∃ x : ℤ, x % 2 = p % 2 ∧ f.symm s < f.symm x ∧
      pZ * |x| + K < qZ * min |s| |b| := by
    by_cases h : |s| ≤ 2 * |p|
    · have hs_big : 2 * L + 4 < |s| := by linarith
      obtain ⟨x, hx, ux, sx⟩ := parity_half hno late hs_big p hL0 (fun w hw g => by
        have h1 : (3 * pZ ^ 2 + 2 * qZ ^ 2) * |p| < 6 * pZ ^ 2 * |p| := by
          have : 3 * pZ ^ 2 + 2 * qZ ^ 2 < 6 * pZ ^ 2 := by linarith
          exact mul_lt_mul_of_pos_right this (by linarith)
        have h2 : 6 * pZ ^ 2 * |p| ≤ 6 * pZ ^ 2 * |s| :=
          mul_le_mul_of_nonneg_left hs_gt_p.le (by linarith)
        have h3 : 6 * pZ ^ 2 * |s| - 4 * pZ ^ 2 ≤ 4 * pZ ^ 2 * |w| := by
          have := mul_le_mul_of_nonneg_left g (show 0 ≤ 2 * pZ ^ 2 by linarith)
          linarith
        have h4 : 4 * pZ ^ 2 < 6 * pZ ^ 2 * (|s| - |p|) := by
          have hsp : 1 ≤ |s| - |p| := by omega
          nlinarith only [hp2_ge, hsp]
        have hw_cond : (3 * pZ ^ 2 + 2 * qZ ^ 2) * |p| < 4 * pZ ^ 2 * |w| := by linarith
        exact lt_of_le_of_ne (after w hw hw_cond)
          (f.symm.injective.ne (by intro e; rw [← e] at g; linarith [hs_big, hL0])))
      refine ⟨x, hx, sx, ?_⟩
      have hxs : pZ * |x| + K < qZ * |s| := by
        have h1 : 2 * pZ * |x| ≤ pZ * |s| + 2 * pZ := by nlinarith only [ux, hp_pos]
        have h2 : |s| ≤ (2 * qZ - pZ) * |s| := by nlinarith only [hp2q, abs_nonneg s]
        have h3 : 2 * pZ + 2 * L < |p| := by linarith
        nlinarith only [h1, h2, h3, hs_gt_p, hKL]
      have hxb : pZ * |x| + K < qZ * |b| := by
        have h1 : |x| ≤ |p| + 1 := by omega
        have h2 : |p| ≤ (2 * qZ ^ 2 - pZ ^ 2) * |p| := by nlinarith only [hgap, abs_nonneg p]
        have h3 : 2 * pZ * qZ + 2 * qZ * L + pZ ^ 2 + pZ * L < |p| := by linarith
        have hpx : pZ * |x| ≤ pZ * |p| + pZ := by nlinarith only [h1, hp_pos]
        have hqb : 2 * qZ ^ 2 * |p| - 2 * pZ * qZ - 2 * qZ * L ≤ qZ * (pZ * |b|) := by
          nlinarith only [big, hq]
        have h4 : pZ * (pZ * |x| + K) < pZ * (qZ * |b|) := by
          nlinarith only [hpx, hqb, h2, h3, hKL, hp_pos]
        nlinarith only [h4, hp_pos]
      rw [mul_min_of_nonneg _ _ hq.le]
      exact lt_min hxs hxb
    · have hs2p : 2 * |p| < |s| := lt_of_not_ge h
      obtain ⟨x, hx, hx_lo, hx_hi⟩ :=
        parity_round (num := (pZ ^ 2 + 2 * qZ ^ 2) * |p|) (den := 2 * pZ ^ 2) (r := p)
          (by linarith)
      have hx_pos : 0 < x := by
        have h1 : 2 * pZ ^ 2 < (pZ ^ 2 + 2 * qZ ^ 2) * |p| := by
          have ha2 : 2 * pZ ^ 2 < (pZ ^ 2 + 2 * qZ ^ 2) * 10 := by linarith
          have ha3 : 10 ≤ |p| := by linarith
          nlinarith only [ha2, ha3, hp2_ge, hq]
        have h2 : 0 < 2 * pZ ^ 2 * x := by linarith
        exact pos_of_mul_pos_right h2 (by linarith)
      have hx_abs : |x| = x := abs_of_pos hx_pos
      have hx_cond : (3 * pZ ^ 2 + 2 * qZ ^ 2) * |p| < 4 * pZ ^ 2 * |x| := by
        rw [hx_abs]
        have h1 : |p| ≤ (2 * qZ ^ 2 - pZ ^ 2) * |p| := by nlinarith only [hgap, abs_nonneg p]
        have h2 : 4 * pZ ^ 2 < |p| := by linarith
        linarith
      have hx_lt_s : |x| < |s| := by
        rw [hx_abs]
        have h1 : |p| ≤ (3 * pZ ^ 2 - 2 * qZ ^ 2) * |p| := by nlinarith only [h2q3p, abs_nonneg p]
        have h2 : 4 * pZ ^ 2 < |p| := by linarith
        have h3 : 2 * pZ ^ 2 * x < 2 * pZ ^ 2 * (2 * |p|) := by linarith
        have h4 : x < 2 * |p| := lt_of_mul_lt_mul_left h3 (by linarith)
        linarith
      refine ⟨x, hx, lt_of_le_of_ne (after x hx hx_cond)
        (f.symm.injective.ne (by intro e; rw [e] at hx_lt_s; exact lt_irrefl _ hx_lt_s)), ?_⟩
      have hxb : pZ * |x| + K < qZ * |b| := by
        rw [hx_abs]
        have h1 : |p| ≤ (2 * qZ ^ 2 - pZ ^ 2) * |p| := by nlinarith only [hgap, abs_nonneg p]
        have h2 : 4 * pZ * qZ + 4 * qZ * L + 4 * pZ ^ 2 + 2 * pZ * L < |p| := by linarith
        have h3 : 2 * qZ * (2 * qZ * |p| - 2 * pZ - 2 * L) ≤ 2 * pZ * (qZ * |b|) := by
          nlinarith only [big, hq]
        have h4 : 2 * pZ * (pZ * x + K) < 2 * pZ * (qZ * |b|) := by
          nlinarith only [hx_hi, h1, h2, h3, hKL, hp_pos]
        exact lt_of_mul_lt_mul_left h4 (by linarith)
      have hxs : pZ * |x| + K < qZ * |s| := by
        rw [hx_abs]
        have hdiff : pZ * qZ ≤ 4 * pZ * qZ - pZ ^ 2 - 2 * qZ ^ 2 := by
          have hid : 4 * pZ * qZ - pZ ^ 2 - 2 * qZ ^ 2 - pZ * qZ = (2 * qZ - pZ) * (pZ - qZ) := by ring
          have hnn : 0 ≤ (2 * qZ - pZ) * (pZ - qZ) := mul_nonneg (by linarith) (by linarith)
          linarith
        have h1 : 4 * pZ ^ 2 + 2 * pZ * L < pZ * qZ * |p| := by
          have ha1 : 1 ≤ pZ * qZ := mul_le_mul (by linarith : (1 : ℤ) ≤ pZ) (by linarith : (1 : ℤ) ≤ qZ) (by linarith) hp_pos.le
          have ha4 : 4 * pZ ^ 2 + 2 * pZ * L < |p| := by linarith
          nlinarith only [ha1, ha4, abs_nonneg p]
        have h2 : 2 * pZ * qZ * (2 * |p|) < 2 * pZ * qZ * |s| :=
          mul_lt_mul_of_pos_left hs2p (mul_pos (by linarith) hq)
        have h3 : 2 * pZ * (pZ * x + K) < 2 * pZ * (qZ * |s|) := by
          have hdiff' : pZ * qZ * |p| ≤ (4 * pZ * qZ - pZ ^ 2 - 2 * qZ ^ 2) * |p| :=
            mul_le_mul_of_nonneg_right hdiff (abs_nonneg p)
          nlinarith only [hx_hi, hdiff', h1, h2, hKL, hp_pos]
        nlinarith only [h3, hp_pos]
      rw [mul_min_of_nonneg _ _ hq.le]
      exact lt_min hxs hxb
  obtain ⟨x, hx, sx, gap⟩ := inner
  have hL_s : L < |s| := by linarith
  have hL_b : L < |b| := by linarith
  have h2y_min : pZ * |2 * y - a| + K < qZ * min |s| |b| := by
    rw [er]
    exact lt_of_lt_of_le h2y_gap (mul_le_mul_of_nonneg_left (le_min hs_gt_p.le hpb_lt.le) hq.le)
  have hmax_gap : pZ * max |x| |2 * y - a| + K < qZ * min |s| |b| := by
    rcases le_or_gt |x| |2 * y - a| with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h.le]
  exact miss ⟨f.symm s, s, b, x, 2 * y - a, by omega, by omega, hN _ hL_s, hN _ hL_b,
    le_rfl, bs.le, sx, sr, hmax_gap⟩

/-- If sufficiently late global magnitude records switch parity, there is
a cut with WeightedCrossGap P Q for every P/Q < sqrt(2) (with 4Q ≤ 3P). -/
theorem root_no_lead_switch {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N P Q : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) (hQ : 0 < Q) (hPQ1 : 4 * Q ≤ 3 * P) (hPQ2 : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) {b p : ℤ}
    (hP : 100 * (P : ℤ) ^ 2 * (Q : ℤ) * (L + 10) < |p|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ |p|)
    (hp : p % 2 ≠ b % 2) (hpb : f.symm p < f.symm b) (hb : |p| < |b|) : False := by
  let pZ : ℤ := P
  let qZ : ℤ := Q
  have hq : 0 < qZ := Nat.cast_pos.mpr hQ
  have hlt1 : 4 * qZ ≤ 3 * pZ := show (4 : ℤ) * Q ≤ 3 * P by exact_mod_cast hPQ1
  have hlt2 : pZ ^ 2 < 2 * qZ ^ 2 := show (P : ℤ) ^ 2 < 2 * (Q : ℤ) ^ 2 by exact_mod_cast hPQ2
  have hgap : 1 ≤ 2 * qZ ^ 2 - pZ ^ 2 := by linarith
  have hqp : qZ < pZ := by nlinarith only [hq, hlt1]
  have hp2q : pZ < 2 * qZ := by nlinarith only [hq, hlt2]
  have hp_pos : 0 < pZ := by linarith
  have hp2_ge : 1 ≤ pZ ^ 2 := by nlinarith only [hp_pos]
  have hL0 : 0 ≤ L := by linarith [Nat.cast_nonneg (α := ℤ) K, hL]
  have hKL : (K : ℤ) ≤ L := hL
  have hP0 : 100 * pZ ^ 2 * qZ * (L + 10) < |p| := hP
  obtain ⟨hp_pos, hp2_ge, hM1, hpM, hp2M, hpqM, hqLM, hpLM, hpqLM, hL_p, h100M, h20, h40, _⟩ :=
    scale_monoms hq hqp hL0 hP0
  have big : 2 * qZ * |p| ≤ pZ * |b| + 2 * pZ + 2 * L := by
    have := cross_midpoints_2 hno late hN hL miss (by linarith) (by linarith) hp.symm hpb
      (fun z hz => by have := hprev z hz; linarith)
    rwa [min_eq_right hb.le] at this
  have small (z : ℤ) (hz : z % 2 = b % 2) (zb : f.symm z < f.symm b) :
      2 * qZ * |z| ≤ pZ * |p| + 2 * pZ + 2 * L := by
    by_contra! h
    have hz_le := hprev z zb
    have hz_gt_half : |p| < 2 * |z| := by
      have h1 : qZ * |p| < 2 * qZ * |z| := by nlinarith only [h, hqp, hp_pos, hL0, abs_nonneg p]
      nlinarith only [h1, hq]
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show z ≠ p by
      intro e; exact hp (by rw [← e, hz]))) with zp | pz
    · have hc := cross_midpoints_2 hno late hN hL miss (by linarith) (by linarith) (by omega) zp
        (fun w hw => by have := hprev w (hw.trans hpb); linarith)
      rw [min_eq_right hz_le] at hc
      linarith
    · have h2p_lt : 2 * |p| < 3 * |z| - 2 := by
        have h1 : 2 * qZ * (3 * |z| - 2) = 3 * (2 * qZ * |z|) - 4 * qZ := by ring
        have h2 : 4 * qZ ≤ 3 * pZ := hlt1
        have h3 : 2 * qZ * (2 * |p|) < 2 * qZ * (3 * |z| - 2) := by
          nlinarith only [h1, h2, h, hqp, hp_pos, hL0, abs_nonneg p]
        exact lt_of_mul_lt_mul_left h3 (by linarith)
      have hc := cross_midpoints_2 hno late hN hL miss (by linarith) (by linarith) (by omega) pz
        (fun w hw => by have := hprev w (hw.trans zb); linarith)
      rw [min_eq_left hz_le] at hc
      have h1 : |z| ≤ (2 * qZ - pZ) * |z| := by nlinarith only [hp2q, abs_nonneg z]
      have h2 : 2 * pZ + 2 * L < |z| := by linarith
      linarith
  let a := b % 2
  have ha : 0 ≤ a ∧ a ≤ 1 ∧ a % 2 = b % 2 := by unfold a; omega
  obtain ⟨y, hy_par, hy_lo, hy_hi⟩ :=
    parity_round (num := (pZ ^ 2 + 2 * qZ ^ 2) * |p|) (den := 8 * pZ * qZ) (r := p)
      (by exact mul_pos (by linarith) hq)
  have hpq_pos : 0 < pZ * qZ := mul_pos hp_pos hq
  have hy_L : L < y := by
    have ha1 : 8 * pZ * qZ * (L + 1) < (pZ ^ 2 + 2 * qZ ^ 2) * |p| := by
      have hc3 : 8 * pZ * qZ * (L + 1) < |p| := by linarith
      have hc4 : 1 ≤ pZ ^ 2 + 2 * qZ ^ 2 := by linarith
      nlinarith only [hc3, hc4, abs_nonneg p]
    have hmul : 8 * pZ * qZ * L < 8 * pZ * qZ * y := by linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hy_pos : 0 < y := by linarith
  have er : |2 * y - a| = 2 * y - a := abs_of_pos (by linarith)
  have ev : |3 * y - 2 * a| = 3 * y - 2 * a := abs_of_pos (by linarith)
  have yb : f.symm y < f.symm b := by
    obtain ⟨z, hz_par, hz_lo, hz_hi⟩ :=
      parity_round (num := (3 * pZ ^ 2 + 2 * qZ ^ 2) * |p|) (den := 8 * pZ * qZ) (r := b)
        (by linarith)
    have hz_big : pZ * |p| + 2 * pZ + 2 * L < 2 * qZ * z := by
      have h1 : |p| ≤ (2 * qZ ^ 2 - pZ ^ 2) * |p| := by nlinarith only [hgap, abs_nonneg p]
      have h2 : 8 * pZ * qZ + 8 * pZ ^ 2 + 8 * pZ * L < |p| := by linarith
      have h3 : 4 * pZ * (pZ * |p| + 2 * pZ + 2 * L) < 4 * pZ * (2 * qZ * z) := by
        nlinarith only [hz_lo, h1, h2]
      exact lt_of_mul_lt_mul_left h3 (by linarith)
    have hz_pos : 0 < z := by
      have : 0 < 2 * qZ * z := by nlinarith only [hz_big, hp_pos, hL0, abs_nonneg p]
      exact pos_of_mul_pos_right this (by linarith)
    have hz_abs : |z| = z := abs_of_pos hz_pos
    have hz_gap : pZ * z + K < qZ * |p| := by
      have h1 : 3 * |p| ≤ 3 * (2 * qZ ^ 2 - pZ ^ 2) * |p| := by nlinarith only [hgap, abs_nonneg p]
      have h2 : 16 * pZ * qZ + 8 * qZ * L < 3 * |p| := by linarith
      have h3 : 8 * qZ * (pZ * z + K) < 8 * qZ * (qZ * |p|) := by
        nlinarith only [hz_hi, h1, h2, hKL, hq]
      exact lt_of_mul_lt_mul_left h3 (by linarith)
    have bz : f.symm b < f.symm z :=
      lt_of_le_of_ne (le_of_not_gt fun zb => by
        have := small z hz_par zb; rw [hz_abs] at this; linarith)
        (f.symm.injective.ne (by
          intro e
          have he : |z| = |b| := congrArg abs e.symm
          rw [hz_abs] at he
          have h1 : pZ * |b| < qZ * |p| := by
            rw [← he]; linarith [hz_gap, Nat.cast_nonneg (α := ℤ) K]
          have h2 : qZ * |p| < pZ * |p| := mul_lt_mul_of_pos_right hqp (by linarith)
          have h3 : pZ * |p| < pZ * |b| := mul_lt_mul_of_pos_left hb hp_pos
          linarith))
    have hy_lt_p : pZ * y < qZ * |p| := by
      have h2 : 16 * pZ * qZ < |p| := by linarith
      have h3 : (pZ ^ 2 + 2 * qZ ^ 2) + 1 ≤ 8 * qZ ^ 2 := by linarith
      have h4 : 8 * qZ * (pZ * y) < 8 * qZ * (qZ * |p|) := by
        nlinarith only [hy_hi, h2, h3, abs_nonneg p]
      exact lt_of_mul_lt_mul_left h4 (by linarith)
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show y ≠ b by
      intro e
      have he : |y| = |b| := congrArg abs e
      rw [abs_of_pos hy_pos] at he
      rw [he] at hy_lt_p
      have h2 : qZ * |p| < pZ * |p| := mul_lt_mul_of_pos_right hqp (by linarith)
      have h3 : pZ * |p| < pZ * |b| := mul_lt_mul_of_pos_left hb hp_pos
      linarith)) with h | h
    · exact h
    have hy_lt_z : y < z := by
      have h1 : 24 * pZ * qZ < 2 * pZ ^ 2 * |p| := by
        have ha2 : 24 * pZ * qZ < |p| := by linarith
        nlinarith only [ha2, hp2_ge, abs_nonneg p]
      have h2 : 8 * pZ * qZ * y < 8 * pZ * qZ * z := by linarith
      exact lt_of_mul_lt_mul_left h2 (by linarith)
    have hmax : max |y| |z| = z := by rw [abs_of_pos hy_pos, hz_abs, max_eq_right hy_lt_z.le]
    have hmin : min |p| |b| = |p| := min_eq_left hb.le
    exact (miss ⟨f.symm b, p, b, y, z, hp, by omega, hN _ (by linarith), hN _ (by linarith),
      hpb.le, le_rfl, h, bz, by rw [hmax, hmin]; exact hz_gap⟩).elim
  have br : f.symm b < f.symm (2 * y - a) := by
    have hbig : pZ * |p| + 2 * pZ + 2 * L < 2 * qZ * (2 * y - a) := by
      have h1 : |p| ≤ (2 * qZ ^ 2 - pZ ^ 2) * |p| := by nlinarith only [hgap, abs_nonneg p]
      have h2 : 12 * pZ * qZ + 4 * pZ ^ 2 + 4 * pZ * L < |p| := by linarith
      have h3 : 4 * pZ * qZ * a ≤ 4 * pZ * qZ := by nlinarith only [ha.2.1, hpq_pos]
      have h4 : 2 * pZ * (pZ * |p| + 2 * pZ + 2 * L) < 2 * pZ * (2 * qZ * (2 * y - a)) := by
        nlinarith only [hy_lo, h1, h2, h3]
      exact lt_of_mul_lt_mul_left h4 (by linarith)
    have h2y_lt_p : 2 * y - a < |p| := by
      have h1 : |p| ≤ (2 * qZ ^ 2 - pZ ^ 2) * |p| := by nlinarith only [hgap, abs_nonneg p]
      have h2 : 16 * pZ * qZ < |p| := by linarith
      have h3 : 0 ≤ 4 * qZ * pZ * a := mul_nonneg (mul_nonneg (by linarith) hp_pos.le) ha.1
      have h4 : 4 * qZ * (pZ * (2 * y - a)) < 4 * qZ * (qZ * |p|) := by
        nlinarith only [hy_hi, h1, h2, h3]
      have h5 : pZ * (2 * y - a) < qZ * |p| := lt_of_mul_lt_mul_left h4 (by linarith)
      nlinarith only [h5, hqp, hp_pos, abs_nonneg p]
    exact lt_of_le_of_ne (le_of_not_gt fun rb => by
      have := small (2 * y - a) (by omega) rb; rw [er] at this; linarith)
      (f.symm.injective.ne (by
        intro e; have := congrArg abs e; rw [er] at this; linarith))
  have vr : f.symm (3 * y - 2 * a) < f.symm (2 * y - a) := by
    have ay := (le_rankGrowth_of_mem_Icc f (r := 2) (x := a) (by omega)).trans_lt
      (late y (by rw [abs_of_pos hy_pos]; exact hy_L))
    rw [show 3 * y - 2 * a = 2 * (2 * y - a) - y by omega]
    exact closed_three_ap_law hno ay (yb.trans br) rfl
  exact root_lead_finish hno late hN hL hQ hPQ1 hPQ2 miss hP hprev hp big ha hy_lo
    (by linarith [hy_hi]) hy_par er ev vr

/-- Without WeightedCrossGap P Q for any P/Q < sqrt(2), the global magnitude
record eventually stays in one parity, and trailing values trail by at least 3/2. -/
theorem root_permanent_lead {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K P Q : ℕ}
    (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a T : ℤ, 0 ≤ T ∧ ∀ b : ℤ, b % 2 ≠ a % 2 → T < |b| →
      ∃ p : ℤ, p % 2 = a % 2 ∧ f.symm p < f.symm b ∧ 3 * |b| ≤ 2 * |p| + 2 ∧
        ∀ z, f.symm z < f.symm b → |z| ≤ |p| := by
  by_cases hsmall : 3 * P < 4 * Q
  · have miss' : ¬ ∃ n, WeightedCrossGap f N (3 * K) n 4 3 := fun ⟨n, h⟩ =>
      miss ⟨n, weightedCrossGap_mono (by decide) hQ (by omega) h⟩
    exact root_permanent_lead hno (by decide : 0 < 3) (by decide : 4 ^ 2 < 2 * 3 ^ 2) miss'
  have hPQ1 : 4 * Q ≤ 3 * P := Nat.le_of_not_lt hsmall
  let R := max N (rankGrowth f 2)
  let M := (Finset.range (R + 1)).sup (fun i => (f i).natAbs)
  let L := max (K : ℤ) M
  have hL : K ≤ L := le_max_left _ _
  have large (z : ℤ) (hz : L < |z|) : R < f.symm z := by
    by_contra! h
    have hm : (f (f.symm z)).natAbs ≤ M :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm
    rw [← Int.natCast_natAbs] at hz
    unfold L at hz
    omega
  have late (z : ℤ) (hz : L < |z|) := (le_max_right N (rankGrowth f 2)).trans_lt (large z hz)
  have hN (z : ℤ) (hz : L < |z|) := (le_max_left N (rankGrowth f 2)).trans_lt (large z hz)
  let D : ℤ := 100 * (P : ℤ) ^ 2 * (Q : ℤ) * (L + 10) + 1
  let t := f.symm D
  have mem : t ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range (t + 1)) (fun i => |f i|) ⟨t, mem⟩
  let a := f i
  have ha : 100 * (P : ℤ) ^ 2 * (Q : ℤ) * (L + 10) < |a| := by
    have ht : |f (f.symm D)| ≤ |a| := hmax t mem
    rw [f.apply_symm_apply] at ht
    have := le_abs_self D
    unfold D at *
    omega
  have base (z : ℤ) (hz : f.symm z ≤ t) : |z| ≤ |a| := by
    have hh := hmax (f.symm z) (Finset.mem_range.mpr (by omega))
    simpa [a] using hh
  have lead (n : ℕ) (hn : t ≤ n) :
      ∃ p : ℤ, p % 2 = a % 2 ∧ f.symm p ≤ n ∧ |a| ≤ |p| ∧
        ∀ z, f.symm z ≤ n → |z| ≤ |p| := by
    induction hn with
    | refl =>
      refine ⟨a, rfl, ?_, le_rfl, base⟩
      unfold a
      rw [f.symm_apply_apply]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    | @step n _ ih =>
      obtain ⟨p, hp, rp, ap, prev⟩ := ih
      let b := f (n + 1)
      have rb : f.symm b = n + 1 := f.symm_apply_apply _
      have bound (z : ℤ) (hz : f.symm z ≤ n + 1) : |z| ≤ |p| ∨ z = b := by
        rcases lt_or_eq_of_le hz with h | h
        · exact .inl (prev z (by omega))
        · exact .inr (f.symm.injective (h.trans rb.symm))
      rcases le_or_gt |b| |p| with h | h
      · refine ⟨p, hp, by omega, ap, fun z hz => ?_⟩
        rcases bound z hz with he | rfl
        · exact he
        · exact h
      have eq : p % 2 = b % 2 := by
        by_contra ne
        exact root_no_lead_switch hno late hN hL hQ hPQ1 hPQ miss (ha.trans_le ap)
          (fun z hz => prev z (by omega)) ne (by omega) h
      refine ⟨b, eq.symm.trans hp, rb.le, ap.trans h.le, fun z hz => ?_⟩
      rcases bound z hz with he | rfl
      · exact he.trans h.le
      · exact le_rfl
  refine ⟨a, |a|, abs_nonneg _, ?_⟩
  intro b hb big
  have tb : t < f.symm b := lt_of_not_ge fun h => big.not_ge (base b h)
  obtain ⟨p, hp, rp, ap, prev⟩ := lead (f.symm b - 1) (by omega)
  have pb : f.symm p < f.symm b := by omega
  have bound (z : ℤ) (hz : f.symm z < f.symm b) := prev z (by omega)
  have ne : p % 2 ≠ b % 2 := by omega
  have bp : |b| ≤ |p| := le_of_not_gt (root_no_lead_switch hno late hN hL hQ hPQ1 hPQ miss
    (ha.trans_le ap) bound ne pb)
  refine ⟨p, hp, pb, ?_, bound⟩
  by_contra! h
  have hL0 : 0 ≤ L := by linarith [Nat.cast_nonneg (α := ℤ) K, hL]
  have h1PQ : 1 ≤ (P : ℤ) ^ 2 * Q := by
    have hq1 : (1 : ℤ) ≤ Q := by omega
    have hp1 : (1 : ℤ) ≤ P := by omega
    nlinarith only [hq1, hp1]
  have haL : 100 * (L + 10) < |a| := by nlinarith only [ha, h1PQ, hL0]
  have h1 := cross_midpoints_2 hno late hN hL miss
    (by linarith) (by linarith) ne.symm pb
    (fun z hz => by have := bound z hz; linarith)
  rw [min_eq_left bp] at h1
  have hp2q := (root_ratio_bounds hQ hPQ).1
  have h2 : (2 * (Q : ℤ) - P) * |p| ≥ |p| := by nlinarith
  nlinarith

/-- Without WeightedCrossGap P Q for any P/Q < sqrt(2), every sufficiently
large trailing point follows all leading points below Q/P of its radius. -/
theorem root_parity_precedence {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K P Q : ℕ}
    (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a T : ℤ, K ≤ T ∧ ∀ b : ℤ, b % 2 ≠ a % 2 → T < |b| →
      ∀ x : ℤ, x % 2 = a % 2 → (P : ℤ) * |x| + K < (Q : ℤ) * |b| → f.symm x < f.symm b := by
  classical
  obtain ⟨a, T, hT, lead⟩ := root_permanent_lead hno hQ hPQ miss
  have hp2q := (root_ratio_bounds hQ hPQ).1
  let R := max N (rankGrowth f 2)
  let M := (Finset.range (R + 1)).sup (fun i => (f i).natAbs)
  let L := max T (max (K : ℤ) M)
  have large (z : ℤ) (hz : L < |z|) : R < f.symm z := by
    by_contra! h
    have hm : (f (f.symm z)).natAbs ≤ M :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm
    rw [← Int.natCast_natAbs] at hz
    unfold L at hz
    omega
  have late (z : ℤ) (hz : L < |z|) := (le_max_right N (rankGrowth f 2)).trans_lt (large z hz)
  have hN (z : ℤ) (hz : L < |z|) := (le_max_left N (rankGrowth f 2)).trans_lt (large z hz)
  have hL : T ≤ L ∧ K ≤ L := by unfold L; omega
  refine ⟨a, 10 * (L + (P : ℤ) + 10), by omega, ?_⟩
  intro b hb big x hx size
  let S := (Finset.range (f.symm b + 1)).filter fun i => f i % 2 = b % 2
  have mem : f.symm b ∈ S := by simp [S]
  obtain ⟨i, hi, top⟩ := Finset.exists_max_image S (fun j => |f j|) ⟨_, mem⟩
  have high : |b| ≤ |f i| := by simpa using top _ mem
  obtain ⟨hi, par⟩ := Finset.mem_filter.mp hi
  have ib : f.symm (f i) ≤ f.symm b := by simpa using Finset.mem_range.mp hi
  have recd (z : ℤ) (hz : z % 2 = (f i) % 2) (far : |f i| < |z|) : f.symm (f i) < f.symm z := by
    by_contra! h
    have hz' : f.symm z ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by simpa using hz.trans par⟩
    exact far.not_ge (by simpa using top _ hz')
  obtain ⟨p, hp, pi, wide, _⟩ := lead (f i) (by omega) (by omega)
  obtain ⟨y, hy, sy, iy⟩ := parity_half hno late (by omega : 2 * L + 4 < |f i|) (f i)
    (by omega) (fun z hz h => recd z hz (by omega))
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show x ≠ b by
    intro e; exact hb (e ▸ hx))) with e | e
  · exact e
  have hpy : (P : ℤ) * |y| + K < (Q : ℤ) * |f i| := by
    have h1 : 2 * (P : ℤ) * |y| ≤ (P : ℤ) * |f i| + 2 * P := by nlinarith
    have h2 : (2 * (Q : ℤ) - P) * |f i| ≥ |f i| := by nlinarith
    nlinarith
  have hpx : (P : ℤ) * |x| + K < (Q : ℤ) * |f i| := by nlinarith
  have hmin : |f i| ≤ min |p| |f i| := le_min (by omega) le_rfl
  have hmax_gap : (P : ℤ) * max |x| |y| + K < (Q : ℤ) * min |p| |f i| := by
    have hle : (Q : ℤ) * |f i| ≤ (Q : ℤ) * min |p| |f i| := mul_le_mul_of_nonneg_left hmin (by omega)
    rcases le_or_gt |x| |y| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h.le]; linarith
  exact (miss ⟨_, p, f i, x, y, by omega, by omega, hN _ (by omega), hN _ (by omega),
    pi.le, le_rfl, ib.trans_lt e, iy, hmax_gap⟩).elim

/-- Reflection about a large trailing point preserves earlier leading points
at distance at least 3/2 of |b|, using P/Q < sqrt(2). -/
theorem root_parity_reflection {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {K P Q : ℕ}
    {a T : ℤ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (hT : K ≤ T)
    (order : ∀ b : ℤ, b % 2 ≠ a % 2 → T < |b| →
      ∀ x : ℤ, x % 2 = a % 2 → (P : ℤ) * |x| + K < (Q : ℤ) * |b| → f.symm x < f.symm b)
    {b x : ℤ} (hb : b % 2 ≠ a % 2) (big : 4 * T + 10 < |b|) (hx : x % 2 = a % 2)
    (early : f.symm x < f.symm b) (far : 3 * |b| ≤ 2 * |x - b|) :
    f.symm (2 * b - x) < f.symm b := by
  have h58 := (root_ratio_bounds hQ hPQ).2.1
  have hgeo : 2 * |b| ≤ |3 * b - 2 * x| ∧ 8 * |2 * b - x| ≤ 5 * |3 * b - 2 * x| := by
    simp only [abs_eq_max_neg] at far ⊢
    omega
  have hbound : (P : ℤ) * |2 * b - x| + K < (Q : ℤ) * |3 * b - 2 * x| := by
    have h1 : (8 * (Q : ℤ) - 5 * P) * |3 * b - 2 * x| ≥ |3 * b - 2 * x| := by nlinarith
    nlinarith
  have h := order (3 * b - 2 * x) (by omega) (by omega) (2 * b - x) (by omega) hbound
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show 2 * b - x ≠ b by
    intro e; have h1 : x = b := by omega
    exact hb (h1 ▸ hx))) with e | e
  · exact e
  rw [show 3 * b - 2 * x = 2 * (2 * b - x) - b by omega] at h
  exact (lt_asymm h (closed_three_ap_law hno early e (by omega))).elim

/-- From root-two precedence, every sufficiently large trailing point is the
exact midpoint of the preceding leading extrema. -/
theorem root_centers_of_order {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {K P Q : ℕ}
    {a T : ℤ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (hT : K ≤ T)
    (order : ∀ b : ℤ, b % 2 ≠ a % 2 → T < |b| →
      ∀ x : ℤ, x % 2 = a % 2 → (P : ℤ) * |x| + K < (Q : ℤ) * |b| → f.symm x < f.symm b) :
    ∀ b : ℤ, b % 2 ≠ a % 2 → 10 * (T + (P : ℤ) + 10) < |b| → CenteredPrefix f a b := by
  classical
  have h23 := (root_ratio_bounds hQ hPQ).2.2.1
  intro b hb big
  let w := -(2 * b) / 3
  let z := w + (a - w) % 2
  have hz : z % 2 = a % 2 ∧ 3 * |z| ≤ 2 * |b| + 6 ∧ 3 * |b| ≤ 2 * |z - b| := by
    unfold z w
    simp only [abs_eq_max_neg] at big ⊢
    omega
  have hz_gap : (P : ℤ) * |z| + K < (Q : ℤ) * |b| := by
    have h1 : (3 * (Q : ℤ) - 2 * P) * |b| ≥ |b| := by nlinarith
    nlinarith
  let S := (Finset.range (f.symm b)).filter fun i => f i % 2 = a % 2
  have mem (x : ℤ) (hx : x % 2 = a % 2) (e : f.symm x < f.symm b) : f.symm x ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e, by simpa using hx⟩
  have mz := mem z hz.1 (order b hb (by omega) z hz.1 hz_gap)
  obtain ⟨i, hi, top⟩ := Finset.exists_max_image S (fun j => |f j - b|) ⟨_, mz⟩
  obtain ⟨hi, par⟩ := Finset.mem_filter.mp hi
  have e : f.symm (f i) < f.symm b := by simpa using Finset.mem_range.mp hi
  have far : 3 * |b| ≤ 2 * |f i - b| := hz.2.2.trans (by
    have hh : |z - b| ≤ |f i - b| := by simpa using top _ mz
    omega)
  have reflected := root_parity_reflection hno hQ hPQ hT order hb (by omega) par e far
  have bound (x : ℤ) (hx : x % 2 = a % 2) (ex : f.symm x < f.symm b) :
      |x - b| ≤ |f i - b| := by simpa using top _ (mem x hx ex)
  rcases le_or_gt b (f i) with h | h
  · rw [abs_of_nonneg (by omega : 0 ≤ f i - b)] at far
    refine ⟨2 * b - f i, f i, by omega, par, reflected, e, by omega, by omega, ?_⟩
    intro x hx ex
    have hh := bound x hx ex
    rw [abs_of_nonneg (by omega : 0 ≤ f i - b)] at hh
    rw [abs_eq_max_neg] at hh
    omega
  · rw [abs_of_neg (by omega : f i - b < 0)] at far
    refine ⟨f i, 2 * b - f i, par, by omega, e, reflected, by omega, by omega, ?_⟩
    intro x hx ex
    have hh := bound x hx ex
    rw [abs_of_neg (by omega : f i - b < 0)] at hh
    rw [abs_eq_max_neg] at hh
    omega

theorem root_parity_centers {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K P Q : ℕ}
    (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a T : ℤ, 0 ≤ T ∧ ∀ b : ℤ, b % 2 ≠ a % 2 → T < |b| → CenteredPrefix f a b := by
  obtain ⟨a, T, hT, order⟩ := root_parity_precedence hno hQ hPQ miss
  exact ⟨a, 10 * (T + (P : ℤ) + 10), by omega, root_centers_of_order hno hQ hPQ hT order⟩

/-- Full reflection symmetry at factor-four trailing inversions under
root-two precedence, covering all leading values up to 11/4 of |b|. -/
theorem root_full_reflection_of_order {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {K P Q : ℕ}
    {a T : ℤ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (hT : K ≤ T)
    (order : ∀ b : ℤ, b % 2 ≠ a % 2 → T < |b| →
      ∀ x : ℤ, x % 2 = a % 2 → (P : ℤ) * |x| + K < (Q : ℤ) * |b| → f.symm x < f.symm b)
    {b q : ℤ} (hb : b % 2 ≠ a % 2) (hq : q % 2 = b % 2)
    (big : 10 * (T + (P : ℤ) + 10) < |b|) (wide : 4 * |b| ≤ |q|) (qb : f.symm q < f.symm b) :
    PrefixSymmetric f a b ∧
      ∀ x : ℤ, x % 2 = a % 2 → 4 * |x| ≤ 11 * |b| → f.symm x < f.symm b := by
  have h11 := (root_ratio_bounds hQ hPQ).2.2.2
  have fill (x : ℤ) (hx : x % 2 = a % 2) (sm : 4 * |x| ≤ 11 * |b|) : f.symm x < f.symm b := by
    have hxq : (P : ℤ) * |x| + K < (Q : ℤ) * |q| := by
      have h1 : 16 * |x| ≤ 11 * |q| := by omega
      have h2 : (16 * (Q : ℤ) - 11 * P) * |q| ≥ |q| := by nlinarith
      nlinarith
    exact (order q (by omega) (by omega) x hx hxq).trans qb
  refine ⟨?_, fill⟩
  intro x hx xb
  by_cases far : 3 * |b| ≤ 2 * |x - b|
  · exact root_parity_reflection hno hQ hPQ hT order hb (by omega) hx xb far
  apply fill _ (by omega)
  simp only [abs_eq_max_neg] at far ⊢
  omega

/-- Recurring adjacent pairs in both parities force WeightedCrossGap P Q
for every rational factor P/Q < sqrt(2), arbitrary prefix, and arbitrary slack. -/
theorem root_cross_gap_of_recurring_pairs {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (pairs : RecurringParityPairs f) {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (N K : ℕ) : ∃ n, WeightedCrossGap f N K n P Q := by
  by_contra miss
  obtain ⟨a, T, hT, centers⟩ := root_parity_centers hno hQ hPQ miss
  have big (i : ℕ) (hi : rankGrowth f T.toNat < i) : T < |f i| := by
    by_contra! h
    rw [abs_eq_max_neg] at h
    have g := le_rankGrowth_of_mem_Icc f (x := f i) (r := T.toNat) (by omega)
    rw [f.symm_apply_apply] at g
    omega
  obtain ⟨n, late, b, c⟩ := pairs (a + 1) (rankGrowth f T.toNat)
  have hb : f n % 2 ≠ a % 2 := by omega
  have bc : f.symm (f n) < f.symm (f (n + 1)) := by simp
  obtain ⟨_, _, _, _, _, _, _, _, _, x, _, e, g, _⟩ := center_growth hb bc
    (centers _ hb (big n late)) (centers _ (by omega) (big (n + 1) (by omega)))
  rw [f.symm_apply_apply] at e g
  omega

end Erdos195
