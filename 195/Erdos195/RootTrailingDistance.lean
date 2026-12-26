module

public import Erdos195.RootCrossGap
import Erdos195.Obstructions
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

private theorem root_ratio_7_10 {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) :
    7 * (P : ℤ) < 10 * Q ∧ (P : ℤ) < 2 * Q := by
  have hp2 : (P : ℤ) ^ 2 < 2 * (Q : ℤ) ^ 2 := by exact_mod_cast hPQ
  have hq : (0 : ℤ) < Q := by omega
  have hp : (0 : ℤ) ≤ P := Nat.cast_nonneg P
  exact ⟨by nlinarith, by nlinarith⟩

private theorem root_close_arith {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    {K : ℕ} {T b x : ℤ} (hT : (K : ℤ) ≤ T)
    (big : 100 * (T + 10) < |b|) (far : 3 * |b| ≤ 4 * |x - b|)
    (notsmall : (Q : ℤ) * |b| ≤ (P : ℤ) * |2 * b - x| + K) :
    T < |3 * b - 2 * x| ∧ (P : ℤ) * |2 * b - x| + K < (Q : ℤ) * |3 * b - 2 * x| := by
  obtain ⟨h710, h12⟩ := root_ratio_7_10 hQ hPQ
  have hp_nn : (0 : ℤ) ≤ P := Nat.cast_nonneg P
  have hq_pos : (0 : ℤ) < Q := by omega
  set v : ℤ := |b|
  set u : ℤ := if 0 ≤ b then x else -x
  set s : ℤ := u - v
  have hv_pos : 0 < v := by omega
  have hv_big : 100 * (T + 10) < v := big
  have hs_abs : |s| = |x - b| := by
    unfold s u v
    split_ifs with hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_neg (by omega : b < 0), show -x - -b = -(x - b) by ring, abs_neg]
  have h2bx : |2 * b - x| = |v - s| := by
    unfold s u v
    split_ifs with hb
    · rw [abs_of_nonneg hb, show b - (x - b) = 2 * b - x by ring]
    · rw [abs_of_neg (by omega : b < 0), show -b - (-x - -b) = -(2 * b - x) by ring, abs_neg]
  have h3b2x : |3 * b - 2 * x| = |v - 2 * s| := by
    unfold s u v
    split_ifs with hb
    · rw [abs_of_nonneg hb, show b - 2 * (x - b) = 3 * b - 2 * x by ring]
    · rw [abs_of_neg (by omega : b < 0), show -b - 2 * (-x - -b) = -(3 * b - 2 * x) by ring, abs_neg]
  rw [← hs_abs] at far
  rw [h2bx] at notsmall ⊢
  rw [h3b2x]
  by_cases hs0 : s ≤ 0
  · set t : ℤ := -s
    have ht_nn : 0 ≤ t := by omega
    have hvt : 3 * v ≤ 4 * t := by
      have : |s| = t := by rw [abs_of_nonpos hs0]
      omega
    have e1 : |v - s| = v + t := by
      rw [show v - s = v + t by unfold t; ring, abs_of_pos (by omega)]
    have e2 : |v - 2 * s| = v + 2 * t := by
      rw [show v - 2 * s = v + 2 * t by unfold t; ring, abs_of_pos (by omega)]
    rw [e1, e2]
    refine ⟨by omega, ?_⟩
    have hmul : (2 * (Q : ℤ) - P) * (3 * v) ≤ (2 * (Q : ℤ) - P) * (4 * t) :=
      mul_le_mul_of_nonneg_left hvt (by linarith)
    nlinarith
  · push Not at hs0
    rw [abs_of_pos hs0] at far
    by_cases hsv : s ≤ v
    · exfalso
      have e1 : |v - s| = v - s := abs_of_nonneg (by omega)
      rw [e1] at notsmall
      have hmul : (P : ℤ) * (4 * (v - s)) ≤ (P : ℤ) * v :=
        mul_le_mul_of_nonneg_left (by omega) hp_nn
      nlinarith
    · push Not at hsv
      have e1 : |v - s| = s - v := by rw [show v - s = -(s - v) by ring, abs_neg, abs_of_pos (by omega)]
      have e2 : |v - 2 * s| = 2 * s - v := by
        rw [show v - 2 * s = -(2 * s - v) by ring, abs_neg, abs_of_pos (by omega)]
      rw [e1, e2]
      refine ⟨by omega, ?_⟩
      have hmul : 0 ≤ (2 * (Q : ℤ) - P) * (s - v) :=
        mul_nonneg (by linarith) (by omega)
      nlinarith

private theorem root_close_reflection {f : ℕ ≃ ℤ} {a T : ℤ} {K P Q : ℕ}
    (hno : ¬ HasMonotoneAP f 4) (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (hT : (K : ℤ) ≤ T)
    (order : ∀ b : ℤ, b % 2 ≠ a % 2 → T < |b| →
      ∀ x : ℤ, x % 2 = a % 2 → (P : ℤ) * |x| + K < (Q : ℤ) * |b| → f.symm x < f.symm b)
    {b x : ℤ} (hb : b % 2 ≠ a % 2) (big : 100 * (T + 10) < |b|) (hx : x % 2 = a % 2)
    (early : f.symm x < f.symm b) (far : 3 * |b| ≤ 4 * |x - b|) :
    f.symm (2 * b - x) < f.symm b := by
  by_cases small : (P : ℤ) * |2 * b - x| + K < (Q : ℤ) * |b|
  · exact order b hb (by omega) _ (by omega) small
  push Not at small
  obtain ⟨hT3, hgap3⟩ := root_close_arith hQ hPQ hT big far small
  have h := order (3 * b - 2 * x) (by omega) hT3 (2 * b - x) (by omega) hgap3
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show 2 * b - x ≠ b by
    intro e
    have hbx : b = x := by omega
    rw [hbx] at hb
    exact hb hx)) with e | e
  · exact e
  rw [show 3 * b - 2 * x = 2 * (2 * b - x) - b by omega] at h
  exact (lt_asymm h (closed_three_ap_law hno early e (by omega))).elim

private theorem root_shell_early {f : ℕ ≃ ℤ} {a T : ℤ} {K P Q : ℕ}
    (hno : ¬ HasMonotoneAP f 4) (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (hT : (K : ℤ) ≤ T)
    (order : ∀ b : ℤ, b % 2 ≠ a % 2 → T < |b| →
      ∀ x : ℤ, x % 2 = a % 2 → (P : ℤ) * |x| + K < (Q : ℤ) * |b| → f.symm x < f.symm b)
    {b x : ℤ} (hb : b % 2 ≠ a % 2) (big : 100 * (T + 10) < |b|) (hx : x % 2 = a % 2)
    (far : 3 * |b| ≤ 4 * |x - b|) (near : 4 * |x - b| ≤ 5 * |b|) :
    f.symm x < f.symm b := by
  by_cases small : (P : ℤ) * |x| + K < (Q : ℤ) * |b|
  · exact order b hb (by omega) _ hx small
  push Not at small
  obtain ⟨_, h12⟩ := root_ratio_7_10 hQ hPQ
  have hp_nn : (0 : ℤ) ≤ P := Nat.cast_nonneg P
  have hq_pos : (0 : ℤ) < Q := by omega
  have hK0 : (0 : ℤ) ≤ K := Nat.cast_nonneg K
  have h2bx_small : 4 * |2 * b - x| ≤ |b| := by
    have hnot4 : |b| < 4 * |x| := by
      by_contra! hle
      have hmul : (P : ℤ) * (4 * |x|) ≤ (P : ℤ) * |b| := mul_le_mul_of_nonneg_left hle hp_nn
      nlinarith
    simp only [abs_eq_max_neg] at big far near hnot4 ⊢
    omega
  have hrefl_small : (P : ℤ) * |2 * b - x| + K < (Q : ℤ) * |b| := by
    have hmul : (P : ℤ) * (4 * |2 * b - x|) ≤ (P : ℤ) * |b| :=
      mul_le_mul_of_nonneg_left h2bx_small hp_nn
    nlinarith
  have e := order b hb (by omega) (2 * b - x) (by omega) hrefl_small
  have h := root_close_reflection hno hQ hPQ hT order hb big (by omega) e (by
    rw [show (2 * b - x) - b = -(x - b) by ring, abs_neg]
    exact far)
  rwa [show 2 * b - (2 * b - x) = x by omega] at h

private theorem root_new_point {f : ℕ ≃ ℤ} {a T : ℤ} {K P Q : ℕ}
    (hno : ¬ HasMonotoneAP f 4) (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (hT : (K : ℤ) ≤ T)
    (order : ∀ b : ℤ, b % 2 ≠ a % 2 → T < |b| →
      ∀ x : ℤ, x % 2 = a % 2 → (P : ℤ) * |x| + K < (Q : ℤ) * |b| → f.symm x < f.symm b)
    {b c x : ℤ} (hb : b % 2 ≠ a % 2) (hc : c % 2 ≠ a % 2)
    (big : 100 * (T + 10) < |b|) (large : 100 * (T + 10) < |c|)
    (bc : f.symm b < f.symm c) (hx : x % 2 = a % 2) (early : f.symm x < f.symm c)
    (far : if b < c then 3 * |b| ≤ 4 * (x - b) else 3 * |b| ≤ 4 * (b - x))
    (far_c : if b < c then 3 * |c| ≤ 4 * (2 * (c - b) + (x - b))
             else 3 * |c| ≤ 4 * (2 * (b - c) + (b - x))) :
    ∃ i ∈ Finset.Ioo (f.symm b) (f.symm c), 2 * (c - b) ∣ f i - x := by
  classical
  let S := (Finset.range (f.symm c)).filter (fun i => f i % 2 = a % 2 ∧ 2 * (c - b) ∣ f i - x)
  let v (z : ℤ) := if b < c then z else -z
  have mem : f.symm x ∈ S := by simp [S, early, hx]
  obtain ⟨i, hi, top⟩ := Finset.exists_max_image S (fun i => v (f i)) ⟨_, mem⟩
  obtain ⟨hi, par, div⟩ := Finset.mem_filter.mp hi
  have ne : b ≠ c := fun h => bc.ne (congrArg f.symm h)
  refine ⟨i, Finset.mem_Ioo.mpr ⟨?_, Finset.mem_range.mp hi⟩, div⟩
  by_contra! h
  have before : f.symm (f i) < f.symm b := by
    apply lt_of_le_of_ne (by simpa using h)
    exact f.symm.injective.ne (by omega)
  have bound : v x ≤ v (f i) := by simpa using top _ mem
  have both : 3 * |b| ≤ 4 * |f i - b| ∧ 3 * |c| ≤ 4 * |2 * b - f i - c| := by
    unfold v at bound
    simp only [abs_eq_max_neg] at far far_c ⊢
    split_ifs at bound far far_c <;> omega
  have r := root_close_reflection hno hQ hPQ hT order hb big par before both.1
  have e := root_close_reflection hno hQ hPQ hT order hc large (by omega) (r.trans bc) both.2
  let z := 2 * c - (2 * b - f i)
  have dz : 2 * (c - b) ∣ z - x := by
    rw [show z - x = 2 * (c - b) + (f i - x) by unfold z; ring]
    exact dvd_add (dvd_refl _) div
  have hz : f.symm z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e, by
    rw [f.apply_symm_apply]; exact ⟨by unfold z; omega, dz⟩⟩
  have impossible : v z ≤ v (f i) := by simpa using top _ hz
  unfold v z at impossible
  split_ifs at impossible <;> omega

/-- Without WeightedCrossGap P Q for any rational P/Q < sqrt(2), the listing
restricted to late trailing points is Lipschitz in rank with constant 16. -/
theorem root_trailing_distance {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K P Q : ℕ}
    (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a T : ℤ, 0 ≤ T ∧ ∀ b c : ℤ, b % 2 ≠ a % 2 → c % 2 ≠ a % 2 →
      T < |b| → T < |c| → f.symm b < f.symm c →
      |c - b| ≤ 16 * ((f.symm c : ℤ) - f.symm b - 1) := by
  classical
  obtain ⟨a, T, hT, order⟩ := root_parity_precedence hno hQ hPQ miss
  refine ⟨a, 100 * (T + 10), by omega, ?_⟩
  intro b c hb hc big large bc
  let t := if |b| ≤ |c| then c else b
  have spec : t = b ∨ t = c := by unfold t; split <;> simp
  have bigger : |b| ≤ |t| ∧ |c| ≤ |t| := by unfold t; split <;> omega
  have ht : t % 2 ≠ a % 2 := by rcases spec with h | h <;> omega
  have diff : b ≠ c := fun h => bc.ne (congrArg f.symm h)
  let m := ((|c - b| + 15) / 16).toNat
  let d (i : ℕ) : ℤ := 2 * ((3 * |t| + 7) / 8) + 1 + 2 * (i : ℤ)
  let x (i : ℕ) := if b < c then t + d i else t - d i
  have seek (i : ℕ) (hi : i < m) :
      ∃ j ∈ Finset.Ioo (f.symm b) (f.symm c), 2 * (c - b) ∣ f j - x i := by
    have size : 3 * |t| ≤ 4 * d i ∧ 4 * d i ≤ 5 * |t| := by
      unfold d; unfold m at hi
      simp only [abs_eq_max_neg] at big bigger hi ⊢
      omega
    have hx : x i % 2 = a % 2 := by unfold x d; split <;> omega
    have mag : |x i - t| = d i := by
      unfold x; rw [abs_eq_max_neg]; split <;> omega
    have e := root_shell_early hno hQ hPQ hT order ht (by omega) hx (by omega) (by omega)
    apply root_new_point hno hQ hPQ hT order hb hc big large bc hx
    · rcases spec with h | h
      · rw [h] at e; exact e.trans bc
      · rwa [h] at e
    · unfold x
      rcases spec with h | h <;> split_ifs <;> omega
    · unfold x
      rcases spec with h | h <;> split_ifs <;> omega
  choose! j mem div using seek
  have card : (Finset.range m).card ≤ (Finset.Ioo (f.symm b) (f.symm c)).card := by
    apply Finset.card_le_card_of_injOn j (fun i hi => mem i (Finset.mem_range.mp hi))
    intro i hi k hk he
    have si := Finset.mem_range.mp hi
    have sk := Finset.mem_range.mp hk
    have di := div i si
    rw [he] at di
    have hdiv := dvd_sub di (div k sk)
    have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
      unfold m at si sk
      unfold x d
      rw [abs_eq_max_neg] at si sk
      split_ifs <;> omega)
    unfold x d at eq
    split_ifs at eq <;> omega
  rw [Finset.card_range, Nat.card_Ioo] at card
  unfold m at card
  omega

private theorem root_finite_overshoot (f : ℕ ≃ ℤ) {r W : ℕ}
    (vdw : ∀ c : ℕ → Fin (r + 1), HasMonoAP c 4 W)
    (i : ℕ → ℕ) {D : ℕ}
    (inc : ∀ j k, j < k → k ≤ D → i j < i k)
    (step : ∀ j, j < D → f (i (j + 1)) ≤ f (i j) + r)
    (wide : f (i 0) + W ≤ f (i D)) : HasMonotoneAP f 4 := by
  classical
  let S := f (i 0)
  let P (n j : ℕ) := j ≤ D ∧ S + (min n W : ℕ) ≤ f (i j)
  have ex (n : ℕ) : ∃ j, P n j := ⟨D, le_rfl, by unfold S; omega⟩
  let p (n : ℕ) := Nat.find (ex n)
  have spec (n : ℕ) : P n (p n) := Nat.find_spec (ex n)
  have mono : Monotone p := by
    intro n m le
    obtain ⟨h₁, h₂⟩ := spec m
    exact Nat.find_min' (ex n) ⟨h₁, by omega⟩
  have bound (n : ℕ) (hn : n < W) :
      S + n ≤ f (i (p n)) ∧ f (i (p n)) ≤ S + n + r := by
    obtain ⟨hp, high⟩ := spec n
    refine ⟨by omega, ?_⟩
    by_cases h : p n = 0
    · rw [h]; unfold S; omega
    let j := p n - 1
    have hlt : j < p n := by unfold j; omega
    have low : f (i j) < S + n :=
      lt_of_not_ge fun bad => Nat.find_min (ex n) hlt ⟨by omega, by omega⟩
    have jump := step j (by omega)
    rw [show j + 1 = p n by unfold j; omega] at jump
    omega
  let color (n : ℕ) : Fin (r + 1) := if hn : n < W then
    ⟨(f (i (p n)) - S - n).toNat, by have := bound n hn; omega⟩ else 0
  obtain ⟨a, d, hd, fit, same⟩ := vdw color
  have eq (j : ℕ) (hj : j < 4) : f (i (p (a + j * d))) = f (i (p a)) + (j : ℤ) * d := by
    have h := congrArg Fin.val (same j hj)
    have hjd : a + j * d < W := lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_right d hj.le) a) fit
    have ha := bound a (by omega)
    have hb := bound _ hjd
    simp only [color, dite_eq_left hjd, dite_eq_left (show a < W by omega),
      Nat.cast_add, Nat.cast_mul] at h hb
    omega
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  refine ⟨f (i (p a)), (d : ℤ), by omega, ?_⟩
  intro j hj
  rw [← eq j (by omega), ← eq (j + 1) hj, f.symm_apply_apply, f.symm_apply_apply]
  apply inc _ _ _ (spec _).1
  apply lt_of_le_of_ne (mono (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_succ j)) a))
  intro h
  have e := congrArg (fun n => f (i n)) h
  rw [eq j (by omega), eq (j + 1) hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at e
  omega

private theorem root_sample_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {r W : ℕ} (vdw : ∀ c : ℕ → Fin (r + 1), HasMonoAP c 4 W)
    (i : ℕ → ℕ) (inc : ∀ j k, j < k → k ≤ 2 * W + 1 → i j < i k)
    (step : ∀ j, j < 2 * W + 1 → |f (i (j + 1)) - f (i j)| ≤ r) : False := by
  have small (j : ℕ) (hj : j ≤ 2 * W + 1) : |f (i j) - f (i 0)| < W := by
    rw [abs_eq_max_neg]
    by_contra! h
    by_cases up : f (i 0) + W ≤ f (i j)
    · exact hno (root_finite_overshoot f vdw i (fun k l kl le => inc k l kl (le.trans hj))
        (fun k hk => by have := step k (hk.trans_le hj); rw [abs_eq_max_neg] at this; omega) up)
    apply hno
    apply (hasMonotoneAP_equiv_neg_iff f 4).mp
    apply root_finite_overshoot _ vdw i (D := j) (fun k l kl le => inc k l kl (le.trans hj))
    · intro k hk
      have := step k (hk.trans_le hj)
      rw [abs_eq_max_neg] at this
      change -f (i (k + 1)) ≤ -f (i k) + r
      omega
    · change -f (i 0) + W ≤ -f (i j)
      omega
  let g (j : Fin (2 * W + 2)) : Fin (2 * W + 1) :=
    ⟨(f (i j.val) - f (i 0) + W).toNat, by
      have := small j.val (by omega); rw [abs_eq_max_neg] at this; omega⟩
  have inj : Function.Injective g := by
    intro j k eq
    have hj := small j.val (by omega)
    have hk := small k.val (by omega)
    rw [abs_eq_max_neg] at hj hk
    have h := congrArg Fin.val eq
    simp only [g] at h
    have e := f.injective (show f (i j.val) = f (i k.val) by omega)
    rcases lt_trichotomy j.val k.val with lt | lt | lt
    · exact ((inc _ _ lt (by omega)).ne e).elim
    · exact Fin.ext lt
    · exact ((inc _ _ lt (by omega)).ne e.symm).elim
  have := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin] at this
  omega

/-- Under failure of WeightedCrossGap P Q for any rational P/Q < sqrt(2),
every fixed run length in the leading parity occurs in every sufficiently wide
rank window. -/
theorem root_syndetic_leading_blocks {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ M : ℕ, ∃ W : ℕ, ∀ L : ℕ, ∃ s : ℕ, L ≤ s ∧ s + M ≤ L + W ∧
      ∀ j : ℕ, j < M → f (s + j) % 2 = a % 2 := by
  classical
  obtain ⟨a, T, hT, dist⟩ := root_trailing_distance hno hQ hPQ miss
  refine ⟨a, ?_⟩
  intro M
  obtain ⟨W, vdw⟩ := van_der_waerden 4 (by omega) (32 * M + 1) (by omega)
  let R := rankGrowth f T.toNat
  refine ⟨R + 1 + (2 * W + 2) * M, ?_⟩
  intro L
  by_contra! gaps
  let s (k : ℕ) := L + R + 1 + k * M
  have ex (k : ℕ) : ∃ j : ℕ, k ≤ 2 * W + 1 → j < M ∧ f (s k + j) % 2 ≠ a % 2 := by
    by_cases hk : k ≤ 2 * W + 1
    · have fit := Nat.mul_le_mul_right M (show k + 1 ≤ 2 * W + 2 by omega)
      rw [Nat.succ_mul] at fit
      obtain ⟨j, hj, hp⟩ := gaps (s k) (by unfold s; omega) (by unfold s; omega)
      exact ⟨j, fun _ => ⟨hj, hp⟩⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose v hv using ex
  let i (k : ℕ) := s k + v k
  have inc (j k : ℕ) (lt : j < k) (hk : k ≤ 2 * W + 1) : i j < i k := by
    have fit := Nat.mul_le_mul_right M (show j + 1 ≤ k by omega)
    rw [Nat.succ_mul] at fit
    have := (hv j (lt.le.trans hk)).1
    unfold i s; omega
  have late (k : ℕ) : T < |f (i k)| := by
    by_contra! h
    rw [abs_eq_max_neg] at h
    have hi : f.symm (f (i k)) ≤ R :=
      le_rankGrowth_of_mem_Icc f (r := T.toNat) (by omega)
    rw [f.symm_apply_apply] at hi
    unfold i s at hi; omega
  apply root_sample_jump hno vdw i inc
  intro k hk
  have h := dist _ _ (hv k hk.le).2 (hv (k + 1) hk).2 (late k) (late (k + 1))
    (by rw [f.symm_apply_apply, f.symm_apply_apply]; exact inc _ _ (by omega) hk)
  change |f (i (k + 1)) - f (i k)| ≤ 16 * ((f.symm (f (i (k + 1))) : ℤ) - f.symm (f (i k)) - 1) at h
  rw [f.symm_apply_apply, f.symm_apply_apply] at h
  have bound := (hv (k + 1) hk).1
  unfold i s at *
  rw [Nat.succ_mul] at h ⊢
  omega

end Erdos195
