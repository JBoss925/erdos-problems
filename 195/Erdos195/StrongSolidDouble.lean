module

public import Erdos195.RootCrossGap
public import Erdos195.AnchorEscape
public import Erdos195.ReflectionPath
public import Erdos195.PathGain
public import Erdos195.AnnularColors
public import Erdos195.SolidPrefix
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

private theorem strong_reflected_outside {b c r s : ℤ}
    (out : (0 < b ∧ c < b) ∨ (b < 0 ∧ b < c))
    (sum' : r + s = 2 * b) (larger : |r| < |s|)
    (hh : min r s ≤ 2 * c - s ∧ 2 * c - s ≤ max r s) : False := by
  simp only [abs_eq_max_neg] at larger
  rcases out with ⟨hb, hcb⟩ | ⟨hb, hbc⟩ <;> omega

private theorem strong_annular_scale_bounds {t L W off A B' : ℤ}
    (hL : 0 ≤ L) (hW : 1 ≤ W) (ht : 100 * (L + 10) * W ≤ t)
    (hoff0 : 0 ≤ off) (hoff1 : off ≤ 2 * W + 1)
    (hA : 1 ≤ |A|) (hAB : 4 * |A| < |B'|) :
    let b := 2 * t * A + off
    let q := 2 * t * B' + off
    let P := t * |A|
    (197 * P ≤ 100 * |b| ∧ 100 * |b| ≤ 203 * P) ∧
    100 * L < |b| ∧
    4 * |b| ≤ |q| ∧
    12 * |b| + 200 * L < 5 * |q| ∧
    (0 < b ↔ 0 < A) := by
  intro b q P
  have htpos : 1000 * W ≤ t := by nlinarith
  have hPlow : t ≤ P := by
    have := mul_le_mul_of_nonneg_left hA (show 0 ≤ t by linarith)
    linarith
  have hb_lo : 2 * P - off ≤ |b| := by
    have h := abs_sub (2 * t * A + off) off
    rw [add_sub_cancel_right, abs_mul, abs_mul,
      abs_of_pos (by decide : (0 : ℤ) < 2), abs_of_pos (by linarith : 0 < t),
      abs_of_nonneg hoff0] at h
    change 2 * t * |A| ≤ |b| + off at h
    linarith [show 2 * t * |A| = 2 * P by unfold P; ring]
  have hb_hi : |b| ≤ 2 * P + off := by
    have h := abs_add_le (2 * t * A) off
    rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2),
      abs_of_pos (by linarith : 0 < t), abs_of_nonneg hoff0] at h
    change |b| ≤ 2 * t * |A| + off at h
    linarith [show 2 * t * |A| = 2 * P by unfold P; ring]
  have hq_lo : 8 * P + 2 * t - off ≤ |q| := by
    have h := abs_sub (2 * t * B' + off) off
    rw [add_sub_cancel_right, abs_mul, abs_mul,
      abs_of_pos (by decide : (0 : ℤ) < 2), abs_of_pos (by linarith : 0 < t),
      abs_of_nonneg hoff0] at h
    have hmul := mul_le_mul_of_nonneg_left (show 4 * |A| + 1 ≤ |B'| by omega)
      (show 0 ≤ 2 * t by linarith)
    have hPeq : 2 * t * (4 * |A| + 1) = 8 * P + 2 * t := by unfold P; ring
    change 2 * t * |B'| ≤ |q| + off at h
    linarith
  have hsign : 0 < b ↔ 0 < A := by
    constructor
    · intro hbpos
      by_contra hAneg
      have hAle : A ≤ -1 := by rw [abs_eq_max_neg] at hA; omega
      have : 2 * t * A ≤ -2 * t := by nlinarith
      unfold b at hbpos; linarith
    · intro hApos
      have : 2 * t ≤ 2 * t * A := by nlinarith
      unfold b; linarith
  have hLP : 100 * (L + 10) ≤ P := by nlinarith
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith, hsign⟩

/-- Generalization of `double_at_center` to arbitrary even modulus 2*m and
root-two precedence order. -/
theorem strong_double_at_center {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {a T L b c q : ℤ} {Pc Qc K m N H : ℕ}
    (hQc : 0 < Qc) (hPQc : Pc ^ 2 < 2 * Qc ^ 2) (hT : K ≤ T) (hm : 0 < m)
    (order : ∀ t : ℤ, t % 2 ≠ a % 2 → T < |t| →
      ∀ x : ℤ, x % 2 = a % 2 → (Pc : ℤ) * |x| + K < (Qc : ℤ) * |t| → f.symm x < f.symm t)
    (late : ∀ z : ℤ, L < |z| → max N (rankGrowth f (H + 8 * m + 100)) < f.symm z)
    (hL : (H : ℤ) + 8 * (m : ℤ) + 100 ≤ L) (TL : T + (Pc : ℤ) ≤ L)
    (hb : b % 2 ≠ a % 2) (hc : c % 2 = b % 2) (hq : q % 2 = b % 2)
    (big : 100 * L < |b|) (out : (0 < b ∧ c < b) ∨ (b < 0 ∧ b < c))
    (size : 12 * |b| + 200 * L < 5 * |q|)
    (qb : f.symm q < f.symm b) (cb : f.symm c < f.symm b)
    (symm : PrefixSymmetric f a c) (P D : ℤ)
    (sc : 197 * P ≤ 100 * |b| ∧ 100 * |b| ≤ 203 * P)
    (hd : 58 * P ≤ 100 * D ∧ 100 * D ≤ 60 * P)
    (tr : Transfers f a c P D) (sign : 0 < c ↔ 0 < b) :
    ∃ n, MultiModSiblingSeparation f a m N H n := by
  have center := root_centers_of_order hno hQc hPQc hT order
  obtain ⟨l, u, hl, hu, el, eu, eq, _, bound⟩ := center b hb (by omega)
  obtain ⟨x, y, hx, hy, ex, ey, sum, span, _⟩ := center q (by omega) (by omega)
  have xl := bound x hx (ex.trans qb)
  have yu := bound y hy (ey.trans qb)
  have ne : l % 4 ≠ u % 4 := by omega
  have wide : 6 * |b| + 100 * L < max |l| |u| := by
    have hi := le_abs_self u
    have lo := neg_le_abs l
    rcases le_or_gt 0 q with h | h
    · rw [abs_of_nonneg h] at size span; omega
    · rw [abs_of_neg h] at size span; omega
  have apply_pair (r s : ℤ) (hr : r % 2 = a % 2) (hs : s % 2 = a % 2) (diff : r % 4 ≠ s % 4)
      (sum' : r + s = 2 * b) (rs : f.symm r < f.symm s) (sb : f.symm s < f.symm b)
      (w' : 6 * |b| + 100 * L < max |r| |s|)
      (bounds : ∀ z, z % 2 = a % 2 → f.symm z < f.symm b → min r s ≤ z ∧ z ≤ max r s) :
      ∃ n, MultiModSiblingSeparation f a m N H n := by
    apply anchor_escape_mod hno hm late hL big hr hs diff sum' rs sb w' bounds P D sc hd
    intro larger z w hz hw near wz
    have cs : f.symm c < f.symm s := by
      apply lt_of_le_of_ne _ (f.symm.injective.ne
        (fun e => hb (hc.symm.trans ((congrArg (· % 2) e).trans hs))))
      by_contra! h
      have hh := bounds _ (by omega : (2 * c - s) % 2 = a % 2) ((symm s hs h).trans cb)
      exact strong_reflected_outside out sum' larger hh
    simpa only [sign] using (tr z w hz hw near wz).trans cs
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show l ≠ u by omega)) with e | e
  · exact apply_pair l u hl hu ne eq e eu wide (fun z hz h => by have := bound z hz h; omega)
  · exact apply_pair u l hu hl ne.symm (by omega) e el (by rwa [max_comm])
      (fun z hz h => by have := bound z hz h; omega)

/-- Whenever WeightedCrossGap P Q fails for any rational P/Q < sqrt(2), one
fixed parity achieves exact factor-2 separation against every residue class
modulo 2*m simultaneously at one cut, for arbitrary m, prefix, and slack. -/
theorem strong_exact_double_mod {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ m M H : ℕ, 0 < m → ∃ n, MultiModSiblingSeparation f a m M H n := by
  classical
  obtain ⟨a, T, hT, order⟩ := root_parity_precedence hno hQ hPQ miss
  refine ⟨a, ?_⟩
  intro m M H hm
  let R := max M (rankGrowth f (H + 8 * m + 100))
  let D₀ := (Finset.range (R + 1)).sup (fun i => (f i).natAbs)
  let L : ℤ := T + (P : ℤ) + (H : ℤ) + 8 * (m : ℤ) + 100 + D₀
  have hL : (H : ℤ) + 8 * (m : ℤ) + 100 ≤ L ∧ T + (P : ℤ) ≤ L := by unfold L; omega
  have late (z : ℤ) (hz : L < |z|) : R < f.symm z := by
    by_contra! h
    have hm' : (f (f.symm z)).natAbs ≤ D₀ :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm'
    rw [← Int.natCast_natAbs] at hz
    unfold L at hz
    omega
  let r : ℤ := (a + 1) % 2
  have hr : r % 2 ≠ a % 2 ∧ 0 ≤ r ∧ r ≤ 1 := by unfold r; omega
  let Mt : ℕ := 100 * (L.toNat + 10)
  have hMt : (Mt : ℤ) = 100 * (L + 10) := by
    unfold Mt
    have : 0 ≤ L := by omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat, Int.toNat_of_nonneg this]
  let B : ℕ := 1060000 * Mt
  obtain ⟨W, hW, gain⟩ := path_gain 2120001 B (by decide)
  let t : ℤ := (Mt : ℤ) * W
  have htW : (W : ℤ) < t := by
    have : (1 : ℤ) < Mt := by linarith
    have : (1 : ℤ) ≤ W := by omega
    unfold t; nlinarith
  have ht0 : 2 * t ≠ 0 := by omega
  have inv (i : ℕ) := annular_inversion hno ht0 (2 * (i : ℤ) + r)
  choose A B' hA1 hAmax _ hAB hord using inv
  let b (i : ℕ) : ℤ := 2 * t * A i + 2 * (i : ℤ) + r
  let q (i : ℕ) : ℤ := 2 * t * B' i + 2 * (i : ℤ) + r
  let Pr (i : ℕ) : ℤ := t * |A i|
  let s (i : ℕ) : ℤ := if 0 < b i then (i : ℤ) else -(i : ℤ)
  have geo (i : ℕ) (hi : i ≤ W) :=
    strong_annular_scale_bounds (t := t) (L := L) (W := W) (off := 2 * (i : ℤ) + r)
      (A := A i) (B' := B' i) (by omega) (by omega)
      (by unfold t; rw [hMt]) (by omega) (by omega) (hA1 i) (hAB i)
  have hb_mod (k : ℕ) : b k % 2 = r % 2 := by
    rw [show b k = 2 * (t * A k + k) + r by unfold b; ring]
    omega
  have hq_mod (k : ℕ) : q k % 2 = r % 2 := by
    rw [show q k = 2 * (t * B' k + k) + r by unfold q; ring]
    omega
  have refl (i : ℕ) (hi : i ≤ W) :
      PrefixSymmetric f a (b i) ∧
      ∀ x : ℤ, x % 2 = a % 2 → 4 * |x| ≤ 11 * |b i| → f.symm x < f.symm (b i) := by
    have g := geo i hi
    have hbq : f.symm (q i) < f.symm (b i) := by
      simpa only [b, q, add_assoc] using hord i
    have hb_eq : 2 * t * A i + (2 * (i : ℤ) + r) = b i := by unfold b; ring
    have hq_eq : 2 * t * B' i + (2 * (i : ℤ) + r) = q i := by unfold q; ring
    rw [hb_eq, hq_eq] at g
    exact root_full_reflection_of_order hno hQ hPQ hT order
      (by rw [hb_mod]; exact hr.1) (by rw [hq_mod, hb_mod]) (by omega) g.2.2.1 hbq
  have hsize (i : ℕ) (hi : i ≤ W) : 100 * (W : ℤ) ≤ Pr i ∧ Pr i ≤ ↑(B * W) := by
    have hmul : (1000 : ℤ) * W ≤ (Mt : ℤ) * W :=
      mul_le_mul_of_nonneg_right (show (1000 : ℤ) ≤ Mt by linarith) (by omega)
    have h1 : 1000 * (W : ℤ) ≤ t := by unfold t; linarith
    have h2 : t ≤ Pr i := by
      unfold Pr
      have := mul_le_mul_of_nonneg_left (hA1 i) (show 0 ≤ t by omega)
      linarith
    have h3 : Pr i ≤ ↑(B * W) := by
      unfold Pr B
      push_cast
      have := mul_le_mul_of_nonneg_left (hAmax i) (show 0 ≤ t by omega)
      unfold t at *
      linarith
    exact ⟨by omega, h3⟩
  have hsymm (i : ℕ) (hi : i ≤ W) := (refl i hi).1
  have hearly (i : ℕ) (hi : i ≤ W) (x : ℤ) (hx : x % 2 = a % 2) (hsm : |x| ≤ 5 * Pr i) :
      f.symm x < f.symm (b i) := by
    have g : 197 * Pr i ≤ 100 * |b i| := by
      have h1 := (geo i hi).1.1
      rw [show 2 * t * A i + (2 * (i : ℤ) + r) = b i by unfold b; ring] at h1
      exact h1
    exact (refl i hi).2 x hx (by have := abs_nonneg (b i); omega)
  obtain ⟨c, hcoeff, hinj, havoid⟩ := annular_colors hno W t r htW A hAmax
  obtain ⟨h, hbound, hfail⟩ := transfer_height f a B W b Pr s hsize hsymm hearly
  have hiso (i j : ℕ) (hi : i ≤ W) (hj : j ≤ W) (hc : c i = c j) :
      |s i - s j| = |(i : ℤ) - j| := by
    have hAi := hcoeff i j hc
    have si := (geo i hi).2.2.2.2
    have sj := (geo j hj).2.2.2.2
    rw [show 2 * t * A i + (2 * (i : ℤ) + r) = b i by unfold b; ring] at si
    rw [show 2 * t * A j + (2 * (j : ℤ) + r) = b j by unfold b; ring] at sj
    rw [hAi] at si
    have hsign : 0 < b i ↔ 0 < b j := si.trans sj.symm
    unfold s
    by_cases hp : 0 < b j
    · simp [hp, hsign.mpr hp]
    · simp only [hp, show ¬ 0 < b i from mt hsign.mp hp, ↓reduceIte]
      rw [show -(i : ℤ) - -(j : ℤ) = -((i : ℤ) - j) by ring, abs_neg]
  have hmag (i : ℕ) (hi : i ≤ W) : |s i| ≤ W := by
    unfold s; split <;> rw [abs_eq_max_neg] <;> omega
  obtain ⟨i, j, hi, hj, hcij, hlt, hdrop⟩ :=
    gain (fun i => f.symm (b i)) c s h hinj havoid hiso hmag hbound
  have hAeq : A i = A j := hcoeff i j hcij
  have hPeq : Pr i = Pr j := by unfold Pr; rw [hAeq]
  have gi := geo i hi
  have gj := geo j hj
  rw [show 2 * t * A i + (2 * (i : ℤ) + r) = b i by unfold b; ring] at gi
  rw [show 2 * t * A j + (2 * (j : ℤ) + r) = b j by unfold b; ring,
      show 2 * t * B' j + (2 * (j : ℤ) + r) = q j by unfold q; ring] at gj
  have hsign : 0 < b i ↔ 0 < b j := by
    have si := gi.2.2.2.2
    rw [hAeq] at si
    exact si.trans gj.2.2.2.2.symm
  have hbj_sub : b j - b i = 2 * ((j : ℤ) - i) := by unfold b; rw [hAeq]; ring
  have hdiff : b j - b i = (if 0 < b i then 2 * (s j - s i) else -2 * (s j - s i)) := by
    unfold s
    by_cases hp : 0 < b i
    · simp only [hp, hsign.mp hp, ↓reduceIte]; linarith
    · simp only [hp, show ¬ 0 < b j from mt hsign.mpr hp, ↓reduceIte]; linarith
  have hupper : s j - s i ≤ W := by
    have e := hiso i j hi hj hcij
    rw [abs_sub_comm] at e
    have hle := le_abs_self (s j - s i)
    rw [e, abs_eq_max_neg] at hle
    omega
  obtain ⟨hspos, hhd1, hhd2, htr⟩ :=
    hfail i j hi hj hPeq hsign hdiff hupper hlt hdrop
  have hgi_big : 100 * L < |b i| := gi.2.1
  have hgj_big : 100 * L < |b j| := gj.2.1
  have hout : (0 < b j ∧ b i < b j) ∨ (b j < 0 ∧ b j < b i) := by
    by_cases hp : 0 < b i
    · left
      simp only [hp, ↓reduceIte] at hdiff
      exact ⟨hsign.mp hp, by omega⟩
    · right
      have hbi_neg : b i < 0 := by
        have hne : b i ≠ 0 := by intro hz; rw [hz, abs_zero] at hgi_big; omega
        omega
      have hbj_neg : b j < 0 := by
        have hne : b j ≠ 0 := by intro hz; rw [hz, abs_zero] at hgj_big; omega
        exact lt_of_le_of_ne (le_of_not_gt (mt hsign.mpr hp)) hne
      simp only [hp, ↓reduceIte] at hdiff
      exact ⟨hbj_neg, by omega⟩
  have hordj : f.symm (q j) < f.symm (b j) := by
    simpa only [b, q, add_assoc] using hord j
  exact strong_double_at_center hno hQ hPQ hT hm order late hL.1 hL.2
    (by rw [hb_mod]; exact hr.1) (by rw [hb_mod, hb_mod]) (by rw [hq_mod, hb_mod])
    hgj_big hout gj.2.2.2.1 hordj hlt (hsymm i hi) (Pr j) (h i)
    gj.1 ⟨hhd1, hhd2⟩ htr hsign

/-- Unconditional two-level dichotomy: for every rational P/Q < sqrt(2), any
4-AP-free listing yields either joint P/Q cross-parity cuts or joint exact
factor-2 cuts against all residue classes modulo 2*m inside one fixed parity. -/
theorem strong_parity_or_exact_double_mod {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) :
    (∀ N K : ℕ, ∃ n, WeightedCrossGap f N K n P Q) ∨
    (∃ a : ℤ, ∀ m M H : ℕ, 0 < m → ∃ n, MultiModSiblingSeparation f a m M H n) := by
  by_cases h : ∀ N K : ℕ, ∃ n, WeightedCrossGap f N K n P Q
  · exact .inl h
  push Not at h
  obtain ⟨N, K, miss⟩ := h
  exact .inr (strong_exact_double_mod hno hQ hPQ (by simpa using miss))

/-- Corollary recovering WeightedSiblingSeparation (factor 2, mod 4) against
every rational cross-parity threshold P/Q < sqrt(2). -/
theorem strong_parity_or_exact_double {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) :
    (∀ N K : ℕ, ∃ n, WeightedCrossGap f N K n P Q) ∨
    (∃ a : ℤ, ∀ M H : ℕ, ∃ n, WeightedSiblingSeparation f a M H n 2 1) := by
  rcases strong_parity_or_exact_double_mod hno hQ hPQ with h | ⟨a, ha⟩
  · exact .inl h
  · refine .inr ⟨a, fun M H => ?_⟩
    obtain ⟨n, hn⟩ := ha 2 M H (by decide)
    exact ⟨n, hn.to_weightedSiblingSeparation⟩

/-- Simultaneously in every trailing class modulo 2m, symmetric centers
at one common scale have arbitrarily wide solid leading intervals. -/
theorem uniform_solid_centers {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ m C T : ℕ, 0 < m → ∃ t : ℤ, (T : ℤ) < t ∧
      ∀ r : ℤ, r%2 ≠ a%2 → ∃ b : ℤ, (2*(m : ℤ)) ∣ b-r ∧ b%2 = r%2 ∧
        t ≤ |b| ∧ |b| ≤ 3180000*t ∧ PrefixSymmetric f a b ∧
        ∀ x : ℤ, x%2 = a%2 → |x| ≤ (C : ℤ)*|b|+T → f.symm x < f.symm b := by
  classical
  obtain ⟨a, T₀, hT₀, order⟩ := root_parity_precedence hno hQ hPQ miss
  refine ⟨a, ?_⟩
  intro m C T hm
  let L : ℤ := T₀ + (P : ℤ) + T + 10
  have hL : 0 ≤ L ∧ T₀ + (P : ℤ) ≤ L ∧ (T : ℤ) ≤ L := by unfold L; omega
  let Mt : ℕ := 100 * (L.toNat + 10) * m
  have hMt : (Mt : ℤ) = 100 * (L + 10) * m := by
    unfold Mt
    push_cast
    rw [Int.toNat_of_nonneg hL.1]
  let B : ℕ := 3 * (C + 2) * 1060000 * Mt
  obtain ⟨W, hW, gain⟩ := path_gain 2120001 B (by decide)
  let t : ℤ := (Mt : ℤ) * W
  have hMt_lo : 1000 * (m : ℤ) ≤ Mt := by rw [hMt]; nlinarith [hL.1]
  have ht_lo : 1000 * ((m : ℤ)*W) ≤ t := by
    unfold t
    linarith [mul_le_mul_of_nonneg_right hMt_lo (show (0 : ℤ) ≤ W by omega)]
  have mw : (m : ℤ) ≤ (m : ℤ)*W := le_mul_of_one_le_right (by omega) (by omega)
  have htW : (m : ℤ)*W < t := by omega
  have ht0 : 2 * t ≠ 0 := by omega
  have htL : 100 * (L + 10) ≤ t := by
    unfold t
    rw [hMt, mul_assoc]
    exact le_mul_of_one_le_right (by omega) (by omega)
  refine ⟨t,by omega,?_⟩
  intro r₀ hr₀
  let r := r₀ % (2*(m : ℤ))
  have rem : 2*(m : ℤ) ∣ r₀-r := Int.dvd_self_sub_emod
  have parity : 2 ∣ r₀-r := dvd_trans (dvd_mul_right _ _) rem
  have hr : r%2 ≠ a%2 ∧ 0 ≤ r ∧ r < 2*(m : ℤ) :=
    ⟨by omega,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have inv (i : ℕ) := annular_inversion hno ht0 (2 * (m : ℤ) * (i : ℤ) + r)
  choose A B' hA1 hAmax _ hAB hord using inv
  let b (i : ℕ) : ℤ := 2 * t * A i + 2 * (m : ℤ) * (i : ℤ) + r
  let q (i : ℕ) : ℤ := 2 * t * B' i + 2 * (m : ℤ) * (i : ℤ) + r
  let Pr (i : ℕ) : ℤ := t * |A i|
  let Cap (i : ℕ) : ℤ := 3 * ((C : ℤ) + 2) * Pr i
  have hb_mod (k : ℕ) : b k % 2 = r % 2 := by
    rw [show b k = 2 * (t * A k + (m : ℤ)*k) + r by unfold b; ring]
    omega
  have hq_mod (k : ℕ) : q k % 2 = r % 2 := by
    rw [show q k = 2 * (t * B' k + (m : ℤ)*k) + r by unfold q; ring]
    omega
  have hP_lo (i : ℕ) : t ≤ Pr i := by
    unfold Pr
    have := mul_le_mul_of_nonneg_left (hA1 i) (show 0 ≤ t by omega)
    linarith
  have hLP (i : ℕ) : 100 * (L + 10) ≤ Pr i := by
    linarith [hP_lo i]
  have hCap_le (i : ℕ) : Cap i ≤ ↑(B * W) := by
    unfold Cap Pr B
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (hAmax i) (show 0 ≤ t by omega)
    have h2 : 0 ≤ 3 * ((C : ℤ) + 2) := by omega
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    unfold t at *
    linarith
  have hgeo (i : ℕ) (hi : i ≤ W) :
      2 * ((m : ℤ)*W) ≤ |b i| ∧ |b i| ≤ 3 * Pr i ∧ Pr i ≤ |b i| ∧ 4 * |b i| ≤ |q i| := by
    let off : ℤ := 2 * (m : ℤ) * (i : ℤ) + r
    have hoff : 0 ≤ off ∧ off ≤ 4 * ((m : ℤ)*W) := by
      unfold off
      have h := mul_le_mul_of_nonneg_left (show (i : ℤ) ≤ W by omega) (show 0 ≤ (m : ℤ) by omega)
      have h0 : 0 ≤ (m : ℤ)*i := by positivity
      rw [mul_assoc]
      omega
    have hb_lo : 2 * Pr i - off ≤ |b i| := by
      have h := abs_sub (2 * t * A i + off) off
      rw [add_sub_cancel_right, abs_mul, abs_mul,
        abs_of_pos (by decide : (0 : ℤ) < 2), abs_of_pos (by omega : 0 < t),
        abs_of_nonneg hoff.1] at h
      rw [show 2 * t * A i + off = b i by unfold b off; ring] at h
      linarith [show 2 * t * |A i| = 2 * Pr i by unfold Pr; ring]
    have hb_hi : |b i| ≤ 2 * Pr i + off := by
      have h := abs_add_le (2 * t * A i) off
      rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2),
        abs_of_pos (by omega : 0 < t), abs_of_nonneg hoff.1] at h
      rw [show 2 * t * A i + off = b i by unfold b off; ring] at h
      linarith [show 2 * t * |A i| = 2 * Pr i by unfold Pr; ring]
    have hq_lo : 8 * Pr i + 2 * t - off ≤ |q i| := by
      have h := abs_sub (2 * t * B' i + off) off
      rw [add_sub_cancel_right, abs_mul, abs_mul,
        abs_of_pos (by decide : (0 : ℤ) < 2), abs_of_pos (by omega : 0 < t),
        abs_of_nonneg hoff.1] at h
      rw [show 2 * t * B' i + off = q i by unfold q off; ring] at h
      have hmul := mul_le_mul_of_nonneg_left (show 4 * |A i| + 1 ≤ |B' i| by have := hAB i; omega)
        (show 0 ≤ 2 * t by omega)
      linarith [show 2 * t * (4 * |A i| + 1) = 8 * Pr i + 2 * t by unfold Pr; ring]
    have := hP_lo i
    exact ⟨by omega, by omega, by omega, by omega⟩
  have refl (i : ℕ) (hi : i ≤ W) :
      PrefixSymmetric f a (b i) ∧
      ∀ x : ℤ, x % 2 = a % 2 → 4 * |x| ≤ 11 * |b i| → f.symm x < f.symm (b i) := by
    have g := hgeo i hi
    have hLPi := hLP i
    have hbq : f.symm (q i) < f.symm (b i) := by
      simpa only [b, q, add_assoc] using hord i
    exact root_full_reflection_of_order hno hQ hPQ hT₀ order
      (by rw [hb_mod]; exact hr.1) (by rw [hq_mod, hb_mod]) (by omega) g.2.2.2 hbq
  have hsymm (i : ℕ) (hi : i ≤ W) := (refl i hi).1
  have hball0 (i : ℕ) (hi : i ≤ W) : SolidBall f a (b i) |b i| := by
    intro x hx hxb
    have h1 := abs_add_le (x - b i) (b i)
    rw [sub_add_cancel] at h1
    exact (refl i hi).2 x hx (by have := abs_nonneg (b i); omega)
  let S (i : ℕ) := (Finset.range (B * W + 1)).filter fun d : ℕ =>
    (d : ℤ) ≤ Cap i ∧ SolidBall f a (b i) (2 * (d : ℤ))
  have hmem (i : ℕ) (hi : i ≤ W) (d : ℕ) (hcap : (d : ℤ) ≤ Cap i)
      (hsol : SolidBall f a (b i) (2 * (d : ℤ))) : d ∈ S i := by
    have hcapB := hCap_le i
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcap, hsol⟩
  have hW_mem (i : ℕ) (hi : i ≤ W) : m*W ∈ S i := by
    have h1 := hP_lo i
    have h2 := (hgeo i hi).1
    have hcapW : ↑(m*W : ℕ) ≤ Cap i := by
      unfold Cap
      push_cast
      have := mul_le_mul_of_nonneg_right (show (6 : ℤ) ≤ 3 * ((C : ℤ) + 2) by omega)
        (show 0 ≤ Pr i by omega)
      linarith
    exact hmem i hi (m*W) hcapW (fun x hx hxw => hball0 i hi x hx (by push_cast at hxw; omega))
  have hne (i : ℕ) (hi : i ≤ W) : (S i).Nonempty := ⟨m*W, hW_mem i hi⟩
  let h (i : ℕ) : ℕ := if hi : i ≤ W then (S i).max' (hne i hi) else 0
  have hvalid (i : ℕ) (hi : i ≤ W) : h i ∈ S i := by
    simp only [h, dite_eq_left hi]
    exact Finset.max'_mem _ _
  have hle_h (j : ℕ) (hj : j ≤ W) (d : ℕ) (hd : d ∈ S j) : d ≤ h j := by
    simp only [h, dite_eq_left hj]
    exact Finset.le_max' _ _ hd
  have hW_le (i : ℕ) (hi : i ≤ W) : m*W ≤ h i := hle_h i hi (m*W) (hW_mem i hi)
  have hbound (i : ℕ) (hi : i ≤ W) : h i ≤ B * W :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hvalid i hi)).1)
  obtain ⟨c, hcoeff, hinj, havoid⟩ := annular_colors_stride hno W t r m (by omega) htW A hAmax
  obtain ⟨i, j, hi, hj, hcij, hlt, hdrop⟩ :=
    gain (fun i => f.symm (b i)) c (fun i => (i : ℤ)) h hinj havoid
      (fun _ _ _ _ _ => rfl)
      (fun i hi => by rw [abs_of_nonneg (Nat.cast_nonneg i)]; omega)
      hbound
  have hAeq : A i = A j := hcoeff i j hcij
  have hPeq : Pr i = Pr j := by unfold Pr; rw [hAeq]
  have hCapeq : Cap i = Cap j := by unfold Cap; rw [hPeq]
  have hdiff : b j - b i = 2 * ((m : ℤ)*((j : ℤ) - i)) := by unfold b; rw [hAeq]; ring
  let Δ : ℕ := ((m : ℤ)*((j : ℤ) - i)).natAbs
  have hΔ_le : Δ ≤ m*W := by
    unfold Δ
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left m (by omega)
  have habs_diff : |b j - b i| = 2 * (Δ : ℤ) := by
    rw [hdiff, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2), ← Int.natCast_natAbs]
  have hclose : |b j - b i| ≤ 2 * (h i : ℤ) := by
    have := hW_le i hi
    omega
  have hsol_i : SolidBall f a (b i) (2 * (h i : ℤ)) :=
    (Finset.mem_filter.mp (hvalid i hi)).2.2
  have hexp : SolidBall f a (b j) (2 * ((h i + Δ : ℕ) : ℤ)) := by
    have e := solidBall_expand hlt (hsymm j hj) hclose hsol_i
    rw [habs_diff, show 2 * (h i : ℤ) + 2 * (Δ : ℤ) = 2 * ((h i + Δ : ℕ) : ℤ) by push_cast; ring] at e
    exact e
  have hover : Cap j < (h i : ℤ) + Δ := by
    by_contra! hle
    have hmem_j : h i + Δ ∈ S j := hmem j hj (h i + Δ) (by push_cast; exact hle) hexp
    have hle_j : h i + Δ ≤ h j := hle_h j hj (h i + Δ) hmem_j
    have hsub_le : (j : ℤ) - i ≤ Δ := by
      unfold Δ
      rw [Int.natCast_natAbs, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) (by omega))
    omega
  have hΔ : (Δ : ℤ) ≤ t := by
    exact le_trans (by exact_mod_cast hΔ_le : (Δ : ℤ) ≤ (m : ℤ)*W) htW.le
  have hbi_hi := (hgeo i hi).2.1
  have hbi_P := (hgeo i hi).2.2.1
  have hLPi := hLP i
  have hP_W := hP_lo i
  have hrad : ((C : ℤ) + 1) * |b i| + T ≤ 2 * (h i : ℤ) := by
    have h1 : 2 * Cap i = 6 * ((C : ℤ) + 1) * Pr i + 6 * Pr i := by unfold Cap; ring
    have h2 : ((C : ℤ) + 1) * |b i| ≤ ((C : ℤ) + 1) * (3 * Pr i) :=
      mul_le_mul_of_nonneg_left hbi_hi (by omega)
    have h3 : 0 ≤ ((C : ℤ) + 1) * Pr i := mul_nonneg (by omega) (by omega)
    linarith
  have dvd : 2*(m : ℤ) ∣ b i-r := by
    refine ⟨100*((L.toNat : ℤ)+10)*W*A i+i,?_⟩
    unfold b t Mt
    push_cast
    ring
  have upper := mul_le_mul_of_nonneg_left (hAmax i) (show 0 ≤ t by omega)
  refine ⟨b i,by simpa using dvd_sub dvd rem,by rw [hb_mod]; omega,
    hP_W.trans hbi_P,by unfold Pr at hbi_hi; linarith,hsymm i hi,?_⟩
  intro x hx hxb
  have htri := abs_add_le x (-b i)
  rw [← sub_eq_add_neg, abs_neg] at htri
  exact hsol_i x hx (by linarith)

/-- Whenever WeightedCrossGap P Q fails for any rational P/Q < sqrt(2),
arbitrarily late symmetric trailing centers are preceded by the entire
solid leading interval [-C|b|-T, C|b|+T]. -/
theorem strong_solid_prefix {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ C T : ℕ, ∃ b : ℤ, b % 2 ≠ a % 2 ∧ (T : ℤ) < |b| ∧
      PrefixSymmetric f a b ∧
      ∀ x : ℤ, x % 2 = a % 2 → |x| ≤ (C : ℤ) * |b| + T → f.symm x < f.symm b := by
  obtain ⟨a,centers⟩ := uniform_solid_centers hno hQ hPQ miss
  refine ⟨a,?_⟩
  intro C T
  obtain ⟨t,ht,allr⟩ := centers 1 C T (by decide)
  obtain ⟨b,_,par,lo,_,sym,full⟩ := allr (a+1) (by omega)
  exact ⟨b,by omega,ht.trans_le lo,sym,full⟩

end Erdos195
