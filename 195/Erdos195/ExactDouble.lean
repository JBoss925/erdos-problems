module

public import Erdos195.AnchorEscape
public import Erdos195.ReflectionPath
public import Erdos195.PathGain
public import Erdos195.AnnularColors
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

private theorem reflected_outside {b c r s : ℤ}
    (out : (0 < b ∧ c < b) ∨ (b < 0 ∧ b < c))
    (sum' : r + s = 2 * b) (larger : |r| < |s|)
    (hh : min r s ≤ 2 * c - s ∧ 2 * c - s ≤ max r s) : False := by
  simp only [abs_eq_max_neg] at larger
  rcases out with ⟨hb, hcb⟩ | ⟨hb, hbc⟩ <;> omega

private theorem annular_scale_bounds {t L W off A B' : ℤ}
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
      abs_of_pos (by decide : (0 : ℤ) < 2), abs_of_pos (by linarith : 0 < t)] at h
    have hoff_abs : |off| = off := abs_of_nonneg hoff0
    rw [hoff_abs] at h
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
      have hAle : A ≤ -1 := by
        rw [abs_eq_max_neg] at hA
        omega
      have : 2 * t * A ≤ -2 * t := by nlinarith
      unfold b at hbpos
      linarith
    · intro hApos
      have : 2 * t ≤ 2 * t * A := by nlinarith
      unfold b
      linarith
  have hLP : 100 * (L + 10) ≤ P := by nlinarith
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith, hsign⟩

/-- Earlier trailing points serve two purposes. One supplies a large
leading interval. The other reflects candidate witnesses past its edge. -/
theorem double_at_center {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {a T L b c q : ℤ} {K N H : ℕ} (hT : K ≤ T)
    (order : ∀ t : ℤ, t%2 ≠ a%2 → T < |t| →
      ∀ x : ℤ, x%2 = a%2 → 11*|x|+K < 10*|t| → f.symm x < f.symm t)
    (late : ∀ z : ℤ, L < |z| → max N (rankGrowth f (H+100)) < f.symm z)
    (hL : (H:ℤ)+100 ≤ L) (TL : T ≤ L)
    (hb : b%2 ≠ a%2) (hc : c%2 = b%2) (hq : q%2 = b%2)
    (big : 100*L < |b|) (out : (0 < b ∧ c < b) ∨ (b < 0 ∧ b < c))
    (size : 12*|b|+200*L < 5*|q|)
    (qb : f.symm q < f.symm b) (cb : f.symm c < f.symm b)
    (symm : PrefixSymmetric f a c) (P D : ℤ)
    (sc : 197*P ≤ 100*|b| ∧ 100*|b| ≤ 203*P)
    (hd : 58*P ≤ 100*D ∧ 100*D ≤ 60*P)
    (tr : Transfers f a c P D) (sign : 0 < c ↔ 0 < b) :
    ∃ n, WeightedSiblingSeparation f a N H n 2 1 := by
  have center := centers_of_order hno hT order
  obtain ⟨l,u,hl,hu,el,eu,eq,_,bound⟩ := center b hb (by omega)
  obtain ⟨x,y,hx,hy,ex,ey,sum,span,_⟩ := center q (by omega) (by omega)
  have xl := bound x hx (ex.trans qb)
  have yu := bound y hy (ey.trans qb)
  have ne : l%4 ≠ u%4 := by omega
  have wide : 6*|b|+100*L < max |l| |u| := by
    have hi := le_abs_self u
    have lo := neg_le_abs l
    rcases le_or_gt 0 q with h|h
    · rw [abs_of_nonneg h] at size span
      omega
    · rw [abs_of_neg h] at size span
      omega
  have apply_pair (r s : ℤ) (hr : r%2 = a%2) (hs : s%2 = a%2) (diff : r%4 ≠ s%4)
      (sum' : r+s = 2*b) (rs : f.symm r < f.symm s) (sb : f.symm s < f.symm b)
      (w' : 6*|b|+100*L < max |r| |s|)
      (bounds : ∀ z, z%2 = a%2 → f.symm z < f.symm b → min r s ≤ z ∧ z ≤ max r s) :
      ∃ n, WeightedSiblingSeparation f a N H n 2 1 := by
    apply anchor_escape hno late hL big hr hs diff sum' rs sb w' bounds P D sc hd
    intro larger z w hz hw near wz
    have cs : f.symm c < f.symm s := by
      apply lt_of_le_of_ne _ (f.symm.injective.ne
        (fun e => hb (hc.symm.trans ((congrArg (· % 2) e).trans hs))))
      by_contra! h
      have hh := bounds _ (by omega : (2*c-s)%2 = a%2) ((symm s hs h).trans cb)
      exact reflected_outside out sum' larger hh
    simpa only [sign] using (tr z w hz hw near wz).trans cs
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show l ≠ u by omega)) with e|e
  · exact apply_pair l u hl hu ne eq e eu wide (fun z hz h => by have := bound z hz h; omega)
  · exact apply_pair u l hu hl ne.symm (by omega) e el (by rwa [max_comm])
      (fun z hz h => by have := bound z hz h; omega)

/-- The exact factor-two endpoint, with arbitrary additive slack, holds
inside one fixed parity whenever joint 11/10 separation across parities fails. -/
theorem exact_double {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a : ℤ, ∀ M H : ℕ, ∃ n, WeightedSiblingSeparation f a M H n 2 1 := by
  classical
  obtain ⟨a, T, hT, order⟩ := parity_precedence hno miss
  refine ⟨a, ?_⟩
  intro M H
  let R := max M (rankGrowth f (H + 100))
  let D₀ := (Finset.range (R + 1)).sup (fun i => (f i).natAbs)
  let L : ℤ := T + H + 100 + D₀
  have hL : (H : ℤ) + 100 ≤ L ∧ T ≤ L := by unfold L; omega
  have late (z : ℤ) (hz : L < |z|) : R < f.symm z := by
    by_contra! h
    have hm : (f (f.symm z)).natAbs ≤ D₀ :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm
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
  choose A B' hA1 hAmax hBmax hAB hord using inv
  let b (i : ℕ) : ℤ := 2 * t * A i + 2 * (i : ℤ) + r
  let q (i : ℕ) : ℤ := 2 * t * B' i + 2 * (i : ℤ) + r
  let P (i : ℕ) : ℤ := t * |A i|
  let s (i : ℕ) : ℤ := if 0 < b i then (i : ℤ) else -(i : ℤ)
  have geo (i : ℕ) (hi : i ≤ W) :=
    annular_scale_bounds (t := t) (L := L) (W := W) (off := 2 * (i : ℤ) + r)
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
      ∀ x : ℤ, x % 2 = a % 2 → |x| ≤ 3 * |b i| → f.symm x < f.symm (b i) := by
    have g := geo i hi
    have hbq : f.symm (q i) < f.symm (b i) := by
      have := hord i
      simpa only [b, q, add_assoc] using this
    have hb_eq : 2 * t * A i + (2 * (i : ℤ) + r) = b i := by unfold b; ring
    have hq_eq : 2 * t * B' i + (2 * (i : ℤ) + r) = q i := by unfold q; ring
    rw [hb_eq] at g
    rw [hq_eq] at g
    have hbi_ne : b i % 2 ≠ a % 2 := by rw [hb_mod]; exact hr.1
    have hqi_eq : q i % 2 = b i % 2 := by rw [hq_mod, hb_mod]
    exact full_reflection_of_order hno hT order hbi_ne hqi_eq (by omega) g.2.2.1 hbq
  have hsize (i : ℕ) (hi : i ≤ W) : 100 * (W : ℤ) ≤ P i ∧ P i ≤ ↑(B * W) := by
    have hmul : (1000 : ℤ) * W ≤ (Mt : ℤ) * W :=
      mul_le_mul_of_nonneg_right (show (1000 : ℤ) ≤ Mt by linarith) (by omega)
    have h1 : 1000 * (W : ℤ) ≤ t := by unfold t; linarith
    have h2 : t ≤ P i := by
      unfold P
      have := mul_le_mul_of_nonneg_left (hA1 i) (show 0 ≤ t by omega)
      linarith
    have h3 : P i ≤ ↑(B * W) := by
      unfold P B
      push_cast
      have := mul_le_mul_of_nonneg_left (hAmax i) (show 0 ≤ t by omega)
      unfold t at *
      linarith
    exact ⟨by omega, h3⟩
  have hsymm (i : ℕ) (hi : i ≤ W) := (refl i hi).1
  have hearly (i : ℕ) (hi : i ≤ W) (x : ℤ) (hx : x % 2 = a % 2) (hsm : |x| ≤ 5 * P i) :
      f.symm x < f.symm (b i) := by
    have g : 197 * P i ≤ 100 * |b i| := by
      have h1 := (geo i hi).1.1
      rw [show 2 * t * A i + (2 * (i : ℤ) + r) = b i by unfold b; ring] at h1
      exact h1
    exact (refl i hi).2 x hx (by have := abs_nonneg (b i); omega)
  obtain ⟨c, hcoeff, hinj, havoid⟩ := annular_colors hno W t r htW A hAmax
  obtain ⟨h, hbound, hfail⟩ := transfer_height f a B W b P s hsize hsymm hearly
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
  have hPeq : P i = P j := by unfold P; rw [hAeq]
  have gi := geo i hi
  have gj := geo j hj
  rw [show 2 * t * A i + (2 * (i : ℤ) + r) = b i by unfold b; ring] at gi
  have hqi_eq : 2 * t * B' j + (2 * (j : ℤ) + r) = q j := by unfold q; ring
  have hbj_eq : 2 * t * A j + (2 * (j : ℤ) + r) = b j := by unfold b; ring
  rw [hbj_eq, hqi_eq] at gj
  have hsign : 0 < b i ↔ 0 < b j := by
    have si := gi.2.2.2.2
    rw [hAeq] at si
    exact si.trans gj.2.2.2.2.symm
  have hbj_sub : b j - b i = 2 * ((j : ℤ) - i) := by
    unfold b; rw [hAeq]; ring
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
        have hne : b i ≠ 0 := by
          intro hz; rw [hz, abs_zero] at hgi_big; omega
        omega
      have hbj_neg : b j < 0 := by
        have hne : b j ≠ 0 := by
          intro hz; rw [hz, abs_zero] at hgj_big; omega
        exact lt_of_le_of_ne (le_of_not_gt (mt hsign.mpr hp)) hne
      simp only [hp, ↓reduceIte] at hdiff
      exact ⟨hbj_neg, by omega⟩
  have hordj : f.symm (q j) < f.symm (b j) := by
    simpa only [b, q, add_assoc] using hord j
  have hbj_ne : b j % 2 ≠ a % 2 := by rw [hb_mod]; exact hr.1
  have hci_eq : b i % 2 = b j % 2 := by rw [hb_mod, hb_mod]
  have hqj_eq : q j % 2 = b j % 2 := by rw [hq_mod, hb_mod]
  exact double_at_center hno hT order late hL.1 hL.2
    hbj_ne hci_eq hqj_eq
    hgj_big hout gj.2.2.2.1 hordj hlt (hsymm i hi) (P j) (h i)
    gj.1 ⟨hhd1, hhd2⟩ htr hsign

/-- Unconditionally, every 4-AP-free listing yields either joint 11/10
cross-parity cuts or joint factor-2 cuts across both modulo-4 classes
of one fixed parity, with arbitrary prefix and additive slack. -/
theorem parity_or_exact_double {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    (∀ N K : ℕ, ∃ n, CrossGap f N K n) ∨
    (∃ a : ℤ, ∀ M H : ℕ, ∃ n, WeightedSiblingSeparation f a M H n 2 1) := by
  by_cases h : ∀ N K : ℕ, ∃ n, CrossGap f N K n
  · exact .inl h
  push Not at h
  obtain ⟨N, K, miss⟩ := h
  exact .inr (exact_double hno (N := N) (K := K) (by simpa using miss))

end Erdos195
