module

public import Erdos195.FullReflection
public import Erdos195.PathGain
public import Erdos195.AnnularColors
public import Erdos195.Annulus
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- All leading points within radius R of b precede b. -/
def SolidBall (f : ℕ ≃ ℤ) (a b R : ℤ) : Prop :=
  ∀ x : ℤ, x % 2 = a % 2 → |x - b| ≤ R → f.symm x < f.symm b

private theorem reflect_in_ball {u d R : ℤ}
    (hu : |u| ≤ R + |d|) (hout : R < |u + d|) (hd : |d| ≤ R) :
    |u - d| ≤ R := by
  simp only [abs_eq_max_neg] at hu hout hd ⊢
  omega

/-- Moving from an earlier center to a later symmetric center expands the
solid ball radius by the exact displacement |c - b|. -/
theorem solidBall_expand {f : ℕ ≃ ℤ} {a b c R : ℤ}
    (bc : f.symm b < f.symm c) (symm : PrefixSymmetric f a c)
    (close : |c - b| ≤ R) (solid : SolidBall f a b R) :
    SolidBall f a c (R + |c - b|) := by
  intro w hw hwc
  by_cases hwb : |w - b| ≤ R
  · exact (solid w hw hwb).trans bc
  · let z := 2 * c - w
    have hz : |z - b| ≤ R := by
      have h := reflect_in_ball (u := w - c) (d := c - b) (R := R) hwc
        (by rw [show (w - c) + (c - b) = w - b by ring]; exact lt_of_not_ge hwb) close
      rw [show (w - c) - (c - b) = -(2 * c - w - b) by ring, abs_neg] at h
      exact h
    have hzc : f.symm z < f.symm c := (solid z (by omega) hz).trans bc
    have h2 : f.symm (2 * c - z) < f.symm c := symm z (by omega) hzc
    rwa [show 2 * c - z = w by unfold z; ring] at h2

/-- Without cross-parity separation, arbitrarily late symmetric trailing
centers are preceded by the entire leading interval [-C|b|-T, C|b|+T]. -/
theorem solid_prefix {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a : ℤ, ∀ C T : ℕ, ∃ b : ℤ, b % 2 ≠ a % 2 ∧ (T : ℤ) < |b| ∧
      PrefixSymmetric f a b ∧
      ∀ x : ℤ, x % 2 = a % 2 → |x| ≤ (C : ℤ) * |b| + T → f.symm x < f.symm b := by
  classical
  obtain ⟨a, T₀, hT₀, order⟩ := parity_precedence hno miss
  refine ⟨a, ?_⟩
  intro C T
  let L : ℤ := T₀ + T + 10
  have hL : 0 ≤ L ∧ T₀ ≤ L ∧ (T : ℤ) ≤ L := by unfold L; omega
  let r : ℤ := (a + 1) % 2
  have hr : r % 2 ≠ a % 2 ∧ 0 ≤ r ∧ r ≤ 1 := by unfold r; omega
  let Mt : ℕ := 100 * (L.toNat + 10)
  have hMt : (Mt : ℤ) = 100 * (L + 10) := by
    unfold Mt
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat, Int.toNat_of_nonneg hL.1]
  let B : ℕ := 3 * (C + 2) * 1060000 * Mt
  obtain ⟨W, hW, gain⟩ := path_gain 2120001 B (by decide)
  let t : ℤ := (Mt : ℤ) * W
  have hMt_lo : (1000 : ℤ) ≤ Mt := by linarith
  have ht_lo : 1000 * (W : ℤ) ≤ t := by
    unfold t
    linarith [mul_le_mul_of_nonneg_right hMt_lo (show (0 : ℤ) ≤ W by omega)]
  have htW : (W : ℤ) < t := by omega
  have ht0 : 2 * t ≠ 0 := by omega
  have inv (i : ℕ) := annular_inversion hno ht0 (2 * (i : ℤ) + r)
  choose A B' hA1 hAmax _ hAB hord using inv
  let b (i : ℕ) : ℤ := 2 * t * A i + 2 * (i : ℤ) + r
  let q (i : ℕ) : ℤ := 2 * t * B' i + 2 * (i : ℤ) + r
  let P (i : ℕ) : ℤ := t * |A i|
  let Cap (i : ℕ) : ℤ := 3 * ((C : ℤ) + 2) * P i
  have hb_mod (k : ℕ) : b k % 2 = r % 2 := by
    rw [show b k = 2 * (t * A k + k) + r by unfold b; ring]
    omega
  have hq_mod (k : ℕ) : q k % 2 = r % 2 := by
    rw [show q k = 2 * (t * B' k + k) + r by unfold q; ring]
    omega
  have hP_lo (i : ℕ) : t ≤ P i := by
    unfold P
    have := mul_le_mul_of_nonneg_left (hA1 i) (show 0 ≤ t by omega)
    linarith
  have hLP (i : ℕ) : 100 * (L + 10) ≤ P i := by
    have htL : 100 * (L + 10) ≤ t := by
      unfold t
      rw [hMt]
      have h1 : (1 : ℤ) ≤ W := by omega
      nlinarith
    linarith [hP_lo i]
  have hCap_le (i : ℕ) : Cap i ≤ ↑(B * W) := by
    unfold Cap P B
    push_cast
    have h1 := mul_le_mul_of_nonneg_left (hAmax i) (show 0 ≤ t by omega)
    have h2 : 0 ≤ 3 * ((C : ℤ) + 2) := by omega
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    unfold t at *
    linarith
  have hgeo (i : ℕ) (hi : i ≤ W) :
      2 * (W : ℤ) ≤ |b i| ∧ |b i| ≤ 3 * P i ∧ P i ≤ |b i| ∧ 4 * |b i| ≤ |q i| := by
    let off : ℤ := 2 * (i : ℤ) + r
    have hoff : 0 ≤ off ∧ off ≤ 2 * (W : ℤ) + 1 := by unfold off; omega
    have hb_lo : 2 * P i - off ≤ |b i| := by
      have h := abs_sub (2 * t * A i + off) off
      rw [add_sub_cancel_right, abs_mul, abs_mul,
        abs_of_pos (by decide : (0 : ℤ) < 2), abs_of_pos (by omega : 0 < t),
        abs_of_nonneg hoff.1] at h
      have heq : 2 * t * A i + off = b i := by unfold b off; ring
      rw [heq] at h
      linarith [show 2 * t * |A i| = 2 * P i by unfold P; ring]
    have hb_hi : |b i| ≤ 2 * P i + off := by
      have h := abs_add_le (2 * t * A i) off
      rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2),
        abs_of_pos (by omega : 0 < t), abs_of_nonneg hoff.1] at h
      have heq : 2 * t * A i + off = b i := by unfold b off; ring
      rw [heq] at h
      linarith [show 2 * t * |A i| = 2 * P i by unfold P; ring]
    have hq_lo : 8 * P i + 2 * t - off ≤ |q i| := by
      have h := abs_sub (2 * t * B' i + off) off
      rw [add_sub_cancel_right, abs_mul, abs_mul,
        abs_of_pos (by decide : (0 : ℤ) < 2), abs_of_pos (by omega : 0 < t),
        abs_of_nonneg hoff.1] at h
      have heq : 2 * t * B' i + off = q i := by unfold q off; ring
      rw [heq] at h
      have hmul := mul_le_mul_of_nonneg_left (show 4 * |A i| + 1 ≤ |B' i| by have := hAB i; omega)
        (show 0 ≤ 2 * t by omega)
      linarith [show 2 * t * (4 * |A i| + 1) = 8 * P i + 2 * t by unfold P; ring]
    have := hP_lo i
    exact ⟨by omega, by omega, by omega, by omega⟩
  have refl (i : ℕ) (hi : i ≤ W) :
      PrefixSymmetric f a (b i) ∧
      ∀ x : ℤ, x % 2 = a % 2 → |x| ≤ 3 * |b i| → f.symm x < f.symm (b i) := by
    have g := hgeo i hi
    have hLPi := hLP i
    have hbq : f.symm (q i) < f.symm (b i) := by
      simpa only [b, q, add_assoc] using hord i
    exact full_reflection_of_order hno hT₀ order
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
  have hW_mem (i : ℕ) (hi : i ≤ W) : W ∈ S i := by
    have h1 := hP_lo i
    have h2 := (hgeo i hi).1
    have hcapW : (W : ℤ) ≤ Cap i := by
      unfold Cap
      have := mul_le_mul_of_nonneg_right (show (6 : ℤ) ≤ 3 * ((C : ℤ) + 2) by omega)
        (show 0 ≤ P i by omega)
      linarith
    exact hmem i hi W hcapW (fun x hx hxw => hball0 i hi x hx (by omega))
  have hne (i : ℕ) (hi : i ≤ W) : (S i).Nonempty := ⟨W, hW_mem i hi⟩
  let h (i : ℕ) : ℕ := if hi : i ≤ W then (S i).max' (hne i hi) else 0
  have hvalid (i : ℕ) (hi : i ≤ W) : h i ∈ S i := by
    simp only [h, dite_eq_left hi]
    exact Finset.max'_mem _ _
  have hle_h (j : ℕ) (hj : j ≤ W) (d : ℕ) (hd : d ∈ S j) : d ≤ h j := by
    simp only [h, dite_eq_left hj]
    exact Finset.le_max' _ _ hd
  have hW_le (i : ℕ) (hi : i ≤ W) : W ≤ h i := hle_h i hi W (hW_mem i hi)
  have hbound (i : ℕ) (hi : i ≤ W) : h i ≤ B * W :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp (hvalid i hi)).1)
  obtain ⟨c, hcoeff, hinj, havoid⟩ := annular_colors hno W t r htW A hAmax
  obtain ⟨i, j, hi, hj, hcij, hlt, hdrop⟩ :=
    gain (fun i => f.symm (b i)) c (fun i => (i : ℤ)) h hinj havoid
      (fun _ _ _ _ _ => rfl)
      (fun i hi => by rw [abs_of_nonneg (Nat.cast_nonneg i)]; omega)
      hbound
  have hAeq : A i = A j := hcoeff i j hcij
  have hPeq : P i = P j := by unfold P; rw [hAeq]
  have hCapeq : Cap i = Cap j := by unfold Cap; rw [hPeq]
  have hdiff : b j - b i = 2 * ((j : ℤ) - i) := by unfold b; rw [hAeq]; ring
  let Δ : ℕ := ((j : ℤ) - i).natAbs
  have hΔ_le : Δ ≤ W := by unfold Δ; omega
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
    have hsub_le : (j : ℤ) - i ≤ Δ := by unfold Δ; omega
    omega
  have hbi_hi := (hgeo i hi).2.1
  have hbi_P := (hgeo i hi).2.2.1
  have hLPi := hLP i
  have hP_W := hP_lo i
  have hrad : ((C : ℤ) + 1) * |b i| + T ≤ 2 * (h i : ℤ) := by
    have h1 : 2 * Cap i = 6 * ((C : ℤ) + 1) * P i + 6 * P i := by unfold Cap; ring
    have h2 : ((C : ℤ) + 1) * |b i| ≤ ((C : ℤ) + 1) * (3 * P i) :=
      mul_le_mul_of_nonneg_left hbi_hi (by omega)
    have h3 : 0 ≤ ((C : ℤ) + 1) * P i := mul_nonneg (by omega) (by omega)
    linarith
  refine ⟨b i, by rw [hb_mod]; exact hr.1, by omega, hsymm i hi, ?_⟩
  intro x hx hxb
  have htri := abs_add_le x (-b i)
  rw [← sub_eq_add_neg, abs_neg] at htri
  exact hsol_i x hx (by linarith)

end Erdos195
