module

public import Erdos195.CommonCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- At x, an entire progression of nearby grid steps fails the same
record comparison. -/
private def Blocked (f : ℕ ≃ ℤ) (L W : ℕ) (x : ℤ) : Prop :=
  ∃ j s e : ℤ, 1 ≤ j ∧ j ≤ 325 ∧ 0 < e ∧ ∀ i : ℕ, i < 10*L →
    let m := s+i*e
    x/65-W ≤ m ∧ m < x/65 ∧ f.symm (x+j*m) < f.symm x

/-- The first blocked point supplies a progression of unblocked points:
the witnesses themselves are farther out and were listed earlier.
Use only the first tenth to control their spread. -/
private theorem unblocked_run (f : ℕ ≃ ℤ) {L W : ℕ} (hL : 0 < L) (hw : L ≤ W)
    {N : ℤ} (hN : 100000 * (W : ℤ) ≤ N) :
    ∃ x d : ℤ, N ≤ x ∧ 0 < d ∧ (L : ℤ)*d ≤ 40*W ∧
      ∀ i : ℕ, i < L → ¬ Blocked f L W (x+i*d) := by
  classical
  by_cases hex : ∃ n : ℕ, N ≤ f n ∧ Blocked f L W (f n)
  · let n := Nat.find hex
    obtain ⟨hx,j,s,e,hj,hj',he,run⟩ := Nat.find_spec hex
    have h0 := run 0 (by omega)
    simp only [Nat.cast_zero,zero_mul,add_zero] at h0
    have hs : 0 < s := by omega
    refine ⟨f n + j*s,j*e,hx.trans (le_add_of_nonneg_right
      (mul_nonneg (by omega) hs.le)),mul_pos (by omega) he,?_,?_⟩
    · have h9 := (run (9*L) (by omega)).2.1
      push_cast at h9
      have hl : 9*(L : ℤ)*e ≤ W := by omega
      have hle := mul_le_mul_of_nonneg_right hj' (show 0 ≤ (L : ℤ)*e by positivity)
      nlinarith [Int.natCast_nonneg W]
    · intro i hi h
      have hl := (run i (by omega)).2.2
      rw [f.symm_apply_apply] at hl
      apply Nat.find_min hex hl
      rw [f.apply_symm_apply,show f n + j*(s+i*e) = f n + j*s + i*(j*e) by ring]
      exact ⟨hx.trans (le_add_of_nonneg_right (by positivity)) |>.trans
        (le_add_of_nonneg_right (by positivity)),h⟩
  · refine ⟨N,1,le_rfl,by decide,by omega,?_⟩
    intro i _ h
    apply hex
    exact ⟨f.symm (N+i*1),by rw [f.apply_symm_apply]; exact ⟨by omega,h⟩⟩

/-- For every listing there are arbitrarily far out progressions of
anchors sharing a single grid step. At each anchor all 325 record
comparisons used by the finite certificate hold. -/
theorem parallel_anchors (L : ℕ) (hL : 0 < L) :
    ∃ W : ℕ, 0 < W ∧ ∀ f : ℕ ≃ ℤ, ∀ N : ℤ, 100000 * (W : ℤ) ≤ N →
      ∃ x d m : ℤ, N ≤ x ∧ 0 < d ∧ 0 < m ∧ ∀ i : ℕ, i < L →
        let y := x+i*d
        y/65-W ≤ m ∧ m < y/65 ∧ ∀ j : ℤ, 1 ≤ j → j ≤ 325 →
          f.symm y < f.symm (y+j*m) := by
  classical
  obtain ⟨V,hV⟩ := van_der_waerden (10*L) (by omega) (325*L) (by omega)
  let W := 10*V+10*L
  have hw : L ≤ W := by unfold W; omega
  have hw' : 10*V ≤ W := by unfold W; omega
  refine ⟨W,by omega,?_⟩
  intro f N hN
  obtain ⟨x,d,hx,hd,spread,run⟩ := unblocked_run f hL hw hN
  let m (t : ℕ) : ℤ := x/65 - V + t
  have bounds (t i : ℕ) (ht : t < V) (hi : i < L) :
      0 < m t ∧ (x+i*d)/65-W ≤ m t ∧ m t < (x+i*d)/65 := by
    have h₁ : (i : ℤ)*d < L*d := mul_lt_mul_of_pos_right (by exact_mod_cast hi) hd
    have h₂ : 0 ≤ (i : ℤ)*d := by positivity
    unfold m
    omega
  by_contra hn
  have fail (t : ℕ) : ∃ i : ℕ, ∃ j : ℤ, i < L ∧ 1 ≤ j ∧ j ≤ 325 ∧
      (t < V → f.symm (x+i*d + j*m t) < f.symm (x+i*d)) := by
    by_cases ht : t < V
    · by_contra! h
      apply hn
      refine ⟨x,d,m t,hx,hd,(bounds t 0 ht hL).1,?_⟩
      intro i hi
      obtain ⟨hmt,hlo,hhi⟩ := bounds t i ht hi
      refine ⟨hlo,hhi,?_⟩
      intro j hj hj'
      have hle := (h i j hi hj hj').2
      exact lt_of_le_of_ne hle (f.symm.injective.ne (ne_of_lt
        (lt_add_of_pos_right _ (mul_pos (by omega) hmt))))
    · exact ⟨0,1,hL,le_rfl,by decide,fun h => (ht h).elim⟩
  choose i j hi hj hj' hf using fail
  let c (t : ℕ) : Fin (325*L) :=
    ⟨325*i t + (j t-1).toNat,by have := hi t; have := hj t; have := hj' t; omega⟩
  obtain ⟨a,e,he,hv,hc⟩ := hV c
  apply run (i a) (hi a)
  refine ⟨j a,m a,e,hj a,hj' a,by exact_mod_cast he,?_⟩
  intro l hl
  let t := a+l*e
  have ht : t < V := by unfold t; nlinarith
  have ce := congrArg Fin.val (hc l hl)
  change 325*i t + (j t-1).toNat = 325*i a + (j a-1).toNat at ce
  have h₁ := hj t
  have h₂ := hj' t
  have h₃ := hj a
  have h₄ := hj' a
  have ei : i t = i a := by omega
  have ej : j t = j a := by omega
  have em : m a + l*(e : ℤ) = m t := by unfold m t; push_cast; ring
  have h := hf t ht
  rw [ei,ej] at h
  dsimp only
  rw [em]
  exact ⟨(bounds t _ ht (hi a)).2.1,(bounds t _ ht (hi a)).2.2,h⟩

end Erdos195
