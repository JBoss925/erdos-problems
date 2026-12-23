module

public import Erdos195.RecordGrids
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Move the origin slightly off the grid. All grid points avoid the
central interval, and an integral gap of one absorbs the translation. -/
private theorem grid_gap {a b t u M : ℤ} (hab : 4*|a| < |b|)
    (hM : 0 ≤ M) (hu : M < u) (ht : 6*u < t) :
    M < |t*a+u| ∧ 4*|t*a+u| + M < |t*b+u| := by
  have ht0 : 0 < t := by omega
  have hu0 : 0 < u := by omega
  have ha := abs_add_le (t*a) u
  have hb := abs_sub (t*b+u) u
  rw [abs_mul, abs_of_pos ht0, abs_of_pos hu0] at ha
  rw [add_sub_cancel_right, abs_mul, abs_of_pos ht0, abs_of_pos hu0] at hb
  constructor
  · by_cases hz : a = 0
    · simp [hz,abs_of_pos hu0,hu]
    have h := abs_sub (t*a+u) u
    rw [add_sub_cancel_right,abs_mul,abs_of_pos ht0,abs_of_pos hu0] at h
    have h1 : 1 ≤ |a| := abs_pos.mpr hz
    nlinarith
  · have h := mul_le_mul_of_nonneg_left (show 4*|a|+1 ≤ |b| by omega) ht0.le
    linarith

/-- The step bound is independent of the prefix and the additive gap.
Arbitrarily late in every residue class there is a length-k arithmetic
progression of ordered pairs (u,v) with v listed before u and |v| > 4|u| + K.
The vector step is nonzero. A single coordinate may be constant. -/
theorem bounded_step_runs {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (q r : ℤ) (hq : 0 < q) (k : ℕ) (hk : 1 ≤ k) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ (N : ℕ) (K : ℤ),
    ∃ u v du dv : ℤ, du ≠ dv ∧ |du| ≤ B ∧ |dv| ≤ B ∧ q ∣ du ∧ q ∣ dv ∧ q ∣ u-r ∧ q ∣ v-r ∧
      ∀ j : ℕ, j < k →
        let a := u + j*du
        let b := v + j*dv
        N < f.symm b ∧ f.symm b < f.symm a ∧ 4*|a|+K < |b| := by
  obtain ⟨W,hW⟩ := repeated_grid_inversions k hk
  refine ⟨q*((W : ℤ)*455), by positivity, ?_⟩
  intro N K
  let R := (Finset.range (N+1)).sup (fun i => (f i).natAbs)
  let M := (R : ℤ) + |K|
  have hM : 0 ≤ M := by unfold M; have := abs_nonneg K; omega
  have late : ∀ z : ℤ, M < |z| → N < f.symm z := by
    intro z hz
    by_contra! h
    have he : (f (f.symm z)).natAbs ≤ R :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at he
    rw [← Int.natCast_natAbs] at hz
    unfold M at hz
    have := abs_nonneg K
    omega
  obtain ⟨g,hg,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hq.ne' r
  -- Offsets grow by 65 at every step. Start far enough from the origin
  -- to clear the prefix, then choose the record much larger than all offsets.
  let L := M + |r| + 1
  let B := 65*(L + W) + 65 + |r|
  have hL : 0 < L := by unfold L; have := abs_nonneg r; omega
  obtain ⟨x,hx,hr⟩ := exists_outward_record g (65*(7*B).toNat) true
  simp only [ite_true, Nat.cast_mul, Nat.cast_ofNat] at hx
  let m (i : ℕ) : ℤ := x/65 - (L+i)
  have bounds : ∀ i : ℕ, i < W →
      0 < m i ∧ M < q*(x-65*m i)+r ∧ 6*(q*(x-65*m i)+r) < q*m i := by
    intro i hi
    have h₁ : M + |r| < x-65*m i := by unfold m L; omega
    have h₂ : 6*(x-65*m i + |r|) < m i := by unfold m; unfold B at hx; have := abs_nonneg r; omega
    have h₃ : x-65*m i ≤ q*(x-65*m i) := by
      nlinarith [abs_nonneg r, mul_nonneg (show 0 ≤ q-1 by omega)
        (show 0 ≤ x-65*m i by have := abs_nonneg r; omega)]
    have h₄ := mul_lt_mul_of_pos_left h₂ hq
    have h₅ : r ≤ q*|r| := by nlinarith [le_abs_self r, abs_nonneg r]
    refine ⟨by have := abs_nonneg r; omega, by have := neg_le_abs r; omega, ?_⟩
    linarith
  obtain ⟨a,b,ha,hb,gap,s,d,hd,hs,run⟩ :=
    hW hg x (by omega) hr m (fun i hi => (bounds i hi).1)
  let start (z : ℤ) := q*(m s*z+(x-65*m s))+r
  let step (z : ℤ) := q*((d : ℤ)*(65-z))
  have expand (z : ℤ) (j : ℕ) :
      start z + j*step z = q*(m (s+j*d)*z+(x-65*m (s+j*d)))+r := by
    unfold start step m
    push_cast
    ring
  have hne : step a ≠ step b := by
    intro he
    have h := mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0)
      (mul_left_cancel₀ hq.ne' he)
    have e : a = b := by omega
    rw [e] at gap
    have := abs_nonneg b
    omega
  have bound (z : ℤ) (hz : |z| ≤ 390) : |step z| ≤ q*((W : ℤ)*455) := by
    have hdW : (d : ℤ) ≤ W := by exact_mod_cast (show d ≤ W by nlinarith)
    unfold step
    rw [abs_mul, abs_mul, abs_of_pos hq, abs_of_pos (show (0 : ℤ) < d by omega)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hdW
      (show |65-z| ≤ 455 by have := abs_le.mp hz; apply abs_le.mpr; omega)
      (abs_nonneg _) (by positivity)) hq.le
  refine ⟨start a,start b,step a,step b,hne,bound a ha,bound b hb,dvd_mul_right _ _,dvd_mul_right _ _,
    by unfold start; rw [add_sub_cancel_right]; exact dvd_mul_right _ _,
    by unfold start; rw [add_sub_cancel_right]; exact dvd_mul_right _ _,?_⟩
  intro j hj
  dsimp only
  rw [expand,expand]
  obtain ⟨_,hu,ht⟩ := bounds (s+j*d) (by nlinarith)
  have big := grid_gap gap hM hu ht
  have rearrange (z : ℤ) :
      q*m (s+j*d)*z + (q*(x-65*m (s+j*d))+r) =
      q*(m (s+j*d)*z+(x-65*m (s+j*d)))+r := by ring
  rw [rearrange,rearrange] at big
  have hK : K ≤ M := by unfold M; have := le_abs_self K; omega
  refine ⟨late _ ?_, (iso _ _).mp (run j hj), ?_⟩ <;> omega

/-- Arbitrarily late in every residue class there is a length-k arithmetic
progression of ordered pairs (u,v) with v listed before u and |v| > 4|u| + K.
The vector step is nonzero. A single coordinate may be constant. -/
theorem coset_inversion_runs {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (q r : ℤ) (hq : 0 < q) (N : ℕ) (K : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ u v du dv : ℤ, du ≠ dv ∧ q ∣ du ∧ q ∣ dv ∧ q ∣ u-r ∧ q ∣ v-r ∧
      ∀ j : ℕ, j < k →
        let a := u + j*du
        let b := v + j*dv
        N < f.symm b ∧ f.symm b < f.symm a ∧ 4*|a|+K < |b| := by
  obtain ⟨_,_,runs⟩ := bounded_step_runs hno q r hq k hk
  obtain ⟨u,v,du,dv,ne,_,_,h⟩ := runs N K
  exact ⟨u,v,du,dv,ne,h⟩

end Erdos195
