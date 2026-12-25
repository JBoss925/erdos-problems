module

public import Erdos195.TrailingDistance
import Erdos195.Obstructions
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A finite path of bounded jumps cannot move far in value without
producing a progression. Color each threshold by its first overshoot. -/
private theorem finite_overshoot (f : ℕ ≃ ℤ) {r W : ℕ}
    (vdw : ∀ c : ℕ → Fin (r+1), HasMonoAP c 4 W)
    (i : ℕ → ℕ) {D : ℕ}
    (inc : ∀ j k, j < k → k ≤ D → i j < i k)
    (step : ∀ j, j < D → f (i (j+1)) ≤ f (i j) + r)
    (wide : f (i 0) + W ≤ f (i D)) : HasMonotoneAP f 4 := by
  classical
  let S := f (i 0)
  let P (n j : ℕ) := j ≤ D ∧ S + (min n W : ℕ) ≤ f (i j)
  have ex (n : ℕ) : ∃ j, P n j := ⟨D,le_rfl,by unfold S; omega⟩
  let p (n : ℕ) := Nat.find (ex n)
  have spec (n : ℕ) : P n (p n) := Nat.find_spec (ex n)
  have mono : Monotone p := by
    intro n m le
    obtain ⟨h₁,h₂⟩ := spec m
    exact Nat.find_min' (ex n) ⟨h₁,by omega⟩
  have bound (n : ℕ) (hn : n < W) :
      S+n ≤ f (i (p n)) ∧ f (i (p n)) ≤ S+n+r := by
    obtain ⟨hp,high⟩ := spec n
    refine ⟨by omega,?_⟩
    by_cases h : p n = 0
    · rw [h]; unfold S; omega
    let j := p n - 1
    have hlt : j < p n := by unfold j; omega
    have low : f (i j) < S+n :=
      lt_of_not_ge fun bad => Nat.find_min (ex n) hlt ⟨by omega,by omega⟩
    have jump := step j (by omega)
    rw [show j+1 = p n by unfold j; omega] at jump
    omega
  let color (n : ℕ) : Fin (r+1) := if hn : n < W then
    ⟨(f (i (p n))-S-n).toNat,by have := bound n hn; omega⟩ else 0
  obtain ⟨a,d,hd,fit,same⟩ := vdw color
  have eq (j : ℕ) (hj : j < 4) : f (i (p (a+j*d))) = f (i (p a))+(j : ℤ)*d := by
    have h := congrArg Fin.val (same j hj)
    have hjd : a+j*d < W := lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_right d hj.le) a) fit
    have ha := bound a (by omega)
    have hb := bound _ hjd
    simp only [color,dite_eq_left hjd,dite_eq_left (show a < W by omega),Nat.cast_add,Nat.cast_mul] at h hb
    omega
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  refine ⟨f (i (p a)),(d : ℤ),by omega,?_⟩
  intro j hj
  rw [← eq j (by omega),← eq (j+1) hj,f.symm_apply_apply,f.symm_apply_apply]
  apply inc _ _ _ (spec _).1
  apply lt_of_le_of_ne (mono (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_succ j)) a))
  intro h
  have e := congrArg (fun n => f (i n)) h
  rw [eq j (by omega),eq (j+1) hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at e
  omega

/-- A sufficiently long sample of the listing must have a large jump.
Both possible directions of travel are allowed. -/
private theorem sample_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {r W : ℕ} (vdw : ∀ c : ℕ → Fin (r+1), HasMonoAP c 4 W)
    (i : ℕ → ℕ) (inc : ∀ j k, j < k → k ≤ 2*W+1 → i j < i k)
    (step : ∀ j, j < 2*W+1 → |f (i (j+1))-f (i j)| ≤ r) : False := by
  have small (j : ℕ) (hj : j ≤ 2*W+1) : |f (i j)-f (i 0)| < W := by
    rw [abs_eq_max_neg]
    by_contra! h
    by_cases up : f (i 0)+W ≤ f (i j)
    · exact hno (finite_overshoot f vdw i (fun k l kl le => inc k l kl (le.trans hj))
        (fun k hk => by have := step k (hk.trans_le hj); rw [abs_eq_max_neg] at this; omega) up)
    apply hno
    apply (hasMonotoneAP_equiv_neg_iff f 4).mp
    apply finite_overshoot _ vdw i (D := j) (fun k l kl le => inc k l kl (le.trans hj))
    · intro k hk
      have := step k (hk.trans_le hj)
      rw [abs_eq_max_neg] at this
      change -f (i (k+1)) ≤ -f (i k)+r
      omega
    · change -f (i 0)+W ≤ -f (i j)
      omega
  let g (j : Fin (2*W+2)) : Fin (2*W+1) :=
    ⟨(f (i j.val)-f (i 0)+W).toNat,by
      have := small j.val (by omega); rw [abs_eq_max_neg] at this; omega⟩
  have inj : Function.Injective g := by
    intro j k eq
    have hj := small j.val (by omega)
    have hk := small k.val (by omega)
    rw [abs_eq_max_neg] at hj hk
    have h := congrArg Fin.val eq
    simp only [g] at h
    have e := f.injective (show f (i j.val) = f (i k.val) by omega)
    rcases lt_trichotomy j.val k.val with lt|lt|lt
    · exact ((inc _ _ lt (by omega)).ne e).elim
    · exact Fin.ext lt
    · exact ((inc _ _ lt (by omega)).ne e.symm).elim
  have := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin] at this
  omega

/-- Under failure of cross separation, every fixed run length in one
parity occurs in every sufficiently wide rank window. -/
theorem syndetic_leading_blocks {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K : ℕ} (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a : ℤ, ∀ M : ℕ, ∃ W : ℕ, ∀ L : ℕ, ∃ s : ℕ, L ≤ s ∧ s+M ≤ L+W ∧
      ∀ j : ℕ, j < M → f (s+j)%2 = a%2 := by
  classical
  obtain ⟨a,T,hT,dist⟩ := trailing_distance hno miss
  refine ⟨a,?_⟩
  intro M
  obtain ⟨W,vdw⟩ := van_der_waerden 4 (by omega) (16*M+1) (by omega)
  let R := rankGrowth f T.toNat
  refine ⟨R+1+(2*W+2)*M,?_⟩
  intro L
  by_contra! gaps
  let s (k : ℕ) := L+R+1+k*M
  have ex (k : ℕ) : ∃ j : ℕ, k ≤ 2*W+1 → j < M ∧ f (s k+j)%2 ≠ a%2 := by
    by_cases hk : k ≤ 2*W+1
    · have fit := Nat.mul_le_mul_right M (show k+1 ≤ 2*W+2 by omega)
      rw [Nat.succ_mul] at fit
      obtain ⟨j,hj,hp⟩ := gaps (s k) (by unfold s; omega) (by unfold s; omega)
      exact ⟨j,fun _ => ⟨hj,hp⟩⟩
    · exact ⟨0,fun h => (hk h).elim⟩
  choose v hv using ex
  let i (k : ℕ) := s k+v k
  have inc (j k : ℕ) (lt : j < k) (hk : k ≤ 2*W+1) : i j < i k := by
    have fit := Nat.mul_le_mul_right M (show j+1 ≤ k by omega)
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
  apply sample_jump hno vdw i inc
  intro k hk
  have h := dist _ _ (hv k hk.le).2 (hv (k+1) hk).2 (late k) (late (k+1))
    (by rw [f.symm_apply_apply,f.symm_apply_apply]; exact inc _ _ (by omega) hk)
  change |f (i (k+1))-f (i k)| ≤ 8*((f.symm (f (i (k+1))) : ℤ)-f.symm (f (i k))-1) at h
  rw [f.symm_apply_apply,f.symm_apply_apply] at h
  have bound := (hv (k+1) hk).1
  unfold i s at *
  rw [Nat.succ_mul] at h ⊢
  omega

end Erdos195
