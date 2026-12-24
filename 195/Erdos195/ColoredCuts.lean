module

public import Erdos195.ScaleCuts
public import Erdos195.ProjectionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Two local cuts with identical labels can be spliced: use the earlier
outer run and the later inner run. Their original residue offsets can differ. -/
theorem colored_cuts (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ Q : ℕ, 0 < Q → ∀ (N : ℕ) (K : ℤ),
      ∃ (color : Fin Q → Fin C) (cut : Fin Q → ℕ) (d u v : Fin Q → ℤ),
        (∀ r, 0 < d r ∧ (Q : ℤ) ∣ d r ∧ (Q : ℤ) ∣ u r-r ∧ (Q : ℤ) ∣ v r-r) ∧
        ∀ r s, color r = color s → d r = d s ∧
          ∀ i j : ℕ, i < k → j < k →
            N < f.symm (v r+j*d r) ∧ f.symm (v r+j*d r) ≤ cut r ∧
            cut s < f.symm (u s+i*d s) ∧ 4*|u s+i*d s|+K < |v r+j*d r| := by
  classical
  obtain ⟨L,hL,partition⟩ := equal_stride_cut k hk
  obtain ⟨W,pairs⟩ := annular_pairs L hL
  let Labels := Fin 2120001 × Fin 2120001 × Fin (W+1)
  refine ⟨Fintype.card Labels,Fintype.card_pos,?_⟩
  intro f hno Q hQ N K
  let R := (Finset.range (N+1)).sup (fun i => (f i).natAbs)
  let M : ℤ := R + |K|
  have hm : 0 ≤ M := by unfold M; positivity
  let t : ℤ := 12*(Q*W : ℕ) + M + 1
  have ht : 0 < t := by unfold t; omega
  have hq : 0 < (Q : ℤ) := by omega
  have large : 12*((Q*W : ℕ) : ℤ) + M < Q*t := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ Q by omega) ht.le
    unfold t at *
    omega
  have localRun (r : Fin Q) :
      ∃ a b : ℤ, ∃ D u v n : ℕ, |a| ≤ 1060000 ∧ |b| ≤ 1060000 ∧
        1 ≤ |a| ∧ 4*|a| < |b| ∧ 0 < D ∧ D ≤ W ∧
        ∀ i : ℕ, i < k → u+i*D < W ∧ v+i*D < W ∧
          f.symm (Q*(t*b+((v+i*D : ℕ) : ℤ))+r.val) ≤ n ∧
          n < f.symm (Q*(t*a+((u+i*D : ℕ) : ℤ))+r.val) := by
    obtain ⟨a,b,ha₀,ha,hb,gap,s,e,he,hs,inv⟩ := pairs hno Q r.val t hq.ne' ht
    let p (i : ℕ) := f.symm (Q*(t*b+((s+i*e : ℕ) : ℤ))+r.val)
    have hp : Function.Injective p := by
      intro i j h
      have eq := mul_left_cancel₀ hq.ne' (add_right_cancel (f.symm.injective h))
      exact Nat.eq_of_mul_eq_mul_right he (by omega)
    obtain ⟨l,h,d,n,hd,hl,hh,early,late⟩ := partition p hp
    refine ⟨a,b,d*e,s+h*e,s+l*e,n,ha,hb,ha₀,gap,by positivity,?_,?_⟩
    · have : d < L := by nlinarith
      nlinarith
    intro i hi
    rw [show s+h*e+i*(d*e) = s+(h+i*d)*e by ring,
        show s+l*e+i*(d*e) = s+(l+i*d)*e by ring]
    have hh' : h+i*d < L := by nlinarith
    have hl' : l+i*d < L := by nlinarith
    exact ⟨by nlinarith,by nlinarith,early i hi,(late i hi).trans (inv _ hh')⟩
  choose a b D u v n ha hb ha₀ gap hd hW runs using localRun
  let label (r : Fin Q) : Labels :=
    (⟨(a r+1060000).toNat,by have := abs_le.mp (ha r); omega⟩,
     ⟨(b r+1060000).toNat,by have := abs_le.mp (hb r); omega⟩,⟨D r,by have := hW r; omega⟩)
  let start (z : Fin Q → ℤ) (w : Fin Q → ℕ) (r : Fin Q) :=
    (Q : ℤ)*(t*z r+w r)+r.val
  let step (r : Fin Q) := (Q : ℤ)*D r
  have expand (z : Fin Q → ℤ) (w : Fin Q → ℕ) (r : Fin Q) (i : ℕ) :
      start z w r+i*step r = (Q : ℤ)*(t*z r+((w r+i*D r : ℕ) : ℤ))+r.val := by
    unfold start step
    push_cast; ring
  refine ⟨(Fintype.equivFin Labels) ∘ label,n,step,start a u,start b v,?_,?_⟩
  · intro r
    refine ⟨mul_pos hq (by exact_mod_cast hd r),dvd_mul_right _ _,?_,?_⟩ <;>
      unfold start <;> rw [add_sub_cancel_right] <;> exact dvd_mul_right _ _
  intro r s hc
  have he := (Fintype.equivFin Labels).injective hc
  have h₁ := congrArg (fun z : Labels => z.1.val) he
  have h₂ := congrArg (fun z : Labels => z.2.2.val) he
  dsimp [label] at h₁ h₂
  have ea : a s = a r := by have := abs_le.mp (ha r); have := abs_le.mp (ha s); omega
  refine ⟨by unfold step; rw [h₂],?_⟩
  intro i j hi hj
  rw [expand,expand]
  obtain ⟨hui,_,_,late⟩ := runs s i hi
  obtain ⟨_,hvj,early,_⟩ := runs r j hj
  have idx (z : Fin Q) (l : ℕ) (hl : l < W) : Q*l+z.val < Q*W := by
    have := Nat.mul_le_mul_left Q hl
    rw [Nat.mul_succ] at this
    omega
  have hg := (annular_bounds (idx s _ hui) (idx r _ hvj) (by omega : 12*((Q*W : ℕ) : ℤ) < Q*t)
    (ha₀ r) (hb r) (gap r)).2.2
  have hmag : 4*|Q*(t*a s+((u s+i*D s : ℕ) : ℤ))+s.val|+M <
      |Q*(t*b r+((v r+j*D r : ℕ) : ℤ))+r.val| := by
    rw [ea]
    push_cast at hg ⊢
    simp only [mul_add,← mul_assoc,← add_assoc] at hg ⊢
    push_cast at large
    linarith [Nat.cast_nonneg (α := ℤ) (Q*W), mul_nonneg (Int.natCast_nonneg Q) (Int.natCast_nonneg W)]
  refine ⟨?_,early,late,by have : K ≤ M := by unfold M; have := le_abs_self K; omega
                           omega⟩
  by_contra! h
  have hmax : (f (f.symm (Q*(t*b r+((v r+j*D r : ℕ) : ℤ))+r.val))).natAbs ≤ R :=
    Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
  rw [f.apply_symm_apply] at hmax
  have := abs_nonneg K
  unfold M at hmag
  have hout : |Q*(t*b r+((v r+j*D r : ℕ) : ℤ))+r.val| ≤ R := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hmax
  have hpos := abs_nonneg (Q*(t*a s+((u s+i*D s : ℕ) : ℤ))+s.val)
  omega

end Erdos195
