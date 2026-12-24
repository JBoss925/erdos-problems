module

public import Erdos195.ColoredCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Stabilize both the coefficient labels and the relative order of all
outer endpoints along a common progression of indices. The length of
this auxiliary progression may depend on Q. The number of labels does not. -/
private theorem stable_rows (L Q : ℕ) (hL : 0 < L) (hQ : 0 < Q) :
    ∃ W : ℕ, ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 → ∀ t : ℤ, 0 < t →
    ∃ a b : Fin Q → ℤ, ∃ s e : ℕ, 0 < e ∧ s+L*e < W ∧
      (∀ r, 1 ≤ |a r| ∧ |a r| ≤ 1060000 ∧ |b r| ≤ 1060000 ∧ 4*|a r| < |b r|) ∧
      let rank := fun (z : Fin Q → ℤ) (r : Fin Q) (i : ℕ) =>
        f.symm (Q*(t*z r + ((s+i*e : ℕ) : ℤ)) + r.val)
      (∀ r i, i < L → rank b r i < rank a r i) ∧
      ∀ r u, rank b r 0 ≤ rank b u 0 → ∀ i, i < L → rank b r i ≤ rank b u i := by
  classical
  let Labels := Fin 2120001 × Fin 2120001
  let Row := (Fin Q → Labels) × (Fin Q → Fin Q → Bool)
  obtain ⟨W,hW⟩ := van_der_waerden L hL (Fintype.card Row) Fintype.card_pos
  refine ⟨W,?_⟩
  intro f hno t ht
  have hq : 0 < (Q : ℤ) := by omega
  choose a b ha₀ ha hb gap inv using fun (i : ℕ) (r : Fin Q) =>
    annular_inversion hno (mul_ne_zero hq.ne' ht.ne') ((Q : ℤ)*i+r.val)
  let lab (i : ℕ) (r : Fin Q) : Labels :=
    (⟨(a i r+1060000).toNat,by have := abs_le.mp (ha i r); omega⟩,
     ⟨(b i r+1060000).toNat,by have := abs_le.mp (hb i r); omega⟩)
  let outer (i : ℕ) (r : Fin Q) := f.symm (Q*(t*b i r+i)+r.val)
  let row (i : ℕ) : Row :=
    (lab i, fun r u => decide (outer i r ≤ outer i u))
  obtain ⟨s,e,he,hw,mono⟩ := hW ((Fintype.equivFin Row) ∘ row)
  have same (i : ℕ) (hi : i < L) : row (s+i*e) = row s :=
    (Fintype.equivFin Row).injective (mono i hi)
  have coeff (i : ℕ) (hi : i < L) (r : Fin Q) :
      a (s+i*e) r = a s r ∧ b (s+i*e) r = b s r := by
    have h := congrArg (fun z : Row => z.1 r) (same i hi)
    have h₁ := congrArg (fun z : Labels => z.1.val) h
    have h₂ := congrArg (fun z : Labels => z.2.val) h
    dsimp [row,lab] at h₁ h₂
    have ha₁ := abs_le.mp (ha s r)
    have hb₁ := abs_le.mp (hb s r)
    have ha₂ := abs_le.mp (ha (s+i*e) r)
    have hb₂ := abs_le.mp (hb (s+i*e) r)
    omega
  refine ⟨a s,b s,s,e,he,hw,fun r => ⟨ha₀ s r,ha s r,hb s r,gap s r⟩,?_,?_⟩
  · intro r i hi
    have h := inv (s+i*e) r
    rw [(coeff i hi r).1,(coeff i hi r).2] at h
    simpa only [mul_add,mul_assoc,add_assoc] using h
  · intro r u h i hi
    have eq := congrArg (fun z : Row => z.2 r u) (same i hi)
    simp only [row,decide_eq_decide] at eq
    have before : outer s r ≤ outer s u := by simpa [outer] using h
    have after := eq.mpr before
    unfold outer at after
    rw [(coeff i hi r).2,(coeff i hi u).2] at after
    exact after

/-- The label count is independent of the requested run length. Once an
offset has been chosen as pivot, split its outer ranks into equal-step runs.
All offsets earlier in the stabilized order inherit the early run, and
all later offsets inherit the late run. -/
theorem uniform_colored_cuts :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ Q : ℕ, 0 < Q → ∀ (N : ℕ) (K : ℤ),
      ∃ (color : Fin Q → Fin C) (ord : Fin Q → ℕ), ∀ z : Fin Q,
        ∃ (n : ℕ) (d : ℤ) (u v : Fin Q → ℤ),
        0 < d ∧ (Q : ℤ) ∣ d ∧ (∀ r, (Q : ℤ) ∣ u r-r ∧ (Q : ℤ) ∣ v r-r) ∧
        ∀ r w, color r = color w → ord r ≤ ord z → ord z ≤ ord w →
          ∀ i j : ℕ, i < k → j < k →
            N < f.symm (v r+j*d) ∧ f.symm (v r+j*d) ≤ n ∧
            n < f.symm (u w+i*d) ∧ 4*|u w+i*d|+K < |v r+j*d| := by
  classical
  let Labels := Fin 2120001 × Fin 2120001
  refine ⟨Fintype.card Labels,Fintype.card_pos,?_⟩
  intro k hk f hno Q hQ N K
  obtain ⟨L,hL,partition⟩ := equal_stride_cut k hk
  obtain ⟨W,rows⟩ := stable_rows L Q hL hQ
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
  obtain ⟨a,b,s,e,he,hs,bounds,inv,order⟩ := rows hno t ht
  let label (r : Fin Q) : Labels :=
    (⟨(a r+1060000).toNat,by have := abs_le.mp (bounds r).2.1; omega⟩,
     ⟨(b r+1060000).toNat,by have := abs_le.mp (bounds r).2.2.1; omega⟩)
  let P (r : Fin Q) (i : ℕ) := f.symm (Q*(t*b r+((s+i*e : ℕ) : ℤ))+r.val)
  refine ⟨(Fintype.equivFin Labels) ∘ label,fun r => P r 0,?_⟩
  intro z
  have hp : Function.Injective (P z) := by
    intro i j h
    have eq := mul_left_cancel₀ hq.ne' (add_right_cancel (f.symm.injective h))
    exact Nat.eq_of_mul_eq_mul_right he (by omega)
  obtain ⟨l,h,d,n,hd,hl,hh,early,late⟩ := partition (P z) hp
  let start (c : Fin Q → ℤ) (w : ℕ) (r : Fin Q) :=
    (Q : ℤ)*(t*c r+((s+w*e : ℕ) : ℤ))+r.val
  let D : ℤ := (Q : ℤ)*((d : ℤ)*e)
  have expand (c : Fin Q → ℤ) (w : ℕ) (r : Fin Q) (i : ℕ) :
      start c w r+i*D = (Q : ℤ)*(t*c r+((s+(w+i*d)*e : ℕ) : ℤ))+r.val := by
    unfold start D
    push_cast; ring
  refine ⟨n,D,start a h,start b l,by unfold D; positivity,dvd_mul_right _ _,?_,?_⟩
  · intro r
    constructor <;> unfold start <;> rw [add_sub_cancel_right] <;> exact dvd_mul_right _ _
  intro r w hc hr hw i j hi hj
  have eq := (Fintype.equivFin Labels).injective hc
  have e₁ := congrArg (fun z : Labels => z.1.val) eq
  dsimp [label] at e₁
  have ea : a w = a r := by
    have := abs_le.mp (bounds r).2.1
    have := abs_le.mp (bounds w).2.1
    omega
  rw [expand,expand]
  have ihu : h+i*d < L := by nlinarith
  have jhl : l+j*d < L := by nlinarith
  have idx (y : Fin Q) (o : ℕ) (ho : o < L) : Q*(s+o*e)+y.val < Q*W := by
    have hlt : s+o*e < W := by nlinarith
    have := Nat.mul_le_mul_left Q hlt
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨ha₀,_,hb,gap⟩ := bounds r
  have hg := (annular_bounds (idx w _ ihu) (idx r _ jhl)
    (by omega : 12*((Q*W : ℕ) : ℤ) < Q*t) ha₀ hb gap).2.2
  have hmag : 4*|Q*(t*a w+((s+(h+i*d)*e : ℕ) : ℤ))+w.val|+M <
      |Q*(t*b r+((s+(l+j*d)*e : ℕ) : ℤ))+r.val| := by
    rw [ea]
    push_cast at hg ⊢
    simp only [mul_add,← mul_assoc,← add_assoc] at hg ⊢
    push_cast at large
    linarith [mul_nonneg (Int.natCast_nonneg Q) (Int.natCast_nonneg W)]
  refine ⟨?_,(order r z hr _ jhl).trans (early j hj),
    ((late i hi).trans_le (order z w hw _ ihu)).trans (inv w _ ihu),?_⟩
  · by_contra! hbad
    let y := (Q : ℤ)*(t*b r+((s+(l+j*d)*e : ℕ) : ℤ))+r.val
    have hmax : (f (f.symm y)).natAbs ≤ R :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr
        (Nat.lt_succ_of_le hbad))
    rw [f.apply_symm_apply] at hmax
    have hout : |y| ≤ R := by rw [← Int.natCast_natAbs]; exact_mod_cast hmax
    have hpos := abs_nonneg (Q*(t*a w+((s+(h+i*d)*e : ℕ) : ℤ))+w.val)
    have := abs_nonneg K
    unfold M at hmag
    unfold y at hout
    omega
  · have : K ≤ M := by unfold M; have := le_abs_self K; omega
    omega

end Erdos195
