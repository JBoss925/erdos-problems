module

public import Erdos195.OddRefinement
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- One cut and one magnitude threshold for all classes modulo 2m.
A whole leading interval is present. Every trailing class has an
unseen symmetric center below the threshold. -/
theorem common_scale_cut {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ m C H M : ℕ, 0 < m → 0 < C → ∃ (n : ℕ) (R : ℤ), M < n ∧ (H : ℤ) < R ∧
      (∀ x : ℤ, x%2 = a%2 → |x| ≤ (C : ℤ)*R+H+2*m → f.symm x ≤ n) ∧
      (∀ r : ℤ, r%2 = a%2 → ∃ x : ℤ, 2*(m : ℤ) ∣ x-r ∧
        (C : ℤ)*R+H < x ∧ x ≤ (C : ℤ)*R+H+2*m ∧ M < f.symm x ∧ f.symm x ≤ n) ∧
      ∀ r : ℤ, r%2 ≠ a%2 → ∃ b : ℤ, 2*(m : ℤ) ∣ b-r ∧
        R ≤ 3180000*|b| ∧ |b| ≤ R ∧ n < f.symm b ∧ PrefixSymmetric f a b := by
  classical
  obtain ⟨a,centers⟩ := uniform_solid_centers hno hQ hPQ miss
  refine ⟨a,?_⟩
  intro m C H M hm hC
  let D := (Finset.range (M+1)).sup (fun i => (f i).natAbs)
  obtain ⟨t,ht,allr⟩ := centers m (3180000*C+1) (H+2*m+D) hm
  let R := 3180000*t
  have large : (D : ℤ) < R ∧ (H : ℤ) < R := by unfold R; omega
  let L := (C : ℤ)*R+H
  let S := (Finset.Icc (-(L+2*m)) (L+2*m)).filter (fun x => x%2 = a%2)
  let n := S.sup f.symm
  have early (x : ℤ) (hx : x%2 = a%2) (sm : |x| ≤ L+2*m) : f.symm x ≤ n :=
    Finset.le_sup (f := f.symm) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp sm),hx⟩)
  have late (r : ℤ) (hr : r%2 ≠ a%2) :
      ∃ b : ℤ, 2*(m : ℤ) ∣ b-r ∧ R ≤ 3180000*|b| ∧ |b| ≤ R ∧
        n < f.symm b ∧ PrefixSymmetric f a b := by
    obtain ⟨b,dvd,_,lo,hi,sym,fill⟩ := allr r hr
    refine ⟨b,dvd,by unfold R; omega,hi,?_,sym⟩
    have bound : L+2*m ≤ ((3180000*C+1 : ℕ) : ℤ)*|b| + ↑(H+2*m+D : ℕ) := by
      unfold L R
      push_cast
      linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℤ) C),abs_nonneg b]
    have pos : 0 < f.symm b := by
      have e := fill (a%2) (by omega) (by
        have nn : 0 ≤ (C : ℤ)*R := mul_nonneg (by omega) (by omega)
        unfold L at bound
        rw [abs_eq_max_neg]
        omega)
      omega
    apply (Finset.sup_lt_iff pos).mpr
    intro x hx
    obtain ⟨mem,par⟩ := Finset.mem_filter.mp hx
    exact fill x par ((abs_le.mpr (Finset.mem_Icc.mp mem)).trans bound)
  have witness (r : ℤ) (hr : r%2 = a%2) :
      ∃ x : ℤ, 2*(m : ℤ) ∣ x-r ∧ L < x ∧ x ≤ L+2*m ∧ M < f.symm x ∧ f.symm x ≤ n := by
    let x := L+1+(r-(L+1))%(2*m)
    have div : 2*(m : ℤ) ∣ x-r := by
      rw [show x-r = -((r-(L+1))-(r-(L+1))%(2*m)) by unfold x; ring]
      exact dvd_neg.mpr Int.dvd_self_sub_emod
    have par : 2 ∣ x-r := dvd_trans (dvd_mul_right _ _) div
    have size : L < x ∧ x ≤ L+2*m := by
      have := Int.emod_nonneg (r-(L+1)) (by omega : 2*(m : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (r-(L+1)) (by omega : 0 < 2*(m : ℤ))
      unfold x
      omega
    have dl : (D : ℤ) < L := by
      unfold L
      have := le_mul_of_one_le_left (show 0 ≤ R by omega) (show 1 ≤ (C : ℤ) by omega)
      omega
    refine ⟨x,div,size.1,size.2,?_,early x (by omega) (by rw [abs_eq_max_neg]; omega)⟩
    by_contra! h
    have he : (f (f.symm x)).natAbs ≤ D :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [Equiv.apply_symm_apply] at he
    omega
  obtain ⟨_,_,_,_,gt,le⟩ := witness a rfl
  exact ⟨n,R,gt.trans_le le,large.2,early,witness,late⟩

/-- In the all-gaps case, impose an extra odd modulus on the four
witnesses while retaining the two specified children of mℤ+r. The
odd modulus can be a common multiple of finitely many odd moduli. -/
theorem all_gaps_with_odd_congruence {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (good : ∀ q r : ℤ, q ≠ 0 → ¬ CosetGapFailure f q r)
    {m d : ℤ} (hm : m ≠ 0) (hd : d%2 = 1) (r : ℤ)
    {P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2) (N K : ℕ) :
    ∃ n : ℕ, ∃ a b x y : ℤ,
      2*m ∣ a-r ∧ 2*m ∣ b-(m+r) ∧ 2*m ∣ x-r ∧ 2*m ∣ y-(m+r) ∧
      d ∣ a-r ∧ d ∣ b-r ∧ d ∣ x-r ∧ d ∣ y-r ∧
      N < f.symm a ∧ N < f.symm b ∧
      f.symm a ≤ n ∧ f.symm b ≤ n ∧ n < f.symm x ∧ n < f.symm y ∧
      (P : ℤ)*max |x| |y| + K < (Q : ℤ)*min |a| |b| := by
  have nz := mul_ne_zero hm (show d ≠ 0 by omega)
  obtain ⟨g,_,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno nz r
  have gaps (T H : ℕ) : ∃ n, WeightedCrossGap g T H n P Q := by
    by_contra miss
    exact good _ _ nz ⟨g,iso,P,Q,T,H,hQ,hPQ,miss⟩
  obtain ⟨n,a,b,x,y,ha,hb,hx,hy,rest⟩ := lift_coset_crossGap nz iso gaps N K
  have left (z : ℤ) (h : 2*(m*d) ∣ z-r) : 2*m ∣ z-r ∧ d ∣ z-r := by
    obtain ⟨k,hk⟩ := h
    exact ⟨⟨d*k,by rw [hk]; ring⟩,⟨2*m*k,by rw [hk]; ring⟩⟩
  have right (z : ℤ) (h : 2*(m*d) ∣ z-(m*d+r)) : 2*m ∣ z-(m+r) ∧ d ∣ z-r := by
    obtain ⟨k,hk⟩ := h
    have eq : d = 2*(d/2)+1 := by omega
    refine ⟨⟨d*k+d/2,?_⟩,⟨2*m*k+m,?_⟩⟩
    · linarith only [hk,congrArg (m*·) eq]
    · linarith only [hk]
  exact ⟨n,a,b,x,y,(left _ ha).1,(right _ hb).1,(left _ hx).1,(right _ hy).1,
    (left _ ha).2,(right _ hb).2,(left _ hx).2,(right _ hy).2,rest⟩

end Erdos195
