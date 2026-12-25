module

public import Erdos195.TrailingDistance
import Erdos195.Obstructions
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A bounded overshoot on every sufficiently large positive threshold
forces a monotone progression among the first crossing values. -/
private theorem crossing_progression (f : ℕ ≃ ℤ) (r : ℕ) (S : ℤ)
    (i : ℕ → ℕ) (bound : ∀ n : ℕ, S+n ≤ f (i n) ∧ f (i n) ≤ S+n+r)
    (mono : Monotone i) : HasMonotoneAP f 4 := by
  let color (n : ℕ) : Fin (r+1) := ⟨(f (i n)-S-n).toNat,by have := bound n; omega⟩
  obtain ⟨W,hW⟩ := van_der_waerden 4 (by omega) (r+1) (by omega)
  obtain ⟨a,d,hd,_,same⟩ := hW color
  have eq (j : ℕ) (hj : j < 4) : f (i (a+j*d)) = f (i a)+(j : ℤ)*d := by
    have := congrArg Fin.val (same j hj)
    have ha := bound a
    have hb := bound (a+j*d)
    simp only [color,Nat.cast_add,Nat.cast_mul] at this hb
    omega
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  refine ⟨f (i a),(d : ℤ),by omega,?_⟩
  intro j hj
  rw [← eq j (by omega),← eq (j+1) hj,f.symm_apply_apply,f.symm_apply_apply]
  apply lt_of_le_of_ne (mono (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.le_succ j)) a))
  intro h
  have e := congrArg f h
  rw [eq j (by omega),eq (j+1) hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at e
  omega

/-- When cross separation fails, one fixed parity occupies arbitrarily
long consecutive rank intervals beyond any prescribed prefix. -/
theorem leading_blocks {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a : ℤ, ∀ M L : ℕ, ∃ s : ℕ, L < s ∧ ∀ j : ℕ, j < M → f (s+j)%2 = a%2 := by
  classical
  obtain ⟨a,T,hT,dist⟩ := trailing_distance hno miss
  refine ⟨a,?_⟩
  intro M L
  by_contra! gaps
  let R := max L (rankGrowth f T.toNat)
  let U := (Finset.range (R+M+1)).sup (fun n => (f n).natAbs)
  let S : ℤ := U+T+1
  let P (n j : ℕ) := f j % 2 ≠ a%2 ∧ S+n ≤ f j
  have ex (n : ℕ) : ∃ j, P n j := by
    let z := S+n+(a+1-(S+n))%2
    refine ⟨f.symm z,?_⟩
    unfold P; rw [f.apply_symm_apply]; unfold z; omega
  let i (n : ℕ) := Nat.find (ex n)
  have spec (n : ℕ) : P n (i n) := Nat.find_spec (ex n)
  have mono : Monotone i := by
    intro n m le
    obtain ⟨h₁,h₂⟩ := spec m
    exact Nat.find_min' (ex n) ⟨h₁,by omega⟩
  apply hno
  apply crossing_progression f (8*M) S i _ mono
  intro n
  obtain ⟨par,high⟩ := spec n
  have late : R+M < i n := by
    by_contra! h
    have test : (f (i n)).natAbs ≤ U := Finset.le_sup (f := fun j => (f j).natAbs)
      (Finset.mem_range.mpr (by omega))
    unfold S at high
    omega
  have lr : L ≤ R := le_max_left _ _
  obtain ⟨j,hj,other⟩ := gaps (i n-M) (by omega)
  let k := i n-M+j
  have ki : k < i n := by unfold k; omega
  have low : f k < S+n := lt_of_not_ge fun bad => Nat.find_min (ex n) ki ⟨other,bad⟩
  have big : T < |f k| := by
    by_contra! h
    rw [abs_eq_max_neg] at h
    have h' := le_rankGrowth_of_mem_Icc f (x := f k) (r := T.toNat) (by omega)
    rw [f.symm_apply_apply] at h'
    have : rankGrowth f T.toNat ≤ R := le_max_right _ _
    unfold k at h'; omega
  have big' : T < |f (i n)| := by unfold S at high; rw [abs_eq_max_neg]; omega
  have d := dist (f k) (f (i n)) other par big big' (by simpa using ki)
  rw [f.symm_apply_apply,f.symm_apply_apply,abs_eq_max_neg] at d
  unfold k at *
  omega

end Erdos195
