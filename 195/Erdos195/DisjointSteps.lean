module

public import Erdos195.StepSpectrum
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos195

/-- Give each absolute step length to one index in a countable family.
Every index gets arbitrarily distant complete intervals [8^k,8^(k+1)). -/
def stepOwner (d : ℤ) : ℕ := (Nat.unpair (Nat.log 8 d.natAbs)).1

/-- A violation may start anywhere and use either sign of the given length. -/
def BadLength (f : ℕ ≃ ℤ) (L : ℕ) : Prop :=
  ∃ a d : ℤ, d.natAbs = L ∧ f.symm a < f.symm (a+d) ∧
    f.symm (a+d) < f.symm (a+2*d) ∧ f.symm (a+2*d) < f.symm (a+3*d)

private theorem allocated (i : ℕ) (Q : ℕ → ℕ) :
    ∃ f : ℕ ≃ ℤ, ¬ HitsSteps f (fun n q => stepOwner (2^n*q) ≠ i ∨ q.natAbs ≤ Q n) := by
  by_contra! force
  obtain ⟨R,hr,window⟩ := universal_steps_spectrum _ force
  let M := (Finset.range ((2*R).toNat+1)).sup Q
  let k := Nat.pair i (2*R*(M+1)+8*R).toNat
  let X := (8 : ℤ)^k
  have huge : 2*R*(M+1)+8*R < X := by
    have lb : ((2*R*(M+1)+8*R).toNat : ℤ) ≤ k := by
      exact_mod_cast Nat.right_le_pair i (2*R*(M+1)+8*R).toNat
    have gt : (k : ℤ) < X := by
      unfold X
      exact_mod_cast (Nat.lt_pow_self (n := k) (by decide : 1 < 8))
    omega
  have rm := mul_nonneg hr.le (Int.natCast_nonneg M)
  obtain ⟨n,q,_,out,p,l,u⟩ := window X (by linarith)
  have e : Nat.log 8 (2^n*q).natAbs = k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [← Int.natCast_natAbs] at l
      unfold X at l
      exact_mod_cast l
    · have hi : |2^n*q| < (8 : ℤ)^(k+1) := by
        rw [pow_succ]
        change _ < X*8
        linarith
      rw [← Int.natCast_natAbs] at hi
      exact_mod_cast hi
  have own : stepOwner (2^n*q) = i := by rw [stepOwner,e]; exact congrArg Prod.fst (Nat.unpair_pair _ _)
  have hq := out.resolve_left (not_not.mpr own)
  have nn : (n : ℤ) < 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  have le : q.natAbs ≤ M := hq.trans (Finset.le_sup (f := Q) (Finset.mem_range.mpr (by omega)))
  have absq : |q| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast le
  have bd := mul_le_mul p absq (abs_nonneg _) (by omega)
  rw [abs_mul,abs_of_pos (by positivity : (0 : ℤ) < 2^n)] at l
  linarith

private theorem split_step {d : ℤ} (hd : d ≠ 0) :
    ∃ (n : ℕ) (q : ℤ), q%2 = 1 ∧ d = 2^n*q := by
  obtain ⟨n,m,⟨t,eq⟩,e⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hd)
  have h : |d| = (2 : ℤ)^n*m := by rw [← Int.natCast_natAbs,e]; push_cast; rfl
  rcases lt_or_gt_of_ne hd with l|l
  · rw [abs_of_neg l] at h
    exact ⟨n,-(m : ℤ),by omega,by rw [mul_neg,← h,neg_neg]⟩
  · rw [abs_of_pos l] at h
    exact ⟨n,m,by omega,h⟩

/-- One countable family works simultaneously for every length. At most
one member admits that length, even with an unrestricted choice of start
and direction. All members also honor any given finite odd-part cutoffs. -/
theorem disjoint_bad_lengths (Q : ℕ → ℕ) :
    ∃ F : ℕ → (ℕ ≃ ℤ),
      (∀ i, ¬ HitsSteps (F i) (fun n q => q.natAbs ≤ Q n)) ∧
      ∀ L i j, BadLength (F i) L → BadLength (F j) L → i = j := by
  choose F miss using fun i => allocated i Q
  have owner (i L : ℕ) (bad : BadLength (F i) L) :
      (Nat.unpair (Nat.log 8 L)).1 = i := by
    obtain ⟨a,d,rfl,h,k,l⟩ := bad
    have ne : d ≠ 0 := by rintro rfl; simp at h
    obtain ⟨n,q,odd,rfl⟩ := split_step ne
    by_contra out
    exact miss i ⟨a,n,q,odd,.inl out,h,k,l⟩
  refine ⟨F,?_,fun L i j a b => (owner i L a).symm.trans (owner j L b)⟩
  rintro i ⟨a,n,q,odd,h,good⟩
  exact miss i ⟨a,n,q,odd,.inr h,good⟩

end Erdos195
