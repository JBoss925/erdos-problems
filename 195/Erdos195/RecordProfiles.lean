module

public import Erdos195.RecordScales
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- Bit i of the profile records whether position i+1 starts some
descending subsequence of length three in the positive window. -/
def StartsDrop (p : ℕ → ℕ) (W i : ℕ) : Prop :=
  ∃ j k : ℕ, i < j ∧ j < k ∧ k < W ∧ p k < p j ∧ p j < p i

/-- No fixed number of labels can encode all the profiles through one
outward record as the window size grows. The two grids returned with
the same label disagree at the bit indexed by the second grid. -/
theorem unbounded_record_profiles {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (K : ℕ) (hk : 0 < K) :
    ∃ (W : ℕ) (a : ℤ), ∀ N : ℕ, ∃ (x : ℤ) (d : ℕ → ℤ),
      OutwardRecord f x ∧
      (∀ i < W, (N : ℤ) < d i ∧ a+((i+1 : ℕ) : ℤ)*d i = x) ∧
      ∀ color : ℕ → Fin K, ∃ s i : ℕ, s < i ∧ i < W ∧ color s = color i ∧
        let row := fun r j : ℕ => f.symm (a+((j+1 : ℕ) : ℤ)*d r)
        StartsDrop (row s) W i ∧ ¬ StartsDrop (row i) W i := by
  obtain ⟨W,vdw⟩ := van_der_waerden 13 (by decide) K hk
  let M := W.factorial
  have mp : 0 < M := Nat.factorial_pos W
  obtain ⟨r,out⟩ := frequent_record_residue f M mp
  let a := (r.val : ℤ)
  refine ⟨W,a,fun N => ?_⟩
  obtain ⟨x,hx,recx,mod⟩ := out (a+M*(N : ℤ))
  have eq : a+(M : ℤ)*(x/M) = x := by
    have := Int.emod_add_mul_ediv x (M : ℤ)
    unfold a
    omega
  have big : (N : ℤ) < x/M := by
    by_contra! le
    have := mul_le_mul_of_nonneg_left le (Int.natCast_nonneg M)
    omega
  let d := fun i => ((↑(M/(i+1) : ℕ) : ℤ))*(x/M)
  have scale (i : ℕ) (hi : i < W) :
      (N : ℤ) < d i ∧ a+((i+1 : ℕ) : ℤ)*d i = x := by
    have dvd : i+1 ∣ M := Nat.dvd_factorial (by omega) hi
    have prod := Nat.mul_div_cancel' dvd
    have pos : 1 ≤ M/(i+1) := by
      exact Nat.div_pos (Nat.le_of_dvd mp dvd) (by omega)
    refine ⟨big.trans_le (le_mul_of_one_le_left (by omega) (by exact_mod_cast pos)),?_⟩
    unfold d
    rw [← mul_assoc,← Nat.cast_mul,prod]
    exact eq
  refine ⟨x,d,recx,scale,fun color => ?_⟩
  obtain ⟨s,e,he,bound,mono⟩ := vdw color
  have ds := (scale s (by omega)).1
  let b := a+((s+1 : ℕ) : ℤ)*d s
  let v := (e : ℤ)*d s
  have vp : 0 < v := mul_pos (by omega) (by omega)
  obtain ⟨i,j,k,ij,jk,lim,hkj,hji⟩ := decreasing_triple_on_thirteen hno b v vp.ne'
  have shift (t : ℕ) :
      a+((s+t*e+1 : ℕ) : ℤ)*d s = b+(t : ℤ)*v := by
    unfold b v
    push_cast
    ring
  have cap : s+k*e < W := by nlinarith
  have u : s+i*e < s+j*e := by nlinarith
  have w : s+j*e < s+k*e := by nlinarith
  have no (l : ℕ) (hl : l < W) :
      ¬ StartsDrop (fun t => f.symm (a+((t+1 : ℕ) : ℤ)*d l)) W l := by
    rintro ⟨m,n,lm,_,_,_,dec⟩
    obtain ⟨dl,el⟩ := scale l hl
    dsimp only at dec
    rw [el] at dec
    have := mul_lt_mul_of_pos_right (show ((l+1 : ℕ) : ℤ) < ((m+1 : ℕ) : ℤ) by omega)
      (show 0 < d l by omega)
    have xn : 0 ≤ x := by
      unfold a at hx
      exact le_of_lt (lt_of_le_of_lt (by positivity) hx)
    exact dec.asymm (recx _ (.inl ⟨xn,by omega⟩))
  have hit : StartsDrop (fun t => f.symm (a+((t+1 : ℕ) : ℤ)*d s)) W (s+i*e) := by
    refine ⟨s+j*e,s+k*e,u,w,cap,?_,?_⟩
    · dsimp only; rwa [shift,shift]
    · dsimp only; rwa [shift,shift]
  have ne : s ≠ s+i*e := by
    intro h
    rw [← h] at hit
    exact no s (by omega) hit
  exact ⟨s,s+i*e,by omega,by omega,(mono i (by omega)).symm,hit,no _ (by omega)⟩

end Erdos195
