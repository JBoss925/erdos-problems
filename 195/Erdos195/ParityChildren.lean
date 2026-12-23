module

public import Erdos195.ParityCut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

namespace Erdos195

/-- Both children of any coset have arbitrarily large additive inversions
across one common cut. The cut and all ranks refer to the original listing.
The two children are represented by a = 0 and a = 1. -/
theorem simultaneous_coset_children {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N K : ℕ) :
    ∃ t : ℕ, ∀ a : ℤ, ∃ x y : ℤ, (2*m) ∣ x-(m*a+r) ∧ (2*m) ∣ y-(m*a+r) ∧
      N < f.symm x ∧ f.symm x ≤ t ∧ t < f.symm y ∧ |y|+K < |x| := by
  obtain ⟨g,hg,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hm r
  let R := (Finset.range (N+1)).sup (fun i => (f i).natAbs)
  let T := rankGrowth g (R+r.natAbs)
  have hm1 : 1 ≤ |m| := abs_pos.mpr hm
  have late (z : ℤ) (hz : T < g.symm z) : N < f.symm (m*z+r) := by
    by_contra! he
    have hmax : (f (f.symm (m*z+r))).natAbs ≤ R :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hmax
    have hbound : |m*z+r| ≤ (R : ℤ) := by rw [← Int.natCast_natAbs]; omega
    have h := abs_sub (m*z+r) r
    rw [add_sub_cancel_right,abs_mul] at h
    have hsmall : |z| ≤ ((R+r.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_add,Int.natCast_natAbs]
      linarith [mul_le_mul_of_nonneg_right hm1 (abs_nonneg z)]
    exact (not_le.mpr hz) (le_rankGrowth_of_mem_Icc g (abs_le.mp hsmall))
  have child (a z : ℤ) (h : z%2 = a%2) : 2*m ∣ m*z+r-(m*a+r) := by
    refine ⟨z/2-a/2, ?_⟩
    calc
      _ = m*(z-a) := by ring
      _ = m*(2*(z/2-a/2)) := by rw [show z-a = 2*(z/2-a/2) by omega]
      _ = _ := by ring
  obtain ⟨n,cut⟩ := simultaneous_parity_cut hg T (K+2*r.natAbs)
  refine ⟨f.symm (m*g n+r),?_⟩
  intro a
  obtain ⟨x,y,hx,hy,hT,h₁,h₂,gap⟩ := cut a
  refine ⟨m*x+r,m*y+r,child _ _ hx,child _ _ hy,late x hT,?_,?_,?_⟩
  · exact le_of_not_gt (fun h => by
      have := (iso _ _).mpr h
      rw [g.symm_apply_apply] at this
      omega)
  · exact (iso _ _).mp (by simpa using h₂)
  · rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.natCast_natAbs] at gap
    have h := abs_sub (m*x+r) r
    rw [add_sub_cancel_right,abs_mul] at h
    have h' := abs_add_le (m*y) r
    rw [abs_mul] at h'
    have hd : 0 ≤ |x|-|y| := by have := abs_nonneg r; omega
    linarith [mul_le_mul_of_nonneg_right hm1 hd]

end Erdos195
