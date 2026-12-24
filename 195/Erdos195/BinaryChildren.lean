module

public import Erdos195.BinaryCut
public import Erdos195.Parity156Cut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

namespace Erdos195

/-- Both children of any coset have arbitrarily large multiplicative inversions
across one common cut. The cut and all ranks refer to the original listing.
The two children are represented by a = 0 and a = 1. -/
theorem parity156_binary_coset_children {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N K : ℕ) :
    ∃ t : ℕ, ∀ a : ℤ, ∃ x y : ℤ, (2*m) ∣ x-(m*a+r) ∧ (2*m) ∣ y-(m*a+r) ∧
      N < f.symm x ∧ f.symm x ≤ t ∧ t < f.symm y ∧ 39*|y|+K < 25*|x| := by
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
  obtain ⟨n,cut⟩ := simultaneous_parity156_cut hg T (K+64*r.natAbs)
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
    have hd : 0 ≤ 25*|x|-39*|y| := by have := abs_nonneg r; omega
    linarith [mul_le_mul_of_nonneg_right hm1 hd]

/-- If each rank block groups the two children separately, arbitrarily
late multiplicative inversions must cross block boundaries. The order
of the children may change from one block to the next. -/
theorem parity156_binary_block_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N K : ℕ) (block : ℕ → ℕ)
    (mono : Monotone block) (first : ℕ → Prop)
    (grouped : ∀ x y : ℤ, (2*m) ∣ x-r → (2*m) ∣ y-(m+r) →
      N < f.symm x → N < f.symm y → block (f.symm x) = block (f.symm y) →
      (f.symm x < f.symm y ↔ first (block (f.symm x)))) :
    ∃ x y : ℤ, m ∣ x-r ∧ m ∣ y-r ∧ (2*m) ∣ x-y ∧ N < f.symm x ∧
      block (f.symm x) < block (f.symm y) ∧ 39*|y|+K < 25*|x| := by
  obtain ⟨n,cut⟩ := parity156_binary_coset_children hno hm r N K
  by_contra missing
  have pair (a : ℤ) : ∃ x y : ℤ, (2*m) ∣ x-(m*a+r) ∧ (2*m) ∣ y-(m*a+r) ∧
      N < f.symm x ∧ f.symm x ≤ n ∧ n < f.symm y ∧
      block (f.symm x) = block n ∧ block (f.symm y) = block n := by
    obtain ⟨x,y,hx,hy,late,before,after,gap⟩ := cut a
    have lift (z : ℤ) (hz : (2*m) ∣ z-(m*a+r)) : m ∣ z-r := by
      have := dvd_add ((dvd_mul_left m 2).trans hz) (dvd_mul_right m a)
      rwa [show z-(m*a+r)+m*a = z-r by ring] at this
    have eq : block (f.symm y) ≤ block (f.symm x) := le_of_not_gt fun h =>
      missing ⟨x,y,lift x hx,lift y hy,by simpa using dvd_sub hx hy,late,h,gap⟩
    have := mono before
    have := mono after.le
    exact ⟨x,y,hx,hy,late,before,after,by omega,by omega⟩
  obtain ⟨x,y,hx,hy,lx,bx,ay,ex,ey⟩ := pair 0
  obtain ⟨u,v,hu,hv,lu,bu,av,eu,ev⟩ := pair 1
  simp only [mul_zero,zero_add,mul_one] at hx hy hu hv
  have he := (grouped x v hx hv lx (lx.trans_le bx |>.trans av)
    (ex.trans ev.symm)).mp (bx.trans_lt av)
  have hh := (grouped y u hy hu (lx.trans_le bx |>.trans ay) lu
    (ey.trans eu.symm)).mpr (by rwa [ey,← ex])
  omega

/-- A dyadic sibling order forces a monotone four-term progression if
the magnitude can drop by at most the stated amount across blocks.
Inside a block there is no restriction on the magnitudes. -/
theorem parity156_monotone_four_of_dyadic_blocks (f : ℕ ≃ ℤ) (s : ℕ) (r : ℤ)
    (N K : ℕ) (block : ℕ → ℕ) (mono : Monotone block) (first : ℕ → Prop)
    (grouped : ∀ x y : ℤ, (2*2^s) ∣ x-r → (2*2^s) ∣ y-(2^s+r) →
      N < f.symm x → N < f.symm y → block (f.symm x) = block (f.symm y) →
      (f.symm x < f.symm y ↔ first (block (f.symm x))))
    (control : ∀ x y : ℤ, 2^s ∣ x-r → 2^s ∣ y-r → (2*2^s) ∣ x-y →
      N < f.symm x → block (f.symm x) < block (f.symm y) →
      25*|x| ≤ 39*|y|+K) :
    HasMonotoneAP f 4 := by
  by_contra hno
  obtain ⟨x,y,hx,hy,hxy,late,lt,gap⟩ :=
    parity156_binary_block_escape hno (show (2 : ℤ)^s ≠ 0 by positivity) r N K block mono first grouped
  exact gap.not_ge (control x y hx hy hxy late lt)

theorem half_binary_coset_children {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N K : ℕ) :
    ∃ t : ℕ, ∀ a : ℤ, ∃ x y : ℤ, (2*m) ∣ x-(m*a+r) ∧ (2*m) ∣ y-(m*a+r) ∧
      N < f.symm x ∧ f.symm x ≤ t ∧ t < f.symm y ∧ 3*|y|+K < 2*|x| := by
  obtain ⟨n,h⟩ := parity156_binary_coset_children hno hm r N (25*K)
  refine ⟨n,fun a => ?_⟩
  obtain ⟨x,y,hx,hy,late,early,after,gap⟩ := h a
  exact ⟨x,y,hx,hy,late,early,after,by have := abs_nonneg y; omega⟩

theorem half_binary_block_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N K : ℕ) (block : ℕ → ℕ)
    (mono : Monotone block) (first : ℕ → Prop)
    (grouped : ∀ x y : ℤ, (2*m) ∣ x-r → (2*m) ∣ y-(m+r) →
      N < f.symm x → N < f.symm y → block (f.symm x) = block (f.symm y) →
      (f.symm x < f.symm y ↔ first (block (f.symm x)))) :
    ∃ x y : ℤ, m ∣ x-r ∧ m ∣ y-r ∧ (2*m) ∣ x-y ∧ N < f.symm x ∧
      block (f.symm x) < block (f.symm y) ∧ 3*|y|+K < 2*|x| := by
  obtain ⟨x,y,hx,hy,hxy,late,lt,gap⟩ :=
    parity156_binary_block_escape hno hm r N (25*K) block mono first grouped
  exact ⟨x,y,hx,hy,hxy,late,lt,by have := abs_nonneg y; omega⟩

theorem half_monotone_four_of_dyadic_blocks (f : ℕ ≃ ℤ) (s : ℕ) (r : ℤ)
    (N K : ℕ) (block : ℕ → ℕ) (mono : Monotone block) (first : ℕ → Prop)
    (grouped : ∀ x y : ℤ, (2*2^s) ∣ x-r → (2*2^s) ∣ y-(2^s+r) →
      N < f.symm x → N < f.symm y → block (f.symm x) = block (f.symm y) →
      (f.symm x < f.symm y ↔ first (block (f.symm x))))
    (control : ∀ x y : ℤ, 2^s ∣ x-r → 2^s ∣ y-r → (2*2^s) ∣ x-y →
      N < f.symm x → block (f.symm x) < block (f.symm y) →
      2*|x| ≤ 3*|y|+K) :
    HasMonotoneAP f 4 := by
  by_contra hno
  obtain ⟨x,y,hx,hy,hxy,late,lt,gap⟩ :=
    half_binary_block_escape hno (show (2 : ℤ)^s ≠ 0 by positivity) r N K block mono first grouped
  exact gap.not_ge (control x y hx hy hxy late lt)

theorem strong_binary_coset_children {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N K : ℕ) :
    ∃ t : ℕ, ∀ a : ℤ, ∃ x y : ℤ, (2*m) ∣ x-(m*a+r) ∧ (2*m) ∣ y-(m*a+r) ∧
      N < f.symm x ∧ f.symm x ≤ t ∧ t < f.symm y ∧ 7*|y|+K < 5*|x| := by
  obtain ⟨n,h⟩ := half_binary_coset_children hno hm r N K
  refine ⟨n,fun a => ?_⟩
  obtain ⟨x,y,hx,hy,late,early,after,gap⟩ := h a
  exact ⟨x,y,hx,hy,late,early,after,by have := abs_nonneg y; omega⟩

theorem strong_binary_block_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N K : ℕ) (block : ℕ → ℕ)
    (mono : Monotone block) (first : ℕ → Prop)
    (grouped : ∀ x y : ℤ, (2*m) ∣ x-r → (2*m) ∣ y-(m+r) →
      N < f.symm x → N < f.symm y → block (f.symm x) = block (f.symm y) →
      (f.symm x < f.symm y ↔ first (block (f.symm x)))) :
    ∃ x y : ℤ, m ∣ x-r ∧ m ∣ y-r ∧ (2*m) ∣ x-y ∧ N < f.symm x ∧
      block (f.symm x) < block (f.symm y) ∧ 7*|y|+K < 5*|x| := by
  obtain ⟨x,y,hx,hy,hxy,late,lt,gap⟩ :=
    half_binary_block_escape hno hm r N K block mono first grouped
  exact ⟨x,y,hx,hy,hxy,late,lt,by have := abs_nonneg y; omega⟩

theorem strong_monotone_four_of_dyadic_blocks (f : ℕ ≃ ℤ) (s : ℕ) (r : ℤ)
    (N K : ℕ) (block : ℕ → ℕ) (mono : Monotone block) (first : ℕ → Prop)
    (grouped : ∀ x y : ℤ, (2*2^s) ∣ x-r → (2*2^s) ∣ y-(2^s+r) →
      N < f.symm x → N < f.symm y → block (f.symm x) = block (f.symm y) →
      (f.symm x < f.symm y ↔ first (block (f.symm x))))
    (control : ∀ x y : ℤ, 2^s ∣ x-r → 2^s ∣ y-r → (2*2^s) ∣ x-y →
      N < f.symm x → block (f.symm x) < block (f.symm y) →
      5*|x| ≤ 7*|y|+K) :
    HasMonotoneAP f 4 := by
  by_contra hno
  obtain ⟨x,y,hx,hy,hxy,late,lt,gap⟩ :=
    strong_binary_block_escape hno (show (2 : ℤ)^s ≠ 0 by positivity) r N K block mono first grouped
  exact gap.not_ge (control x y hx hy hxy late lt)

theorem binary_coset_children {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N K : ℕ) :
    ∃ t : ℕ, ∀ a : ℤ, ∃ x y : ℤ, (2*m) ∣ x-(m*a+r) ∧ (2*m) ∣ y-(m*a+r) ∧
      N < f.symm x ∧ f.symm x ≤ t ∧ t < f.symm y ∧ 11*|y|+K < 10*|x| := by
  obtain ⟨n,h⟩ := strong_binary_coset_children hno hm r N K
  refine ⟨n,fun a => ?_⟩
  obtain ⟨x,y,hx,hy,late,early,after,gap⟩ := h a
  exact ⟨x,y,hx,hy,late,early,after,by have := abs_nonneg y; omega⟩

theorem binary_block_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : m ≠ 0) (r : ℤ) (N K : ℕ) (block : ℕ → ℕ)
    (mono : Monotone block) (first : ℕ → Prop)
    (grouped : ∀ x y : ℤ, (2*m) ∣ x-r → (2*m) ∣ y-(m+r) →
      N < f.symm x → N < f.symm y → block (f.symm x) = block (f.symm y) →
      (f.symm x < f.symm y ↔ first (block (f.symm x)))) :
    ∃ x y : ℤ, m ∣ x-r ∧ m ∣ y-r ∧ (2*m) ∣ x-y ∧ N < f.symm x ∧
      block (f.symm x) < block (f.symm y) ∧ 11*|y|+K < 10*|x| := by
  obtain ⟨x,y,hx,hy,hxy,late,lt,gap⟩ :=
    strong_binary_block_escape hno hm r N K block mono first grouped
  exact ⟨x,y,hx,hy,hxy,late,lt,by have := abs_nonneg y; omega⟩

theorem monotone_four_of_dyadic_blocks (f : ℕ ≃ ℤ) (s : ℕ) (r : ℤ)
    (N K : ℕ) (block : ℕ → ℕ) (mono : Monotone block) (first : ℕ → Prop)
    (grouped : ∀ x y : ℤ, (2*2^s) ∣ x-r → (2*2^s) ∣ y-(2^s+r) →
      N < f.symm x → N < f.symm y → block (f.symm x) = block (f.symm y) →
      (f.symm x < f.symm y ↔ first (block (f.symm x))))
    (control : ∀ x y : ℤ, 2^s ∣ x-r → 2^s ∣ y-r → (2*2^s) ∣ x-y →
      N < f.symm x → block (f.symm x) < block (f.symm y) →
      10*|x| ≤ 11*|y|+K) :
    HasMonotoneAP f 4 := by
  by_contra hno
  obtain ⟨x,y,hx,hy,hxy,late,lt,gap⟩ :=
    binary_block_escape hno (show (2 : ℤ)^s ≠ 0 by positivity) r N K block mono first grouped
  exact gap.not_ge (control x y hx hy hxy late lt)

end Erdos195
