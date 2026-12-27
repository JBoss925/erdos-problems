module

public import Erdos195.GridOffsets
public import Erdos195.ScaleCycle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Erdos195

/-- Every comparison between distinct rows is independent of both columns.
Row zero is first and all entries occur after the requested prefix. -/
def OrderedGrid (p : ℤ → ℕ) (R k N : ℕ) (a d s : ℤ) : Prop :=
  0 < a ∧ 0 < s ∧ a+k*s+N < d ∧
  (∀ x : ℤ, x ≠ 0 → p a < p (a+x*d)) ∧
  (∀ x : ℤ, |x| ≤ (R : ℤ) → ∀ i : ℕ, i < k → N < p (a+x*d+i*s)) ∧
  ∀ x y : ℤ, |x| ≤ (R : ℤ) → |y| ≤ (R : ℤ) → x ≠ y →
    ∀ i j : ℕ, i < k → j < k →
      (p (a+x*d+i*s) < p (a+y*d+j*s) ↔ p (a+x*d) < p (a+y*d))

/-- Color the anchor and step jointly by all comparisons between rows.
Two independent column offsets can then be interpolated by one parameter shift. -/
theorem ordered_grid (f : ℕ ≃ ℤ) (R k N : ℕ) :
    ∃ a d s : ℤ, OrderedGrid f.symm R k N a d s := by
  classical
  let A := Finset.Icc (-(R : ℤ)) R
  obtain ⟨L,S,hL,h0,solve⟩ := grid_offsets R k
  obtain ⟨T,U,hT⟩ := bounded_copy S (A → A → Bool)
  let M := T.sup (fun z => z.1.natAbs + z.2.natAbs)
  obtain ⟨D,after⟩ := escape_prefix f N
  let H := D+2*M+1
  obtain ⟨F,far⟩ := escape_prefix f (rankGrowth f H)
  let a₀ : ℤ := D+M+1
  let d₀ : ℤ := F+2*(H : ℤ)+k*(U*L)+N+M+1
  let val := fun (z : ℤ × ℤ) (x : ℤ) => a₀+z.1+x*(d₀+z.2)
  let color := fun (z : ℤ × ℤ) (x y : A) => decide (f.symm (val z x) < f.symm (val z y))
  obtain ⟨n,b,c,hn,nu,mono⟩ := hT color
  have zero := mono (0 : ℤ × ℤ) h0
  have zb : b ∈ T ∧ color b = c := by simpa using zero
  have bm : b.1.natAbs+b.2.natAbs ≤ M :=
    Finset.le_sup (f := fun z => z.1.natAbs+z.2.natAbs) zb.1
  let a := a₀+b.1
  let d := d₀+b.2
  let s := (n : ℤ)*L
  have ah : (D : ℤ) < a ∧ a ≤ H := by unfold a a₀ H; omega
  have sd : (F : ℤ)+2*(H : ℤ)+k*s+N < d := by
    have le := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ U by omega) hL.le) (Int.natCast_nonneg k)
    unfold d d₀ s
    omega
  have hs : 0 < s := by unfold s; positivity
  have ks := mul_nonneg (Int.natCast_nonneg k) hs.le
  have first (x : ℤ) (hx : x ≠ 0) : f.symm a < f.symm (a+x*d) := by
    apply (le_rankGrowth_of_mem_Icc f (r := H) (by omega : -(H : ℤ) ≤ a ∧ a ≤ H)).trans_lt
    apply far
    have tri := abs_sub (a+x*d) a
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by omega : 0 < d),abs_of_pos (by omega : 0 < a)] at tri
    have := le_mul_of_one_le_left (by omega : 0 ≤ d) (show 1 ≤ |x| from abs_pos.mpr hx)
    omega
  have cross (x y : ℤ) (hx : |x| ≤ (R : ℤ)) (hy : |y| ≤ (R : ℤ)) (ne : x ≠ y)
      (i j : ℕ) (hi : i < k) (hj : j < k) :
      f.symm (a+x*d+i*s) < f.symm (a+y*d+j*s) ↔ f.symm (a+x*d) < f.symm (a+y*d) := by
    obtain ⟨z,hz,ex,ey⟩ := solve x y hx hy ne i j hi hj
    have same := (mono z hz).2.trans zb.2.symm
    have e := congrFun (congrFun same ⟨x,Finset.mem_Icc.mpr (abs_le.mp hx)⟩)
      ⟨y,Finset.mem_Icc.mpr (abs_le.mp hy)⟩
    have shift (t : ℤ) (l : ℕ) (eq : z.1+t*z.2 = l*L) :
        val (n • z+b) t = a+t*d+l*s := by
      simp only [val,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,a,d,s]
      simp only [nsmul_eq_mul]
      linear_combination (n : ℤ)*eq
    simp only [color,shift x i ex,shift y j ey] at e
    exact decide_eq_decide.mp e
  refine ⟨a,d,s,by omega,hs,by omega,first,?_,cross⟩
  intro x hx i hi
  have aa := after a (by rw [abs_eq_max_neg]; omega)
  by_cases e : x = 0
  · subst x
    rw [zero_mul,add_zero]
    have := mul_nonneg (Int.natCast_nonneg i) hs.le
    exact after _ (by rw [abs_eq_max_neg]; omega)
  have h := cross 0 x (by simp) hx (Ne.symm e) 0 i (by omega) hi
  simp only [zero_mul,add_zero,Nat.cast_zero] at h
  exact aa.trans (h.mpr (first x e))

/-- All entries of the last row precede the whole middle row, which
precedes the first. The two column indices are independent. -/
def RowDrop (p : ℤ → ℕ) (k : ℕ) (a d s : ℤ) : Prop :=
  ∃ i j l : ℤ, 1 ≤ i ∧ i < j ∧ j < l ∧ l ≤ 9 ∧
    ∀ u v : ℕ, u < k → v < k →
      p (a+l*d+u*s) < p (a+j*d+v*s) ∧ p (a+j*d+u*s) < p (a+i*d+v*s)

private theorem lift_drop {p : ℤ → ℕ} {a d s : ℤ} {k N : ℕ}
    (grid : OrderedGrid p 36 k N a d s) {m : ℤ} (hm : m ≠ 0) (small : |m| ≤ 4)
    (drop : ScaleDrop (fun j => p (a+j*d)) m) : RowDrop p k a (m*d) s := by
  obtain ⟨i,j,l,hi,ij,jl,hl,last,mid⟩ := drop
  have bound (x : ℤ) (lo : 1 ≤ x) (up : x ≤ 9) : |x*m| ≤ ((36 : ℕ) : ℤ) := by
    rw [abs_mul,abs_of_pos (by omega : 0 < x)]
    have := mul_le_mul_of_nonneg_left small (by omega : 0 ≤ x)
    omega
  have cmp := grid.2.2.2.2.2
  refine ⟨i,j,l,hi,ij,jl,hl,?_⟩
  intro u v hu hv
  simp only [← mul_assoc]
  exact ⟨(cmp (l*m) (j*m) (bound l (by omega) hl) (bound j (by omega) (by omega))
      (fun e => jl.ne (mul_right_cancel₀ hm e.symm)) u v hu hv).mpr last,
    (cmp (j*m) (i*m) (bound j (by omega) (by omega)) (bound i hi (by omega))
      (fun e => ij.ne (mul_right_cancel₀ hm e.symm)) u v hu hv).mpr mid⟩

/-- Simultaneous row reversals on both sides, with the same anchor, row
spacing and column stride, in a grid of 73 completely ordered rows. -/
theorem bilateral_ordered_grid {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (k N : ℕ) :
    ∃ a d s m : ℤ, OrderedGrid f.symm 36 k N a d s ∧ (m = 1 ∨ m = 2 ∨ m = 4) ∧
      RowDrop f.symm k a (m*d) s ∧ RowDrop f.symm k a (-(m*d)) s := by
  obtain ⟨a,d,s,h⟩ := ordered_grid f 36 k N
  have hd : d ≠ 0 := by
    have := h.1
    have := h.2.2.1
    have := mul_nonneg (Int.natCast_nonneg k) h.2.1.le
    omega
  obtain ⟨inj,free⟩ := grid_free hno a d hd
  have early (j : ℤ) (hj : j ≠ 0) : f.symm (a+0*d) < f.symm (a+j*d) := by
    rw [zero_mul,add_zero]
    exact h.2.2.2.1 j hj
  have ex : ∃ m : ℤ, (m = 1 ∨ m = 2 ∨ m = 4) ∧ BothDrop (fun j => f.symm (a+j*d)) m := by
    rcases dyadic_bilateral inj free early (d := 1) (by decide) with l|l|l
    · exact ⟨1,by decide,l⟩
    · exact ⟨2,by decide,l⟩
    · exact ⟨4,by decide,l⟩
  obtain ⟨m,hm,pos,neg⟩ := ex
  have small : |m| ≤ 4 := by rw [abs_eq_max_neg]; omega
  refine ⟨a,d,s,m,h,hm,lift_drop h (by omega) small pos,?_⟩
  rw [← neg_mul]
  exact lift_drop h (by omega) (by rwa [abs_neg]) neg

end Erdos195
