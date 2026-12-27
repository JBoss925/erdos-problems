module

public import Erdos195.GridOffsets
public import Erdos195.ScaleCycle
public import Erdos195.FirstAligned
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
theorem ordered_grid_early (f : ℕ ≃ ℤ) (R k N : ℕ) :
    ∃ a d s : ℤ, OrderedGrid f.symm R k N a d s ∧
      f.symm (a+d) < f.symm (a+2*d) ∧ f.symm (a+d) < f.symm (a+3*d) := by
  classical
  let A := Finset.Icc (-(R : ℤ)) R
  obtain ⟨L,S,hL,h0,solve⟩ := grid_offsets R k
  obtain ⟨T,U,hT⟩ := bounded_copy S (A → A → Bool)
  let M := T.sup (fun z => z.1.natAbs + z.2.natAbs)
  obtain ⟨D,after⟩ := escape_prefix f N
  -- Reserve room for all parameter shifts before choosing the early run.
  obtain ⟨W,hw,find⟩ := first_run_blocks (8*M+1) (by omega)
  let B := (M : ℤ)*W
  have bp : 0 ≤ B := by unfold B; positivity
  let h : ℤ := D+W+1
  let H := (h+5*B).toNat
  have hh : (H : ℤ) = h+5*B := by unfold H h; omega
  obtain ⟨F,far⟩ := escape_prefix f (rankGrowth f H)
  let cap := (U : ℤ)*L*W
  have cp : 0 ≤ (k : ℤ)*cap := by unfold cap; positivity
  obtain ⟨t,e,j,he,ew,hj,jw,ht,v,rows⟩ := find (fun x => f.symm (h+x))
    (fun _ _ eq => add_left_cancel (f.symm.injective eq))
    (F+2*(H : ℤ)+k*cap+N+B) (by omega)
  let a₀ : ℤ := h+4*M*e-j
  let d₀ := t+j
  let val := fun (z : ℤ × ℤ) (x : ℤ) => a₀+z.1*e+x*(d₀+z.2*e)
  let color := fun (z : ℤ × ℤ) (x y : A) => decide (f.symm (val z x) < f.symm (val z y))
  obtain ⟨n,b,c,hn,nu,mono⟩ := hT color
  have zero := mono (0 : ℤ × ℤ) h0
  have zb : b ∈ T ∧ color b = c := by simpa using zero
  have bm : b.1.natAbs+b.2.natAbs ≤ M :=
    Finset.le_sup (f := fun z => z.1.natAbs+z.2.natAbs) zb.1
  let a := a₀+b.1*e
  let d := d₀+b.2*e
  let s := (n : ℤ)*L*e
  have me : (M : ℤ)*e ≤ B := mul_le_mul_of_nonneg_left ew (Int.natCast_nonneg _)
  have aoff : 0 ≤ (4*(M : ℤ)+b.1)*e ∧ (4*(M : ℤ)+b.1)*e ≤ 5*B := by
    constructor
    · exact mul_nonneg (by omega) he.le
    have z := mul_le_mul_of_nonneg_right (show 4*(M : ℤ)+b.1 ≤ 5*M by omega) he.le
    linarith
  have ah : (D : ℤ) < a ∧ a ≤ H := by
    unfold a a₀ h at *
    constructor <;> linarith
  have sd : (F : ℤ)+2*(H : ℤ)+k*s+N < d := by
    have sc : s ≤ cap := mul_le_mul
      (mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ U by omega) hL.le)
      ew he.le (by positivity)
    have := mul_le_mul_of_nonneg_left sc (Int.natCast_nonneg k)
    have low := mul_le_mul_of_nonneg_right (show -(M : ℤ) ≤ b.2 by omega) he.le
    have nonneg : 0 ≤ 100*((8*M+1 : ℕ) : ℤ)*e := by positivity
    unfold d d₀
    linarith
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
    have ee := congrFun (congrFun same ⟨x,Finset.mem_Icc.mpr (abs_le.mp hx)⟩)
      ⟨y,Finset.mem_Icc.mpr (abs_le.mp hy)⟩
    have shift (t : ℤ) (l : ℕ) (eq : z.1+t*z.2 = l*L) :
        val (n • z+b) t = a+t*d+l*s := by
      simp only [val,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,a,d,s]
      simp only [nsmul_eq_mul]
      linear_combination (n : ℤ)*e*eq
    simp only [color,shift x i ex,shift y j ey] at ee
    exact decide_eq_decide.mp ee
  have idx (r : ℤ) (hr : 1 ≤ r ∧ r ≤ 3) :
      ∃ i : ℕ, i < 8*M+1 ∧ (i : ℤ) = 4*M+b.1+r*b.2 := by
    have le := mul_le_mul_of_nonneg_right hr.2 (abs_nonneg b.2)
    have le' : |r*b.2| ≤ 3*M := by
      rw [abs_mul,abs_of_pos (by omega : 0 < r)]
      rw [← Int.natCast_natAbs] at le ⊢
      omega
    rw [abs_eq_max_neg] at le'
    exact ⟨(4*M+b.1+r*b.2).toNat,by omega,by omega⟩
  have small : f.symm (a+d) ≤ v := by
    obtain ⟨i,hi,eq⟩ := idx 1 (by decide)
    rw [show a+d = h+(t+i*e) by unfold a d a₀ d₀; rw [eq]; ring]
    exact (rows i hi).1
  have big₂ : v < f.symm (a+2*d) := by
    obtain ⟨i,hi,eq⟩ := idx 2 (by decide)
    rw [show a+2*d = h+(2*t+j+i*e) by unfold a d a₀ d₀; rw [eq]; ring]
    exact (rows i hi).2.1
  have big₃ : v < f.symm (a+3*d) := by
    obtain ⟨i,hi,eq⟩ := idx 3 (by decide)
    rw [show a+3*d = h+(3*t+2*j+i*e) by unfold a d a₀ d₀; rw [eq]; ring]
    exact (rows i hi).2.2
  refine ⟨a,d,s,⟨by omega,hs,by omega,first,?_,cross⟩,small.trans_lt big₂,small.trans_lt big₃⟩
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

theorem ordered_grid (f : ℕ ≃ ℤ) (R k N : ℕ) :
    ∃ a d s : ℤ, OrderedGrid f.symm R k N a d s := by
  obtain ⟨a,d,s,h,_⟩ := ordered_grid_early f R k N
  exact ⟨a,d,s,h⟩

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
theorem bilateral_ordered_grid_1243 {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (k N : ℕ) :
    ∃ a d s m : ℤ, OrderedGrid f.symm 36 k N a d s ∧ (m = 1 ∨ m = 2 ∨ m = 4) ∧
      f.symm a < f.symm (a+d) ∧ f.symm (a+d) < f.symm (a+3*d) ∧
      f.symm (a+3*d) < f.symm (a+2*d) ∧
      RowDrop f.symm k a (m*d) s ∧ RowDrop f.symm k a (-(m*d)) s := by
  obtain ⟨a,d,s,h,h12,h13⟩ := ordered_grid_early f 36 k N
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
  have h01 := h.2.2.2.1 1 (by decide)
  rw [one_mul] at h01
  have bad := (fourFree_symm_iff f).mpr hno a (a+d) h01
  rw [show 2*(a+d)-a = a+2*d by omega,show 3*(a+d)-2*a = a+3*d by omega] at bad
  have h32 := lt_of_le_of_ne (le_of_not_gt (bad h12))
    (f.symm.injective.ne (by omega))
  refine ⟨a,d,s,m,h,hm,h01,h13,h32,lift_drop h (by omega) small pos,?_⟩
  rw [← neg_mul]
  exact lift_drop h (by omega) (by rwa [abs_neg]) neg

theorem bilateral_ordered_grid {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (k N : ℕ) :
    ∃ a d s m : ℤ, OrderedGrid f.symm 36 k N a d s ∧ (m = 1 ∨ m = 2 ∨ m = 4) ∧
      RowDrop f.symm k a (m*d) s ∧ RowDrop f.symm k a (-(m*d)) s := by
  obtain ⟨a,d,s,m,h,hm,_,_,_,r⟩ := bilateral_ordered_grid_1243 hno k N
  exact ⟨a,d,s,m,h,hm,r⟩

end Erdos195
