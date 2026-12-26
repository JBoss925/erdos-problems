module

public import Erdos195.EqualStride
public import Erdos195.Thirteen
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Two applications of the equal-stride cut lemma. Subsampling the
first run by the second stride keeps the three resulting strides equal. -/
theorem three_equal_stride_cuts (k : ℕ) (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ p : ℕ → ℕ, Function.Injective p →
      ∃ a b c d t u : ℕ, 0 < d ∧ a+k*d < L ∧ b+k*d < L ∧ c+k*d < L ∧
        ∀ i : ℕ, i < k → p (a+i*d) ≤ t ∧ t < p (b+i*d) ∧
          p (b+i*d) ≤ u ∧ u < p (c+i*d) := by
  obtain ⟨M,hM,split⟩ := equal_stride_cut k hk
  obtain ⟨L,hL,first⟩ := equal_stride_cut M hM
  refine ⟨L,hL,?_⟩
  intro p hp
  obtain ⟨x,y,d,t,hd,hx,hy,early,late⟩ := first p hp
  let q := fun i : ℕ => p (y+i*d)
  have hq : Function.Injective q := fun _ _ h =>
    mul_right_cancel₀ hd.ne' (Nat.add_left_cancel (hp h))
  obtain ⟨b,c,e,u,he,hb,hc,second,third⟩ := split q hq
  have below (a j : ℕ) (ha : a+M*d < L) (hj : j+k*e < M) :
      a+j*d+k*(e*d) < L := by
    rw [add_assoc,← mul_assoc,← add_mul]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d hj.le) a) ha
  refine ⟨x,y+b*d,y+c*d,e*d,t,u,Nat.mul_pos he hd,?_,below y b hy hb,below y c hy hc,?_⟩
  · simpa using below x 0 hx (by omega)
  intro i hi
  have hi' := Nat.mul_le_mul_right e hi.le
  have mid := late (b+i*e) (by omega)
  have mid' := second i hi
  have last := third i hi
  unfold q at mid' last
  rw [add_mul,← add_assoc,mul_assoc i] at mid mid' last
  exact ⟨by rw [← mul_assoc]; exact early _ (by omega),mid,mid',last⟩

/-- Every long enough interval contains three spatially separated
progressions with one positive stride. Their entire rank ranges are
strictly separated in the reverse order. Both value gaps grow linearly
with the length of the ambient interval. -/
theorem triple_inversion_runs {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (k : ℕ) (hk : 0 < k) :
    ∃ W : ℕ, 0 < W ∧ ∀ D : ℕ, W ≤ D → ∀ a : ℤ,
      ∃ (x y z d : ℤ) (t u : ℕ), 0 < d ∧ a ≤ x ∧ x+k*d+D ≤ y ∧ y+k*d+D ≤ z ∧
        z+k*d < a+25*D ∧ ∀ i : ℕ, i < k →
          f.symm (z+i*d) ≤ t ∧ t < f.symm (y+i*d) ∧
          f.symm (y+i*d) ≤ u ∧ u < f.symm (x+i*d) := by
  classical
  obtain ⟨L,hL,cuts⟩ := three_equal_stride_cuts k hk
  let Labels := Fin 13 × Fin 13 × Fin 13
  let enc := Fintype.equivFin Labels
  obtain ⟨W,vdw⟩ := van_der_waerden L hL (Fintype.card Labels)
    (by simp [Labels,Fintype.card_prod])
  refine ⟨W+1,by omega,?_⟩
  intro D hD a
  choose l m h lm mh bound first last using
    fun r : ℕ => decreasing_triple_on_thirteen hno (a+r) (2*D) (by omega)
  let color (r : ℕ) := enc (⟨l r,by have := lm r; have := mh r; have := bound r; omega⟩,
    ⟨m r,by have := mh r; have := bound r; omega⟩,⟨h r,by have := bound r; omega⟩)
  obtain ⟨s,e,he,small,mono⟩ := vdw color
  let row (j i : ℕ) := a+↑(s+i*e)+j*(2*(D : ℤ))
  have rev (i : ℕ) (hi : i < L) :
      f.symm (row (h s) i) < f.symm (row (m s) i) ∧
      f.symm (row (m s) i) < f.symm (row (l s) i) := by
    have same := mono i hi
    unfold color at same
    have eq := enc.injective same
    have el : l (s+i*e) = l s := congrArg (fun u : Labels => u.1.val) eq
    have em : m (s+i*e) = m s := congrArg (fun u : Labels => u.2.1.val) eq
    have eh : h (s+i*e) = h s := congrArg (fun u : Labels => u.2.2.val) eq
    unfold row
    rw [← el,← em,← eh]
    exact ⟨first _,last _⟩
  let p := fun i => f.symm (row (m s) i)
  have inj : Function.Injective p := by
    intro i j hij
    have eq := add_left_cancel (add_right_cancel (f.symm.injective hij))
    exact mul_right_cancel₀ he.ne' (Nat.add_left_cancel (Int.ofNat_injective eq))
  obtain ⟨A,B,C,d,t,u,hd,ha,hb,hc,sep⟩ := cuts p inj
  let step : ℤ := ↑(d*e)
  have step_pos : 0 < step := by unfold step; positivity
  have add (r j i : ℕ) : row r j+i*step = row r (j+i*d) := by
    unfold row step
    push_cast
    ring
  have room (r i : ℕ) (hi : i < L) :
      a+r*(2*(D : ℤ)) ≤ row r i ∧ row r i < a+r*(2*(D : ℤ))+D := by
    have := Nat.mul_le_mul_right e hi.le
    unfold row
    omega
  have gap (r r' i j : ℕ) (lt : r < r') (hi : i+k*d < L) (hj : j+k*d < L) :
      row r i+k*step+D ≤ row r' j := by
    rw [add]
    have step' := mul_le_mul_of_nonneg_right (show (r : ℤ)+1 ≤ r' by omega)
      (show 0 ≤ 2*(D : ℤ) by omega)
    linarith [(room r _ hi).2,(room r' j (by omega)).1]
  refine ⟨row (l s) C,row (m s) B,row (h s) A,step,t,u,step_pos,?_,
    gap _ _ _ _ (lm s) hc hb,gap _ _ _ _ (mh s) hb ha,?_,?_⟩
  · exact le_trans (le_add_of_nonneg_right (by positivity)) (room (l s) C (by omega)).1
  · rw [add]
    have high := mul_le_mul_of_nonneg_right (show (h s : ℤ) ≤ 12 by exact_mod_cast bound s)
      (show 0 ≤ 2*(D : ℤ) by omega)
    linarith [(room (h s) _ ha).2]
  intro i hi
  rw [add,add,add]
  obtain ⟨ea,eb,lb,lc⟩ := sep i hi
  have := Nat.mul_le_mul_right d hi.le
  exact ⟨(rev (A+i*d) (by omega)).1.le.trans ea,eb,lb,
    lc.trans (rev (C+i*d) (by omega)).2⟩

end Erdos195
