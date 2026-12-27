module

public import Erdos195.Windows
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos195

theorem cover_extra {α : Type} (f : ℕ ≃ ℤ) (r : ℕ) (S : Finset α) (u : α → ℤ)
    (inj : Function.Injective u)
    (h : ∀ i ∈ S, r < (u i).natAbs ∧ f.symm (u i) ≤ rankGrowth f r) :
    2*r + S.card ≤ rankGrowth f r := by
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have dis : Disjoint I (S.image u) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have := (h i hi).1
    have := Finset.mem_Icc.mp hx
    omega
  have sub : (I ∪ S.image u).image f.symm ⊆ Finset.range (rankGrowth f r + 1) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    rcases Finset.mem_union.mp hx with hI | hu
    · exact le_rankGrowth_of_mem_Icc f (Finset.mem_Icc.mp hI)
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact (h i hi).2
  have size := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ f.symm.injective, Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ inj, Finset.card_range] at size
  simp only [I,Int.card_Icc] at size
  omega

/-- At arbitrarily large radii r, the combined excess over the two trivial cover
bounds at r and r/3 pays for a family of distinct progressions through a last entry. -/
theorem cover_pair_cost {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (N : ℕ) :
    ∃ r ≥ N, 2*r + 3*(r/3) ≤ rankGrowth f r + rankGrowth f (r/3) + 1 := by
  let R := rankGrowth f N + 1
  obtain ⟨x,hx,top⟩ := Finset.exists_mem_eq_sup (Finset.Icc (-(R : ℤ)) R)
    ⟨0,Finset.mem_Icc.mpr (by omega)⟩ f.symm
  change rankGrowth f R = f.symm x at top
  have xr := Finset.mem_Icc.mp hx
  let r := x.natAbs
  let s := r/3
  have rn : N ≤ r := by
    by_contra! hn
    have := le_rankGrowth_of_mem_Icc f (r := N) (x := x) (by unfold r at hn; omega)
    have := two_mul_le_rankGrowth f R
    unfold R at *
    omega
  have last (y : ℤ) (hy : y.natAbs < r) : f.symm y < f.symm x := by
    unfold r at hy
    have le := le_rankGrowth_of_mem_Icc f (r := R) (x := y) (by omega)
    exact lt_of_le_of_ne (le.trans_eq top) (fun e => by have := f.symm.injective e; omega)
  let u := fun i : ℕ => if x < 0 then -((s : ℤ)+i+1) else (s : ℤ)+i+1
  let v := fun i => 2*x-u i
  have inj : Function.Injective u := by
    intro i j e
    unfold u at e
    split at e <;> omega
  have geom (i : ℕ) (hi : i ∈ Finset.range (s-1)) :
      s < (u i).natAbs ∧ (u i).natAbs < r ∧ (2*u i-x).natAbs ≤ s ∧ r < (v i).natAbs := by
    rw [Finset.mem_range] at hi
    unfold v u
    unfold s r at *
    split <;> omega
  let P := fun i => f.symm (u i) ≤ rankGrowth f s
  let T := Finset.range (s-1)
  have small := cover_extra f s (T.filter P) u inj (by
    intro i hi
    obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hi
    exact ⟨(geom i ht).1,hp⟩)
  have big := cover_extra f r (T.filter (fun i => ¬ P i)) v (by
    intro i j e
    apply inj
    unfold v at e
    omega) (by
      intro i hi
      obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,hu,ha,hv⟩ := geom i ht
      refine ⟨hv, ?_⟩
      have early := le_rankGrowth_of_mem_Icc f (r := s) (x := 2*u i-x) (by omega)
      have late := le_rankGrowth_of_mem_Icc f (r := r) (x := x) (by unfold r; omega)
      by_contra! e
      have free := (fourFree_symm_iff f).mpr hno (2*u i-x) (u i)
      rw [show 2*u i-(2*u i-x) = x by omega, show 3*u i-2*(2*u i-x) = v i by unfold v; omega] at free
      exact free (early.trans_lt (lt_of_not_ge hp)) (last _ hu) (late.trans_lt e))
  have count := Finset.card_filter_add_card_filter_not (s := T) P
  rw [show T.card = s-1 from Finset.card_range _] at count
  refine ⟨r,rn,?_⟩
  change 2*r + 3*s ≤ rankGrowth f r + rankGrowth f s + 1
  omega

/-- No uniform rational cover slope below 9/4, even with additive slack. -/
theorem cover_slope_obstruction {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {a b : ℕ} (slope : 4*a < 9*b) (K : ℕ)
    (bound : ∀ r, b * rankGrowth f r ≤ a*r + K) : False := by
  obtain ⟨r,hr,cost⟩ := cover_pair_cost hno (3*(2*a+2*K+b+1))
  have lower : 3*(r/3) ≤ r := by omega
  have upper : r ≤ 3*(r/3)+2 := by omega
  have gap : 2*a+2*K+b < r/3 := by omega
  have step := Nat.mul_le_mul_right (r/3) (show 4*a+1 ≤ 9*b by omega)
  linarith only [gap, step, Nat.mul_le_mul_left b cost, bound r, bound (r/3),
    Nat.mul_le_mul_left a upper, Nat.mul_le_mul_left b lower]

theorem finite_window_obstruction {B : ℕ → ℕ} (hB : Monotone B)
    {a b : ℕ} (slope : 4*a < 9*b) (K : ℕ)
    (bound : ∀ r, b * B r ≤ a*r + K) : ∃ R, ¬ FitsWindow B R := by
  by_contra! h
  obtain ⟨f,hno,hf⟩ := (fits_all_iff hB).mp h
  exact cover_slope_obstruction hno slope K fun r =>
    (Nat.mul_le_mul_left b (hf r)).trans (bound r)

end Erdos195
