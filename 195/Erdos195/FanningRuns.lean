module

public import Erdos195.Obstructions
public import Erdos195.ReflectedCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Four rows have respective strides 2-v, 1, v and 2v-1, with v ≥ 3.
Each column is an exact arithmetic progression. Two common cuts order
the first three rows, so every fourth entry must precede its third.
All entries are beyond an arbitrary initial prefix. -/
theorem fanning_runs {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (k : ℕ) (hk : 0 < k) (N : ℕ) :
    ∃ (a d v : ℤ) (t u : ℕ), 0 < d ∧ 3 ≤ v ∧
      ∀ i : ℕ, i < k →
        let A := a + i*(2-v)
        let B := a+d+i
        let C := a+2*d+i*v
        let E := a+3*d+i*(2*v-1)
        N < f.symm A ∧ f.symm A ≤ t ∧ t < f.symm B ∧
          f.symm B ≤ u ∧ u < f.symm C ∧ N < f.symm E ∧ f.symm E < f.symm C := by
  classical
  let m := k+3
  obtain ⟨W,vdw⟩ := van_der_waerden k hk m (by unfold m; omega)
  obtain ⟨R,late⟩ := escape_prefix f N
  let q : ℤ := (R : ℤ) + m*W + 2*m + 1
  let J := R + 2*(m*W) + 5*m + 5
  let t := rankGrowth f J
  obtain ⟨L,far⟩ := escape_prefix f t
  let p (b i : ℕ) := f.symm (q+b+i)
  let T (b : ℕ) := (Finset.range m).sup (p b)
  have ex : ∃ u : ℕ, ∃ b : ℕ, L+m < b ∧ T b = u :=
    ⟨_,L+m+1,by omega,rfl⟩
  obtain ⟨b,hb,tb⟩ := Nat.find_spec ex
  let u := Nat.find ex
  have first (j : ℕ) : ∃ i : Fin m,
      u < f.symm (q+2*b+((m*j+i.val : ℕ) : ℤ)) := by
    let c := 2*b+m*j
    have lc : L+m < c := by unfold c; omega
    have ne : (Finset.range m).Nonempty := ⟨0,Finset.mem_range.mpr (by unfold m; omega)⟩
    obtain ⟨i,hi,top⟩ := Finset.exists_max_image (Finset.range m) (p c) ne
    refine ⟨⟨i,Finset.mem_range.mp hi⟩,?_⟩
    have low : u ≤ p c i := (Nat.find_min' ex ⟨c,lc,rfl⟩).trans (Finset.sup_le top)
    have strict : u < p c i := by
      obtain ⟨r,hr,maxr⟩ := Finset.exists_max_image (Finset.range m) (p b) ne
      have le : u ≤ p b r := by rw [show u = T b from tb.symm]; exact Finset.sup_le maxr
      have le' : p b r ≤ u := (Finset.le_sup (f := p b) hr).trans_eq tb
      have hr' := Finset.mem_range.mp hr
      apply lt_of_le_of_ne low
      intro e
      have h := f.symm.injective (show p b r = p c i by omega)
      unfold c at h
      omega
    change u < f.symm (q+2*b+((m*j+i : ℕ) : ℤ))
    unfold p c at strict
    convert strict using 2
    push_cast
    ring
  choose col high using first
  obtain ⟨s,h,hh,win,mono⟩ := vdw col
  let w := m*s+(col s).val
  let v : ℤ := (m : ℤ)*h
  have hv : 3 ≤ v := by
    unfold v
    have h1 : (1 : ℤ) ≤ h := by omega
    have h2 : (3 : ℤ) ≤ m := by unfold m; omega
    nlinarith
  refine ⟨q-w,(b : ℤ)+w,v,t,u,by omega,hv,?_⟩
  intro i hi
  dsimp only
  let j := s+i*h
  have jw : j < W := by unfold j; exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _) win
  have co : col j = col s := mono i hi
  have small : m*j+(col j).val < m*W := by
    have h1 := Nat.mul_le_mul_left m (show j+1 ≤ W by omega)
    rw [Nat.mul_add,Nat.mul_one] at h1
    have := (col j).isLt
    omega
  let A : ℤ := q-w+i*(2-v)
  let B : ℤ := q+b+i
  let C : ℤ := q+2*b+↑(m*j+(col j).val : ℕ)
  let E : ℤ := 2*C-B
  have eqC : C = q-w+2*((b : ℤ)+w)+i*v := by
    unfold C
    rw [co]
    unfold j w v
    push_cast
    ring
  have eqB : B = q-w+((b : ℤ)+w)+i := by unfold B; ring
  have eqE : E = q-w+3*((b : ℤ)+w)+i*(2*v-1) := by
    unfold E
    rw [eqC,eqB]
    ring
  rw [← eqB,← eqC,← eqE]
  have ap : C = 2*B-A := by rw [eqC,eqB]; unfold A; ring
  have ab : A = q+2*i-↑(m*j+(col j).val : ℕ) := by
    unfold C B at ap
    omega
  have bounds : (R : ℤ) < A ∧ A ≤ (J : ℤ) := by
    rw [ab]
    unfold q J
    push_cast
    have sm : ((m*j+(col j).val : ℕ) : ℤ) < (m : ℤ)*W := by exact_mod_cast small
    have im : i < m := by unfold m; omega
    omega
  have ea : f.symm A ≤ t := le_rankGrowth_of_mem_Icc f (by omega)
  have lb : t < f.symm B := far _ (by unfold B q; rw [abs_eq_max_neg]; have := Nat.cast_nonneg (α := ℤ) (m*W); omega)
  have eb : f.symm B ≤ u := (Finset.le_sup (f := p b) (Finset.mem_range.mpr
    (show i < m by unfold m; omega))).trans_eq tb
  have lc : u < f.symm C := high j
  have bc : B < C := by
    unfold B C
    have : i < m := by unfold m; omega
    omega
  have le : (R : ℤ) < E := by unfold E; omega
  exact ⟨late A (by rw [abs_eq_max_neg]; omega),ea,lb,eb,lc,
    late E (by rw [abs_eq_max_neg]; omega),
    closed_three_ap_law hno (ea.trans_lt lb) (eb.trans_lt lc) ap⟩

end Erdos195
