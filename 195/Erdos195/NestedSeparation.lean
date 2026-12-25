module

public import Erdos195.ParityCenter
public import Erdos195.TrailingInversion
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

namespace Erdos195

/-- A joint gap with weights A on the inner and B on the outer magnitudes. -/
def WeightedSiblingSeparation (f : ℕ ≃ ℤ) (a : ℤ) (N K n A B : ℕ) : Prop :=
  ∃ u v x y : ℤ, u%2 = a%2 ∧ v%2 = a%2 ∧ u%4 ≠ v%4 ∧
    x%4 = u%4 ∧ y%4 = v%4 ∧ N < f.symm u ∧ N < f.symm v ∧
    f.symm u ≤ n ∧ f.symm v ≤ n ∧ n < f.symm x ∧ n < f.symm y ∧
    (A : ℤ)*max |x| |y| + K < (B : ℤ)*min |u| |v|

/-- A common 8/5 gap across both children of parity a. -/
def SiblingSeparation (f : ℕ ≃ ℤ) (a : ℤ) (N K n : ℕ) : Prop :=
  WeightedSiblingSeparation f a N K n 8 5

private theorem missing_mod_four {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {L : ℤ} (late : ∀ z : ℤ, L < |z| → rankGrowth f 10 < f.symm z)
    {v : ℤ} (hv : 4*L+20 < |v|) (hl : 0 ≤ L)
    (prev : ∀ z : ℤ, z%2 = v%2 → f.symm z < f.symm v → 2*|z|+10 < 3*|v|)
    (r : ℤ) (hr : r%2 = v%2) :
    ∃ y : ℤ, y%4 = r%4 ∧ 2*|y| ≤ |v|+8 ∧ f.symm v < f.symm y := by
  let y := v/2 + (r-v/2)%4
  have h : y%4 = r%4 ∧ 2*|y| ≤ |v|+8 ∧ L < |y| ∧ y ≠ v ∧
      -10 ≤ 2*y-v ∧ 2*y-v ≤ 10 ∧ 3*|v| ≤ 2*|2*v-y|+10 := by
    unfold y
    simp only [abs_eq_max_neg] at hv ⊢
    omega
  refine ⟨y,h.1,h.2.1,?_⟩
  rcases lt_or_gt_of_ne (f.symm.injective.ne h.2.2.2.1) with e|e
  · have first := (le_rankGrowth_of_mem_Icc f (r := 10) (x := 2*y-v) (by omega)).trans_lt
      (late y h.2.2.1)
    have := prev (2*v-y) (by omega) (closed_three_ap_law hno first e (by omega))
    omega
  · exact e

theorem weighted_nested_witness {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K A B : ℕ} {L a u v : ℤ} (hL : K ≤ L)
    (late : ∀ z : ℤ, L < |z| → max N (rankGrowth f 10) < f.symm z)
    (hu : u%2 = a%2) (hv : v%2 = a%2) (ne : u%4 ≠ v%4)
    (uv : f.symm u < f.symm v)
    (high : 100*(L+10) < min |u| |v|)
    (near : 4*max |u| |v| + 10*(L+10) < 5*min |u| |v|)
    (prev : ∀ z, z%2 = a%2 → f.symm z < f.symm v → |z| ≤ max |u| |v|)
    (gap : ∀ w : ℤ, 2*w ≤ max |u| |v| + 8 → (A : ℤ)*w + K < (B : ℤ)*min |u| |v|) :
    ∃ n, WeightedSiblingSeparation f a N K n A B := by
  have half := missing_mod_four hno (fun z hz => (le_max_right _ _).trans_lt (late z hz))
    (by omega : 4*L+20 < |v|) (by omega) (fun z hz h => by
      have := prev z (hz.trans hv) h
      omega)
  obtain ⟨x,hx,sx,vx⟩ := half u (hu.trans hv.symm)
  obtain ⟨y,hy,sy,vy⟩ := half v rfl
  exact ⟨_,u,v,x,y,hu,hv,ne,hx,hy,(le_max_left _ _).trans_lt (late u (by omega)),
    (le_max_left _ _).trans_lt (late v (by omega)),uv.le,le_rfl,vx,vy,gap _ (by omega)⟩

/-- Failure of separation between even and odd forces a fixed parity
whose two children admit common 8/5 gaps for all demands. -/
theorem nested_separation {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a : ℤ, ∀ M H : ℕ, ∃ n, SiblingSeparation f a M H n := by
  obtain ⟨a,T,hT,center⟩ := parity_centers hno miss
  refine ⟨a,?_⟩
  intro M H
  let R := max M (rankGrowth f 10)
  let D := (Finset.range (R+1)).sup (fun i => (f i).natAbs)
  let L := max T (max (H : ℤ) D)
  have hL : T ≤ L ∧ H ≤ L := by unfold L; omega
  have late (z : ℤ) (hz : L < |z|) : R < f.symm z := by
    by_contra! h
    have hm : (f (f.symm z)).natAbs ≤ D :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm
    rw [← Int.natCast_natAbs] at hz
    unfold L at hz
    omega
  obtain ⟨b,q,hb,hq,big,wide,qb⟩ := trailing_inversion hno a (100*(L+10))
  obtain ⟨l,u,hl,hu,el,eu,eq,_,bound⟩ := center b hb (by omega)
  obtain ⟨x,y,hx,hy,ex,ey,sum,span,_⟩ := center q (by omega) (by omega)
  have xl := bound x hx (ex.trans qb)
  have yu := bound y hy (ey.trans qb)
  have ne : l%4 ≠ u%4 := by omega
  have diam : 10*|b|+200*(L+10) ≤ max |l| |u| := by
    have hi := le_abs_self u
    have lo := neg_le_abs l
    rcases le_or_gt 0 q with h|h
    · rw [abs_of_nonneg h] at wide span
      omega
    · rw [abs_of_neg h] at wide span
      omega
  have close : max |l| |u| ≤ min |l| |u| + 2*|b| := by
    have h := abs_sub l (l+u)
    have h' := abs_sub u (l+u)
    rw [show l-(l+u) = -u by omega,abs_neg,eq,abs_mul] at h
    rw [show u-(l+u) = -l by omega,abs_neg,eq,abs_mul] at h'
    rw [abs_of_pos (by decide : (0:ℤ)<2)] at h h'
    omega
  have prev (z : ℤ) (hz : z%2 = a%2) (ez : f.symm z < f.symm b) : |z| ≤ max |l| |u| := by
    have := bound z hz ez
    rw [abs_eq_max_neg]; have := le_abs_self u; have := neg_le_abs l; omega
  unfold SiblingSeparation
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show l ≠ u by omega)) with e|e
  · exact weighted_nested_witness hno hL.2 late hl hu ne e (by omega) (by omega)
      (fun z hz h => prev z hz (h.trans eu)) (by intro w hw; omega)
  · exact weighted_nested_witness hno hL.2 late hu hl ne.symm e (by omega) (by omega)
      (fun z hz h => by rw [max_comm]; exact prev z hz (h.trans el)) (by intro w hw; omega)

theorem parity_or_child_separation {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    (∀ N K : ℕ, ∃ n, CrossGap f N K n) ∨
    (∃ a : ℤ, ∀ N K : ℕ, ∃ n, SiblingSeparation f a N K n) := by
  by_cases h : ∀ N K : ℕ, ∃ n, CrossGap f N K n
  · exact .inl h
  push Not at h
  obtain ⟨N,K,miss⟩ := h
  exact .inr (nested_separation hno (N := N) (K := K) (by simpa using miss))

end Erdos195
