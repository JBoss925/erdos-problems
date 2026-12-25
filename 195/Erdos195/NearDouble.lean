module

public import Erdos195.NestedSeparation
public import Erdos195.WideCenter
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- A single parity works for every factor 2−1/d, with arbitrary slack
and arbitrary prefix, if a joint even-odd gap ever fails. -/
theorem near_double {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a : ℤ, ∀ M H d : ℕ, 0 < d →
      ∃ n, WeightedSiblingSeparation f a M H n (2*d-1) d := by
  obtain ⟨a,wide⟩ := wide_center hno miss
  refine ⟨a,?_⟩
  intro M H d hd
  let R := max M (rankGrowth f 10)
  let D := (Finset.range (R+1)).sup (fun i => (f i).natAbs)
  let L : ℤ := H+D
  have hL : H ≤ L := by unfold L; omega
  have late (z : ℤ) (hz : L < |z|) : R < f.symm z := by
    by_contra! h
    have hm : (f (f.symm z)).natAbs ≤ D :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm
    rw [← Int.natCast_natAbs] at hz
    unfold L at hz
    omega
  obtain ⟨b,hb,_,⟨l,u,hl,hu,el,eu,eq,_,bound⟩,x,hx,ex,big⟩ :=
    wide (4*d+20) (200*(L.toNat+d+10))
  have prev (z : ℤ) (hz : z%2 = a%2) (ez : f.symm z < f.symm b) : |z| ≤ max |l| |u| := by
    have := bound z hz ez
    rw [abs_eq_max_neg]; have := le_abs_self u; have := neg_le_abs l; omega
  have close : max |l| |u| ≤ min |l| |u| + 2*|b| := by
    have h := abs_sub l (l+u)
    have h' := abs_sub u (l+u)
    rw [show l-(l+u) = -u by omega,abs_neg,eq,abs_mul] at h
    rw [show u-(l+u) = -l by omega,abs_neg,eq,abs_mul] at h'
    rw [abs_of_pos (by decide : (0:ℤ)<2)] at h h'
    omega
  have ne : l%4 ≠ u%4 := by omega
  have size := big.trans_le (prev x hx ex)
  push_cast at size
  rw [Int.toNat_of_nonneg (show 0 ≤ L by omega)] at size
  have prod := mul_nonneg (Int.natCast_nonneg d) (abs_nonneg b)
  have diam : 20*|b|+200*(L+10) < max |l| |u| := by linarith
  have gap (w : ℤ) (hw : 2*w ≤ max |l| |u| + 8) :
      (↑(2*d-1 : ℕ) : ℤ)*w + H < (d : ℤ)*min |l| |u| := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*d),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    have hpos : 0 ≤ 2*(d : ℤ)-1 := by omega
    linarith [mul_le_mul_of_nonneg_left hw hpos,
      mul_le_mul_of_nonneg_left close (Int.natCast_nonneg d),abs_nonneg b]
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show l ≠ u by omega)) with e|e
  · exact weighted_nested_witness hno hL late hl hu ne e (by omega) (by omega)
      (fun z hz h => prev z hz (h.trans eu)) gap
  · exact weighted_nested_witness hno hL late hu hl ne.symm e (by omega) (by omega)
      (fun z hz h => by rw [max_comm]; exact prev z hz (h.trans el))
      (by rw [max_comm,min_comm]; exact gap)

theorem parity_or_near_double {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    (∀ N K : ℕ, ∃ n, CrossGap f N K n) ∨
    (∃ a : ℤ, ∀ M H d : ℕ, 0 < d →
      ∃ n, WeightedSiblingSeparation f a M H n (2*d-1) d) := by
  by_cases h : ∀ N K : ℕ, ∃ n, CrossGap f N K n
  · exact .inl h
  push Not at h
  obtain ⟨N,K,miss⟩ := h
  exact .inr (near_double hno (N := N) (K := K) (by simpa using miss))

end Erdos195
