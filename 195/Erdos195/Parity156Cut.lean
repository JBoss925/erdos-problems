module

public import Erdos195.Parity156Large
public import Erdos195.Parity156Small
public import Erdos195.HalfWindow
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Before the missing point z or the next threshold crossing, a new
maximum would already give simultaneous inversions. -/
private theorem freeze {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 10000*((K:ℤ)+10) ≤ L) {b p : ℤ} (hp : 10000*(L+10) < |p|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ |p|)
    (hr : ∀ w : ℤ, w%2 = b%2 → |b| < |w| → f.symm b < f.symm w)
    {z : ℤ} (hz : z%2 = b%2) (bz : f.symm b < f.symm z)
    (gap : 39*|z|+K < 25*|b|) (hb : L < |b|)
    (D : ℤ) (lo : 100*|b| < D) (hiD : D ≤ 100*|p|)
    (ans : ¬ ∃ t, ∀ a, Parity156Gap f N K t a) :
    ∃ c : ℤ, f.symm b < f.symm c ∧ c%2 = b%2 ∧
      (∀ w, f.symm w < f.symm c → |w| ≤ |p|) ∧
      (c = z ∨ D ≤ 100*|c| ∧ ∀ w : ℤ, w%2 = c%2 → |c| < |w| → f.symm c < f.symm w) := by
  classical
  let B (i : ℕ) := f.symm b < i ∧ (f i)%2 = b%2 ∧ (f i = z ∨ D ≤ 100*|f i|)
  have hex : ∃ i, B i := ⟨f.symm z,bz,by simpa using hz,Or.inl (f.apply_symm_apply _)⟩
  let c := f (Nat.find hex)
  have spec : B (f.symm c) := by unfold c; rw [f.symm_apply_apply]; exact Nat.find_spec hex
  obtain ⟨hbc,hc,why⟩ := spec
  rw [f.apply_symm_apply] at hc why
  have hcz : f.symm c ≤ f.symm z := by
    unfold c; rw [f.symm_apply_apply]
    exact Nat.find_min' hex ⟨bz,by simpa using hz,Or.inl (f.apply_symm_apply _)⟩
  have recdC (big : D ≤ 100*|c|) (w : ℤ) (hw : w%2 = c%2) (gt : |c| < |w|) : f.symm c < f.symm w := by
    have bw := hr w (by omega) (by omega)
    apply lt_of_le_of_ne _ (f.symm.injective.ne (show c ≠ w from fun e => gt.ne (congrArg abs e)))
    by_contra! e
    unfold c at e
    rw [f.symm_apply_apply] at e
    exact Nat.find_min hex e ⟨bw,by simpa using hw.trans hc,.inr (by rw [f.apply_symm_apply]; omega)⟩
  have prev (w : ℤ) (hw : f.symm w < f.symm c) : |w| ≤ |p| := by
    by_contra! hz'
    let D (i : ℕ) := |p| < |f i|
    have ex : ∃ i, D i := ⟨f.symm w,by simpa [D] using hz'⟩
    let i := Nat.find ex
    have hi : |p| < |f i| := Nat.find_spec ex
    have hic : i < f.symm c := lt_of_le_of_lt (Nat.find_min' ex (by simpa [D] using hz')) hw
    have hbi : f.symm b < i := by
      rcases lt_trichotomy i (f.symm b) with g|g|g
      · have := hprev (f i) (by simpa using g)
        omega
      · rw [g,f.apply_symm_apply] at hi; omega
      · exact g
    have hpar : (f i)%2 ≠ b%2 := by
      intro e
      unfold c at hic
      rw [f.symm_apply_apply] at hic
      exact Nat.find_min hex hic ⟨hbi,e,.inr (by omega)⟩
    have recd (w : ℤ) (_ : w%2 = (f i)%2) (hw : |f i| < |w|) : f.symm (f i) < f.symm w := by
      rw [f.symm_apply_apply]
      have e : i ≤ f.symm w := Nat.find_min' ex (by simpa [D] using hi.trans hw)
      exact lt_of_le_of_ne e (fun eq => by rw [eq,f.apply_symm_apply] at hw; omega)
    have g := parity156_binary_record_gap hno late hN (K := K) (by omega) (by omega : 2*L+20 < |f i|) recd
    rw [f.symm_apply_apply] at g
    exact ans (parity156_binary_both hpar g ⟨b,z,rfl,hz,hN _ (by omega),hbi.le,hic.trans_le hcz,by omega⟩)
  exact ⟨c,hbc,hc,prev,why.imp_right fun h => ⟨h,recdC h⟩⟩

/-- A record at least 19 percent as large as the preceding maximum. -/
private theorem comparable_record {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 10000*((K:ℤ)+10) ≤ L) {b p : ℤ} (hP : 10000*(L+10) < |p|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ |p|)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → 39*|z|+K < 25*|p| → f.symm z < f.symm b)
    (hp : p%2 ≠ b%2) (hpb : f.symm p < f.symm b)
    (shift : ∀ z : ℤ, L < |z| → rankGrowth f (10000*((K : ℤ)+10)).toNat < f.symm z)
    (hr : ∀ w : ℤ, w%2 = b%2 → |b| < |w| → f.symm b < f.symm w)
    (mid : 19*|p| ≤ 100*|b|) : ∃ t, ∀ a, Parity156Gap f N K t a := by
  by_cases h : 100*|b| ≤ 39*|p|
  · exact parity156_binary_small_jump hno late hN hL hP (by omega) hprev hfill mid h
  by_cases large : 67*|p| ≤ 100*|b|
  · exact parity156_large hno late hN hL hP hprev hfill hp hpb shift large
  obtain ⟨z,hz,low,up,bz⟩ := shifted_half_bounds hno shift (by omega : 4*L+10 < |b|) b
    (by omega) hL (fun w hw hw' => hr w hw (by omega))
  by_contra ans
  obtain ⟨c,hbc,hc,prev,why⟩ := freeze hno late hN hL hP hprev hr hz bz (by omega)
    (by omega) (67*|p|) (by omega) (by omega) ans
  have fill (w : ℤ) (hw : w%2 ≠ c%2) (g : 39*|w|+K < 25*|p|) :=
    (hfill w (by omega) g).trans hbc
  apply ans
  rcases why with eq|big
  · rw [← eq] at low up
    exact parity156_binary_small_jump hno late hN hL hP (by omega : 30*(L+10) < |c|)
      prev fill (by omega) (by omega)
  · exact parity156_large hno late hN hL hP prev fill (by omega) (hpb.trans hbc) shift big.1

/-- A single cut supports inversions of factor 39/25 in each parity,
with arbitrary prefix and additive slack. -/
theorem simultaneous_parity156_cut {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (N K : ℕ) : ∃ n : ℕ, ∀ r : ℤ, Parity156Gap f N K n r := by
  let A := 10000*((K : ℤ)+10)
  let T := max (max N (rankGrowth f 2)) (rankGrowth f A.toNat)
  let M := (Finset.range (T+1)).sup (fun i => (f i).natAbs)
  let L : ℤ := max A M
  have hL : 10000*((K : ℤ)+10) ≤ L := le_max_left _ _
  have large (z : ℤ) (hz : L < |z|) : T < f.symm z := by
    by_contra! h
    have hm : (f (f.symm z)).natAbs ≤ M :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm
    rw [← Int.natCast_natAbs] at hz
    unfold L at hz
    omega
  have late (z : ℤ) (hz : L < |z|) := (le_max_right N (rankGrowth f 2)).trans_lt ((le_max_left _ _).trans_lt (large z hz))
  have hN (z : ℤ) (hz : L < |z|) := (le_max_left N (rankGrowth f 2)).trans_lt ((le_max_left _ _).trans_lt (large z hz))
  have shift (z : ℤ) (hz : L < |z|) := (le_max_right (max N (rankGrowth f 2)) (rankGrowth f A.toNat)).trans_lt (large z hz)
  obtain ⟨b,p,hb,hp,hpb,hpar,hprev,hr⟩ := exists_second_parity_record f (10000*(L+10))
  have gb := parity156_binary_record_gap hno late hN (K := K) (by omega) (by omega : 2*L+20 < |b|) hr
  by_cases gp : Parity156Gap f N K (f.symm b) p
  · exact parity156_binary_both hpar gp gb
  have hfill : ∀ z : ℤ, z%2 ≠ b%2 → 39*|z|+K < 25*|p| → f.symm z < f.symm b := by
    intro z hz h
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show z ≠ b by omega)) with h'|h'
    · exact h'
    · exact (gp ⟨p,z,rfl,by omega,hN _ (by omega),hpb.le,h',h⟩).elim
  by_cases mid : 19*|p| ≤ 100*|b|
  · exact comparable_record hno late hN hL hp hprev hfill hpar hpb shift hr mid
  have late20 (z : ℤ) (hz : L < |z|) :=
    (rankGrowth_mono f (show 20 ≤ A.toNat by unfold A; omega)).trans_lt (shift z hz)
  obtain ⟨y,z,hy,hz,sy,sz,by',yz,dist,out⟩ :=
    midpoint_rise (p := p) hno late20 (by omega : 100*(L+10) < |b|) (by omega) hr
  have bz := by'.trans yz
  by_contra ans
  obtain ⟨c,hbc,hc,prev,why⟩ := freeze hno late hN hL hp hprev hr hz bz (by omega)
    (by omega) (19*|p|) (by omega) (by omega) ans
  rcases why with eq|big
  · rw [eq] at prev
    have reflect : f.symm (2*y-p) < f.symm y := by
      rcases lt_or_gt_of_ne (f.symm.injective.ne (show 2*y-p ≠ y by omega)) with e|e
      · exact e
      have bounds : 808*|p| ≤ 1000*|2*y-p| ∧ 1000*|2*y-p| ≤ 1192*|p| := by
        have l := abs_add_le (p-2*y) (2*y)
        rw [sub_add_cancel,abs_sub_comm p,abs_mul] at l
        have u := abs_sub (2*y) p
        rw [abs_mul] at u
        norm_num at l u
        omega
      have hs := abs_add_le (2*p-3*y) (3*y)
      rw [sub_add_cancel,abs_sub_comm (2*p),abs_mul,abs_mul] at hs
      norm_num at hs
      exact (ans (parity156_tiny_escape hno late hN hL hp (fun w hw => prev w (hw.trans yz))
        (fun w hw g => (hfill w (by omega) g).trans by') (by omega : 1000*|y| ≤ 96*|p|)
        bounds (by omega) (by omega) (hpb.trans by') e)).elim
    have eq' : 2*z-(2*y-p) = p+2*(z-y) := by ring
    rw [← eq'] at out
    have upper := abs_add_le p (2*(z-y))
    rw [← eq',abs_mul] at upper
    norm_num at upper
    have after : f.symm z < f.symm (2*z-(2*y-p)) :=
      lt_of_le_of_ne (le_of_not_gt fun h => out.not_ge (prev _ h))
        (f.symm.injective.ne (by omega))
    have hs := abs_add_le (3*z-2*(2*y-p)) z
    rw [show 3*z-2*(2*y-p)+z = 2*(2*z-(2*y-p)) by ring,abs_mul] at hs
    norm_num at hs
    exact ans (parity156_tiny_escape hno late hN hL hp prev
      (fun w hw g => (hfill w (by omega) g).trans bz) (by omega)
      (by omega : 808*|p| ≤ 1000*|2*z-(2*y-p)| ∧ 1000*|2*z-(2*y-p)| ≤ 1192*|p|)
      (by omega) (by omega) (reflect.trans yz) after)
  · exact ans (comparable_record hno late hN hL hp prev
      (fun w hw g => (hfill w (by omega) g).trans hbc) (by omega) (hpb.trans hbc) shift big.2 big.1)

end Erdos195
