module

public import Erdos195.Parity156Base
public import Erdos195.ShiftHalf

@[expose] public section

namespace Erdos195

/-- For a large jump, a shifted midpoint forces the new record beyond
50/39 of the earlier radius. A second midpoint, at the earlier
maximum, lets us use an anchor below half that radius. -/
theorem parity156_large {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 10000*((K:ℤ)+10) ≤ L) {b p : ℤ} (hP : 10000*(L+10) < |p|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ |p|)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → 39*|z|+K < 25*|p| → f.symm z < f.symm b)
    (hp : p%2 ≠ b%2) (hpb : f.symm p < f.symm b)
    (shift : ∀ z : ℤ, L < |z| → rankGrowth f (10000*((K : ℤ)+10)).toNat < f.symm z)
    (hlarge : 67*|p| ≤ 100*|b|) : ∃ t, ∀ a, Parity156Gap f N K t a := by
  have after (z : ℤ) (hz : |p| < |z|) : f.symm b ≤ f.symm z :=
    le_of_not_gt (fun h => hz.not_ge (hprev _ h))
  obtain ⟨m,hm,ml,mh,bm⟩ := shifted_half_bounds hno shift (by omega : 4*L+10 < |b|) p
    (by omega) hL (fun z hz h => lt_of_le_of_ne (after z (by omega)) (f.symm.injective.ne (by omega)))
  have wide : 50*|p| ≤ 39*|b| := by
    have := hfill m (by omega)
    omega
  obtain ⟨w,hw,wl,wh,pw⟩ := shifted_half_bounds hno shift (by omega : 4*L+10 < |p|) b
    (by omega) hL (fun z _ h => hpb.trans_le (after z (by omega)))
  have choices : ∃ y u : ℤ, y%2 = p%2 ∧ u%2 = p%2 ∧
      2*L+20 < |u| ∧ f.symm b < f.symm u ∧ 40*|p| ≤ 100*y ∧
      39*y+K < 25*|p| ∧ 78*y+K < 25*|b| ∧ 39*|u|+K+50 < 75*y := by
    by_cases h : 10*|b| ≤ 17*|p|
    · let y := (30*|b|+2*|p|)/100 + (p-(30*|b|+2*|p|)/100)%2
      exact ⟨y,m,by unfold y; omega,hm,by omega,bm,by unfold y; omega,by unfold y; omega,
        by unfold y; omega,by unfold y; omega⟩
    · let y := 53*|p|/100 + (p-53*|p|/100)%2
      let u := |p|+1+(p-(|p|+1))%2
      have eu : u%2 = p%2 ∧ |p| < |u| ∧ |u| ≤ |p|+2 := by
        have hu : 0 < u := by unfold u; omega
        rw [abs_of_pos hu]
        unfold u; omega
      exact ⟨y,u,by unfold y; omega,eu.1,by omega,
        lt_of_le_of_ne (after u eu.2.1) (f.symm.injective.ne (by omega)),
        by unfold y; omega,by unfold y; omega,by unfold y; omega,by unfold y; omega⟩
  obtain ⟨y,u,hy,hu,ul,bu,yl,yp,yb,yu⟩ := choices
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 ∧ a%2 = b%2 := by unfold a; omega
  have ey : |y| = y := abs_of_pos (by omega)
  have er : |2*y-a| = 2*y-a := abs_of_pos (by omega)
  have ev : |3*y-2*a| = 3*y-2*a := abs_of_pos (by omega)
  have ay := (le_rankGrowth_of_mem_Icc f (r := 2) (x := a) (by omega)).trans_lt
    (late y (by omega))
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show y ≠ 2*y-a by omega)) with yr|ry
  · have vr : f.symm (3*y-2*a) < f.symm (2*y-a) := by
      rw [show 3*y-2*a = 2*(2*y-a)-y by omega]
      exact closed_three_ap_law hno ay yr rfl
    exact parity156_binary_rectangle hno late hN (by omega) (s := b) (u := u) (v := 3*y-2*a)
      (r := 2*y-a) (by omega) (by omega) (by omega) (by omega) (by omega) ul (by omega) bu vr
  · exact parity156_binary_rectangle hno late hN (by omega) (s := p) (u := w) (v := 2*y-a)
      (r := y) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) pw ry

end Erdos195
