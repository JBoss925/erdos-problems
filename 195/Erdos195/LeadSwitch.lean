module

public import Erdos195.ShiftHalf

@[expose] public section

namespace Erdos195

/-- Both parities have an outer point before the cut and an inner one
after it. Each outer magnitude exceeds both inner magnitudes by the
required factor and slack. -/
def CrossGap (f : ℕ ≃ ℤ) (N K n : ℕ) : Prop :=
  ∃ a b x y : ℤ, a%2 ≠ b%2 ∧ x%2 ≠ y%2 ∧ N < f.symm a ∧ N < f.symm b ∧
    f.symm a ≤ n ∧ f.symm b ≤ n ∧ n < f.symm x ∧ n < f.symm y ∧
    11*max |x| |y| + K < 10*min |a| |b|

/-- A sufficiently large point whose predecessors are below 3/2 of its
magnitude leaves a missing midpoint of each parity. -/
theorem cross_midpoints {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) (miss : ¬ ∃ n, CrossGap f N K n) {a c : ℤ}
    (ha : 2*L+4 < |a|) (hc : L < |c|) (hp : a%2 ≠ c%2) (hca : f.symm c < f.symm a)
    (prev : ∀ z, f.symm z < f.symm a → 2*|z| < 3*|a|-2) :
    10*min |a| |c| ≤ 11*((|a|+2)/2)+K := by
  have half (r : ℤ) := parity_half hno late ha r (by omega) (fun z _ hz =>
    lt_of_le_of_ne (le_of_not_gt fun h => hz.not_gt (prev _ h))
      (f.symm.injective.ne (by rintro rfl; omega)))
  obtain ⟨x,hx,ux,ax⟩ := half a
  obtain ⟨y,hy,uy,ay⟩ := half c
  by_contra! h
  exact miss ⟨f.symm a,a,c,x,y,hp,by omega,hN _ (by omega),hN _ hc,le_rfl,hca.le,
    ax,ay,by omega⟩

private theorem lead_finish {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) (miss : ¬ ∃ n, CrossGap f N K n) {b p : ℤ}
    (hP : 1000*(L+10) < |p|) (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ |p|)
    (hp : p%2 ≠ b%2)
    (big : 18*|p| < 10*|b|) {a y : ℤ} (ha : 0 ≤ a ∧ a ≤ 1 ∧ a%2 = b%2)
    (hy : 58*|p|-100 ≤ 100*y ∧ 100*y ≤ 58*|p|+100 ∧ y%2 = p%2)
    (er : |2*y-a| = 2*y-a) (ev : |3*y-2*a| = 3*y-2*a)
    (vr : f.symm (3*y-2*a) < f.symm (2*y-a)) : False := by
  classical
  let D (i : ℕ) := (f i)%2 = p%2 ∧ 14*|p| < 10*|f i|
  have hex : ∃ i, D i := ⟨f.symm (3*y-2*a), by unfold D; rw [f.apply_symm_apply]; omega⟩
  let s := f (Nat.find hex)
  have hs : s%2 = p%2 ∧ 14*|p| < 10*|s| := Nat.find_spec hex
  have sr : f.symm s < f.symm (2*y-a) := by
    unfold s; rw [f.symm_apply_apply]
    exact lt_of_le_of_lt (Nat.find_min' hex (by unfold D; rw [f.apply_symm_apply]; omega)) vr
  have bs : f.symm b < f.symm s :=
    lt_of_le_of_ne (le_of_not_gt fun sb => by have := hprev _ sb; omega)
      (f.symm.injective.ne (by omega))
  have after (x : ℤ) (hx : x%2 = p%2) (h : 14*|p| < 10*|x|) : f.symm s ≤ f.symm x := by
    unfold s; rw [f.symm_apply_apply]
    exact Nat.find_min' hex (by unfold D; rw [f.apply_symm_apply]; exact ⟨hx,h⟩)
  have inner : ∃ x : ℤ, x%2 = p%2 ∧ f.symm s < f.symm x ∧
      11*|x|+K < 10*min |s| |b| := by
    by_cases h : 10*|s| ≤ 25*|p|
    · obtain ⟨x,hx,ux,sx⟩ := parity_half hno late (by omega : 2*L+4 < |s|) p (by omega)
        (fun w hw g => lt_of_le_of_ne (after w hw (by omega)) (f.symm.injective.ne (by intro e; have := congrArg (fun t : ℤ => |t|) e; omega)))
      exact ⟨x,hx,sx,by omega⟩
    let x := 15*|p|/10+(p-15*|p|/10)%2
    have hx : 15*|p|-10 ≤ 10*x ∧ 10*x ≤ 15*|p|+10 ∧ x%2 = p%2 := by unfold x; omega
    have ex : |x| = x := abs_of_pos (by omega)
    exact ⟨x,hx.2.2,lt_of_le_of_ne (after _ hx.2.2 (by omega))
      (f.symm.injective.ne (by intro e; have := congrArg (fun t : ℤ => |t|) e; omega)),by omega⟩
  obtain ⟨x,hx,sx,gap⟩ := inner
  exact miss ⟨f.symm s,s,b,x,2*y-a,by omega,by omega,hN _ (by omega),hN _ (by omega),
    le_rfl,bs.le,sx,sr,by omega⟩

/-- If sufficiently late global magnitude records switch parity, there is
a cut separating both outer points from both inner points. -/
theorem no_lead_switch {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) (miss : ¬ ∃ n, CrossGap f N K n) {b p : ℤ}
    (hP : 1000*(L+10) < |p|) (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ |p|)
    (hp : p%2 ≠ b%2) (hpb : f.symm p < f.symm b) (hb : |p| < |b|) : False := by
  classical
  have big : 18*|p| < 10*|b| := by
    have := cross_midpoints hno late hN hL miss (by omega) (by omega) hp.symm hpb
      (fun z hz => by have := hprev z hz; omega)
    omega
  have small (z : ℤ) (hz : z%2 = b%2) (zb : f.symm z < f.symm b) :
      10*|z| ≤ 7*|p| := by
    by_contra! h
    have := hprev _ zb
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show z ≠ p by omega)) with zp|pz
    · have := cross_midpoints hno late hN hL miss (by omega) (by omega) (by omega) zp
        (fun w hw => by have := hprev w (hw.trans hpb); omega)
      omega
    · have := cross_midpoints hno late hN hL miss (by omega) (by omega) (by omega) pz
        (fun w hw => by have := hprev w (hw.trans zb); omega)
      omega
  let a := b%2
  let y := 58*|p|/100 + (p-58*|p|/100)%2
  have ha : 0 ≤ a ∧ a ≤ 1 ∧ a%2 = b%2 := by unfold a; omega
  have hy : 58*|p|-100 ≤ 100*y ∧ 100*y ≤ 58*|p|+100 ∧ y%2 = p%2 := by unfold y; omega
  have ey : |y| = y := abs_of_pos (by omega)
  have er : |2*y-a| = 2*y-a := abs_of_pos (by omega)
  have ev : |3*y-2*a| = 3*y-2*a := abs_of_pos (by omega)
  have yb : f.symm y < f.symm b := by
    let z := 8*|p|/10+(b-8*|p|/10)%2
    have hz : 8*|p|-10 ≤ 10*z ∧ 10*z ≤ 8*|p|+10 ∧ z%2 = b%2 := by unfold z; omega
    have ez : |z| = z := abs_of_pos (by omega)
    have bz : f.symm b < f.symm z :=
      lt_of_le_of_ne (le_of_not_gt fun zb => by have := small _ hz.2.2 zb; omega)
        (f.symm.injective.ne (by intro e; have := congrArg (fun t : ℤ => |t|) e; omega))
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show y ≠ b by omega)) with h|h
    · exact h
    exact (miss ⟨f.symm b,p,b,y,z,hp,by omega,hN _ (by omega),hN _ (by omega),
      hpb.le,le_rfl,h,bz,by omega⟩).elim
  have br : f.symm b < f.symm (2*y-a) :=
    lt_of_le_of_ne (le_of_not_gt fun rb => by have := small _ (by omega) rb; omega)
      (f.symm.injective.ne (by intro e; have := congrArg (fun t : ℤ => |t|) e; omega))
  have vr : f.symm (3*y-2*a) < f.symm (2*y-a) := by
    have ay := (le_rankGrowth_of_mem_Icc f (r := 2) (x := a) (by omega)).trans_lt
      (late y (by omega))
    rw [show 3*y-2*a = 2*(2*y-a)-y by omega]
    exact closed_three_ap_law hno ay (yb.trans br) rfl
  exact lead_finish hno late hN hL miss hP hprev hp big ha hy er ev vr

end Erdos195
