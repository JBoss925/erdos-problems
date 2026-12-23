module

public import Erdos195.ForcedDigraph
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- An inversion of additive size greater than K in the indicated parity,
straddling the cut immediately after rank n, with both ranks past N. -/
def ParityGap (f : ℕ ≃ ℤ) (N K n : ℕ) (r : ℤ) : Prop :=
  ∃ x y : ℤ, x%2 = r%2 ∧ y%2 = r%2 ∧ N < f.symm x ∧ f.symm x ≤ n ∧
    n < f.symm y ∧ |y| + K < |x|

private theorem splitAbs (x : ℤ) : (0 ≤ x ∧ |x| = x) ∨ (x < 0 ∧ |x| = -x) := by
  rcases le_or_gt 0 x with h | h
  · exact .inl ⟨h, abs_of_nonneg h⟩
  · exact .inr ⟨h, abs_of_neg h⟩

private theorem parity_both {f : ℕ ≃ ℤ} {N K n : ℕ} {a b : ℤ} (h : a%2 ≠ b%2)
    (ha : ParityGap f N K n a) (hb : ParityGap f N K n b) :
    ∃ t, ∀ r, ParityGap f N K t r := by
  refine ⟨n,fun r => ?_⟩
  by_cases he : r%2 = a%2
  · unfold ParityGap at *
    rw [he]
    exact ha
  · unfold ParityGap at *
    rw [show r%2 = b%2 by omega]
    exact hb

/-- Once the small anchors are in place, the midpoint of a record is
unvisited if the corresponding fourth term is still unvisited. -/
private theorem parity_half {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {b : ℤ} (hb : 2*L+4 < |b|) (r : ℤ) (hL : 0 ≤ L)
    (far : ∀ z : ℤ, z%2 = r%2 → 3*|b|-2 ≤ 2*|z| → f.symm b < f.symm z) :
    ∃ y : ℤ, y%2 = r%2 ∧ 2*|y| ≤ |b|+2 ∧ f.symm b < f.symm y := by
  let y := b/2 + (r-b/2)%2
  have ha : -2 ≤ 2*y-b ∧ 2*y-b ≤ 2 := by unfold y; omega
  have he : y%2 = r%2 := by unfold y; omega
  have hy : L < |y| ∧ 2*|y| ≤ |b|+2 ∧ b ≠ y ∧ 3*|b|-2 ≤ 2*|2*b-y| := by
    rcases splitAbs b with h|h <;> rcases splitAbs y with g|g <;>
      rcases splitAbs (2*b-y) with l|l <;> omega
  refine ⟨y,he,hy.2.1,?_⟩
  rcases lt_or_gt_of_ne (f.symm.injective.ne hy.2.2.1) with h|h
  · exact h
  have h₁ := (le_rankGrowth_of_mem_Icc f (r := 2) (x := 2*y-b) (by omega)).trans_lt
    (late y hy.1)
  exact False.elim <| lt_asymm (far (2*b-y) (by omega) hy.2.2.2)
    (closed_three_ap_law hno h₁ h (by omega))

private theorem parity_record_gap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {b : ℤ} (hb : 2*L+4 < |b|)
    (hr : ∀ z : ℤ, z%2 = b%2 → |b| < |z| → f.symm b < f.symm z) :
    ParityGap f N K (f.symm b) b := by
  obtain ⟨y,he,hy,hby⟩ := parity_half hno late hb b (by omega)
    (fun z hz h => hr z hz (by omega))
  exact ⟨b,y,rfl,he,hN b (by omega),le_rfl,hby,by omega⟩

/-- While one parity carries an inversion, the other cannot cross an
unvisited magnitude plus K without creating simultaneous inversions.
The first crossing of that magnitude in the second parity is a record. -/
private theorem parity_cross {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {s r u v : ℤ} (hs : N < f.symm s)
    (hp : s%2 ≠ u%2) (hr : r%2 = s%2) (hv : v%2 = u%2)
    (h₁ : |r|+K < |s|) (h₂ : |u|+K < |v|) (hu : 2*L+4 < |u|)
    (hsu : f.symm s < f.symm u) (hsv : f.symm s < f.symm v)
    (hvr : f.symm v < f.symm r) : ∃ t, ∀ a, ParityGap f N K t a := by
  classical
  let P (i : ℕ) := (f i)%2 = u%2 ∧ |u|+K < |f i|
  have hex : ∃ i, P i := ⟨f.symm v,by simpa [P] using And.intro hv h₂⟩
  let i := Nat.find hex
  obtain ⟨hi,hbig⟩ : P i := Nat.find_spec hex
  have hiv : i ≤ f.symm v := Nat.find_min' hex (by simpa [P] using And.intro hv h₂)
  rcases le_or_gt i (f.symm s) with h|h
  · exact parity_both hp
      ⟨s,r,rfl,hr,hs,le_rfl,hsv.trans hvr,h₁⟩
      ⟨f i,u,hi,rfl,hN _ (by omega),by simpa using h,hsu,hbig⟩
  · have hr' : ∀ z : ℤ, z%2 = (f i)%2 → |f i| < |z| → f.symm (f i) < f.symm z := by
      intro z hz h
      rw [f.symm_apply_apply]
      have hle : i ≤ f.symm z := Nat.find_min' hex (by
        unfold P; rw [f.apply_symm_apply]; omega)
      exact lt_of_le_of_ne hle (fun he => by
        have eq := congrArg f he
        rw [f.apply_symm_apply] at eq
        rw [eq] at h
        omega)
    have g := parity_record_gap hno late hN hL (by omega) hr'
    rw [f.symm_apply_apply] at g
    exact parity_both (a := s) (b := f i) (by omega)
      ⟨s,r,rfl,hr,hs,h.le,hiv.trans_lt hvr,h₁⟩ g

/-- Two crossed rank inequalities, each pointing from a large value of
one parity to a small value of the other parity, suffice. -/
private theorem parity_rectangle {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {s r u v : ℤ}
    (hp : s%2 ≠ u%2) (hr : r%2 = s%2) (hv : v%2 = u%2)
    (h₁ : |r|+K < |s|) (h₂ : |u|+K < |v|) (hu : 2*L+4 < |u|)
    (hrg : 2*L+4 < |r|) (hsu : f.symm s < f.symm u)
    (hvr : f.symm v < f.symm r) : ∃ t, ∀ a, ParityGap f N K t a := by
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show s ≠ v by omega)) with h|h
  · exact parity_cross hno late hN hL (hN s (by omega)) hp hr hv h₁ h₂ hu hsu h hvr
  · exact parity_cross hno late hN hL (hN v (by omega)) (by omega : v%2 ≠ r%2)
      hv.symm hr.symm h₂ h₁ hrg hvr h hsu

private theorem anchor_forces {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {L : ℤ} (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {a b x P : ℤ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hx : L < |x|) (hxb : f.symm x < f.symm b) (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfar : P < |2*x-a|) : f.symm (3*x-2*a) < f.symm (2*x-a) := by
  have hax := (le_rankGrowth_of_mem_Icc f (r := 2) (x := a) (by omega)).trans_lt (late x hx)
  have hxy : f.symm x < f.symm (2*x-a) :=
    hxb.trans_le (le_of_not_gt (fun h => (not_le.mpr hfar) (hprev _ h)))
  rw [show 3*x-2*a = 2*(2*x-a)-x by ring]
  exact closed_three_ap_law hno hax hxy rfl

/-- At a record of the lagging parity B, let P be the larger previous
maximum. If the other parity A has no gap, all its values inside P−K
have appeared. An A point opposite b then gives crossed inequalities. -/
private theorem parity_small_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {b P : ℤ} (hP : 100*(L+10) < P) (hb : 100*(L+10) < |b|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → |z|+K < P → f.symm z < f.symm b)
    (hsmall : 5*|b| ≤ 4*P) : ∃ t, ∀ a, ParityGap f N K t a := by
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
  have he : a%2 = b%2 := by unfold a; omega
  let w := P-K-1
  let z := w - ((w-b-1)%2)
  let x := if 0 ≤ b then -z else z
  have hz : P-K-2 ≤ z ∧ z ≤ P-K-1 ∧ z%2 ≠ b%2 := by unfold z w; omega
  have hx : |x| = z ∧ x%2 ≠ b%2 ∧ |2*b-x| = 2*|b|+z ∧ |3*b-2*x| = 3*|b|+2*z := by
    unfold x
    split
    · rw [abs_of_neg (show -z < 0 by omega), abs_of_nonneg (show 0 ≤ b by omega),
        abs_of_pos (show 0 < 2*b- -z by omega), abs_of_pos (show 0 < 3*b-2* -z by omega)]
      omega
    · rw [abs_of_pos (show 0 < z by omega), abs_of_neg (show b < 0 by omega),
        abs_of_neg (show 2*b-z < 0 by omega), abs_of_neg (show 3*b-2*z < 0 by omega)]
      omega
  have hx' : 2*z-1 ≤ |2*x-a| ∧ |2*x-a| ≤ 2*z+1 ∧ 3*z-2 ≤ |3*x-2*a| := by
    rcases splitAbs x with h|h <;> rcases splitAbs (2*x-a) with g|g <;>
      rcases splitAbs (3*x-2*a) with l|l <;> omega
  have hxb := hfill x hx.2.1 (by omega)
  have h₁ := anchor_forces hno late ha (by omega : L < |x|) hxb hprev (by omega)
  have hby : f.symm b < f.symm (2*b-x) := by
    apply lt_of_le_of_ne _ (f.symm.injective.ne (by omega))
    exact le_of_not_gt (fun h => by have := hprev _ h; omega)
  have h₂ : f.symm (3*b-2*x) < f.symm (2*b-x) := by
    rw [show 3*b-2*x = 2*(2*b-x)-b by ring]
    exact closed_three_ap_law hno hxb hby rfl
  exact parity_rectangle hno late hN hL (s := 3*b-2*x) (u := 2*b-x)
    (v := 3*x-2*a) (r := 2*x-a) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h₂ h₁

/-- A large jump of parity B leaves a missing A midpoint. Smoothness of
A forces b beyond twice its previous radius, up to additive error. -/
private theorem parity_large_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {b P : ℤ} (hP : 100*(L+10) < P) (hb : 100*(L+10) < |b|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → |z|+K < P → f.symm z < f.symm b)
    (hlarge : 4*P < 5*|b|) : ∃ t, ∀ a, ParityGap f N K t a := by
  have after (z : ℤ) (hp : z%2 ≠ b%2) (hz : P < |z|) : f.symm b < f.symm z :=
    lt_of_le_of_ne (le_of_not_gt (fun h => (not_le.mpr hz) (hprev _ h)))
      (f.symm.injective.ne (by omega))
  obtain ⟨y,hy,hy',hby⟩ := parity_half hno late (by omega : 2*L+4 < |b|) (b+1) (by omega)
    (fun z hz h => after z (by omega) (by omega))
  have hwide : 2*P ≤ |b|+2+2*K := by
    have hw := hfill y (by omega)
    omega
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
  have he : a%2 = b%2 := by unfold a; omega
  let x := 3*P/4 - ((3*P/4-b-1)%2)
  have hx : 3*P-7 ≤ 4*x ∧ 4*x ≤ 3*P ∧ x%2 ≠ b%2 := by unfold x; omega
  have hx0 : |x| = x := abs_of_pos (by omega)
  have hx1 : |2*x-a| = 2*x-a := abs_of_pos (by omega)
  have hx2 : |3*x-2*a| = 3*x-2*a := abs_of_pos (by omega)
  have hxb := hfill x hx.2.2 (by omega)
  have h₁ := anchor_forces hno late ha (by omega : L < |x|) hxb hprev (by omega)
  let u := P+1+((b-P)%2)
  have hu : P < u ∧ u ≤ P+2 ∧ u%2 ≠ b%2 := by unfold u; omega
  have hu0 : |u| = u := abs_of_pos (by omega)
  exact parity_cross hno late hN hL (hN b (by omega)) hu.2.2.symm
    (r := 2*x-a) (v := 3*x-2*a) (by omega) (by omega) (by omega) (by omega)
    (by omega) (after u hu.2.2 (by omega)) (after _ (by omega) (by omega)) h₁

/-- One parity reaches the threshold second. Its first crossing is a record,
and the previous global maximum belongs to the other parity. -/
private theorem exists_second_parity_record (f : ℕ ≃ ℤ) (D : ℤ) :
    ∃ b p : ℤ, D < |b| ∧ D < |p| ∧ f.symm p < f.symm b ∧ p%2 ≠ b%2 ∧
      (∀ z, f.symm z < f.symm b → |z| ≤ |p|) ∧
      (∀ z : ℤ, z%2 = b%2 → |b| < |z| → f.symm b < f.symm z) := by
  classical
  let P (r : ℤ) (i : ℕ) := (f i)%2 = r%2 ∧ D < |f i|
  have hex (r : ℤ) : ∃ i, P r i := by
    let z := 2*(|D|+1)+r%2
    refine ⟨f.symm z, ?_⟩
    unfold P
    rw [f.apply_symm_apply]
    have := le_abs_self D
    have h := abs_nonneg D
    rw [abs_of_pos (show 0 < z by unfold z; omega)]
    unfold z
    omega
  have both (r : ℤ) : P r (Nat.find (hex r)) := Nat.find_spec (hex r)
  obtain ⟨r,s,hrs,he⟩ : ∃ r s : ℤ, Nat.find (hex s) < Nat.find (hex r) ∧ s%2 ≠ r%2 := by
    rcases lt_trichotomy (Nat.find (hex 0)) (Nat.find (hex 1)) with h|h|h
    · exact ⟨1,0,h,by decide⟩
    · have h₀ := (both 0).1
      have h₁ := (both 1).1
      rw [h] at h₀
      omega
    · exact ⟨0,1,h,by decide⟩
  let i := Nat.find (hex r)
  obtain ⟨hi,hd⟩ : P r i := both r
  have hm : Nat.find (hex s) ∈ Finset.range i := Finset.mem_range.mpr hrs
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range i) (fun j => |f j|) ⟨_,hm⟩
  have hbig := (both s).2.trans_le (hmax _ hm)
  have hj' := Finset.mem_range.mp hj
  have hp : (f j)%2 ≠ (f i)%2 := by
    intro h
    exact Nat.find_min (hex r) hj' ⟨h.trans hi,hbig⟩
  refine ⟨f i,f j,hd,hbig,by simpa using hj',hp,?_,?_⟩
  · intro z hz
    rw [f.symm_apply_apply] at hz
    simpa using hmax _ (Finset.mem_range.mpr hz)
  · intro z hz h
    rw [f.symm_apply_apply]
    have hle : i ≤ f.symm z := Nat.find_min' (hex r) (by
      unfold P; rw [f.apply_symm_apply]; exact ⟨hz.trans hi,hd.trans h⟩)
    exact lt_of_le_of_ne hle (fun heq => by
      have eq := congrArg f heq
      rw [f.apply_symm_apply] at eq
      rw [eq] at h
      omega)

/-- In every avoiding listing, arbitrarily late cuts have simultaneous
inversions of arbitrarily large additive gap in both parity classes. -/
theorem simultaneous_parity_cut {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (N K : ℕ) : ∃ n : ℕ, ∀ r : ℤ, ParityGap f N K n r := by
  let T := max N (rankGrowth f 2)
  let M := (Finset.range (T+1)).sup (fun i => (f i).natAbs)
  let L : ℤ := max (K : ℤ) M
  have hL : (K : ℤ) ≤ L := le_max_left _ _
  have large (z : ℤ) (hz : L < |z|) : T < f.symm z := by
    by_contra! h
    have hm : (f (f.symm z)).natAbs ≤ M :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm
    rw [← Int.natCast_natAbs] at hz
    unfold L at hz
    omega
  have late (z : ℤ) (hz : L < |z|) := (le_max_right N (rankGrowth f 2)).trans_lt (large z hz)
  have hN (z : ℤ) (hz : L < |z|) := (le_max_left N (rankGrowth f 2)).trans_lt (large z hz)
  obtain ⟨b,p,hb,hp,hpb,hpar,hprev,hr⟩ := exists_second_parity_record f (100*(L+10))
  have gb := parity_record_gap hno late hN hL (by omega : 2*L+4 < |b|) hr
  by_cases gp : ParityGap f N K (f.symm b) p
  · exact parity_both hpar gp gb
  have hfill : ∀ z : ℤ, z%2 ≠ b%2 → |z|+K < |p| → f.symm z < f.symm b := by
    intro z hz h
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show z ≠ b by omega)) with h'|h'
    · exact h'
    · exact (gp ⟨p,z,rfl,by omega,hN _ (by omega),hpb.le,h',h⟩).elim
  rcases le_or_gt (5*|b|) (4*|p|) with h|h
  · exact parity_small_jump hno late hN hL hp hb hprev hfill h
  · exact parity_large_jump hno late hN hL hp hb hprev hfill h

end Erdos195
