module

public import Erdos195.ShiftHalf
public import Erdos195.RootThreshold
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A late inversion with a fixed √2 gain within a parity. -/
def RootBinaryGap (f : ℕ ≃ ℤ) (N K n : ℕ) (r : ℤ) : Prop :=
  ∃ x y : ℤ, x%2 = r%2 ∧ y%2 = r%2 ∧ N < f.symm x ∧ f.symm x ≤ n ∧
    n < f.symm y ∧ rootGap K |y| < |x|

private theorem root_binary_both {f : ℕ ≃ ℤ} {N K n : ℕ} {a b : ℤ} (h : a%2 ≠ b%2)
    (ha : RootBinaryGap f N K n a) (hb : RootBinaryGap f N K n b) :
    ∃ t, ∀ r, RootBinaryGap f N K t r := by
  refine ⟨n,fun r => ?_⟩
  by_cases he : r%2 = a%2
  · unfold RootBinaryGap at *
    rw [he]
    exact ha
  · unfold RootBinaryGap at *
    rw [show r%2 = b%2 by omega]
    exact hb

private theorem root_binary_record_gap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 100*((K : ℤ)+10) ≤ L) {b : ℤ} (hb : 2*L+4 < |b|)
    (hr : ∀ z : ℤ, z%2 = b%2 → |b| < |z| → f.symm b < f.symm z) :
    RootBinaryGap f N K (f.symm b) b := by
  obtain ⟨y,he,hy,hby⟩ := parity_half hno late hb b (by omega)
    (fun z hz h => hr z hz (by omega))
  exact ⟨b,y,rfl,he,hN b (by omega),le_rfl,hby,by have := root_upper K (abs_nonneg y); omega⟩

/-- While one parity carries an inversion, the other cannot cross a
scaled unvisited magnitude without creating simultaneous inversions.
The first crossing of that magnitude in the second parity is a record. -/
private theorem root_binary_cross {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 100*((K : ℤ)+10) ≤ L) {s r u v : ℤ} (hs : N < f.symm s)
    (hp : s%2 ≠ u%2) (hr : r%2 = s%2) (hv : v%2 = u%2)
    (h₁ : rootGap K |r| < |s|) (h₂ : rootGap K |u| < |v|) (hu : 2*L+4 < |u|)
    (hsu : f.symm s < f.symm u) (hsv : f.symm s < f.symm v)
    (hvr : f.symm v < f.symm r) : ∃ t, ∀ a, RootBinaryGap f N K t a := by
  classical
  have low := root_lower K (abs_nonneg u)
  let P (i : ℕ) := (f i)%2 = u%2 ∧ rootGap K |u| < |f i|
  have hex : ∃ i, P i := ⟨f.symm v,by simpa [P] using And.intro hv h₂⟩
  let i := Nat.find hex
  obtain ⟨hi,hbig⟩ : P i := Nat.find_spec hex
  have hiv : i ≤ f.symm v := Nat.find_min' hex (by simpa [P] using And.intro hv h₂)
  rcases le_or_gt i (f.symm s) with h|h
  · exact root_binary_both hp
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
    have g := root_binary_record_gap hno late hN hL (by omega) hr'
    rw [f.symm_apply_apply] at g
    exact root_binary_both (a := s) (b := f i) (by omega)
      ⟨s,r,rfl,hr,hs,h.le,hiv.trans_lt hvr,h₁⟩ g

/-- Two crossed rank inequalities, each pointing from a large value of
one parity to a small value of the other parity, suffice. -/
private theorem root_binary_rectangle {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 100*((K : ℤ)+10) ≤ L) {s r u v : ℤ}
    (hp : s%2 ≠ u%2) (hr : r%2 = s%2) (hv : v%2 = u%2)
    (h₁ : rootGap K |r| < |s|) (h₂ : rootGap K |u| < |v|) (hu : 2*L+4 < |u|)
    (hrg : 2*L+4 < |r|) (hsu : f.symm s < f.symm u)
    (hvr : f.symm v < f.symm r) : ∃ t, ∀ a, RootBinaryGap f N K t a := by
  have low := root_lower K (abs_nonneg r)
  have low2 := root_lower K (abs_nonneg u)
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show s ≠ v by omega)) with h|h
  · exact root_binary_cross hno late hN hL (hN s (by omega)) hp hr hv h₁ h₂ hu hsu h hvr
  · exact root_binary_cross hno late hN hL (hN v (by omega)) (by omega : v%2 ≠ r%2)
      hv.symm hr.symm h₂ h₁ hrg hvr h hsu

/-- At a record of the lagging parity B, let P be the larger previous
maximum. If the other parity A has no gap, all its values satisfying rootGap K |z| < P
have appeared. An A point opposite b then gives crossed inequalities. -/
private theorem root_binary_small_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 100*((K : ℤ)+10) ≤ L) {b P : ℤ} (hP : 10000*(L+10) < P) (hb : 30*(L+10) < |b|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → rootGap K |z| < P → f.symm z < f.symm b)
    (hmid : 4*P ≤ 25*|b|) (hsmall : 100*|b| ≤ 67*P) : ∃ t, ∀ a, RootBinaryGap f N K t a := by
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
  have he : a%2 = b%2 := by unfold a; omega
  let w := (884*P-1150*|b|)/1000
  let z := w - ((w-b-1)%2)
  let x := if 0 ≤ b then -z else z
  have hz : 884*P-1150*|b|-2000 ≤ 1000*z ∧ 1000*z ≤ 884*P-1150*|b| ∧ z%2 ≠ b%2 := by unfold z w; omega
  have hx : |x| = z ∧ x%2 ≠ b%2 ∧ |2*b-x| = 2*|b|+z ∧ |3*b-2*x| = 3*|b|+2*z := by
    unfold x
    split
    · rw [abs_of_neg (show -z < 0 by omega), abs_of_nonneg (show 0 ≤ b by omega),
        abs_of_pos (show 0 < 2*b- -z by omega), abs_of_pos (show 0 < 3*b-2* -z by omega)]
      omega
    · rw [abs_of_pos (show 0 < z by omega), abs_of_neg (show b < 0 by omega),
        abs_of_neg (show 2*b-z < 0 by omega), abs_of_neg (show 3*b-2*z < 0 by omega)]
      omega
  let y := (5*P+3*|b|)/10 - (((5*P+3*|b|)/10-b-1)%2)
  have hy : 5*P+3*|b|-20 ≤ 10*y ∧ 10*y ≤ 5*P+3*|b| ∧ y%2 ≠ b%2 := by
    unfold y; omega
  have hy0 : |y| = y := abs_of_pos (by omega)
  have hy1 : |2*y-a| = 2*y-a := abs_of_pos (by omega)
  have hy2 : |3*y-2*a| = 3*y-2*a := abs_of_pos (by omega)
  have upperX := root_upper K (abs_nonneg x)
  have hxb := hfill x hx.2.1 (by omega)
  have upperY := root_upper K (abs_nonneg y)
  have h₁ := anchor_forces hno late ha (by omega : L < |y|) (hfill y hy.2.2 (by omega)) hprev (by omega)
  have hby : f.symm b < f.symm (2*b-x) := by
    apply lt_of_le_of_ne _ (f.symm.injective.ne (by omega))
    exact le_of_not_gt (fun h => by have := hprev _ h; omega)
  have h₂ : f.symm (3*b-2*x) < f.symm (2*b-x) := by
    rw [show 3*b-2*x = 2*(2*b-x)-b by ring]
    exact closed_three_ap_law hno hxb hby rfl
  have upR := root_upper K (abs_nonneg (2*y-a))
  have upU := root_upper K (abs_nonneg (2*b-x))
  exact root_binary_rectangle hno late hN hL (s := 3*b-2*x) (u := 2*b-x)
    (v := 3*y-2*a) (r := 2*y-a) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h₂ h₁

/-- A large jump of parity B leaves a missing A midpoint. Smoothness of
A forces b beyond √2 of its previous radius, up to additive error. -/
private theorem root_binary_large_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 100*((K : ℤ)+10) ≤ L) {b P : ℤ} (hP : 10000*(L+10) < P) (hb : 30*(L+10) < |b|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → rootGap K |z| < P → f.symm z < f.symm b)
    (shift : ∀ z : ℤ, L < |z| → rankGrowth f (100*((K : ℤ)+10)).toNat < f.symm z)
    (hlarge : 67*P < 100*|b|) : ∃ t, ∀ a, RootBinaryGap f N K t a := by
  have after (z : ℤ) (hp : z%2 ≠ b%2) (hz : P < |z|) : f.symm b < f.symm z :=
    lt_of_le_of_ne (le_of_not_gt (fun h => (not_le.mpr hz) (hprev _ h)))
      (f.symm.injective.ne (by omega))
  obtain ⟨y,hy,hy',hby⟩ := shifted_half hno shift (by omega : 4*L+10 < |b|) (b+1)
    (by omega) hL (fun z hz h => after z (by omega) (by omega))
  have hwide : P ≤ rootGap K |y| := by
    have hw := hfill y (by omega)
    omega
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
  have he : a%2 = b%2 := by unfold a; omega
  let x := P/2+4 - ((P/2+4-b-1)%2)
  have hx : P+3 ≤ 2*x ∧ 2*x ≤ P+8 ∧ x%2 ≠ b%2 := by unfold x; omega
  have hx0 : |x| = x := abs_of_pos (by omega)
  have hx1 : |2*x-a| = 2*x-a := abs_of_pos (by omega)
  have hx2 : |3*x-2*a| = 3*x-2*a := abs_of_pos (by omega)
  have upperX := root_upper K (abs_nonneg x)
  have hxb := hfill x hx.2.2 (by omega)
  have h₁ := anchor_forces hno late ha (by omega : L < |x|) hxb hprev (by omega)
  let u := P+1+((b-P)%2)
  have hu : P < u ∧ u ≤ P+2 ∧ u%2 ≠ b%2 := by unfold u; omega
  have hu0 : |u| = u := abs_of_pos (by omega)
  have upR := root_comp K (x := |2*x-a|) (y := |y|) (by omega)
  have upU := root_upper K (abs_nonneg u)
  exact root_binary_cross hno late hN hL (hN b (by omega)) hu.2.2.symm
    (r := 2*x-a) (v := 3*x-2*a) (by omega) (by omega) (by omega) (by omega)
    (by omega) (after u hu.2.2 (by omega)) (after _ (by omega) (by omega)) h₁

/-- A point near the outer boundary and a missing reflection force
crossed comparisons, even if the reflecting center is tiny. -/
private theorem root_tiny_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 100*((K : ℤ)+10) ≤ L) {b P x : ℤ} (hP : 10000*(L+10) < P)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → rootGap K |z| < P → f.symm z < f.symm b)
    (ht : 25*|b| < 4*P) (hx : P = |x|) (hout : P < |2*b-x|) (hp : x%2 ≠ b%2)
    (hxb : f.symm x < f.symm b) (hby : f.symm b < f.symm (2*b-x)) :
    ∃ t, ∀ a, RootBinaryGap f N K t a := by
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
  have he : a%2 = b%2 := by unfold a; omega
  let y := 66*P/100 - ((66*P/100-b-1)%2)
  have hy : 66*P-200 ≤ 100*y ∧ 100*y ≤ 66*P ∧ y%2 ≠ b%2 := by unfold y; omega
  have hy0 : |y| = y := abs_of_pos (by omega)
  have hy1 : |2*y-a| = 2*y-a := abs_of_pos (by omega)
  have hy2 : |3*y-2*a| = 3*y-2*a := abs_of_pos (by omega)
  have upperY := root_upper K (abs_nonneg y)
  have h₁ := anchor_forces hno late ha (by omega : L < |y|) (hfill y hy.2.2 (by omega)) hprev (by omega)
  have h₂ : f.symm (3*b-2*x) < f.symm (2*b-x) := by
    rw [show 3*b-2*x = 2*(2*b-x)-b by ring]
    exact closed_three_ap_law hno hxb hby rfl
  have hu : |2*b-x| = P+2*|b| ∧ |3*b-2*x| = 2*P+3*|b| := by
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h] at hx
      have : b < 0 := by
        by_contra! hn
        rw [abs_of_nonneg hn] at ht
        rw [abs_of_neg (by omega : 2*b-x < 0)] at hout
        omega
      rw [abs_of_neg this, abs_of_neg (by omega : 2*b-x < 0),abs_of_neg (by omega : 3*b-2*x < 0)]
      omega
    · rw [abs_of_neg h] at hx
      have : 0 < b := by
        by_contra! hn
        rw [abs_of_nonpos hn] at ht
        rw [abs_of_pos (by omega : 0 < 2*b-x)] at hout
        omega
      rw [abs_of_pos this, abs_of_pos (by omega : 0 < 2*b-x),abs_of_pos (by omega : 0 < 3*b-2*x)]
      omega
  have upR := root_upper K (abs_nonneg (2*y-a))
  have upU := root_upper K (abs_nonneg (2*b-x))
  exact root_binary_rectangle hno late hN hL (s := 3*b-2*x) (u := 2*b-x)
    (v := 3*y-2*a) (r := 2*y-a) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h₂ h₁

/-- Use a point z of b's parity opposite the previous maximum p, with
magnitude near 70.7 percent of |b|. If z comes first, the missing midpoint
keeps a gap open until b. Otherwise b keeps a gap open until z. During
that interval a new record of the other parity would settle the claim. -/
private theorem root_tiny_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : 100*((K : ℤ)+10) ≤ L) {b p : ℤ} (hP : 10000*(L+10) < |p|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ |p|)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → rootGap K |z| < |p| → f.symm z < f.symm b)
    (shift : ∀ z : ℤ, L < |z| → rankGrowth f (100*((K : ℤ)+10)).toNat < f.symm z)
    (ht : 25*|b| < 4*|p|) (hp : p%2 ≠ b%2) (hpb : f.symm p < f.symm b)
    (hb : 10000*(L+10) < |b|)
    (hr : ∀ w : ℤ, w%2 = b%2 → |b| < |w| → f.symm b < f.symm w) :
    ∃ t, ∀ a, RootBinaryGap f N K t a := by
  classical
  by_cases ans : ∃ t, ∀ a, RootBinaryGap f N K t a
  · exact ans
  by_cases out : |p| < |2*b-p|
  · have after : f.symm b < f.symm (2*b-p) :=
      lt_of_le_of_ne (le_of_not_gt fun e => out.not_ge (hprev _ e))
        (f.symm.injective.ne (by omega))
    exact root_tiny_escape hno late hN hL hP hprev hfill ht (rfl : |p| = |p|) out hp hpb after
  obtain ⟨u,hu,small,bu⟩ := shifted_half hno shift (by omega : 4*L+10 < |b|) b
    (by omega) hL (fun w hw h => hr w hw (by omega))
  obtain ⟨t,te,tl,th,tu,tb⟩ := root_pair K (b := b) (u := u) (by omega) small
  let z := if 0 ≤ p then -t else t
  have zabs : |z| = t := by unfold z; split <;> simp [abs_of_pos (by omega : 0 < t)]
  have hz : z%2 = b%2 ∧ 700*|b| ≤ 1000*|z| ∧ 1000*|z| ≤ 710*|b| ∧
      |p| < |2*z-p| := by
    unfold z
    split
    · rw [abs_neg,abs_of_pos (by omega : 0 < t),abs_of_nonneg (by assumption : 0 ≤ p),
        abs_of_neg (by omega : 2*(-t)-p < 0)]
      omega
    · rw [abs_of_pos (by omega : 0 < t),abs_of_neg (by omega : p < 0),
        abs_of_pos (by omega : 0 < 2*t-p)]
      omega
  have escape (c : ℤ) (hc : c%2 = b%2) (hpc : f.symm p < f.symm c)
      (prev : ∀ w, f.symm w < f.symm c → |w| ≤ |p|)
      (fill : ∀ w : ℤ, w%2 ≠ c%2 → rootGap K |w| < |p| → f.symm w < f.symm c)
      (why : c = z ∨ 4*|p| ≤ 25*|c|) : ∃ t, ∀ a, RootBinaryGap f N K t a := by
    by_cases big : 4*|p| ≤ 25*|c|
    · have hc' : 30*(L+10) < |c| := by omega
      rcases le_or_gt (100*|c|) (67*|p|) with d|d
      · exact root_binary_small_jump hno late hN hL hP hc' prev fill big d
      · exact root_binary_large_jump hno late hN hL hP hc' prev fill shift d
    have eq := why.resolve_right big
    subst c
    apply root_tiny_escape hno late hN hL hP prev fill (by omega) (rfl : |p| = |p|) hz.2.2.2
      (by omega) hpc
    exact lt_of_le_of_ne (le_of_not_gt fun e => hz.2.2.2.not_ge (prev _ e))
      (f.symm.injective.ne (by omega))
  rcases le_or_gt (f.symm z) (f.symm b) with zb|bz
  · have active (n : ℕ) (lo : f.symm z ≤ n) (hi : n ≤ f.symm b) : RootBinaryGap f N K n b :=
      ⟨z,u,hz.1,hu,hN _ (by omega),lo,hi.trans_lt bu,by omega⟩
    have recp (w : ℤ) (_ : w%2 = p%2) (hw : |p| < |w|) : f.symm p < f.symm w :=
      hpb.trans_le (le_of_not_gt fun h => hw.not_ge (hprev _ h))
    have pz : f.symm p < f.symm z := by
      by_contra! h
      exact ans (root_binary_both hp (root_binary_record_gap hno late hN hL (by omega) recp)
        (active _ h hpb.le))
    apply escape z hz.1 pz (fun w hw => hprev w (hw.trans_le zb)) _ (.inl rfl)
    intro w hw g
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show w ≠ z by omega)) with a|a
    · exact a
    exact (ans (root_binary_both hp ⟨p,w,rfl,by omega,hN _ (by omega),pz.le,a,g⟩
      (active _ le_rfl zb))).elim
  let B (i : ℕ) := f.symm b < i ∧ (f i)%2 = b%2 ∧ (f i = z ∨ 4*|p| ≤ 25*|f i|)
  have hex : ∃ i, B i := ⟨f.symm z,bz,by simpa using hz.1,Or.inl (f.apply_symm_apply _)⟩
  let c := f (Nat.find hex)
  have spec : B (f.symm c) := by unfold c; rw [f.symm_apply_apply]; exact Nat.find_spec hex
  obtain ⟨hbc,hc,why⟩ := spec
  rw [f.apply_symm_apply] at hc why
  have hcz : f.symm c ≤ f.symm z := by
    unfold c; rw [f.symm_apply_apply]
    exact Nat.find_min' hex ⟨bz,by simpa using hz.1,Or.inl (f.apply_symm_apply _)⟩
  apply escape c hc (hpb.trans hbc) _ (fun w hw g => (hfill w (by omega) g).trans hbc) why
  intro w hw
  · by_contra! hz'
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
    have g := root_binary_record_gap hno late hN hL (by omega : 2*L+4 < |f i|) recd
    rw [f.symm_apply_apply] at g
    exact ans (root_binary_both hpar g ⟨b,z,rfl,hz.1,hN _ (by omega),hbi.le,hic.trans_le hcz,by rw [zabs]; exact tb⟩)

/-- In every avoiding listing, arbitrarily late cuts have simultaneous
inversions with factor √2 and arbitrary additive slack in both parity classes. -/
theorem simultaneous_root_binary_cut {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (N K : ℕ) : ∃ n : ℕ, ∀ r : ℤ, RootBinaryGap f N K n r := by
  let A := 100*((K : ℤ)+10)
  let T := max (max N (rankGrowth f 2)) (rankGrowth f A.toNat)
  let M := (Finset.range (T+1)).sup (fun i => (f i).natAbs)
  let L : ℤ := max A M
  have hL : 100*((K : ℤ)+10) ≤ L := le_max_left _ _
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
  have gb := root_binary_record_gap hno late hN hL (by omega : 2*L+4 < |b|) hr
  by_cases gp : RootBinaryGap f N K (f.symm b) p
  · exact root_binary_both hpar gp gb
  have hfill : ∀ z : ℤ, z%2 ≠ b%2 → rootGap K |z| < |p| → f.symm z < f.symm b := by
    intro z hz h
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show z ≠ b by omega)) with h'|h'
    · exact h'
    · exact (gp ⟨p,z,rfl,by omega,hN _ (by omega),hpb.le,h',h⟩).elim
  by_cases mid : 25*|b| < 4*|p|
  · exact root_tiny_jump hno late hN hL hp hprev hfill shift (by omega) hpar hpb hb hr
  rcases le_or_gt (100*|b|) (67*|p|) with h|h
  · exact root_binary_small_jump hno late hN hL hp (by omega : 30*(L+10) < |b|) hprev hfill (by omega) h
  · exact root_binary_large_jump hno late hN hL hp (by omega : 30*(L+10) < |b|) hprev hfill shift h

end Erdos195
