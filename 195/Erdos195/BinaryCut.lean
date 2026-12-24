module

public import Erdos195.ParityCut
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A late inversion with a fixed ten percent gain within a parity. -/
def BinaryGap (f : ℕ ≃ ℤ) (N K n : ℕ) (r : ℤ) : Prop :=
  ∃ x y : ℤ, x%2 = r%2 ∧ y%2 = r%2 ∧ N < f.symm x ∧ f.symm x ≤ n ∧
    n < f.symm y ∧ 11*|y| + K < 10*|x|

private theorem binary_both {f : ℕ ≃ ℤ} {N K n : ℕ} {a b : ℤ} (h : a%2 ≠ b%2)
    (ha : BinaryGap f N K n a) (hb : BinaryGap f N K n b) :
    ∃ t, ∀ r, BinaryGap f N K t r := by
  refine ⟨n,fun r => ?_⟩
  by_cases he : r%2 = a%2
  · unfold BinaryGap at *
    rw [he]
    exact ha
  · unfold BinaryGap at *
    rw [show r%2 = b%2 by omega]
    exact hb

private theorem binary_record_gap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {b : ℤ} (hb : 2*L+4 < |b|)
    (hr : ∀ z : ℤ, z%2 = b%2 → |b| < |z| → f.symm b < f.symm z) :
    BinaryGap f N K (f.symm b) b := by
  obtain ⟨y,he,hy,hby⟩ := parity_half hno late hb b (by omega)
    (fun z hz h => hr z hz (by omega))
  exact ⟨b,y,rfl,he,hN b (by omega),le_rfl,hby,by omega⟩

/-- While one parity carries an inversion, the other cannot cross a
scaled unvisited magnitude without creating simultaneous inversions.
The first crossing of that magnitude in the second parity is a record. -/
private theorem binary_cross {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {s r u v : ℤ} (hs : N < f.symm s)
    (hp : s%2 ≠ u%2) (hr : r%2 = s%2) (hv : v%2 = u%2)
    (h₁ : 11*|r|+K < 10*|s|) (h₂ : 11*|u|+K < 10*|v|) (hu : 2*L+4 < |u|)
    (hsu : f.symm s < f.symm u) (hsv : f.symm s < f.symm v)
    (hvr : f.symm v < f.symm r) : ∃ t, ∀ a, BinaryGap f N K t a := by
  classical
  let P (i : ℕ) := (f i)%2 = u%2 ∧ 11*|u|+K < 10*|f i|
  have hex : ∃ i, P i := ⟨f.symm v,by simpa [P] using And.intro hv h₂⟩
  let i := Nat.find hex
  obtain ⟨hi,hbig⟩ : P i := Nat.find_spec hex
  have hiv : i ≤ f.symm v := Nat.find_min' hex (by simpa [P] using And.intro hv h₂)
  rcases le_or_gt i (f.symm s) with h|h
  · exact binary_both hp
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
    have g := binary_record_gap hno late hN hL (by omega) hr'
    rw [f.symm_apply_apply] at g
    exact binary_both (a := s) (b := f i) (by omega)
      ⟨s,r,rfl,hr,hs,h.le,hiv.trans_lt hvr,h₁⟩ g

/-- Two crossed rank inequalities, each pointing from a large value of
one parity to a small value of the other parity, suffice. -/
private theorem binary_rectangle {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {s r u v : ℤ}
    (hp : s%2 ≠ u%2) (hr : r%2 = s%2) (hv : v%2 = u%2)
    (h₁ : 11*|r|+K < 10*|s|) (h₂ : 11*|u|+K < 10*|v|) (hu : 2*L+4 < |u|)
    (hrg : 2*L+4 < |r|) (hsu : f.symm s < f.symm u)
    (hvr : f.symm v < f.symm r) : ∃ t, ∀ a, BinaryGap f N K t a := by
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show s ≠ v by omega)) with h|h
  · exact binary_cross hno late hN hL (hN s (by omega)) hp hr hv h₁ h₂ hu hsu h hvr
  · exact binary_cross hno late hN hL (hN v (by omega)) (by omega : v%2 ≠ r%2)
      hv.symm hr.symm h₂ h₁ hrg hvr h hsu

/-- At a record of the lagging parity B, let P be the larger previous
maximum. If the other parity A has no gap, all its values satisfying 11|z|+K < 10P
have appeared. An A point opposite b then gives crossed inequalities. -/
private theorem binary_small_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {b P : ℤ} (hP : 1000*(L+10) < P) (hb : 30*(L+10) < |b|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → 11*|z|+K < 10*P → f.symm z < f.symm b)
    (hmid : P ≤ 20*|b|) (hsmall : 10*|b| ≤ 7*P) : ∃ t, ∀ a, BinaryGap f N K t a := by
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
  have he : a%2 = b%2 := by unfold a; omega
  let w := 907*P/1000
  let z := w - ((w-b-1)%2)
  let x := if 0 ≤ b then -z else z
  have hz : 907*P-2000 ≤ 1000*z ∧ 1000*z ≤ 907*P ∧ z%2 ≠ b%2 := by unfold z w; omega
  have hx : |x| = z ∧ x%2 ≠ b%2 ∧ |2*b-x| = 2*|b|+z ∧ |3*b-2*x| = 3*|b|+2*z := by
    unfold x
    split
    · rw [abs_of_neg (show -z < 0 by omega), abs_of_nonneg (show 0 ≤ b by omega),
        abs_of_pos (show 0 < 2*b- -z by omega), abs_of_pos (show 0 < 3*b-2* -z by omega)]
      omega
    · rw [abs_of_pos (show 0 < z by omega), abs_of_neg (show b < 0 by omega),
        abs_of_neg (show 2*b-z < 0 by omega), abs_of_neg (show 3*b-2*z < 0 by omega)]
      omega
  let y := 4*P/5+|b|/8 - ((4*P/5+|b|/8-b-1)%2)
  have hy : 32*P+5*|b|-120 ≤ 40*y ∧ 40*y ≤ 32*P+5*|b| ∧ y%2 ≠ b%2 := by
    unfold y; omega
  have hy0 : |y| = y := abs_of_pos (by omega)
  have hy1 : |2*y-a| = 2*y-a := abs_of_pos (by omega)
  have hy2 : |3*y-2*a| = 3*y-2*a := abs_of_pos (by omega)
  have hxb := hfill x hx.2.1 (by omega)
  have h₁ := anchor_forces hno late ha (by omega : L < |y|) (hfill y hy.2.2 (by omega)) hprev (by omega)
  have hby : f.symm b < f.symm (2*b-x) := by
    apply lt_of_le_of_ne _ (f.symm.injective.ne (by omega))
    exact le_of_not_gt (fun h => by have := hprev _ h; omega)
  have h₂ : f.symm (3*b-2*x) < f.symm (2*b-x) := by
    rw [show 3*b-2*x = 2*(2*b-x)-b by ring]
    exact closed_three_ap_law hno hxb hby rfl
  exact binary_rectangle hno late hN hL (s := 3*b-2*x) (u := 2*b-x)
    (v := 3*y-2*a) (r := 2*y-a) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h₂ h₁

/-- A large jump of parity B leaves a missing A midpoint. Smoothness of
A forces b beyond 20/11 of its previous radius, up to additive error. -/
private theorem binary_large_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {b P : ℤ} (hP : 1000*(L+10) < P) (hb : 30*(L+10) < |b|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → 11*|z|+K < 10*P → f.symm z < f.symm b)
    (hlarge : 7*P < 10*|b|) : ∃ t, ∀ a, BinaryGap f N K t a := by
  have after (z : ℤ) (hp : z%2 ≠ b%2) (hz : P < |z|) : f.symm b < f.symm z :=
    lt_of_le_of_ne (le_of_not_gt (fun h => (not_le.mpr hz) (hprev _ h)))
      (f.symm.injective.ne (by omega))
  obtain ⟨y,hy,hy',hby⟩ := parity_half hno late (by omega : 2*L+4 < |b|) (b+1) (by omega)
    (fun z hz h => after z (by omega) (by omega))
  have hwide : 20*P ≤ 11*|b|+22+2*K := by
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
  exact binary_cross hno late hN hL (hN b (by omega)) hu.2.2.symm
    (r := 2*x-a) (v := 3*x-2*a) (by omega) (by omega) (by omega) (by omega)
    (by omega) (after u hu.2.2 (by omega)) (after _ (by omega) (by omega)) h₁

/-- A point near the outer boundary and a missing reflection force
crossed comparisons, even if the reflecting center is tiny. -/
private theorem tiny_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {b P x : ℤ} (hP : 1000*(L+10) < P)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ P)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → 11*|z|+K < 10*P → f.symm z < f.symm b)
    (ht : 20*|b| < P) (hx : 9*P ≤ 10*|x|) (hp : x%2 ≠ b%2)
    (hxb : f.symm x < f.symm b) (hby : f.symm b < f.symm (2*b-x)) :
    ∃ t, ∀ a, BinaryGap f N K t a := by
  let a := b%2
  have ha : 0 ≤ a ∧ a ≤ 1 := by unfold a; omega
  have he : a%2 = b%2 := by unfold a; omega
  let y := 68*P/100 - ((68*P/100-b-1)%2)
  have hy : 68*P-200 ≤ 100*y ∧ 100*y ≤ 68*P ∧ y%2 ≠ b%2 := by unfold y; omega
  have hy0 : |y| = y := abs_of_pos (by omega)
  have hy1 : |2*y-a| = 2*y-a := abs_of_pos (by omega)
  have hy2 : |3*y-2*a| = 3*y-2*a := abs_of_pos (by omega)
  have h₁ := anchor_forces hno late ha (by omega : L < |y|) (hfill y hy.2.2 (by omega)) hprev (by omega)
  have h₂ : f.symm (3*b-2*x) < f.symm (2*b-x) := by
    rw [show 3*b-2*x = 2*(2*b-x)-b by ring]
    exact closed_three_ap_law hno hxb hby rfl
  have hu : 8*P ≤ 10*|2*b-x| ∧ 10*|2*b-x| ≤ 11*P ∧ 20*|3*b-2*x| ≥ 33*P := by
    have bounds := abs_le.mp (le_refl |b|)
    have := hprev x hxb
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h] at hx this
      rw [abs_of_neg (by omega : 2*b-x < 0),abs_of_neg (by omega : 3*b-2*x < 0)]
      omega
    · rw [abs_of_neg h] at hx this
      rw [abs_of_pos (by omega : 0 < 2*b-x),abs_of_pos (by omega : 0 < 3*b-2*x)]
      omega
  exact binary_rectangle hno late hN hL (s := 3*b-2*x) (u := 2*b-x)
    (v := 3*y-2*a) (r := 2*y-a) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h₂ h₁

/-- Use a point z of b's parity opposite the previous maximum p, with
magnitude near three quarters of |b|. If z comes first, the missing midpoint
keeps a gap open until b. Otherwise b keeps a gap open until z. During
that interval a new record of the other parity would settle the claim. -/
private theorem tiny_jump {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 2 < f.symm z)
    {K N : ℕ} (hN : ∀ z : ℤ, L < |z| → N < f.symm z)
    (hL : K ≤ L) {b p : ℤ} (hP : 1000*(L+10) < |p|)
    (hprev : ∀ z, f.symm z < f.symm b → |z| ≤ |p|)
    (hfill : ∀ z : ℤ, z%2 ≠ b%2 → 11*|z|+K < 10*|p| → f.symm z < f.symm b)
    (ht : 20*|b| < |p|) (hp : p%2 ≠ b%2) (hpb : f.symm p < f.symm b)
    (hb : 1000*(L+10) < |b|)
    (hr : ∀ w : ℤ, w%2 = b%2 → |b| < |w| → f.symm b < f.symm w) :
    ∃ t, ∀ a, BinaryGap f N K t a := by
  classical
  by_cases ans : ∃ t, ∀ a, BinaryGap f N K t a
  · exact ans
  by_cases out : |p| < |2*b-p|
  · have after : f.symm b < f.symm (2*b-p) :=
      lt_of_le_of_ne (le_of_not_gt fun e => out.not_ge (hprev _ e))
        (f.symm.injective.ne (by omega))
    exact tiny_escape hno late hN hL hP hprev hfill ht (by omega : 9*|p| ≤ 10*|p|) hp hpb after
  let t := 3*|b|/4 + (b-3*|b|/4)%2
  let z := if 0 ≤ p then -t else t
  have hz : z%2 = b%2 ∧ 3*|b|-4 ≤ 4*|z| ∧ 4*|z| ≤ 3*|b|+4 ∧
      |p| < |2*z-p| := by
    have ht' : 3*|b|-4 ≤ 4*t ∧ 4*t ≤ 3*|b|+4 ∧ t%2 = b%2 := by unfold t; omega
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
      (fill : ∀ w : ℤ, w%2 ≠ c%2 → 11*|w|+K < 10*|p| → f.symm w < f.symm c)
      (why : c = z ∨ |p| ≤ 20*|c|) : ∃ t, ∀ a, BinaryGap f N K t a := by
    by_cases big : |p| ≤ 20*|c|
    · have hc' : 30*(L+10) < |c| := by omega
      rcases le_or_gt (10*|c|) (7*|p|) with d|d
      · exact binary_small_jump hno late hN hL hP hc' prev fill big d
      · exact binary_large_jump hno late hN hL hP hc' prev fill d
    have eq := why.resolve_right big
    subst c
    apply tiny_escape hno late hN hL hP prev fill (by omega) (by omega : 9*|p| ≤ 10*|p|)
      (by omega) hpc
    exact lt_of_le_of_ne (le_of_not_gt fun e => hz.2.2.2.not_ge (prev _ e))
      (f.symm.injective.ne (by omega))
  rcases le_or_gt (f.symm z) (f.symm b) with zb|bz
  · obtain ⟨u,hu,small,bu⟩ := parity_half hno late (by omega : 2*L+4 < |b|) b (by omega)
      (fun w hw h => hr w hw (by omega))
    have active (n : ℕ) (lo : f.symm z ≤ n) (hi : n ≤ f.symm b) : BinaryGap f N K n b :=
      ⟨z,u,hz.1,hu,hN _ (by omega),lo,hi.trans_lt bu,by omega⟩
    have recp (w : ℤ) (_ : w%2 = p%2) (hw : |p| < |w|) : f.symm p < f.symm w :=
      hpb.trans_le (le_of_not_gt fun h => hw.not_ge (hprev _ h))
    have pz : f.symm p < f.symm z := by
      by_contra! h
      exact ans (binary_both hp (binary_record_gap hno late hN hL (by omega) recp)
        (active _ h hpb.le))
    apply escape z hz.1 pz (fun w hw => hprev w (hw.trans_le zb)) _ (.inl rfl)
    intro w hw g
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show w ≠ z by omega)) with a|a
    · exact a
    exact (ans (binary_both hp ⟨p,w,rfl,by omega,hN _ (by omega),pz.le,a,g⟩
      (active _ le_rfl zb))).elim
  let B (i : ℕ) := f.symm b < i ∧ (f i)%2 = b%2 ∧ (f i = z ∨ |p| ≤ 20*|f i|)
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
    have g := binary_record_gap hno late hN hL (by omega : 2*L+4 < |f i|) recd
    rw [f.symm_apply_apply] at g
    exact ans (binary_both hpar g ⟨b,z,rfl,hz.1,hN _ (by omega),hbi.le,hic.trans_le hcz,by omega⟩)

/-- In every avoiding listing, arbitrarily late cuts have simultaneous
inversions with factor 11/10 and arbitrary additive slack in both parity classes. -/
theorem simultaneous_binary_cut {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (N K : ℕ) : ∃ n : ℕ, ∀ r : ℤ, BinaryGap f N K n r := by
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
  obtain ⟨b,p,hb,hp,hpb,hpar,hprev,hr⟩ := exists_second_parity_record f (1000*(L+10))
  have gb := binary_record_gap hno late hN hL (by omega : 2*L+4 < |b|) hr
  by_cases gp : BinaryGap f N K (f.symm b) p
  · exact binary_both hpar gp gb
  have hfill : ∀ z : ℤ, z%2 ≠ b%2 → 11*|z|+K < 10*|p| → f.symm z < f.symm b := by
    intro z hz h
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show z ≠ b by omega)) with h'|h'
    · exact h'
    · exact (gp ⟨p,z,rfl,by omega,hN _ (by omega),hpb.le,h',h⟩).elim
  by_cases mid : 20*|b| < |p|
  · exact tiny_jump hno late hN hL hp hprev hfill (by omega) hpar hpb hb hr
  rcases le_or_gt (10*|b|) (7*|p|) with h|h
  · exact binary_small_jump hno late hN hL hp (by omega : 30*(L+10) < |b|) hprev hfill (by omega) h
  · exact binary_large_jump hno late hN hL hp (by omega : 30*(L+10) < |b|) hprev hfill h

end Erdos195
