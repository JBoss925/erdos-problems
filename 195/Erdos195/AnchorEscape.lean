module

public import Erdos195.NestedSeparation
import Mathlib.Algebra.Order.Group.Abs

@[expose] public section

namespace Erdos195

/-- A shifted midpoint in any leading residue remains unvisited at v. -/
private theorem fixed_hole {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L a v : ℤ} {N K : ℕ}
    (late : ∀ z : ℤ, L < |z| → max N (rankGrowth f (K+100)) < f.symm z)
    (hL : (K : ℤ)+100 ≤ L) (hv : v%2 = a%2) (big : 10*L < |v|)
    (far : ∀ z : ℤ, z%2 = a%2 → 3*|v| ≤ 2*|z| → ¬ f.symm z < f.symm v)
    (r : ℤ) (hr : r%2 = a%2) :
    ∃ y : ℤ, y%4 = r%4 ∧ 2*|y|+K < |v| ∧ |2*y-v| ≤ L ∧ f.symm v < f.symm y := by
  let t := (|v|-K-10)/2
  let s := if 0 ≤ v then t else -t
  let y := s + (r-s)%4
  have hy : y%4 = r%4 ∧ s ≤ y ∧ y ≤ s+3 := by unfold y; omega
  have ht : 2*t+K+10 ≤ |v| ∧ |v| ≤ 2*t+K+11 := by unfold t; omega
  have hs : (0 ≤ v ∧ s = t) ∨ (v < 0 ∧ s = -t) := by unfold s; split <;> omega
  have geom : L < |y| ∧ 2*|y|+K < |v| ∧ |2*y-v| ≤ (K : ℤ)+20 ∧
      3*|v| ≤ 2*|2*v-y| := by
    simp only [abs_eq_max_neg] at ht big ⊢
    rcases hs with h|h <;> omega
  have fixed := (le_rankGrowth_of_mem_Icc f (r := K+100) (x := 2*y-v) (by
    have h := geom.2.2.1
    rw [abs_eq_max_neg] at h
    omega)).trans_lt ((le_max_right _ _).trans_lt (late y geom.1))
  refine ⟨y,hy.1,geom.2.1,by omega,?_⟩
  have diff : y ≠ v := by
    intro h
    have := congrArg abs h
    omega
  rcases lt_or_gt_of_ne (f.symm.injective.ne diff) with e|e
  · exact (far _ (by omega) geom.2.2.2 (closed_three_ap_law hno fixed e (by omega))).elim
  · exact e

private theorem translate_geometry {L b u v P D y : ℤ} {K : ℕ}
    (hL : (K : ℤ)+100 ≤ L) (hb : 100*L < |b|) (eq : u+v = 2*b)
    (wide : 6*|b|+100*L < max |u| |v|) (h : |u| < |v|)
    (size : 197*P ≤ 100*|b| ∧ 100*|b| ≤ 203*P)
    (hd : 58*P ≤ 100*D ∧ 100*D ≤ 60*P) (hy : |2*y-v| ≤ L) :
    let z := y - (if 0 < b then 4*D else -4*D)
    2*|z|+K < |u| ∧ |2*z-v| ≤ 5*P ∧ 3*|v| ≤ 2*|2*v-z| := by
  rw [max_eq_right h.le] at wide
  simp only [abs_eq_max_neg] at hb wide h size hy ⊢
  split <;> omega

/-- Transfer of an earlier rank through two reflections rules out the
bad order of the shifted anchor and its midpoint. -/
theorem anchor_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L a b u v : ℤ} {N K : ℕ}
    (late : ∀ z : ℤ, L < |z| → max N (rankGrowth f (K+100)) < f.symm z)
    (hL : (K : ℤ)+100 ≤ L) (hb : 100*L < |b|) (hu : u%2 = a%2) (hv : v%2 = a%2)
    (ne : u%4 ≠ v%4) (eq : u+v = 2*b) (uv : f.symm u < f.symm v)
    (vb : f.symm v < f.symm b) (wide : 6*|b|+100*L < max |u| |v|)
    (bound : ∀ x, x%2 = a%2 → f.symm x < f.symm b → min u v ≤ x ∧ x ≤ max u v)
    (P D : ℤ) (size : 197*P ≤ 100*|b| ∧ 100*|b| ≤ 203*P)
    (hd : 58*P ≤ 100*D ∧ 100*D ≤ 60*P)
    (transfer : |u| < |v| → ∀ x y : ℤ, x%2 = a%2 → y%2 = a%2 → |x| ≤ 5*P → f.symm y < f.symm x →
      f.symm (y + (if 0 < b then 4*D else -4*D)) < f.symm v) :
    ∃ n, WeightedSiblingSeparation f a N K n 2 1 := by
  have geo : 10*L < min |u| |v| ∧ 2*max |u| |v| < 3*|v| := by
    simp only [abs_eq_max_neg] at wide hb ⊢
    omega
  have far (z : ℤ) (hz : z%2 = a%2) (high : 3*|v| ≤ 2*|z|) :
      ¬ f.symm z < f.symm v := by
    intro h
    have hh := bound z hz (h.trans vb)
    have q : |z| ≤ max |u| |v| := by
      simp only [abs_eq_max_neg]
      omega
    omega
  have missing (r : ℤ) (hr : r%2 = a%2) :
      ∃ z : ℤ, z%4 = r%4 ∧ 2*|z|+K < min |u| |v| ∧ f.symm v < f.symm z := by
    obtain ⟨y,hy,sm,close,vy⟩ := fixed_hole hno late hL hv (by omega) far r hr
    rcases le_or_gt |v| |u| with h|h
    · exact ⟨y,hy,by omega,vy⟩
    let z := y - (if 0 < b then 4*D else -4*D)
    obtain ⟨small,anchor,out⟩ := translate_geometry hL hb eq wide h size hd close
    have hz : z%4 = r%4 := by unfold z; split <;> omega
    have vz : v ≠ z := by
      intro e
      have : |v| = |z| := congrArg abs e
      change 2*|z|+K < |u| at small
      omega
    have xz : f.symm (2*z-v) < f.symm z := by
      rcases lt_or_gt_of_ne (f.symm.injective.ne (show 2*z-v ≠ z by omega)) with e|e
      · exact e
      have bad := transfer h (2*z-v) z (by omega) (by omega) anchor e
      unfold z at bad
      rw [sub_add_cancel] at bad
      exact (lt_asymm vy bad).elim
    refine ⟨z,hz,small.trans_le (le_min le_rfl h.le),?_⟩
    rcases lt_or_gt_of_ne (f.symm.injective.ne vz) with e|e
    · exact e
    exact (far (2*v-z) (by omega) out (closed_three_ap_law hno xz e (by omega))).elim
  obtain ⟨x,hx,sx,vx⟩ := missing u hu
  obtain ⟨y,hy,sy,vy⟩ := missing v hv
  exact ⟨_,u,v,x,y,hu,hv,ne,hx,hy,(le_max_left _ _).trans_lt (late u (by omega)),
    (le_max_left _ _).trans_lt (late v (by omega)),uv.le,le_rfl,vx,vy,by omega⟩

end Erdos195
