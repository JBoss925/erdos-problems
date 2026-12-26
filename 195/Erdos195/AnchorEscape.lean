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

/-- At one cut n, two outer witnesses in both mod-4 classes of parity a
exceed twice a late inner witness in every residue class of parity a
modulo 2*m, with arbitrary additive slack K. -/
def MultiModSiblingSeparation (f : ℕ ≃ ℤ) (a : ℤ) (m N K n : ℕ) : Prop :=
  ∃ u v : ℤ, u % 2 = a % 2 ∧ v % 2 = a % 2 ∧ u % 4 ≠ v % 4 ∧
    N < f.symm u ∧ N < f.symm v ∧ f.symm u ≤ n ∧ f.symm v ≤ n ∧
    ∀ r : ℤ, r % 2 = a % 2 → ∃ z : ℤ, z % (2 * (m : ℤ)) = r % (2 * (m : ℤ)) ∧
      n < f.symm z ∧ 2 * |z| + K < min |u| |v|

theorem MultiModSiblingSeparation.to_weightedSiblingSeparation {f : ℕ ≃ ℤ}
    {a : ℤ} {N K n : ℕ} (h : MultiModSiblingSeparation f a 2 N K n) :
    WeightedSiblingSeparation f a N K n 2 1 := by
  obtain ⟨u, v, hu, hv, ne, lu, lv, un, vn, all⟩ := h
  obtain ⟨x, hx, nx, gx⟩ := all u hu
  obtain ⟨y, hy, ny, gy⟩ := all v hv
  have hx4 : x % 4 = u % 4 := by simpa using hx
  have hy4 : y % 4 = v % 4 := by simpa using hy
  refine ⟨u, v, x, y, hu, hv, ne, hx4, hy4, lu, lv, un, vn, nx, ny, ?_⟩
  rcases le_or_gt |x| |y| with hxy | hxy
  · rw [max_eq_right hxy]; omega
  · rw [max_eq_left hxy.le]; omega

/-- A shifted midpoint in any leading residue class modulo 2*m remains
unvisited at v, with exact slack K and magnitude below |v|/2. -/
private theorem fixed_hole_mod {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L a v : ℤ} {m N K : ℕ}
    (hm : 0 < m)
    (late : ∀ z : ℤ, L < |z| → max N (rankGrowth f (K + 8 * m + 100)) < f.symm z)
    (hL : (K : ℤ) + 8 * (m : ℤ) + 100 ≤ L) (hv : v % 2 = a % 2) (big : 10 * L < |v|)
    (far : ∀ z : ℤ, z % 2 = a % 2 → 3 * |v| ≤ 2 * |z| → ¬ f.symm z < f.symm v)
    (r : ℤ) (hr : r % 2 = a % 2) :
    ∃ y : ℤ, y % (2 * (m : ℤ)) = r % (2 * (m : ℤ)) ∧
      2 * |y| + K < |v| ∧ |2 * y - v| ≤ L ∧ f.symm v < f.symm y := by
  let M : ℤ := 2 * (m : ℤ)
  have hM : 2 ≤ M := by unfold M; omega
  let num : ℤ := |v| - K - 4 * m - 10
  let t := num / 2
  let s := if 0 ≤ v then t else -t
  let y := s + (r - s) % M
  have hmod_nn : 0 ≤ (r - s) % M := Int.emod_nonneg _ (by omega)
  have hmod_lt : (r - s) % M < M := Int.emod_lt_of_pos _ (by omega)
  have hy_mod : y % M = r % M := by
    unfold y
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel]
  have hy_mod2 : y % 2 = r % 2 := by
    have h1 := Int.emod_emod_of_dvd y (dvd_mul_right (2 : ℤ) (m : ℤ))
    have h2 := Int.emod_emod_of_dvd r (dvd_mul_right (2 : ℤ) (m : ℤ))
    change y % M % 2 = y % 2 at h1
    change r % M % 2 = r % 2 at h2
    rw [← h1, hy_mod, h2]
  have ht : 2 * t + K + 4 * m + 10 ≤ |v| ∧ |v| ≤ 2 * t + K + 4 * m + 11 := by
    have h1 := Int.mul_ediv_add_emod num 2
    have h2 := Int.emod_nonneg num (by decide : (2 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos num (by decide : (0 : ℤ) < 2)
    unfold t num at h1 ⊢
    exact ⟨by omega, by omega⟩
  have hs : (0 ≤ v ∧ s = t) ∨ (v < 0 ∧ s = -t) := by unfold s; split <;> omega
  have hy_bd : s ≤ y ∧ y ≤ s + M - 1 := by unfold y; omega
  have geom : L < |y| ∧ 2 * |y| + K < |v| ∧ |2 * y - v| ≤ (K : ℤ) + 8 * (m : ℤ) + 20 ∧
      3 * |v| ≤ 2 * |2 * v - y| := by
    unfold M at hy_bd
    simp only [abs_eq_max_neg] at ht big ⊢
    rcases hs with h | h <;> omega
  have fixed := (le_rankGrowth_of_mem_Icc f (r := K + 8 * m + 100) (x := 2 * y - v) (by
    have h := geom.2.2.1
    rw [abs_eq_max_neg] at h
    omega)).trans_lt ((le_max_right _ _).trans_lt (late y geom.1))
  refine ⟨y, hy_mod, geom.2.1, by omega, ?_⟩
  have diff : y ≠ v := by
    intro h; have := congrArg abs h; omega
  rcases lt_or_gt_of_ne (f.symm.injective.ne diff) with e | e
  · exact (far _ (by omega) geom.2.2.2 (closed_three_ap_law hno fixed e (by omega))).elim
  · exact e

/-- Transfer of an earlier rank through two reflections forces exact
factor-2 separation against every leading residue class modulo 2*m
simultaneously at one cut. -/
theorem anchor_escape_mod {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L a b u v : ℤ} {m N K : ℕ}
    (hm : 0 < m)
    (late : ∀ z : ℤ, L < |z| → max N (rankGrowth f (K + 8 * m + 100)) < f.symm z)
    (hL : (K : ℤ) + 8 * (m : ℤ) + 100 ≤ L) (hb : 100 * L < |b|) (hu : u % 2 = a % 2) (hv : v % 2 = a % 2)
    (ne : u % 4 ≠ v % 4) (eq : u + v = 2 * b) (uv : f.symm u < f.symm v)
    (vb : f.symm v < f.symm b) (wide : 6 * |b| + 100 * L < max |u| |v|)
    (bound : ∀ x, x % 2 = a % 2 → f.symm x < f.symm b → min u v ≤ x ∧ x ≤ max u v)
    (P D : ℤ) (size : 197 * P ≤ 100 * |b| ∧ 100 * |b| ≤ 203 * P)
    (hd : 58 * P ≤ 100 * D ∧ 100 * D ≤ 60 * P)
    (transfer : |u| < |v| → ∀ x y : ℤ, x % 2 = a % 2 → y % 2 = a % 2 → |x| ≤ 5 * P → f.symm y < f.symm x →
      f.symm (y + (if 0 < b then 4 * D else -4 * D)) < f.symm v) :
    ∃ n, MultiModSiblingSeparation f a m N K n := by
  have geo : 10 * L < min |u| |v| ∧ 2 * max |u| |v| < 3 * |v| := by
    simp only [abs_eq_max_neg] at wide hb ⊢
    omega
  have far (z : ℤ) (hz : z % 2 = a % 2) (high : 3 * |v| ≤ 2 * |z|) :
      ¬ f.symm z < f.symm v := by
    intro h
    have hh := bound z hz (h.trans vb)
    have q : |z| ≤ max |u| |v| := by
      simp only [abs_eq_max_neg]
      omega
    omega
  have missing (r : ℤ) (hr : r % 2 = a % 2) :
      ∃ z : ℤ, z % (2 * (m : ℤ)) = r % (2 * (m : ℤ)) ∧
        2 * |z| + K < min |u| |v| ∧ f.symm v < f.symm z := by
    rcases le_or_gt |v| |u| with h | h
    · obtain ⟨y, hy, sm, _, vy⟩ := fixed_hole_mod hno hm late hL hv (by omega) far r hr
      exact ⟨y, hy, by omega, vy⟩
    let sh : ℤ := if 0 < b then 4 * D else -4 * D
    have hsh2 : sh % 2 = 0 := by unfold sh; split <;> omega
    obtain ⟨y, hy, _, close, vy⟩ :=
      fixed_hole_mod hno hm late (by omega : (K : ℤ) + 8 * (m : ℤ) + 100 ≤ L) hv (by omega) far
        (r + sh) (by omega)
    let z := y - sh
    have hz_mod : z % (2 * (m : ℤ)) = r % (2 * (m : ℤ)) := by
      unfold z
      rw [Int.sub_emod, hy, ← Int.sub_emod, add_sub_cancel_right]
    have hz_mod2 : z % 2 = a % 2 := by
      have h1 := Int.emod_emod_of_dvd z (dvd_mul_right (2 : ℤ) (m : ℤ))
      have h2 := Int.emod_emod_of_dvd r (dvd_mul_right (2 : ℤ) (m : ℤ))
      rw [← h1, hz_mod, h2, hr]
    obtain ⟨small, anchor, out⟩ :=
      translate_geometry (by omega : (K : ℤ) + 100 ≤ L) hb eq wide h size hd close
    change 2 * |z| + K < |u| at small
    change |2 * z - v| ≤ 5 * P at anchor
    change 3 * |v| ≤ 2 * |2 * v - z| at out
    have vz : v ≠ z := by
      intro e; have := congrArg abs e; omega
    have xz : f.symm (2 * z - v) < f.symm z := by
      rcases lt_or_gt_of_ne (f.symm.injective.ne (show 2 * z - v ≠ z by omega)) with e | e
      · exact e
      have bad := transfer h (2 * z - v) z (by omega) hz_mod2 anchor e
      change f.symm (z + sh) < f.symm v at bad
      unfold z at bad
      rw [sub_add_cancel] at bad
      exact (lt_asymm vy bad).elim
    refine ⟨z, hz_mod, small.trans_le (le_min le_rfl h.le), ?_⟩
    rcases lt_or_gt_of_ne (f.symm.injective.ne vz) with e | e
    · exact e
    exact (far (2 * v - z) (by omega) out (closed_three_ap_law hno xz e (by omega))).elim
  refine ⟨_, u, v, hu, hv, ne, (le_max_left _ _).trans_lt (late u (by omega)),
    (le_max_left _ _).trans_lt (late v (by omega)), uv.le, le_rfl, ?_⟩
  intro r hr
  obtain ⟨z, hz, sz, vz⟩ := missing r hr
  exact ⟨z, hz, vz, sz⟩

end Erdos195
