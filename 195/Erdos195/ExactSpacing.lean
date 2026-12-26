module

public import Erdos195.CommonScale
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Two exact four-term progressions from p. The first has rank pattern
1243 with two points on either side of the cut. The second has pattern
1324 with only its last point unseen. -/
def PairedProgressions (f : ℕ ≃ ℤ) (n : ℕ) (m p z x : ℤ) : Prop :=
  ∃ d e : ℤ, m ∣ d ∧ m ∣ e ∧ d ≠ 0 ∧ e ≠ 0 ∧ z = p+d ∧ x = p+3*e ∧
    f.symm p < f.symm z ∧ f.symm z ≤ n ∧
    n < f.symm (p+3*d) ∧ f.symm (p+3*d) < f.symm (p+2*d) ∧
    f.symm p < f.symm (p+2*e) ∧ f.symm (p+2*e) < f.symm (p+e) ∧
    f.symm (p+e) ≤ n ∧ n < f.symm x

private theorem force_pair {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {n : ℕ} {m r p z x D : ℤ} (hp : |p| ≤ D) (hx : 6*D < |x|) (hz : D < |z|)
    (late : ∀ y : ℤ, D < |y| → f.symm p < f.symm y)
    (cz : m ∣ z-r) (cx : m ∣ x-r) (ez : f.symm z ≤ n) (lx : n < f.symm x)
    (top : ∀ y : ℤ, m ∣ y-r → f.symm y ≤ n → |y| ≤ |z|)
    (bottom : ∀ y : ℤ, m ∣ y-r → |y| < |x| → f.symm y ≤ n)
    (cong : 3*m ∣ x-p) : PairedProgressions f n m p z x := by
  obtain ⟨k,hk⟩ := cong
  let e := m*k
  have xe : x = p+3*e := by unfold e; linarith
  have cp : m ∣ p-r := by
    have h : m ∣ 3*e := ⟨3*k,by unfold e; ring⟩
    convert dvd_sub cx h using 1
    omega
  have dz : m ∣ z-p := by simpa using dvd_sub cz cp
  have ce : m ∣ e := ⟨k,rfl⟩
  have cv : m ∣ p+2*e-r := by
    rw [show p+2*e-r = p-r+2*e by ring]
    exact dvd_add cp (dvd_mul_of_dvd_right ce 2)
  have cu : m ∣ p+e-r := by
    rw [show p+e-r = p-r+e by ring]
    exact dvd_add cp ce
  have c2 : m ∣ 2*z-p-r := by
    rw [show 2*z-p-r = z-r+(z-p) by ring]
    exact dvd_add cz dz
  have c3 : m ∣ 3*z-2*p-r := by
    rw [show 3*z-2*p-r = z-r+2*(z-p) by ring]
    exact dvd_add cz (dvd_mul_of_dvd_right dz 2)
  have geo : |z| < |2*z-p| ∧ |z| < |3*z-2*p| ∧
      D < |p+e| ∧ D < |p+2*e| ∧ |p+e| < |x| ∧ |p+2*e| < |x| ∧ z ≠ p ∧ e ≠ 0 := by
    simp only [abs_eq_max_neg] at hp hx hz ⊢
    omega
  obtain ⟨g2,g3,gu,gv,hu,hv,ne,ne'⟩ := geo
  have l2 := lt_of_not_ge (fun h => g2.not_ge (top _ c2 h))
  have l3 := lt_of_not_ge (fun h => g3.not_ge (top _ c3 h))
  have eu := bottom _ cu hu
  have ev := bottom _ cv hv
  have free := (fourFree_symm_iff f).mpr hno
  have down : f.symm (3*z-2*p) < f.symm (2*z-p) := by
    apply lt_of_le_of_ne
    · exact le_of_not_gt (free p z (late z hz) (ez.trans_lt l2))
    · exact f.symm.injective.ne (by omega)
  have rev : f.symm (p+2*e) < f.symm (p+e) := by
    apply lt_of_le_of_ne
    · apply le_of_not_gt
      intro h
      have bad := free p (p+e) (late _ gu)
      rw [show 2*(p+e)-p = p+2*e by ring,show 3*(p+e)-2*p = x by omega] at bad
      exact bad h (ev.trans_lt lx)
    · exact f.symm.injective.ne (by omega)
  refine ⟨z-p,e,dz,ce,by omega,ne',by omega,xe,late _ hz,ez,?_,?_,late _ gv,rev,eu,lx⟩
  · rwa [show p+3*(z-p) = 3*z-2*p by ring]
  · rwa [show p+3*(z-p) = 3*z-2*p by ring,show p+2*(z-p) = 2*z-p by ring]

/-- At every sufficiently late cut, simultaneously in every residue class
modulo every positive m ≤ B, both extremal witnesses share a common
arithmetic progression of W+1 anchors. No gap assumption is needed. -/
theorem simultaneous_paired_progressions {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (B W : ℕ) : ∃ L : ℕ, ∀ n ≥ L, ∀ m r : ℤ, 0 < m → m ≤ (B : ℤ) →
      ∃ z x : ℤ, m ∣ z-r ∧ m ∣ x-r ∧
        (∀ y : ℤ, m ∣ y-r → f.symm y ≤ n → |y| ≤ |z|) ∧
        (∀ y : ℤ, m ∣ y-r → |y| < |x| → f.symm y ≤ n) ∧
        ∀ i : ℕ, i ≤ W → PairedProgressions f n m (x%(3*m)+3*m*i) z x := by
  classical
  let H := 3*B*(W+1)
  obtain ⟨A,far⟩ := escape_prefix f (rankGrowth f H)
  let D := A+H+B+1
  refine ⟨rankGrowth f (8*D),?_⟩
  intro n hn m r hm hB
  have full (y : ℤ) (hy : |y| ≤ 8*(D : ℤ)) : f.symm y ≤ n :=
    (le_rankGrowth_of_mem_Icc f (abs_le.mp (by simpa using hy : |y| ≤ ↑(8*D : ℕ)))).trans hn
  have point (t : ℕ) : ∃ y : ℤ, m ∣ y-r ∧ (t : ℤ) < |y| ∧ |y| ≤ (t : ℤ)+m := by
    let y := (t : ℤ)+1+(r-(t+1 : ℤ))%m
    refine ⟨y,?_,?_⟩
    · rw [show y-r = -((r-(t+1 : ℤ))-(r-(t+1 : ℤ))%m) by unfold y; ring]
      exact dvd_neg.mpr Int.dvd_self_sub_emod
    · have := Int.emod_nonneg (r-(t+1 : ℤ)) hm.ne'
      have := Int.emod_lt_of_pos (r-(t+1 : ℤ)) hm
      unfold y
      rw [abs_eq_max_neg]
      omega
  obtain ⟨u,cu,du,hu⟩ := point D
  have eu := full u (by unfold D at *; omega)
  let S := ((Finset.range (n+1)).image f).filter fun y => m ∣ y-r
  have mem (y : ℤ) : y ∈ S ↔ f.symm y ≤ n ∧ m ∣ y-r := by
    simp only [S,Finset.mem_filter,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,c⟩
      exact ⟨by simpa using Nat.le_of_lt_succ hj,c⟩
    · exact fun ⟨h,c⟩ => ⟨⟨f.symm y,by omega,f.apply_symm_apply _⟩,c⟩
  obtain ⟨z,mz,top⟩ := Finset.exists_max_image S (fun y => |y|) ⟨u,(mem u).mpr ⟨eu,cu⟩⟩
  obtain ⟨ez,cz⟩ := (mem z).mp mz
  have dz := du.trans_le (top u ((mem u).mpr ⟨eu,cu⟩))
  have ex : ∃ k : ℕ, ∃ x : ℤ, x.natAbs = k ∧ m ∣ x-r ∧ n < f.symm x := by
    obtain ⟨T,late⟩ := escape_prefix f n
    obtain ⟨x,cx,tx,_⟩ := point T
    exact ⟨_,x,rfl,cx,late x tx⟩
  obtain ⟨x,hx,cx,lx⟩ := Nat.find_spec ex
  have bottom (y : ℤ) (cy : m ∣ y-r) (hy : |y| < |x|) : f.symm y ≤ n := by
    by_contra! h
    have := Nat.find_min' ex (m := y.natAbs) ⟨y,rfl,cy,h⟩
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hy
    omega
  have upper (y : ℤ) (cy : m ∣ y-r) (ey : f.symm y ≤ n) := top y ((mem y).mpr ⟨ey,cy⟩)
  refine ⟨z,x,cz,cx,upper,bottom,?_⟩
  intro i hi
  have bound : |x%(3*m)+3*m*i| ≤ (H : ℤ) := by
    have h1 := Int.emod_nonneg x (by omega : 3*m ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : 0 < 3*m)
    have h3 := mul_le_mul (show 3*m ≤ 3*(B : ℤ) by omega)
      (show (i : ℤ)+1 ≤ (W : ℤ)+1 by omega) (by omega) (by omega)
    unfold H
    push_cast
    have nn : 0 ≤ 3*m*i := by positivity
    rw [abs_of_nonneg (by omega)]
    linarith
  have large : 8*(D : ℤ) < |x| := lt_of_not_ge (fun h => lx.not_ge (full x h))
  apply force_pair hno (D := D) (by unfold D; omega) (by omega) dz
    (fun y hy => (le_rankGrowth_of_mem_Icc f (abs_le.mp bound)).trans_lt
      (far y (by unfold D at hy; omega))) cz cx ez lx upper bottom
  rw [← sub_sub]
  exact dvd_sub Int.dvd_self_sub_emod (dvd_mul_right _ _)

/-- A joint gap can be realized by extremal points supporting the two
exact patterns in both parities at once. -/
theorem paired_progressions_at_gap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {P Q : ℕ} (gaps : ∀ T H, ∃ n, WeightedCrossGap f T H n P Q) (W K M : ℕ) :
    ∃ (n : ℕ) (z w x y : ℤ), M < n ∧ z%2 ≠ w%2 ∧ x%2 ≠ y%2 ∧
      (P : ℤ)*max |x| |y| + K < (Q : ℤ)*min |z| |w| ∧
      ∀ i : ℕ, i ≤ W →
        PairedProgressions f n 2 (x%6+6*i) z x ∧
        PairedProgressions f n 2 (y%6+6*i) w y := by
  obtain ⟨L,work⟩ := simultaneous_paired_progressions hno 2 W
  obtain ⟨n,a,b,u,v,ab,uv,ta,_,ea,eb,lu,lv,gap⟩ := gaps (max M L) K
  obtain ⟨z,x,cz,cx,top,bottom,pair⟩ := work n (by omega) 2 a (by decide) (by decide)
  obtain ⟨w,y,cw,cy,top',bottom',pair'⟩ := work n (by omega) 2 b (by decide) (by decide)
  have early : min |a| |b| ≤ min |z| |w| :=
    min_le_min (top a (by simp) ea) (top' b (by simp) eb)
  have small (r t : ℤ) (rule : ∀ j : ℤ, 2 ∣ j-r → |j| < |t| → f.symm j ≤ n) :
      |t| ≤ max |u| |v| := by
    by_contra! big
    rcases (show 2 ∣ u-r ∨ 2 ∣ v-r by omega) with h|h
    · exact lu.not_ge (rule u h ((le_max_left _ _).trans_lt big))
    · exact lv.not_ge (rule v h ((le_max_right _ _).trans_lt big))
  have late := max_le (small a x bottom) (small b y bottom')
  refine ⟨n,z,w,x,y,by omega,by omega,by omega,?_,?_⟩
  · exact lt_of_le_of_lt (add_le_add_left
      (mul_le_mul_of_nonneg_left late (Nat.cast_nonneg P)) _)
      (gap.trans_le (mul_le_mul_of_nonneg_left early (Nat.cast_nonneg Q)))
  · intro i hi
    exact ⟨pair i hi,pair' i hi⟩

/-- Under a missing gap, any prescribed odd step residue is realized
by a five-term progression alternating across the synchronized cut. -/
theorem alternating_five_at_common_scale {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ m M : ℕ, 0 < m → ∃ n : ℕ, M < n ∧
      ∀ b₀ : ℤ, b₀%2 ≠ a%2 → ∃ b : ℤ, 4*(m : ℤ) ∣ b-b₀ ∧ n < f.symm b ∧
        ∀ s : ℤ, s%2 = 1 → ∃ d : ℤ, 2*(m : ℤ) ∣ d-s ∧ d%2 = 1 ∧
          f.symm (b-d) ≤ n ∧ f.symm (b+d) ≤ n ∧ n < f.symm (b+2*d) ∧
          f.symm (b+3*d) ≤ n := by
  obtain ⟨a,cut⟩ := common_scale_cut hno hQ hPQ miss
  refine ⟨a,?_⟩
  intro m M hm
  obtain ⟨n,R,hn,hr,full,_,late⟩ := cut (2*m) 2 0 M (by omega) (by decide)
  norm_num at full late
  rw [show (2 : ℤ)*(2*m) = 4*m by ring] at late
  refine ⟨n,hn,?_⟩
  intro b₀ hb
  obtain ⟨b,cb,_,sb,lb,_⟩ := late b₀ hb
  refine ⟨b,cb,lb,?_⟩
  intro s hs
  have par : 2 ∣ b-b₀ := dvd_trans (by exact ⟨2*(m : ℤ),by ring⟩) cb
  obtain ⟨c,cc,_,sc,lc,_⟩ := late (b+2*s) (by omega)
  obtain ⟨k,hk⟩ := cc
  let d := s+2*m*k
  have eq : c = b+2*d := by unfold d; linarith
  have odd : d%2 = 1 := by unfold d; rw [mul_assoc]; omega
  rw [abs_eq_max_neg] at sb sc
  refine ⟨d,⟨k,by unfold d; ring⟩,odd,full _ (by omega) ?_,full _ (by omega) ?_,
    by rwa [← eq],full _ (by omega) ?_⟩ <;> rw [abs_eq_max_neg] <;> omega

end Erdos195
