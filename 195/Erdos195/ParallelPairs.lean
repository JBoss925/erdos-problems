module

public import Erdos195.ParallelAnchors
public import Erdos195.Record65
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- The finite record certificate needs only the 325 forward comparisons
at the anchor, so it applies separately at each of the parallel anchors. -/
private theorem anchor_pair {g : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP g 4)
    {m : ℤ} (hm : 0 < m) (y : ℤ)
    (hr : ∀ j : ℤ, 1 ≤ j → j ≤ 325 → g.symm y < g.symm (y+j*m)) :
    ∃ a b : ℤ, |a| ≤ 390 ∧ |b| ≤ 390 ∧ 4*|a| < |b| ∧
      g.symm (m*b+(y-65*m)) < g.symm (m*a+(y-65*m)) := by
  obtain ⟨f,hf,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hm.ne' (y-65*m)
  by_contra hn
  apply Record65.finite_contradiction hf (by norm_num : (4 : ℝ) < 389 / 97)
  · intro a b hw h
    have gap : 4*|a| < |b| := by exact_mod_cast h
    have hne : a ≠ b := by
      intro he
      rw [he] at gap
      have := abs_nonneg b
      omega
    rcases lt_or_gt_of_ne (f.symm.injective.ne hne) with hab | hba
    · exact hab
    exact (hn ⟨a,b,hw.1,hw.2,gap,(iso b a).mp hba⟩).elim
  · intro z hz hz'
    apply (iso 65 z).mpr
    rw [show m*65+(y-65*m) = y by ring,show m*z+(y-65*m) = y+(z-65)*m by ring]
    exact hr _ (by omega) (by omega)

/-- An integral gap in the grid coordinates absorbs the errors from two
possibly different translations. -/
private theorem mixed_pair_gap {a b u v t E M : ℤ}
    (hab : 4*|a| < |b|) (ht : 0 < t) (ht' : 5*E+M < t)
    (hu : |u| ≤ E) (hv : |v| ≤ E) :
    4*|t*a+u|+M < |t*b+v| := by
  have ha := abs_add_le (t*a) u
  have hb := abs_sub (t*b+v) v
  rw [abs_mul,abs_of_pos ht] at ha
  rw [add_sub_cancel_right,abs_mul,abs_of_pos ht] at hb
  linarith [mul_le_mul_of_nonneg_left (show 4*|a|+1 ≤ |b| by omega) ht.le]

/-- In every residue class, arbitrarily late parallel progressions of
inversions have a common positive step bounded in terms of the length
and modulus alone. Every outer magnitude beats four times every inner
magnitude, even with arbitrary slack. -/
theorem parallel_pairs (k : ℕ) (hk : 0 < k) :
    ∃ D : ℤ, ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ q r : ℤ, 0 < q → ∀ N : ℕ, ∀ K : ℤ, ∃ u v d : ℤ,
        0 < d ∧ d ≤ q*D ∧ q ∣ u-r ∧ q ∣ v-r ∧ q ∣ d ∧
        (∀ i : ℕ, i < k → N < f.symm (v+i*d) ∧ f.symm (v+i*d) < f.symm (u+i*d)) ∧
        ∀ i j : ℕ, i < k → j < k → 4*|u+i*d|+K < |v+j*d| := by
  classical
  obtain ⟨L,hL⟩ := van_der_waerden k hk (781*781) (by decide)
  have hL0 : 0 < L := by
    obtain ⟨_,_,_,hl,_⟩ := hL (fun _ => 0)
    omega
  obtain ⟨W,hw,hW⟩ := parallel_anchors L hL0
  let D : ℤ := 65*W+65
  have hd0 : 0 < D := by unfold D; omega
  refine ⟨D,?_⟩
  intro f hno q r hq N K
  let R : ℕ := (Finset.range (N+1)).sup (fun i => (f i).natAbs)
  let M := max K (R : ℤ)
  have hM : 0 ≤ M := le_trans (Int.natCast_nonneg _) (le_max_right _ _)
  have late (z : ℤ) (hz : M < |z|) : N < f.symm z := by
    by_contra! h
    have he : (f (f.symm z)).natAbs ≤ (Finset.range (N+1)).sup (fun i => (f i).natAbs) :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at he
    rw [← Int.natCast_natAbs] at hz
    unfold M R at hz
    omega
  let E := q*D+|r|
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨g,hg,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hq.ne' r
  obtain ⟨x,d,m,hx,hd,hm,anchors⟩ :=
    hW g (100000*W + 65*(5*E+M+1)) (by omega)
  let y (i : ℕ) := x+i*d
  let z (i : ℕ) := y i-65*m
  have ht : 5*E+M < q*m := by
    have h := (anchors 0 hL0).1
    simp only [Nat.cast_zero,zero_mul,add_zero] at h
    have h1 : 5*E+M < m := by omega
    exact h1.trans_le (by nlinarith)
  have bounds (i : ℕ) (hi : i < L) : 0 ≤ z i ∧ z i ≤ D := by
    obtain ⟨lo,up,_⟩ := anchors i hi
    unfold z y D
    omega
  have err (i : ℕ) (hi : i < L) : |q*z i+r| ≤ E := by
    obtain ⟨lo,up⟩ := bounds i hi
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos hq,abs_of_nonneg lo]
    exact add_le_add (mul_le_mul_of_nonneg_left up hq.le) le_rfl
  -- Color each anchor by one violating pair. Repeating this color
  -- fixes both grid coefficients, while the anchors continue to move.
  choose a b ha hb hab hinv using fun i : ℕ =>
    anchor_pair hg hm (y (i%L)) (anchors _ (Nat.mod_lt i hL0)).2.2
  let c (i : ℕ) : Fin (781*781) :=
    ⟨(a i+390).toNat * 781 + (b i+390).toNat, by
      have := abs_le.mp (ha i)
      have := abs_le.mp (hb i)
      omega⟩
  obtain ⟨s,e,he,hs,hc⟩ := hL c
  let idx (i : ℕ) := s+i*e
  have idxlt (i : ℕ) (hi : i ≤ k) : idx i < L := by unfold idx; nlinarith
  let p (i : ℕ) (w : ℤ) := q*(m*w+z i)+r
  have inv (i : ℕ) (hi : i < k) :
      f.symm (p (idx i) (b s)) < f.symm (p (idx i) (a s)) := by
    have heq := congrArg Fin.val (hc i hi)
    change (a (idx i)+390).toNat * 781 + (b (idx i)+390).toNat =
      (a s+390).toNat * 781 + (b s+390).toNat at heq
    have ha₁ := abs_le.mp (ha s)
    have hb₁ := abs_le.mp (hb s)
    have ha₂ := abs_le.mp (ha (idx i))
    have hb₂ := abs_le.mp (hb (idx i))
    have ea : a (idx i) = a s := by omega
    have eb : b (idx i) = b s := by omega
    have h := hinv (idx i)
    rw [ea,eb,Nat.mod_eq_of_lt (idxlt i hi.le)] at h
    exact (iso _ _).mp h
  let step := q*((e : ℤ)*d)
  have hstep : 0 < step := by unfold step; positivity
  have hbound : step ≤ q*D := by
    apply mul_le_mul_of_nonneg_left _ hq.le
    have h1 := (bounds (idx 1) (idxlt _ hk)).2
    have h0 := (bounds (idx 0) (idxlt _ (Nat.zero_le k))).1
    rw [show z (idx 1) = z (idx 0)+(e : ℤ)*d by unfold z y idx; push_cast; ring] at h1
    omega
  have expand (w : ℤ) (i : ℕ) : p s w+i*step = p (idx i) w := by
    unfold p step z y idx
    push_cast
    ring
  have gap (i j : ℕ) (hi : i < k) (hj : j < k) :
      4*|p (idx i) (a s)|+M < |p (idx j) (b s)| := by
    have h := mixed_pair_gap (hab s) (mul_pos hq hm) ht
      (err _ (idxlt i hi.le)) (err _ (idxlt j hj.le))
    simpa only [p,mul_add,← mul_assoc,← add_assoc] using h
  refine ⟨p s (a s),p s (b s),step,hstep,hbound,?_,?_,dvd_mul_right _ _,?_,?_⟩
  · unfold p; rw [add_sub_cancel_right]; exact dvd_mul_right _ _
  · unfold p; rw [add_sub_cancel_right]; exact dvd_mul_right _ _
  · intro i hi
    rw [expand,expand]
    refine ⟨late _ ?_,inv i hi⟩
    linarith [gap i i hi hi,abs_nonneg (p (idx i) (a s))]
  · intro i j hi hj
    rw [expand,expand]
    exact lt_of_le_of_lt (add_le_add le_rfl (le_max_left _ _)) (gap i j hi hj)

end Erdos195
