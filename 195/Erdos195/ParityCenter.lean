module

public import Erdos195.PermanentLead
import Mathlib.Algebra.Order.Group.Abs

@[expose] public section

namespace Erdos195

/-- Without cross separation, every sufficiently large point b of the
trailing parity comes after all leading points through 10/11 of its
radius, up to slack. This applies even when b is not a record. -/
theorem parity_precedence {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a T : ℤ, K ≤ T ∧ ∀ b : ℤ, b%2 ≠ a%2 → T < |b| →
      ∀ x : ℤ, x%2 = a%2 → 11*|x|+K < 10*|b| → f.symm x < f.symm b := by
  classical
  obtain ⟨a,T,hT,lead⟩ := permanent_lead hno miss
  let R := max N (rankGrowth f 2)
  let M := (Finset.range (R+1)).sup (fun i => (f i).natAbs)
  let L := max T (max (K : ℤ) M)
  have large (z : ℤ) (hz : L < |z|) : R < f.symm z := by
    by_contra! h
    have hm : (f (f.symm z)).natAbs ≤ M :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm
    rw [← Int.natCast_natAbs] at hz
    unfold L at hz
    omega
  have late (z : ℤ) (hz : L < |z|) := (le_max_right N (rankGrowth f 2)).trans_lt (large z hz)
  have hN (z : ℤ) (hz : L < |z|) := (le_max_left N (rankGrowth f 2)).trans_lt (large z hz)
  have hL : T ≤ L ∧ K ≤ L := by unfold L; omega
  refine ⟨a,10*(L+10),by omega,?_⟩
  intro b hb big x hx size
  let S := (Finset.range (f.symm b+1)).filter fun i => f i % 2 = b%2
  have mem : f.symm b ∈ S := by simp [S]
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image S (fun j => |f j|) ⟨_,mem⟩
  have high : |b| ≤ |f i| := by simpa using top _ mem
  obtain ⟨hi,par⟩ := Finset.mem_filter.mp hi
  have ib : f.symm (f i) ≤ f.symm b := by simpa using Finset.mem_range.mp hi
  have recd (z : ℤ) (hz : z%2 = (f i)%2) (far : |f i| < |z|) : f.symm (f i) < f.symm z := by
    by_contra! h
    have hz' : f.symm z ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),by simpa using hz.trans par⟩
    exact far.not_ge (by simpa using top _ hz')
  obtain ⟨p,hp,pi,wide,_⟩ := lead (f i) (by omega) (by omega)
  obtain ⟨y,hy,sy,iy⟩ := parity_half hno late (by omega : 2*L+4 < |f i|) (f i)
    (by omega) (fun z hz h => recd z hz (by omega))
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show x ≠ b by omega)) with e|e
  · exact e
  exact (miss ⟨_,p,f i,x,y,by omega,by omega,hN _ (by omega),hN _ (by omega),
    pi.le,le_rfl,ib.trans_lt e,iy,by omega⟩).elim

/-- Far enough from b, reflection about b preserves the leading points
already listed. Otherwise the AP completion precedes the reflected
point, in violation of magnitude precedence. -/
theorem parity_reflection {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {K : ℕ} {a T : ℤ}
    (hT : K ≤ T)
    (order : ∀ b : ℤ, b%2 ≠ a%2 → T < |b| →
      ∀ x : ℤ, x%2 = a%2 → 11*|x|+K < 10*|b| → f.symm x < f.symm b)
    {b x : ℤ} (hb : b%2 ≠ a%2) (big : T < |b|) (hx : x%2 = a%2)
    (early : f.symm x < f.symm b) (far : 3*|b| ≤ 2*|x-b|) :
    f.symm (2*b-x) < f.symm b := by
  have bounds : T < |3*b-2*x| ∧ 11*|2*b-x|+K < 10*|3*b-2*x| := by
    simp only [abs_eq_max_neg] at big far ⊢
    omega
  have h := order (3*b-2*x) (by omega) bounds.1 (2*b-x) (by omega) bounds.2
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show 2*b-x ≠ b by omega)) with e|e
  · exact e
  rw [show 3*b-2*x = 2*(2*b-x)-b by omega] at h
  exact (lt_asymm h (closed_three_ap_law hno early e (by omega))).elim

/-- The extrema of the leading parity before b have midpoint exactly b. -/
def CenteredPrefix (f : ℕ ≃ ℤ) (a b : ℤ) : Prop :=
  ∃ l u : ℤ, l%2 = a%2 ∧ u%2 = a%2 ∧ f.symm l < f.symm b ∧ f.symm u < f.symm b ∧
    l+u = 2*b ∧ 3*|b| ≤ u-l ∧
    ∀ x : ℤ, x%2 = a%2 → f.symm x < f.symm b → l ≤ x ∧ x ≤ u

theorem centers_of_order {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {K : ℕ} {a T : ℤ}
    (hT : K ≤ T)
    (order : ∀ b : ℤ, b%2 ≠ a%2 → T < |b| →
      ∀ x : ℤ, x%2 = a%2 → 11*|x|+K < 10*|b| → f.symm x < f.symm b) :
    ∀ b : ℤ, b%2 ≠ a%2 → 10*(T+10) < |b| → CenteredPrefix f a b := by
  classical
  intro b hb big
  let w := -(2*b)/3
  let z := w + (a-w)%2
  have hz : z%2 = a%2 ∧ 11*|z|+K < 10*|b| ∧ 3*|b| ≤ 2*|z-b| := by
    unfold z w
    simp only [abs_eq_max_neg] at big ⊢
    omega
  let S := (Finset.range (f.symm b)).filter fun i => f i % 2 = a%2
  have mem (x : ℤ) (hx : x%2 = a%2) (e : f.symm x < f.symm b) : f.symm x ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e,by simpa using hx⟩
  have mz := mem z hz.1 (order b hb (by omega) z hz.1 hz.2.1)
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image S (fun j => |f j-b|) ⟨_,mz⟩
  obtain ⟨hi,par⟩ := Finset.mem_filter.mp hi
  have e : f.symm (f i) < f.symm b := by simpa using Finset.mem_range.mp hi
  have far : 3*|b| ≤ 2*|f i-b| := hz.2.2.trans (by
    have hh : |z-b| ≤ |f i-b| := by simpa using top _ mz
    omega)
  have reflected := parity_reflection hno hT order hb (by omega) par e far
  have bound (x : ℤ) (hx : x%2 = a%2) (ex : f.symm x < f.symm b) :
      |x-b| ≤ |f i-b| := by simpa using top _ (mem x hx ex)
  rcases le_or_gt b (f i) with h|h
  · rw [abs_of_nonneg (by omega : 0 ≤ f i-b)] at far
    refine ⟨2*b-f i,f i,by omega,par,reflected,e,by omega,by omega,?_⟩
    intro x hx ex
    have hh := bound x hx ex
    rw [abs_of_nonneg (by omega : 0 ≤ f i-b)] at hh
    rw [abs_eq_max_neg] at hh
    omega
  · rw [abs_of_neg (by omega : f i-b < 0)] at far
    refine ⟨f i,2*b-f i,par,by omega,e,reflected,by omega,by omega,?_⟩
    intro x hx ex
    have hh := bound x hx ex
    rw [abs_of_neg (by omega : f i-b < 0)] at hh
    rw [abs_eq_max_neg] at hh
    omega

theorem parity_centers {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a T : ℤ, 0 ≤ T ∧ ∀ b : ℤ, b%2 ≠ a%2 → T < |b| → CenteredPrefix f a b := by
  classical
  obtain ⟨a,T,hT,order⟩ := parity_precedence hno miss
  exact ⟨a,10*(T+10),by omega,centers_of_order hno hT order⟩

end Erdos195
