module

public import Erdos195.StrongSolidDouble
public import Erdos195.EverywhereSuperlinear
public import Erdos195.WideCenter
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

private theorem escape_prefix (f : ℕ ≃ ℤ) (N : ℕ) :
    ∃ R : ℕ, ∀ x : ℤ, (R : ℤ) < |x| → N < f.symm x := by
  let R := (Finset.range (N+1)).sup (fun i => (f i).natAbs)
  refine ⟨R, fun x hx => ?_⟩
  by_contra! h
  have he : (f (f.symm x)).natAbs ≤ R :=
    Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
  rw [Equiv.apply_symm_apply] at he
  rw [abs_eq_max_neg] at hx
  omega

/-- In coordinates on the leading parity the reflection is z ↦ d-z with d odd.
A missing gap bounds the entire earlier set by the first omitted radius. -/
private theorem reflected_bound (g : ℕ ≃ ℤ) (E : ℤ → Prop)
    (ord : ∀ z x, E z → ¬ E x → g.symm z < g.symm x)
    {d x : ℤ} (odd : d % 2 ≠ 0) (sym : ∀ z, E z → E (d-z)) (out : ¬ E x)
    {M H A R r : ℕ} (late : ∀ z : ℤ, (R : ℤ) < |z| → M < g.symm z)
    (miss : ¬ ∃ n, WeightedCrossGap g M H n A 1)
    (big : R + H + 1 ≤ r) (hd : |d| ≤ (r : ℤ)) (hx : |x| ≤ (r : ℤ)+1) :
    ∀ z, E z → |z| ≤ (((3*A+2)*r : ℕ) : ℤ) := by
  intro z hz
  by_contra! h
  push_cast at h
  have hh : (A : ℤ)*(3*r) + 2*r < |z| := by linarith
  have hw := sym z hz
  have hy : ¬ E (d-x) := fun e => out (by simpa using sym _ e)
  have h1 : |z| ≤ |d| + |d-z| := by simpa using abs_sub d (d-z)
  have h2 := abs_sub d x
  have h3 : (A : ℤ)*max |x| |d-x| ≤ (A : ℤ)*(3*r) :=
    mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h4 : 0 ≤ (A : ℤ)*(3*r) := by positivity
  apply miss
  refine ⟨max (g.symm z) (g.symm (d-z)), z, d-z, x, d-x, by omega, by omega,
    late _ (by omega), late _ (by omega), le_max_left _ _, le_max_right _ _,
    max_lt (ord _ _ hz out) (ord _ _ hw out), max_lt (ord _ _ hz hy) (ord _ _ hw hy), ?_⟩
  rw [Nat.cast_one, one_mul]
  omega

/-- A failed sub-root-two gap forces one child either to have joint gaps of
every integer factor, or to have finite liminf cover time divided by radius. -/
theorem reflected_cover_dichotomy {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ (a : ℤ) (g : ℕ ≃ ℤ), ¬ HasMonotoneAP g 4 ∧
      (∀ x y, g.symm x < g.symm y ↔ f.symm (2*x+a) < f.symm (2*y+a)) ∧
      ((∀ A M H, ∃ n, WeightedCrossGap g M H n A 1) ∨ ∃ C, FrequentlyLinearRank g C) := by
  classical
  obtain ⟨a, solid⟩ := strong_solid_prefix hno hQ hPQ miss
  obtain ⟨g, hg, iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno
    (by decide : (2 : ℤ) ≠ 0) a
  refine ⟨a, g, hg, iso, ?_⟩
  by_cases allGaps : ∀ A M H, ∃ n, WeightedCrossGap g M H n A 1
  · exact Or.inl allGaps
  push Not at allGaps
  obtain ⟨A,M,H,fail⟩ := allGaps
  obtain ⟨R,late⟩ := escape_prefix g M
  refine Or.inr ⟨↑(2*(3*A+2)+1 : ℕ), ?_⟩
  intro L
  obtain ⟨b,par,large,sym,full⟩ := solid 4 (4*(a.natAbs+R+H+L+1))
  let E := fun z : ℤ => f.symm (2*z+a) < f.symm b
  have ord : ∀ z x, E z → ¬ E x → g.symm z < g.symm x :=
    fun z x hz hx => (iso z x).mpr (hz.trans_le (le_of_not_gt hx))
  have refl : ∀ z, E z → E (b-a-z) := by
    intro z hz
    unfold E
    rw [show 2*(b-a-z)+a = 2*b-(2*z+a) by ring]
    exact sym _ (by omega) hz
  have ex : ∃ t : ℕ, ∃ x : ℤ, x.natAbs = t ∧ ¬ E x := by
    obtain ⟨D,hd⟩ := escape_prefix f (f.symm b)
    let z : ℤ := D + a.natAbs + 1
    refine ⟨z.natAbs,z,rfl,not_lt_of_ge (hd (2*z+a) ?_).le⟩
    unfold z
    rw [abs_eq_max_neg]
    omega
  obtain ⟨x,he,hx⟩ := Nat.find_spec ex
  have far : 4*|b| + ↑(4*(a.natAbs+R+H+L+1) : ℕ) < |2*x+a| := by
    by_contra! hh
    exact hx (full _ (by omega) (by simpa using hh))
  let r := Nat.find ex - 1
  rw [abs_eq_max_neg] at far large
  rw [abs_eq_max_neg] at far
  have big : R+H+L+1 ≤ r ∧ |b-a| ≤ (r : ℤ) ∧ |x| ≤ (r : ℤ)+1 := by
    simp only [r,abs_eq_max_neg]
    omega
  have bound := reflected_bound g E ord (d := b-a) (by omega) refl hx late
    (fun ⟨n,hn⟩ => fail n hn) (r := r) (by omega) big.2.1 big.2.2
  have cov : rankGrowth g r ≤ 2*((3*A+2)*r)+1 := by
    apply Finset.sup_le
    intro z hz
    have mem := Finset.mem_Icc.mp hz
    have ez : E z := by
      by_contra hn
      have := Nat.find_min' ex (m := z.natAbs) ⟨z,rfl,hn⟩
      unfold r at mem
      omega
    apply rank_le_of_prefix_abs_le
    intro w hw
    exact bound w (of_not_not fun hn => (ord z w ez hn).asymm hw)
  refine ⟨r, by omega, ?_⟩
  have hn : rankGrowth g r ≤ (2*(3*A+2)+1)*r := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  exact_mod_cast hn

/-- If a sub-root-two gap fails again anywhere inside the selected child,
that child separates at every integer factor. The descendant can be any
nonconstant affine restriction, including the identity. -/
theorem repeated_failure_forces_unbounded_gaps {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ (a : ℤ) (g : ℕ ≃ ℤ), ¬ HasMonotoneAP g 4 ∧
      (∀ x y, g.symm x < g.symm y ↔ f.symm (2*x+a) < f.symm (2*y+a)) ∧
      ∀ (h : ℕ ≃ ℤ) (m r : ℤ), m ≠ 0 →
      (∀ x y, h.symm x < h.symm y ↔ g.symm (m*x+r) < g.symm (m*y+r)) →
      ∀ U V S T : ℕ, 0 < V → U ^ 2 < 2 * V ^ 2 →
      (¬ ∃ n, WeightedCrossGap h S T n U V) →
      ∀ A M H, ∃ n, WeightedCrossGap g M H n A 1 := by
  obtain ⟨a,g,hg,iso,alt⟩ := reflected_cover_dichotomy hno hQ hPQ miss
  refine ⟨a,g,hg,iso,?_⟩
  intro h m r hm sub U V S T hv huv fail
  rcases alt with gaps | ⟨C,freq⟩
  · exact gaps
  have hh : ¬ HasMonotoneAP h 4 := by
    obtain ⟨h',hh',iso'⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hg hm r
    rw [hasMonotoneAP_equiv_iff_rank h (by decide)]
    rw [hasMonotoneAP_equiv_iff_rank h' (by decide)] at hh'
    rintro ⟨z,d,hd,step⟩
    exact hh' ⟨z,d,hd,fun j hj => (iso' _ _).mpr ((sub _ _).mp (step j hj))⟩
  exact (not_frequentlyLinearRank_of_no_crossGap hh hv huv fail _
    (frequentlyLinearRank_coset hm sub freq)).elim

/-- At the root or in one fixed parity, all sub-root-two gaps occur. -/
theorem root_or_child_all_gaps {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ (m a : ℤ) (g : ℕ ≃ ℤ), (m = 1 ∧ a = 0 ∨ m = 2) ∧ ¬ HasMonotoneAP g 4 ∧
      (∀ x y, g.symm x < g.symm y ↔ f.symm (m*x+a) < f.symm (m*y+a)) ∧
      ∀ P Q N K : ℕ, 0 < Q → P ^ 2 < 2 * Q ^ 2 →
        ∃ n, WeightedCrossGap g N K n P Q := by
  by_cases good : ∀ P Q N K : ℕ, 0 < Q → P ^ 2 < 2 * Q ^ 2 →
      ∃ n, WeightedCrossGap f N K n P Q
  · exact ⟨1,0,f,Or.inl ⟨rfl,rfl⟩,hno,by simp,good⟩
  push Not at good
  obtain ⟨P,Q,N,K,hQ,hPQ,fail⟩ := good
  have miss : ¬ ∃ n, WeightedCrossGap f N K n P Q := fun ⟨n,h⟩ => fail n h
  obtain ⟨a,g,hg,iso,alt⟩ := reflected_cover_dichotomy hno hQ hPQ miss
  refine ⟨2,a,g,Or.inr rfl,hg,iso,?_⟩
  intro U V S T hv huv
  rcases alt with gaps | ⟨C,freq⟩
  · obtain ⟨n,h⟩ := gaps U S T
    obtain ⟨u,v,x,y,hu,hx,hu',hv',iu,iv,ix,iy,ineq⟩ := h
    refine ⟨n,u,v,x,y,hu,hx,hu',hv',iu,iv,ix,iy,ineq.trans_le ?_⟩
    exact mul_le_mul_of_nonneg_right (by omega) (le_min (abs_nonneg _) (abs_nonneg _))
  · exact frequentlyLinearRank_forces_weighted_crossGap hg freq hv huv S T

end Erdos195
