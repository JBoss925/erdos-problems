module

public import Erdos195.ExtraPair
public import Erdos195.ReflectedCover

@[expose] public section
namespace Erdos195

/-- The odd extremes of a reflected cut force an inversion at radii
five and three times the original radius, on one of the two sides. -/
theorem reflected_extreme_reversal {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    (reflect : ReflectOdds f) (a : ℤ) (seed : ∃ x : ℤ, x%2 = 1 ∧ f.symm x < f.symm (2*a)) :
    ∃ d : ℤ, d%2 = 1 ∧ (∀ x : ℤ, x%2 = 1 → f.symm x < f.symm (2*a) →
      (x-2*a).natAbs ≤ d.natAbs) ∧
      f.symm (2*a-d) < f.symm (2*a+d) ∧ f.symm (2*a+d) < f.symm (2*a) ∧
      f.symm (2*a) < f.symm (2*a+5*d) ∧ f.symm (2*a+5*d) < f.symm (2*a+3*d) := by
  let S := ((Finset.range (f.symm (2*a))).image f).filter fun x => x%2 = 1
  have mem (x : ℤ) : x ∈ S ↔ f.symm x < f.symm (2*a) ∧ x%2 = 1 := by
    simp [S,Finset.mem_image,← Equiv.eq_symm_apply]
  obtain ⟨t,o,l⟩ := seed
  obtain ⟨u,hu,top⟩ := S.exists_max_image (fun x => (x-2*a).natAbs)
    ⟨t,(mem t).mpr ⟨l,o⟩⟩
  obtain ⟨early,odd⟩ := (mem u).mp hu
  have other := reflect a u odd early
  obtain ⟨d,p,q,e,b⟩ : ∃ d : ℤ, d%2 = 1 ∧ d.natAbs = (u-2*a).natAbs ∧
      f.symm (2*a-d) < f.symm (2*a+d) ∧ f.symm (2*a+d) < f.symm (2*a) := by
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show u ≠ 4*a-u by omega)) with h|h
    · refine ⟨2*a-u,by omega,by omega,?_,?_⟩ <;>
        simp only [show 2*a-(2*a-u) = u by omega,show 2*a+(2*a-u) = 4*a-u by omega] <;> assumption
    · refine ⟨u-2*a,by omega,rfl,?_,?_⟩ <;>
        simp only [show 2*a-(u-2*a) = 4*a-u by omega,show 2*a+(u-2*a) = u by omega] <;> assumption
  have bound (x : ℤ) (hx : x%2 = 1) (ex : f.symm x < f.symm (2*a)) :
      (x-2*a).natAbs ≤ d.natAbs := q.symm ▸ top x ((mem x).mpr ⟨ex,hx⟩)
  have late (x : ℤ) (hx : x%2 = 1) (g : d.natAbs < (x-2*a).natAbs) :
      f.symm (2*a) < f.symm x := by
    exact lt_of_le_of_ne (le_of_not_gt fun h => g.not_ge (bound x hx h)) (f.symm.injective.ne (by omega))
  have z := late (2*a+3*d) (by omega) (by omega)
  have w := closed_three_ap_law avoid e (b.trans z) (by omega)
  rw [show 2*(2*a+3*d)-(2*a+d) = 2*a+5*d by omega] at w
  exact ⟨d,p,bound,e,b,late _ (by omega) (by omega),w⟩

/-- An odd hole at least N away from two bracketing odd predecessors. -/
def DeepOddHole (f : ℕ ≃ ℤ) (b : ℤ) (N : ℕ) : Prop :=
  ∃ x y z : ℤ, x%2 = 1 ∧ y%2 = 1 ∧ z%2 = 1 ∧
    f.symm x < f.symm b ∧ f.symm z < f.symm b ∧ f.symm b < f.symm y ∧
    x+N ≤ y ∧ y+N ≤ z

/-- A new odd point outside the previous odd span by at least N. -/
def OddSpanJump (f : ℕ ≃ ℤ) (b c : ℤ) (N : ℕ) : Prop :=
  ∃ w : ℤ, w%2 = 1 ∧ f.symm b < f.symm w ∧ f.symm w < f.symm c ∧
    ((∀ x : ℤ, x%2 = 1 → f.symm x < f.symm b → x+N ≤ w) ∨
     (∀ x : ℤ, x%2 = 1 → f.symm x < f.symm b → w+N ≤ x))

private theorem late_even_marker (f : ℕ ≃ ℤ) (N : ℕ) : ∃ a : ℤ, N < f.symm (2*a) := by
  by_contra! small
  apply Set.infinite_range_of_injective (f := fun a : ℤ => f.symm (2*a))
    (fun _ _ eq => by have := f.symm.injective eq; omega)
  exact (Set.finite_Iic N).subset (by rintro _ ⟨a,rfl⟩; exact small a)

private theorem first_odd_above (f : ℕ ≃ ℤ) (L : ℤ) :
    ∃ v : ℤ, v%2 = 1 ∧ L < v ∧ ∀ z : ℤ, z%2 = 1 → L < z → f.symm v ≤ f.symm z := by
  classical
  have ex : ∃ i : ℕ, f i % 2 = 1 ∧ L < f i := by
    refine ⟨f.symm (2*|L|+1),?_⟩
    rw [Equiv.apply_symm_apply]
    have := le_abs_self L
    have := abs_nonneg L
    omega
  refine ⟨f (Nat.find ex),(Nat.find_spec ex).1,(Nat.find_spec ex).2,?_⟩
  intro z odd large
  rw [Equiv.symm_apply_apply]
  exact Nat.find_min' ex (by rw [Equiv.apply_symm_apply]; exact ⟨odd,large⟩)

/-- No symmetry is required. A whole interval of odd values remains
unseen at b. Either all of it lies far inside the old span, or a single
new odd value extends the right edge by at least a third of v. -/
theorem odd_block_or_jump {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4) (N : ℕ) :
    ∃ b c v : ℤ, b%2 = 0 ∧ c%2 = 0 ∧ N < f.symm b ∧ f.symm b < f.symm c ∧
      (∀ t : ℤ, t%2 = 0 → f.symm b < f.symm t → f.symm c ≤ f.symm t) ∧
      12*(N:ℤ)+12 < v ∧
      (∀ y : ℤ, y%2 = 1 → 2*v-N ≤ y → y ≤ 2*v+N → f.symm b < f.symm y) ∧
      ((f.symm 1 < f.symm b ∧ ∃ z : ℤ, z%2 = 1 ∧ f.symm z < f.symm b ∧ 5*v ≤ 2*z) ∨
       ∃ w : ℤ, w%2 = 1 ∧ f.symm b < f.symm w ∧ f.symm w < f.symm c ∧
         ∀ x : ℤ, x%2 = 1 → f.symm x < f.symm b → 3*x+v ≤ 3*w) := by
  classical
  obtain ⟨a,l⟩ := late_even_marker f (N + f.symm 1)
  obtain ⟨R,far⟩ := escape_prefix f (f.symm (2*a) + rankGrowth f N)
  obtain ⟨v,vo,vl,record⟩ := first_odd_above f (R+12*(N:ℤ)+12)
  have late := far v (by have := le_abs_self v; omega)
  obtain ⟨w,wo,wl,first⟩ := first_odd_above f (3*v-2*N-1)
  have vw := lt_of_le_of_ne (record w wo (by omega)) (f.symm.injective.ne (by omega))
  have u : f.symm (2*a) < f.symm w := by omega
  have missed (y : ℤ) (oy : y%2 = 1) (lo : 2*v-N ≤ y) (hi : y ≤ 2*v+N) :
      f.symm w < f.symm y := by
    have early := le_rankGrowth_of_mem_Icc f (r := N) (x := 2*v-y) (by omega)
    have vy := lt_of_le_of_ne (record y oy (by omega)) (f.symm.injective.ne (by omega))
    have rev := closed_three_ap_law avoid (show f.symm (2*v-y) < f.symm v by omega) vy (by omega)
    exact lt_of_le_of_lt (first (2*y-v) (by omega) (by omega)) rev
  let S := ((Finset.range (f.symm w)).image f).filter fun t => t%2 = 0
  have mem (t : ℤ) : t ∈ S ↔ f.symm t < f.symm w ∧ t%2 = 0 := by
    simp [S,Finset.mem_image,← Equiv.eq_symm_apply]
  have ma := (mem (2*a)).mpr ⟨u,by omega⟩
  obtain ⟨b,hb,last⟩ := S.exists_max_image f.symm ⟨2*a,ma⟩
  have ab := last _ ma
  obtain ⟨bw,eb⟩ := (mem b).mp hb
  have next : ∃ n : ℕ, f.symm w < n ∧ f n % 2 = 0 := by
    obtain ⟨t,ht⟩ := late_even_marker f (f.symm w)
    exact ⟨f.symm (2*t),ht,by rw [Equiv.apply_symm_apply]; omega⟩
  let c := f (Nat.find next)
  obtain ⟨wc,ec⟩ : f.symm w < f.symm c ∧ c%2 = 0 := by
    unfold c
    rw [Equiv.symm_apply_apply]
    exact Nat.find_spec next
  refine ⟨b,c,v,eb,ec,by omega,bw.trans wc,?_,by omega,fun y o p q => bw.trans (missed y o p q),?_⟩
  · intro t et bt
    have wt : f.symm w < f.symm t := by
      have ne := f.symm.injective.ne (show w ≠ t by omega)
      have := fun lt => last t ((mem t).mpr ⟨lt,et⟩)
      omega
    unfold c
    rw [Equiv.symm_apply_apply]
    exact Nat.find_min' next ⟨wt,by rw [Equiv.apply_symm_apply]; exact et⟩
  · by_cases span : ∃ z : ℤ, z%2 = 1 ∧ f.symm z < f.symm b ∧ 5*v ≤ 2*z
    · exact Or.inl ⟨by omega,span⟩
    refine Or.inr ⟨w,wo,bw,wc,?_⟩
    intro x ox hx
    have small : 2*x < 5*v := lt_of_not_ge fun h => span ⟨x,ox,hx,h⟩
    omega

/-- Arbitrarily late consecutive even markers have a deep hole or a
large jump in every avoiding listing. -/
theorem hole_or_jump {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4) (N : ℕ) :
    ∃ b c : ℤ, b%2 = 0 ∧ c%2 = 0 ∧ N < f.symm b ∧ f.symm b < f.symm c ∧
      (∀ t : ℤ, t%2 = 0 → f.symm b < f.symm t → f.symm c ≤ f.symm t) ∧
      (DeepOddHole f b N ∨ OddSpanJump f b c N) := by
  obtain ⟨b,c,v,eb,ec,l,h,next,big,miss,alt⟩ := odd_block_or_jump avoid (N+1)
  refine ⟨b,c,eb,ec,by omega,h,next,?_⟩
  rcases alt with ⟨one,z,oz,hz,large⟩|⟨w,ow,p,q,far⟩
  · exact Or.inl ⟨1,2*v+1,z,by decide,by omega,oz,one,hz,
      miss _ (by omega) (by omega) (by omega),by omega,by omega⟩
  · refine Or.inr ⟨w,ow,p,q,Or.inl ?_⟩
    intro x ox hx
    have := far x ox hx
    omega

/-- In any avoiding listing with reflection, arbitrarily late consecutive
even markers must exhibit arbitrarily deep holes or arbitrarily large
outward jumps. There is no restriction on drift of the even centers. -/
theorem reflected_hole_or_jump {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    (_reflect : ReflectOdds f) (N : ℕ) :
    ∃ b c : ℤ, b%2 = 0 ∧ c%2 = 0 ∧ N < f.symm b ∧ f.symm b < f.symm c ∧
      (∀ t : ℤ, t%2 = 0 → f.symm b < f.symm t → f.symm c ≤ f.symm t) ∧
      (DeepOddHole f b N ∨ OddSpanJump f b c N) := by
  exact hole_or_jump avoid N

end Erdos195
