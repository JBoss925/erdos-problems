module

public import Erdos195.ExtraPair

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

/-- In any avoiding listing with reflection, arbitrarily late consecutive
even markers must exhibit arbitrarily deep holes or arbitrarily large
outward jumps. There is no restriction on drift of the even centers. -/
theorem reflected_hole_or_jump {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    (reflect : ReflectOdds f) (N : ℕ) :
    ∃ b c : ℤ, b%2 = 0 ∧ c%2 = 0 ∧ N < f.symm b ∧ f.symm b < f.symm c ∧
      (∀ t : ℤ, t%2 = 0 → f.symm b < f.symm t → f.symm c ≤ f.symm t) ∧
      (DeepOddHole f b N ∨ OddSpanJump f b c N) := by
  classical
  obtain ⟨a,l⟩ := late_even_marker f (N + f.symm 1 + f.symm (2*N+1))
  obtain ⟨d,p,bound,e,h,u,v⟩ := reflected_extreme_reversal avoid reflect a
    ⟨1,by decide,by omega⟩
  have one := bound 1 (by decide) (by omega)
  have two := bound (2*N+1) (by omega) (by omega)
  have big : N ≤ d.natAbs := by omega
  let w := 2*a+5*d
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
  refine ⟨b,c,eb,ec,by omega,bw.trans wc,?_,?_⟩
  · intro t et bt
    have wt : f.symm w < f.symm t := by
      have ne := f.symm.injective.ne (show w ≠ t by unfold w; omega)
      have := fun lt => last t ((mem t).mpr ⟨lt,et⟩)
      omega
    unfold c
    rw [Equiv.symm_apply_apply]
    exact Nat.find_min' next ⟨wt,by rw [Equiv.apply_symm_apply]; exact et⟩
  · have before := h.trans_le ab
    have after := bw.trans v
    by_cases hole : DeepOddHole f b N
    · exact Or.inl hole
    refine Or.inr ⟨w,by unfold w; omega,bw,wc,?_⟩
    rcases lt_or_ge d 0 with neg|pos
    · right
      intro x ox xx
      by_contra! no
      unfold w at no
      exact hole ⟨x,2*a+3*d,2*a+d,ox,by omega,by omega,xx,before,after,by omega,by omega⟩
    · left
      intro x ox xx
      by_contra! no
      unfold w at no
      exact hole ⟨2*a+d,2*a+3*d,x,by omega,by omega,ox,before,xx,after,by omega,by omega⟩

end Erdos195
