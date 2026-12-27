module

public import Erdos195.BitOrder

@[expose] public section
namespace Erdos195

/-- Put an arbitrary set first in reverse binary order, followed by its
complement in forward binary order. -/
def bitCut (S : Set ℤ) (x y : ℤ) : Prop :=
  (x ∈ S ∧ y ∉ S) ∨ (x ∈ S ∧ y ∈ S ∧ lt2IntDual y x) ∨
    (x ∉ S ∧ y ∉ S ∧ lt2IntDual x y)

theorem bitCut_strict_of_dual (ord : StrictZOrder lt2IntDual) (S : Set ℤ) :
    StrictZOrder (bitCut S) := by
  constructor
  · intro x
    have := ord.irrefl x
    unfold bitCut
    tauto
  · intro x y z
    have := ord.trans x y z
    have := ord.trans z y x
    unfold bitCut
    grind only
  · intro x y
    have := ord.trichot x y
    unfold bitCut
    grind only

/-- The cut need not be a finite interval. The only split with fewer
than three terms on each side is blocked by the reversed comparison. -/
theorem bitCut_avoids (S : Set ℤ) : OrderAvoidsFour (bitCut S) := by
  intro a b h l r
  have ne : b-a ≠ 0 := by
    intro eq
    obtain rfl : b = a := by omega
    have no : ¬ lt2IntDual b b := fun x => x.1 rfl
    unfold bitCut at h
    tauto
  have u := lt2IntColex_no_3AP a (b-a) ne
  have v := lt2IntDual_no_3AP b (b-a) ne
  have w := lt2IntColex_not_and_dual_4AP a (b-a) ne
  rw [show a+(b-a) = b by omega, show a+2*(b-a) = 2*b-a by omega] at u w
  rw [show a+3*(b-a) = 3*b-2*a by omega] at w
  rw [show b+(b-a) = 2*b-a by omega, show b+2*(b-a) = 3*b-2*a by omega] at v
  unfold lt2IntColex at u w
  unfold bitCut at h l r
  grind only

/-- Realize exactly S as the part with finite predecessors, whenever
S tends to zero 2-adically without containing zero. -/
theorem bitCut_exact {S : Set ℤ} (inf : S.Infinite) (nz : 0 ∉ S)
    (thin : ∀ n : ℕ, {x ∈ S | ¬ (2 : ℤ)^n ∣ x}.Finite) :
    StrictZOrder (bitCut S) ∧ OrderAvoidsFour (bitCut S) ∧
      ∀ x : ℤ, {y : ℤ | bitCut S y x}.Finite ↔ x ∈ S := by
  refine ⟨bitCut_strict_of_dual lt2IntDual_strict S,bitCut_avoids S,?_⟩
  intro x
  constructor
  · intro fin
    by_contra miss
    exact inf (fin.subset fun y hy => Or.inl ⟨hy,miss⟩)
  · intro hx
    have ne : x ≠ 0 := fun eq => nz (eq ▸ hx)
    apply (thin (padicValInt 2 x + 1)).subset
    intro y hy
    rcases hy with h|h|h
    · exact False.elim (h.2 hx)
    · refine ⟨h.1,fun dvd => ?_⟩
      exact lt2IntDual_strict.irrefl x
        (lt2IntDual_strict.trans x y x h.2.2 (lt2IntColex_of_dvd ne dvd))
    · exact False.elim (h.2.1 hx)

/-- Arbitrarily many prescribed points can be included in an infinite
initial segment of type ω. No single order is claimed to work for all F. -/
theorem infinite_cut_cover {F : Set ℤ} (fin : F.Finite) :
    ∃ (r : ℤ → ℤ → Prop) (c : ℤ), StrictZOrder r ∧ OrderAvoidsFour r ∧
      c ∉ F ∧ ∀ x : ℤ, {y : ℤ | r y x}.Finite ↔
        x ∈ F ∨ ∃ n : ℕ, x = c + 2^n := by
  obtain ⟨c,hc⟩ := fin.exists_notMem
  let T := (fun x => x-c) '' F
  let P := fun n : ℕ => (2 : ℤ)^n
  let S := T ∪ Set.range P
  have inf : S.Infinite := (Set.infinite_range_of_injective
    (pow_right_strictMono₀ (show (1 : ℤ) < 2 by decide)).injective).mono Set.subset_union_right
  have nz : 0 ∉ S := by
    rintro (⟨x,hx,e⟩|⟨n,e⟩)
    · exact hc ((show x = c by dsimp only at e; omega) ▸ hx)
    · exact (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0)) e
  have thin (n : ℕ) : {x ∈ S | ¬ (2 : ℤ)^n ∣ x}.Finite := by
    apply ((fin.image (fun x => x-c)).union ((Set.finite_Iio n).image P)).subset
    rintro x ⟨h,bad⟩
    rcases h with h|⟨k,rfl⟩
    · exact .inl h
    · exact .inr ⟨k,lt_of_not_ge (fun le => bad (pow_dvd_pow _ le)),rfl⟩
  obtain ⟨ord,free,iff⟩ := bitCut_exact inf nz thin
  refine ⟨fun x y => bitCut S (-c+1*x) (-c+1*y),c,ord.affine (-c) 1 (by decide),
    free.affine (-c) 1,hc,?_⟩
  intro x
  have eq : {y : ℤ | bitCut S (-c+1*y) (-c+1*x)} =
      (fun z => z+c) '' {z : ℤ | bitCut S z (-c+1*x)} := by
    ext y
    constructor
    · exact fun h => ⟨-c+1*y,h,by dsimp only; omega⟩
    · rintro ⟨z,h,rfl⟩
      simpa only [Set.mem_ofPred_eq,one_mul,show -c+(z+c) = z by omega] using h
  rw [eq,Set.finite_image_iff (fun _ _ _ _ e => add_right_cancel e),iff]
  change (-c+1*x ∈ T ∨ -c+1*x ∈ Set.range P) ↔ _
  constructor
  · rintro (⟨y,hy,e⟩|⟨n,e⟩)
    · exact .inl ((show y = x by dsimp only at e; omega) ▸ hy)
    · unfold P at e
      exact .inr ⟨n,by omega⟩
  · rintro (h|⟨n,e⟩)
    · exact .inl ⟨x,h,by dsimp only; omega⟩
    · exact .inr ⟨n,by unfold P; omega⟩

end Erdos195
