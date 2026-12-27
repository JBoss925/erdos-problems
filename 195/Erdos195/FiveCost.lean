module

public import Erdos195.TripleScale
public import Erdos195.PairFive

@[expose] public section
namespace Erdos195

/-- Fourth terms paid for at 3k have magnitude at most 5k. This leaves
the entire far count at 3k available for the next scale. -/
theorem five_offset_cost {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (k : ℕ) :
    6*k + 5*(k-4-3*k/5) + (farCover f (3*k)).card ≤
      rankGrowth f (3*k) + 2*(farCover f k).card := by
  obtain ⟨t,u,⟨c,it⟩,iu,h⟩ := pair_family_five hno k
  let I := Finset.range (5*(k-4-3*k/5))
  let P := fun i => t i ∈ farCover f k
  let A := I.filter P
  let D := I.filter (fun i => ¬ P i)
  have small : A.card ≤ 2*(farCover f k).card := by
    have sub : A.image (fun i => (t i,c i)) ⊆ (farCover f k) ×ˢ (Finset.univ : Finset Bool) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2,Finset.mem_univ _⟩
    have size := Finset.card_le_card sub
    rw [Finset.card_image_iff.mpr (show Set.InjOn (fun i => (t i,c i)) ↑A from
      it.mono (fun _ hi => (Finset.mem_filter.mp hi).1)),Finset.card_product,
      show (Finset.univ : Finset Bool).card = 2 by decide] at size
    omega
  have large (x : ℤ) (hx : x ∈ D.image u) :
      3*k < x.natAbs ∧ x.natAbs ≤ 5*k ∧ f.symm x ≤ rankGrowth f (3*k) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨mem,out⟩ := Finset.mem_filter.mp hi
    obtain ⟨ht,lo,up,e⟩ := h i mem
    exact ⟨lo,up,e.resolve_left (fun le => out ((far_mem f k _).mpr ⟨le,ht⟩))⟩
  have dis : Disjoint (D.image u) (farCover f (3*k)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have := (large x hx).2.1
    have := ((far_mem f _ x).mp hy).2
    omega
  have big := cover_extra f (3*k) (D.image u ∪ farCover f (3*k)) id
    Function.injective_id (by
      intro x hx
      change 3*k < x.natAbs ∧ f.symm x ≤ _
      rcases Finset.mem_union.mp hx with hu|hf
      · exact ⟨(large x hu).1,(large x hu).2.2⟩
      obtain ⟨le,far⟩ := (far_mem f _ x).mp hf
      exact ⟨by omega,le⟩)
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_iff.mpr
    (show Set.InjOn u ↑D from iu.mono (fun _ hi => (Finset.mem_filter.mp hi).1))] at big
  have count : A.card + D.card = 5*(k-4-3*k/5) :=
    (Finset.card_filter_add_card_filter_not (s := I) P).trans (Finset.card_range _)
  omega

/-- On every tail the normalized cost at a tripled argument can be
arbitrarily close to, or larger than, the starting normalized cost.
Minimize an integer approximation so no boundedness hypothesis is needed. -/
theorem triple_normalized (S : ℕ → ℕ) (N D : ℕ) :
    ∃ m ≥ N, 3*(D*S m) ≤ D*S (3*m) + 3*m := by
  classical
  have ex : ∃ n, ∃ k ≥ N+1, D*S k / k = n := ⟨_,N+1,le_rfl,rfl⟩
  obtain ⟨m,hm,eq⟩ := Nat.find_spec ex
  have step : Nat.find ex ≤ D*S (3*m) / (3*m) :=
    Nat.find_min' ex ⟨3*m,by omega,rfl⟩
  have lo := (Nat.le_div_iff_mul_le (by omega : 0 < 3*m)).mp step
  have hi := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp
    (show D*S m / m < Nat.find ex + 1 by omega)
  rw [Nat.add_mul,one_mul] at hi
  rw [← Nat.mul_assoc, Nat.mul_comm _ 3, Nat.mul_assoc] at lo
  exact ⟨m,by omega,by omega⟩

/-- A weighted three-radius inequality valid without a growth assumption. -/
theorem weighted_cover_cost {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N : ℕ} (bands : ∀ m ≥ N, 216*m ≤ rankGrowth f (75*m) +
      2*(farCover f (30*m)).card + 2*(farCover f (36*m)).card + 36)
    (D : ℕ) :
    ∃ m ≥ N, D*(1272*m) ≤ D*(rankGrowth f (75*m) + 2*rankGrowth f (90*m) +
      2*rankGrowth f (108*m) + 116) + 3*m := by
  let S := fun m => 2*(farCover f (30*m)).card + 2*(farCover f (36*m)).card
  obtain ⟨m,hm,h⟩ := triple_normalized S N D
  have a := five_offset_cost hno (30*m)
  have b := five_offset_cost hno (36*m)
  rw [show 3*(30*m) = 90*m by omega] at a
  rw [show 3*(36*m) = 108*m by omega] at b
  have sum : 1272*m + S (3*m) ≤ rankGrowth f (75*m) + 2*rankGrowth f (90*m) +
      2*rankGrowth f (108*m) + 116 + 3*S m := by
    have := bands m hm
    unfold S
    rw [show 30*(3*m) = 90*m by omega, show 36*(3*m) = 108*m by omega]
    omega
  have scale := Nat.mul_le_mul_left D sum
  rw [Nat.mul_add, Nat.mul_add D (_ + 116), ← Nat.mul_assoc D 3,
    Nat.mul_comm D 3, Nat.mul_assoc 3 D] at scale
  exact ⟨m,hm,by omega⟩

end Erdos195
