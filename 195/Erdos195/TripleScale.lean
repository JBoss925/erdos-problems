module

public import Erdos195.CoverCost
public import Erdos195.PairFamily
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos195

/-- Distant entries already present when the central interval is complete. -/
def farCover (f : ℕ ≃ ℤ) (k : ℕ) : Finset ℤ :=
  ((Finset.range (rankGrowth f k + 1)).image f).filter (fun x => 5*k < 3*x.natAbs)

private theorem far_mem (f : ℕ ≃ ℤ) (k : ℕ) (x : ℤ) :
    x ∈ farCover f k ↔ f.symm x ≤ rankGrowth f k ∧ 5*k < 3*x.natAbs := by
  simp [farCover, Finset.mem_image, ← Equiv.eq_symm_apply]

theorem far_cost (f : ℕ ≃ ℤ) (k : ℕ) :
    2*k + (farCover f k).card ≤ rankGrowth f k := by
  apply cover_extra f k _ id Function.injective_id
  intro x hx
  obtain ⟨le,far⟩ := (far_mem f k x).mp hx
  exact ⟨by change k < x.natAbs; omega,le⟩

/-- Fourth terms paid for at 3k have magnitude at most 5k. This leaves
the entire far count at 3k available for the next scale. -/
theorem triple_scale_cost {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (k : ℕ) :
    6*k + 3*(k-2-3*k/5) + (farCover f (3*k)).card ≤
      rankGrowth f (3*k) + (farCover f k).card := by
  obtain ⟨t,u,it,iu,h⟩ := pair_family hno k
  let I := Finset.range (3*(k-2-3*k/5))
  let P := fun i => t i ∈ farCover f k
  let A := I.filter P
  let D := I.filter (fun i => ¬ P i)
  have small : A.card ≤ (farCover f k).card := by
    rw [← Finset.card_image_iff.mpr (show Set.InjOn t ↑A from
      it.mono (fun _ hi => (Finset.mem_filter.mp hi).1))]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hi).2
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
  have count : A.card + D.card = 3*(k-2-3*k/5) :=
    (Finset.card_filter_add_card_filter_not (s := I) P).trans (Finset.card_range _)
  omega

/-- Every pair of deadlines at k and 3k must pay for the whole family. -/
theorem paired_deadlines {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (k : ℕ) :
    8*k + 3*(k-2-3*k/5) ≤ rankGrowth f k + rankGrowth f (3*k) := by
  have := far_cost f k
  have := triple_scale_cost hno k
  omega

/-- Minimize the far count on a tail so that the next scale cannot spend it down. -/
theorem cover_twelve_fifths {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (N : ℕ) :
    ∃ r ≥ N, 12*r ≤ 5*rankGrowth f r + 30 := by
  classical
  have ex : ∃ n, ∃ k ≥ N, (farCover f k).card = n := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨k,hk,eq⟩ := Nat.find_spec ex
  have step : Nat.find ex ≤ (farCover f (3*k)).card :=
    Nat.find_min' ex ⟨3*k,by omega,rfl⟩
  have := triple_scale_cost hno k
  exact ⟨3*k,by omega,by omega⟩

theorem finite_window_twelve_fifths {B : ℕ → ℕ} (hB : Monotone B)
    {a b : ℕ} (slope : 5*a < 12*b) (K : ℕ)
    (bound : ∀ r, b * B r ≤ a*r + K) : ∃ R, ¬ FitsWindow B R := by
  by_contra! h
  obtain ⟨f,hno,hf⟩ := (fits_all_iff hB).mp h
  obtain ⟨r,hr,cost⟩ := cover_twelve_fifths hno (5*K+30*b+1)
  have step := Nat.mul_le_mul_right r (show 5*a+1 ≤ 12*b by omega)
  linarith only [hr,step,Nat.mul_le_mul_left b cost,
    (Nat.mul_le_mul_left b (hf r)).trans (bound r)]

end Erdos195
