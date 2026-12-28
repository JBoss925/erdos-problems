module

public import Erdos195.RadialPair

@[expose] public section
namespace Erdos195

/-- A record among the odd values on the positive ray. -/
def OddRightRecord (f : ℕ ≃ ℤ) (v : ℤ) : Prop :=
  v%2 = 1 ∧ 0 < v ∧ ∀ x : ℤ, x%2 = 1 → v < x → f.symm v < f.symm x

/-- A descending comparison reached through a record. The anchor
may be any already visited point, including an earlier record. -/
theorem odd_record_cross {f : ℕ ≃ ℤ} (avoid : OutwardClosure f)
    {v y : ℤ} (recV : OddRightRecord f v) (odd : y%2 = 1)
    (lt : v < y) (early : f.symm (2*v-y) < f.symm v) :
    f.symm v < f.symm (2*y-v) ∧ f.symm (2*y-v) < f.symm y := by
  have vo := recV.1
  exact ⟨recV.2.2 _ (by omega) (by omega),
    avoid v y (by have := recV.2.1; simp only [abs_eq_max_neg]; omega) early (recV.2.2 _ odd lt)⟩

/-- Along a chain of overlapping blocks, each release consumes a rank
while the ranks of the increasing record centers move in the other
direction. Even the first block cannot be released until the chain ends. -/
theorem odd_cross_chain {f : ℕ ≃ ℤ} (avoid : OutwardClosure f)
    (v y : ℕ → ℤ) (k : ℕ) (recV : ∀ i ≤ k, OddRightRecord f (v i))
    (rise : ∀ i < k, v i < v (i+1))
    (start : y 0 % 2 = 1) (lt : ∀ i ≤ k, v i < y i)
    (early : ∀ i ≤ k, f.symm (2*v i-y i) < f.symm (v i))
    (step : ∀ i ≤ k, y (i+1) = 2*y i-v i) :
    f.symm (v 0) + 2*k + 2 ≤ f.symm (y 0) := by
  have aux (i : ℕ) (hi : i ≤ k) :
      y i % 2 = 1 ∧ f.symm (v 0)+i ≤ f.symm (v i) ∧
      f.symm (y i)+i ≤ f.symm (y 0) := by
    induction i with
    | zero => exact ⟨start,le_rfl,le_rfl⟩
    | succ i ih =>
      have d : i ≤ k := by omega
      obtain ⟨o,l,r⟩ := ih d
      have u := (recV i d).2.2 _ (recV (i+1) hi).1 (rise i hi)
      have w := (odd_record_cross avoid (recV i d) o (lt i d) (early i d)).2
      rw [← step i d] at w
      have := (recV i d).1
      have := step i d
      exact ⟨by omega,by omega,by omega⟩
  obtain ⟨o,l,r⟩ := aux k le_rfl
  obtain ⟨a,b⟩ := odd_record_cross avoid (recV k le_rfl) o (lt k le_rfl) (early k le_rfl)
  omega

/-- When later odd records overlap the triple of the first record,
one common offset produces an entire reflected copy of those records
before *any* point of the initial missing block appears. All these
crossings occur beyond four times the first record. -/
theorem synchronized_odd_crossings {f : ℕ ≃ ℤ} (avoid : OutwardClosure f)
    (N : ℕ) (pos : 0 < N) :
    ∃ L : ℕ, ∀ v : ℤ, (L:ℤ) < v → OddRightRecord f v →
      ∃ z : ℤ, z%2 = 1 ∧ |z-3*v| ≤ 2*(N:ℤ) ∧
        (∀ y : ℤ, y%2 = 1 → |y-2*v| ≤ (N:ℤ) → f.symm z < f.symm y) ∧
        (∀ w : ℤ, OddRightRecord f w → |2*w-3*v| ≤ (N:ℤ) →
          4*v < 2*z-w ∧ f.symm w < f.symm (2*z-w) ∧ f.symm (2*z-w) < f.symm z) := by
  classical
  obtain ⟨R,far⟩ := escape_prefix f (rankGrowth f (3*N))
  refine ⟨R+10*N,?_⟩
  intro v hv rv
  let B := (Finset.Icc (2*v-N) (2*v+N)).filter fun x => x%2 = 1
  have mem (y : ℤ) : y ∈ B ↔ y%2 = 1 ∧ |y-2*v| ≤ (N:ℤ) := by
    simp only [B,Finset.mem_filter,Finset.mem_Icc,abs_le]
    omega
  have nonempty : B.Nonempty := ⟨2*v+1,(mem _).mpr ⟨by omega,abs_le.mpr (by omega)⟩⟩
  obtain ⟨u,hu,first⟩ := B.exists_min_image f.symm nonempty
  obtain ⟨ou,d⟩ := (mem u).mp hu
  have du := abs_le.mp d
  have vo := rv.1
  have init := le_rankGrowth_of_mem_Icc f (r := 3*N) (x := 2*v-u) (by omega)
  have later := far v (by have := le_abs_self v; omega)
  have z := (odd_record_cross avoid rv ou (by omega) (init.trans_lt later)).2
  refine ⟨2*u-v,by omega,abs_le.mpr (by omega),?_,?_⟩
  · intro y oy dy
    exact z.trans_le (first y ((mem y).mpr ⟨oy,dy⟩))
  · intro w rw dw
    have hw := abs_le.mp dw
    have h := le_rankGrowth_of_mem_Icc f (r := 3*N) (x := 2*w-(2*u-v)) (by omega)
    exact ⟨by omega,odd_record_cross avoid rw (by omega) (by omega)
      (h.trans_lt (far w (by have := le_abs_self w; omega)))⟩

end Erdos195
