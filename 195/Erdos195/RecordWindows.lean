module

public import Erdos195.ForcedDigraph
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Group.Abs

@[expose] public section

namespace Erdos195

/-- A point that precedes every point farther out on its own ray. -/
def OutwardRecord (f : ℕ ≃ ℤ) (x : ℤ) : Prop :=
  ∀ y : ℤ, (0 ≤ x ∧ x < y) ∨ (x < 0 ∧ y < x) → f.symm x < f.symm y

/-- Arbitrarily distant records exist on either ray of every listing. -/
theorem exists_outward_record (f : ℕ ≃ ℤ) (L : ℕ) (positive : Bool) :
    ∃ x : ℤ, (if positive then (L : ℤ) < x else x < -(L : ℤ)) ∧ OutwardRecord f x := by
  classical
  let P := fun x : ℤ => if positive then (L : ℤ) < x else x < -(L : ℤ)
  have hex : ∃ n : ℕ, P (f n) := by
    refine ⟨f.symm (if positive then (L : ℤ)+1 else -(L : ℤ)-1), ?_⟩
    rw [f.apply_symm_apply]
    unfold P
    split <;> omega
  let i := Nat.find hex
  have hx : P (f i) := Nat.find_spec hex
  refine ⟨f i, hx, ?_⟩
  intro y hy
  rw [f.symm_apply_apply]
  have hle : i ≤ f.symm y := Nat.find_min' hex (by
    rw [f.apply_symm_apply]
    unfold P at hx ⊢
    split at hx <;> split <;> first | contradiction | omega)
  exact lt_of_le_of_ne hle (fun h => by
    have he := congrArg f h
    rw [f.apply_symm_apply] at he
    omega)

/-- At every sufficiently distant record x, the entire integer window
|2b−x| ≤ R comes after x in the listing. The anchors 2b−x have already
appeared, and the common cut at x is beyond any prescribed prefix. -/
theorem outward_record_window {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (R N : ℕ) :
    ∃ L : ℕ, R ≤ L ∧ ∀ x : ℤ, (L : ℤ) < |x| → OutwardRecord f x →
      N < f.symm x ∧ ∀ b : ℤ, |2*b-x| ≤ (R : ℤ) →
        f.symm (2*b-x) < f.symm x ∧ f.symm x < f.symm b := by
  let T := max N (rankGrowth f R)
  let M := (Finset.range (T+1)).sup (fun i => (f i).natAbs)
  have late : ∀ z : ℤ, (M : ℤ) < |z| → T < f.symm z := by
    intro z hz
    by_contra! hle
    have hmax : (f (f.symm z)).natAbs ≤ M :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hmax
    rw [← Int.natCast_natAbs] at hz
    omega
  refine ⟨2*M+R, by omega, ?_⟩
  intro x hx rec
  have hxt := late x (by omega)
  have hx' := lt_abs.mp hx
  refine ⟨lt_of_le_of_lt (le_max_left _ _) hxt, ?_⟩
  intro b hb
  have ha : f.symm (2*b-x) ≤ T :=
    le_trans (le_rankGrowth_of_mem_Icc f (abs_le.mp hb)) (le_max_right _ _)
  have hb' := abs_le.mp hb
  have hbt := late b (lt_abs.mpr (by omega))
  refine ⟨ha.trans_lt hxt, ?_⟩
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show x ≠ b by omega)) with h | h
  · exact h
  · exact (lt_asymm (rec (2*x-b) (by omega))
      (closed_three_ap_law hno (ha.trans_lt hbt) h (by omega))).elim

/-- The two record sets on the rays have no bounded-error doubling pairs
outside a finite region. -/
theorem outward_record_gap {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (R : ℕ) :
    ∃ L : ℕ, ∀ x y : ℤ, (L : ℤ) < |x| → OutwardRecord f x → OutwardRecord f y →
      (R : ℤ) < |2*y-x| := by
  obtain ⟨L,hL,window⟩ := outward_record_window hno R 0
  refine ⟨L, ?_⟩
  intro x y hx rx ry
  by_contra! hy
  have hxy := ((window x hx rx).2 y hy).2
  have := lt_abs.mp hx
  exact lt_asymm hxy (ry x (by have := abs_le.mp hy; omega))

/-- After an arbitrary prefix, a single record cut on a prescribed ray
leaves every residue class modulo every positive m ≤ R represented in
the unvisited window at half scale. -/
theorem simultaneous_record_cut {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (R N : ℕ) (positive : Bool) :
    ∃ x : ℤ, (if positive then (R : ℤ) < x else x < -(R : ℤ)) ∧
      OutwardRecord f x ∧ N < f.symm x ∧
      ∀ m : ℤ, 0 < m → m ≤ (R : ℤ) → ∀ c : ℤ, ∃ b : ℤ,
        m ∣ b-c ∧ |2*b-x| ≤ (R : ℤ) ∧ f.symm (2*b-x) < f.symm x ∧
          f.symm x < f.symm b := by
  obtain ⟨L,hL,window⟩ := outward_record_window hno R N
  obtain ⟨x,hx,rx⟩ := exists_outward_record f L positive
  have hx' : (L : ℤ) < |x| := lt_abs.mpr (by split at hx <;> omega)
  obtain ⟨late,block⟩ := window x hx' rx
  refine ⟨x, ?_, rx, late, ?_⟩
  · split at hx <;> split <;> first | contradiction | omega
  intro m hm hmR c
  let a := (x-R+1)/2
  let b := a + (c-a)%m
  have hb : |2*b-x| ≤ (R : ℤ) := by
    apply abs_le.mpr
    have := Int.emod_nonneg (c-a) hm.ne'
    have := Int.emod_lt_of_pos (c-a) hm
    unfold b a at *
    omega
  refine ⟨b, ?_, hb, block b hb⟩
  refine ⟨-((c-a)/m), ?_⟩
  unfold b
  rw [Int.emod_def]
  ring

end Erdos195
