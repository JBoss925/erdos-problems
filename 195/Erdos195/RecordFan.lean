module

public import Erdos195.RecordOverlap
public import Erdos195.ReflectedCover
public import Erdos195.Obstructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- The five possibilities for a descending triple beyond a record. -/
def FanDrop (p : ℤ → ℕ) (i : Fin 5) : Prop :=
  match i with
  | 0 => p 4 < p 3 ∧ p 3 < p 2
  | 1 => p 5 < p 3 ∧ p 3 < p 2
  | 2 => p 6 < p 3 ∧ p 3 < p 2
  | 3 => p 9 < p 6 ∧ p 6 < p 5
  | 4 => p 7 < p 5 ∧ p 5 < p 4

/-- The progressions 0123, 0369, 1357 and 3456 suffice. -/
theorem record_fan_drop {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (first : p 0 < p 1) (second : p 1 < p 2) (third : p 1 < p 3) :
    ∃ i, FanDrop p i := by
  have rev : p 3 < p 2 := lt_of_le_of_ne
    (le_of_not_gt (free 0 1 first second)) (inj.ne (by decide))
  by_cases h4 : p 4 < p 3
  · exact ⟨0,h4,rev⟩
  by_cases h5 : p 5 < p 3
  · exact ⟨1,h5,rev⟩
  by_cases h6 : p 6 < p 3
  · exact ⟨2,h6,rev⟩
  have up (a b : ℤ) (ne : a ≠ b) (h : ¬ p b < p a) : p a < p b :=
    lt_of_le_of_ne (le_of_not_gt h) (inj.ne ne)
  by_cases h65 : p 6 < p 5
  · have bad : ¬ p 6 < p 9 := free 0 3 (first.trans third) (up 3 6 (by decide) h6)
    exact ⟨3,up 9 6 (by decide) bad,h65⟩
  by_cases h54 : p 5 < p 4
  · have bad : ¬ p 5 < p 7 := free 1 3 third (up 3 5 (by decide) h5)
    exact ⟨4,up 7 5 (by decide) bad,h54⟩
  exact (free 3 4 (up 3 4 (by decide) h4) (up 4 5 (by decide) h54)
    (up 5 6 (by decide) h65)).elim

/-- A record provides a fan for every earlier anchor on its inner side. -/
theorem record_fan_at {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {x a : ℤ} (out : OutwardRecord f x) (ray : (0 ≤ x ∧ a < x) ∨ (x < 0 ∧ x < a))
    (early : f.symm a < f.symm x) :
    ∃ i, FanDrop (fun j => f.symm (a+j*(x-a))) i := by
  let g := fun j : ℤ => a+j*(x-a)
  have inj : Function.Injective (fun j => f.symm (g j)) := by
    intro i j e
    exact mul_right_cancel₀ (show x-a ≠ 0 by omega)
      (add_left_cancel (f.symm.injective e))
  have free : FourFree (fun j => f.symm (g j)) := by
    intro i j h l r
    apply (fourFree_symm_iff f).mpr hno (g i) (g j) h
    · rwa [show 2*g j-g i = g (2*j-i) by unfold g; ring]
    · rwa [show 2*g j-g i = g (2*j-i) by unfold g; ring,
        show 3*g j-2*g i = g (3*j-2*i) by unfold g; ring]
  apply record_fan_drop inj free
  · simpa [g] using early
  · rw [show g 1 = x by unfold g; ring]
    exact out _ (by unfold g; omega)
  · rw [show g 1 = x by unfold g; ring]
    exact out _ (by unfold g; omega)

/-- For every sufficiently distant record on either ray, one triple pattern
persists on a progression of anchors after any prescribed prefix. -/
theorem synchronized_record_fan {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (k N : ℕ) (hk : 0 < k) :
    ∃ L : ℕ, ∀ x : ℤ, (L : ℤ) < |x| → OutwardRecord f x →
      ∃ (i : Fin 5) (s d : ℕ), 0 < d ∧ s+k*d < L ∧ ∀ j : ℕ, j < k →
        let a : ℤ := ↑(s+j*d)
        N < f.symm a ∧ f.symm a < f.symm x ∧
          FanDrop (fun z => f.symm (a+z*(x-a))) i := by
  classical
  obtain ⟨W,vdw⟩ := van_der_waerden k hk 5 (by decide)
  obtain ⟨D,late⟩ := escape_prefix f N
  obtain ⟨M,far⟩ := escape_prefix f (rankGrowth f (D+1+W))
  refine ⟨M+D+W+2,?_⟩
  intro x hx out
  let a := fun j : ℕ => ((D+1+j : ℕ) : ℤ)
  have early (j : ℕ) (hj : j < W) : f.symm (a j) < f.symm x :=
    (le_rankGrowth_of_mem_Icc f (r := D+1+W) (x := a j) (by unfold a; omega)).trans_lt
      (far x (by omega))
  have colors (j : ℕ) : ∃ i, j < W → FanDrop (fun z => f.symm (a j+z*(x-a j))) i := by
    by_cases hj : j < W
    · obtain ⟨i,hi⟩ := record_fan_at hno out (a := a j)
        (by rw [abs_eq_max_neg] at hx; unfold a; omega) (early j hj)
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose c hc using colors
  obtain ⟨s,d,hd,hs,mono⟩ := vdw c
  refine ⟨c s,D+1+s,d,hd,by omega,?_⟩
  intro j hj
  have jw : s+j*d < W := by nlinarith
  have drop := hc (s+j*d) jw
  rw [mono j hj] at drop
  dsimp only
  rw [Nat.add_assoc (D+1) s (j*d)]
  exact ⟨late _ (by rw [abs_eq_max_neg]; omega),early _ jw,drop⟩

end Erdos195
