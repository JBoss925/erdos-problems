module

public import Erdos195.RankVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A path through colored positions cannot pay for every forward move
inside a linear budget. For one color the time coordinate 2h−s must
increase by at least the absolute displacement if no such move exists. -/
theorem path_gain (C B : ℕ) (hC : 0 < C) :
    ∃ W : ℕ, 0 < W ∧ ∀ (p : ℕ → ℕ) (c : ℕ → Fin C) (s : ℕ → ℤ) (h : ℕ → ℕ),
      (∀ i j, i ≤ W → j ≤ W → p i = p j → i = j) → AvoidsMonoFourOn p c W →
      (∀ i j, i ≤ W → j ≤ W → c i = c j → |s i - s j| = |(i : ℤ)-j|) →
      (∀ i, i ≤ W → |s i| ≤ W) →
      (∀ i, i ≤ W → h i ≤ B*W) →
      ∃ i j, i ≤ W ∧ j ≤ W ∧ c i = c j ∧ p i < p j ∧
        ((h j : ℤ) < h i ∨ (h j : ℤ) < h i + (s j-s i)) := by
  obtain ⟨W,hW,avg⟩ := colored_crossing_average C (16*C*(2*B+4)+1) hC (by omega)
  refine ⟨W,hW,?_⟩
  intro p c s h inj avoid iso mag bound
  by_contra! no
  let D := (2*B+4)*W
  let T := C*D
  let cost (i : ℕ) := (2*(h i : ℤ)+W-s i).toNat
  let q (i : ℕ) := if i ≤ W then (c i).val*D+cost i else T+i
  have limits (i : ℕ) (hi : i ≤ W) :
      (cost i : ℤ) = 2*(h i : ℤ)+W-s i ∧ cost i+2*W ≤ D := by
    have g := mag i hi
    rw [abs_eq_max_neg] at g
    have a := bound i hi
    unfold D cost
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have slots (i j : ℕ) (hi : i ≤ W) (le : (c i).val < j) :
      q i + 2*W ≤ j*D := by
    have z := Nat.mul_le_mul_right D le
    rw [Nat.succ_mul] at z
    rw [show q i = (c i).val * D + cost i from ite_eq_left hi]
    have := (limits i hi).2
    omega
  have inside (i : ℕ) (hi : i ≤ W) : q i < T := by
    have := slots i C hi (c i).isLt
    unfold T; omega
  have order (i j : ℕ) (hi : i ≤ W) (hj : j ≤ W) (e : c i = c j)
      (lt : p i < p j) : q i < q j ∧ i + q i ≤ j + q j ∧ j + q i ≤ i + q j := by
    have ng := no i j hi hj e lt
    have eq := iso i j hi hj e
    rw [abs_eq_max_neg,abs_eq_max_neg] at eq
    have li := (limits i hi).1
    have lj := (limits j hj).1
    have ne : i ≠ j := fun he => lt.ne (congrArg p he)
    simp only [q, ite_eq_left hi, ite_eq_left hj, e]
    omega
  have sep (i j : ℕ) (lt : i < j) :
      j + q i ≤ i + q j ∨ j + q j ≤ i + q i := by
    by_cases hj : j ≤ W
    · have hi := lt.le.trans hj
      rcases lt_trichotomy (c i).val (c j).val with e|e|e
      · have := slots i _ hi e
        have lj : (c j).val * D ≤ q j := by simp [q,hj]
        omega
      · have eq := Fin.ext e
        rcases lt_or_gt_of_ne (fun g : p i = p j => lt.ne (inj i j hi hj g)) with a|a
        · exact .inl (order i j hi hj eq a).2.2
        · exact .inr (order j i hj hi eq.symm a).2.1
      · have := slots j _ hj e
        have li : (c i).val * D ≤ q i := by simp [q,hi]
        omega
    rw [show q j = T+j from ite_eq_right hj]
    by_cases hi : i ≤ W
    · have := inside i hi
      omega
    rw [show q i = T+i from ite_eq_right hi]
    omega
  have qinj : Function.Injective q := by
    intro i j e
    rcases lt_trichotomy i j with a|a|a
    · have := sep i j a; omega
    · exact a
    · have := sep j i a; omega
  have slow (x y : ℕ) : x ≤ y + 8*((q x-q y)+(q y-q x)) := by
    rcases le_or_gt x y with a|a
    · omega
    have := sep y x a
    omega
  have good : AvoidsMonoFourOn q c W := by
    intro a d hd fit same mono
    have transfer (i j : ℕ) (hi : i < 4) (hj : j < 4)
        (lt : q (a+i*d) < q (a+j*d)) : p (a+i*d) < p (a+j*d) := by
      have small (k : ℕ) (hk : k < 4) : a+k*d ≤ W :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right d (show k ≤ 3 by omega)) _).trans fit
      rcases lt_or_gt_of_ne (fun e : p (a+i*d) = p (a+j*d) =>
        lt.ne (congrArg q (inj _ _ (small i hi) (small j hj) e))) with h|h
      · exact h
      exact (lt.asymm (order _ _ (small j hj) (small i hi)
        ((same j hj).trans (same i hi).symm) h).1).elim
    apply avoid a d hd fit same
    rcases mono with u|u
    · exact .inl fun i hi => transfer _ _ (by omega) hi (u i hi)
    · exact .inr fun i hi => transfer _ _ hi (by omega) (u i hi)
  obtain ⟨g,inv,total⟩ := rank_cost q slow
  have hcost := avg q c qinj good T (fun k => ∑ t ∈ Finset.range T, edgeCost g k t)
    (fun _ _ _ h => crossings_cost inv h) inside
  have excess := hcost.trans (Nat.mul_le_mul_left 2 (total T 0 W))
  unfold T D at excess
  nlinarith

end Erdos195
