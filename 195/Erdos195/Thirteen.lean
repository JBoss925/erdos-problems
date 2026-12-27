module

public import Erdos195.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

private def drops (a b c d : Bool) : Bool :=
  (a && !b) || (b && !c) || (c && !d)

private def suffix (b0 b1 b2 b3 b4 b5 b6 : Bool) : Prop :=
    ∀ b7 : Bool,
    (drops b4 b5 b6 b7 && drops b1 b3 b5 b7) = true →
    ∀ b8 : Bool,
    (drops b5 b6 b7 b8 && drops b2 b4 b6 b8) = true →
    ∀ b9 : Bool,
    (drops b6 b7 b8 b9 && drops b3 b5 b7 b9 && drops b0 b3 b6 b9) = true →
    ∀ b10 : Bool,
    (drops b7 b8 b9 b10 && drops b4 b6 b8 b10 && drops b1 b4 b7 b10) = true →
    ∀ b11 : Bool,
    (drops b8 b9 b10 b11 && drops b5 b7 b9 b11 && drops b2 b5 b8 b11) = true →
    ∀ b12 : Bool,
    (drops b9 b10 b11 b12 && drops b6 b8 b10 b12 && drops b3 b6 b9 b12) = true →
    False

private local instance (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    Decidable (suffix b0 b1 b2 b3 b4 b5 b6) := by
  unfold suffix
  infer_instance

/-- Every binary string of length 13 has four equally spaced
bits in nondecreasing order. Check prefixes in increasing length,
pruning as soon as any progression has no drop. -/
private theorem binary_bound :
    ∀ b0 : Bool,
    ∀ b1 : Bool,
    ∀ b2 : Bool,
    ∀ b3 : Bool,
    (drops b0 b1 b2 b3) = true →
    ∀ b4 : Bool,
    (drops b1 b2 b3 b4) = true →
    ∀ b5 : Bool,
    (drops b2 b3 b4 b5) = true →
    ∀ b6 : Bool,
    (drops b3 b4 b5 b6 && drops b0 b2 b4 b6) = true →
    suffix b0 b1 b2 b3 b4 b5 b6 := by decide +kernel

private theorem no_binary_thirteen (c : ℕ → Bool)
    (avoid : ∀ a d : ℕ, 0 < d → a+3*d ≤ 12 → d ≤ 3 →
      drops (c a) (c (a+d)) (c (a+2*d)) (c (a+3*d)) = true) : False := by
  refine binary_bound (c 0) (c 1) (c 2) (c 3) ?_ (c 4) ?_ (c 5) ?_ (c 6) ?_ (c 7) ?_ (c 8) ?_ (c 9) ?_ (c 10) ?_ (c 11) ?_ (c 12) ?_
  all_goals try simp only [Bool.and_eq_true]
  all_goals repeat' apply And.intro
  · exact avoid 0 1 (by decide) (by decide) (by decide)
  · exact avoid 1 1 (by decide) (by decide) (by decide)
  · exact avoid 2 1 (by decide) (by decide) (by decide)
  · exact avoid 3 1 (by decide) (by decide) (by decide)
  · exact avoid 0 2 (by decide) (by decide) (by decide)
  · exact avoid 4 1 (by decide) (by decide) (by decide)
  · exact avoid 1 2 (by decide) (by decide) (by decide)
  · exact avoid 5 1 (by decide) (by decide) (by decide)
  · exact avoid 2 2 (by decide) (by decide) (by decide)
  · exact avoid 6 1 (by decide) (by decide) (by decide)
  · exact avoid 3 2 (by decide) (by decide) (by decide)
  · exact avoid 0 3 (by decide) (by decide) (by decide)
  · exact avoid 7 1 (by decide) (by decide) (by decide)
  · exact avoid 4 2 (by decide) (by decide) (by decide)
  · exact avoid 1 3 (by decide) (by decide) (by decide)
  · exact avoid 8 1 (by decide) (by decide) (by decide)
  · exact avoid 5 2 (by decide) (by decide) (by decide)
  · exact avoid 2 3 (by decide) (by decide) (by decide)
  · exact avoid 9 1 (by decide) (by decide) (by decide)
  · exact avoid 6 2 (by decide) (by decide) (by decide)
  · exact avoid 3 3 (by decide) (by decide) (by decide)

/-- Short steps suffice for the sharp finite alternative. In any ordering of thirteen positions,
either four equally spaced positions have increasing ranks or three
positions have decreasing ranks. Only the first thirteen values matter. -/
theorem thirteen_short_alternative (p : ℕ → ℕ)
    (inj : ∀ i j : ℕ, i < j → j ≤ 12 → p i ≠ p j) :
    (∃ i s : ℕ, 0 < s ∧ s ≤ 3 ∧ i+3*s ≤ 12 ∧ p i < p (i+s) ∧
      p (i+s) < p (i+2*s) ∧ p (i+2*s) < p (i+3*s)) ∨
    ∃ i j k : ℕ, i < j ∧ j < k ∧ k ≤ 12 ∧ j ≤ i+3 ∧ k ≤ j+3 ∧ p k < p j ∧ p j < p i := by
  classical
  by_cases inc : ∃ i s : ℕ, 0 < s ∧ s ≤ 3 ∧ i+3*s ≤ 12 ∧ p i < p (i+s) ∧
      p (i+s) < p (i+2*s) ∧ p (i+2*s) < p (i+3*s)
  · exact Or.inl inc
  right
  let c := fun i : ℕ => decide (∃ k : ℕ, i < k ∧ k ≤ 12 ∧ k ≤ i+3 ∧ p k < p i)
  by_contra none
  have down (i j : ℕ) (ij : i < j) (hj : j ≤ 12) (gap : j ≤ i+3) (h : ¬ p i < p j) :
      c i = true ∧ c j = false := by
    have lt := lt_of_le_of_ne (le_of_not_gt h) (inj i j ij hj).symm
    refine ⟨decide_eq_true ⟨j,ij,hj,gap,lt⟩,decide_eq_false ?_⟩
    rintro ⟨k,jk,hk,g,rev⟩
    exact none ⟨i,j,k,ij,jk,hk,gap,g,rev,lt⟩
  apply no_binary_thirteen c
  intro i s hs bound small
  by_cases h1 : p i < p (i+s)
  · by_cases h2 : p (i+s) < p (i+2*s)
    · by_cases h3 : p (i+2*s) < p (i+3*s)
      · exact (inc ⟨i,s,hs,small,bound,h1,h2,h3⟩).elim
      obtain ⟨u,v⟩ := down _ _ (by omega) (by omega) (by omega) h3
      simp [drops,u,v]
    obtain ⟨u,v⟩ := down _ _ (by omega) (by omega) (by omega) h2
    simp [drops,u,v]
  obtain ⟨u,v⟩ := down _ _ (by omega) (by omega) (by omega) h1
  simp [drops,u,v]

/-- Sharp finite alternative. In any ordering of thirteen positions,
either four equally spaced positions have increasing ranks or three
positions have decreasing ranks. Only the first thirteen values matter. -/
theorem thirteen_alternative (p : ℕ → ℕ)
    (inj : ∀ i j : ℕ, i < j → j ≤ 12 → p i ≠ p j) :
    (∃ i s : ℕ, 0 < s ∧ i+3*s ≤ 12 ∧ p i < p (i+s) ∧
      p (i+s) < p (i+2*s) ∧ p (i+2*s) < p (i+3*s)) ∨
    ∃ i j k : ℕ, i < j ∧ j < k ∧ k ≤ 12 ∧ p k < p j ∧ p j < p i := by
  rcases thirteen_short_alternative p inj with ⟨i,s,hs,_,h⟩ | ⟨i,j,k,ij,jk,hk,_,_,h⟩
  · exact Or.inl ⟨i,s,hs,h⟩
  · exact Or.inr ⟨i,j,k,ij,jk,hk,h⟩

/-- Every thirteen-term progression has a decreasing subsequence of
length three in its rank sequence. The three indices need not be
equally spaced. -/
theorem decreasing_triple_on_thirteen {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (a d : ℤ) (hd : d ≠ 0) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧ k ≤ 12 ∧
      f.symm (a+k*d) < f.symm (a+j*d) ∧ f.symm (a+j*d) < f.symm (a+i*d) := by
  let p := fun i : ℕ => f.symm (a+i*d)
  have inj : Function.Injective p := by
    intro i j e
    exact_mod_cast mul_right_cancel₀ hd (add_left_cancel (f.symm.injective e))
  rcases thirteen_alternative p (fun _ _ lt _ => inj.ne lt.ne) with
    ⟨i,s,hs,_,h1,h2,h3⟩|dec
  · exfalso
    apply hno
    rw [hasMonotoneAP_four_iff]
    refine ⟨a+i*d,s*d,mul_ne_zero (by omega) hd,?_⟩
    have eq (t : ℕ) : a+↑(i+t*s)*d = a+i*d+t*(s*d) := by push_cast; ring
    unfold p at h1 h2 h3
    have e1 : a+↑(i+s)*d = a+i*d+s*d := by push_cast; ring
    rw [e1] at h1 h2
    rw [eq 2] at h2 h3
    rw [eq 3] at h3
    exact ⟨h1,h2,h3⟩
  · exact dec

/-- Sharpness for finite orderings. This permutation of the twelve ranks
has neither a decreasing subsequence of length three nor an increasing
four-term arithmetic subsequence of positions. -/
theorem twelve_point_example :
    ∃ p : Fin 12 → Fin 12, Function.Injective p ∧
      (∀ i j k : Fin 12, i < j → j < k → p k < p j → ¬ p j < p i) ∧
      (∀ i d : Fin 12, 0 < d.val → i.val + 3*d.val < 12 →
        p i < p (i+d) → p (i+d) < p (i+2*d) → ¬ p (i+2*d) < p (i+3*d)) := by
  refine ⟨fun i => match i.val with
    | 0 => 7 | 1 => 0 | 2 => 8 | 3 => 1 | 4 => 9 | 5 => 10
    | 6 => 2 | 7 => 3 | 8 => 11 | 9 => 4 | 10 => 5 | _ => 6,?_,?_,?_⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos195
