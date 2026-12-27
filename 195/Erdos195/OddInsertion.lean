module

public import Erdos195.InfinitePred

@[expose] public section
namespace Erdos195

private def rad (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => |c 0|
  | n+1 => rad c n + |c (n+1) - c n| + 1

private theorem expands (c : ℕ → ℤ) (x : ℤ) {i j : ℕ} (le : i ≤ j)
    (hit : |x-c i| ≤ rad c i) : |x-c j| ≤ rad c j := by
  induction j, le using Nat.le_induction with
  | base => exact hit
  | succ n _ ih =>
    rw [rad]
    have := abs_add_le (x-c n) (c n-c (n+1))
    rw [sub_add_sub_cancel,abs_sub_comm (c n) (c (n+1))] at this
    omega

private theorem covers (c : ℕ → ℤ) (n : ℕ) : |c n| + n ≤ rad c n := by
  induction n with
  | zero => simp [rad]
  | succ n ih =>
    rw [rad]
    have h := abs_add_le (c (n+1)-c n) (c n)
    rw [sub_add_cancel] at h
    omega

/-- At an odd center, equidistant even points are both earlier or both later. -/
def OddReflection (f : ℕ ≃ ℤ) : Prop :=
  ∀ b x : ℤ, b%2 = 1 → x%2 = 0 →
    (f.symm x < f.symm b ↔ f.symm (2*b-x) < f.symm b)

theorem odd_reflection_blocks {f : ℕ ≃ ℤ} (symm : OddReflection f) (a d : ℤ)
    (odd : d%2 = 1) :
    ¬ (f.symm a < f.symm (a+d) ∧ f.symm (a+d) < f.symm (a+2*d) ∧
       f.symm (a+2*d) < f.symm (a+3*d)) := by
  rintro ⟨u,v,w⟩
  by_cases e : a%2 = 0
  · have h := (symm (a+d) a (by omega) e).mp u
    rw [show 2*(a+d)-a = a+2*d by omega] at h
    exact h.asymm v
  · have h := (symm (a+2*d) (a+d) (by omega) (by omega)).mp v
    rw [show 2*(a+2*d)-(a+d) = a+3*d by omega] at h
    exact h.asymm w

/-- Any prescribed listing of the odd integers extends to a listing of
all integers without an odd-step monotone four-term progression.
The even points enter in finite batches, with arbitrary tie order. -/
theorem odd_insertion (g : ℕ ≃ ℤ) (tie : ℤ ≃ ℕ) :
    ∃ f : ℕ ≃ ℤ, OddReflection f ∧
      (∀ i j : ℕ, f.symm (2*g i+1) < f.symm (2*g j+1) ↔ i < j) ∧
      ∀ a d : ℤ, d%2 = 1 →
        ¬ (f.symm a < f.symm (a+d) ∧ f.symm (a+d) < f.symm (a+2*d) ∧
           f.symm (a+2*d) < f.symm (a+3*d)) := by
  let c := fun n : ℕ => 2*g n+1
  have hit (x : ℤ) : ∃ n, |x-c n| ≤ rad c n := by
    refine ⟨x.natAbs,?_⟩
    have := covers c x.natAbs
    have := abs_add_le x (-c x.natAbs)
    rw [abs_neg,← sub_eq_add_neg] at this
    rw [Int.natCast_natAbs] at *
    omega
  let enter (x : ℤ) := Nat.find (hit x)
  have entry (x : ℤ) (i : ℕ) : enter x ≤ i ↔ |x-c i| ≤ rad c i :=
    ⟨fun h => expands c x h (Nat.find_spec (hit x)),Nat.find_min' (hit x)⟩
  let t (x : ℤ) := if x%2 = 0 then 2*enter x else 2*g.symm (x/2)+1
  have tc (i : ℕ) : t (c i) = 2*i+1 := by
    unfold t c
    rw [ite_eq_right (by omega),show (2*g i+1)/2 = g i by omega,g.symm_apply_apply]
  let r := fun x y : ℤ => t x < t y ∨ (t x = t y ∧ tie x < tie y)
  have ord : StrictZOrder r := by
    constructor
    · intro x; simp [r]
    · intro x y z; unfold r; omega
    · intro x y
      by_cases h : x = y
      · exact .inl h
      · have := tie.injective.ne h
        unfold r
        omega
  have fin (y : ℤ) : {x | r x y}.Finite := by
    let n := t y
    apply ((Set.finite_Icc (c n-rad c n) (c n+rad c n)).union
      ((Set.finite_Iic n).image c)).subset
    intro x hx
    have le : t x ≤ n := hx.elim le_of_lt fun h => h.1.le
    unfold t at le
    split at le
    · have h := (entry x n).mp (by omega)
      have := le_abs_self (x-c n)
      have := neg_le_abs (x-c n)
      exact .inl ⟨by omega,by omega⟩
    · right
      refine ⟨g.symm (x/2),show g.symm (x/2) ≤ n by omega,?_⟩
      unfold c
      rw [g.apply_symm_apply]
      omega
  obtain ⟨f,iso⟩ := ord.listing fin
  have test (x : ℤ) (i : ℕ) (xe : x%2 = 0) :
      f.symm x < f.symm (c i) ↔ |x-c i| ≤ rad c i := by
    rw [iso,← entry]
    unfold r
    rw [tc,show t x = 2*enter x by simp [t,xe]]
    omega
  have symm : OddReflection f := by
    intro b x bo xe
    let i := g.symm (b/2)
    have cb : c i = b := by unfold c i; rw [g.apply_symm_apply]; omega
    have left := test x i xe
    have right := test (2*b-x) i (by omega)
    rw [cb] at left right
    rw [left,right,show 2*b-x-b = b-x by omega,abs_sub_comm]
  refine ⟨f,symm,?_,odd_reflection_blocks symm⟩
  intro i j
  change f.symm (c i) < f.symm (c j) ↔ _
  rw [iso]
  unfold r
  rw [tc,tc]
  by_cases e : i = j
  · subst i; simp
  · omega

end Erdos195
