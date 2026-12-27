module

public import Erdos195.Bilateral

@[expose] public section
namespace Erdos195

/-- Either of the two triples used in the sparse record construction. -/
def ShellPair (p : ℤ → ℕ) : Prop :=
  (p 7 < p 3 ∧ p 3 < p 2) ∨ (p 9 < p 6 ∧ p 6 < p 4)

/-- The words AAA, B·B·B and BA·B give reverse progressions
of steps one, two and three respectively. Together they exclude length nine. -/
theorem nine_word_escape {p : ℤ → ℕ} (free : FourFree p) :
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ 8 ∧ ¬ ShellPair (fun i => p (t+i)) := by
  by_contra! h
  have w0 : (p 7 < p 3 ∧ p 3 < p 2) ∨ (p 9 < p 6 ∧ p 6 < p 4) :=
    h 0 (by decide) (by decide)
  have w1 : (p 8 < p 4 ∧ p 4 < p 3) ∨ (p 10 < p 7 ∧ p 7 < p 5) :=
    h 1 (by decide) (by decide)
  have w2 : (p 9 < p 5 ∧ p 5 < p 4) ∨ (p 11 < p 8 ∧ p 8 < p 6) :=
    h 2 (by decide) (by decide)
  have w3 : (p 10 < p 6 ∧ p 6 < p 5) ∨ (p 12 < p 9 ∧ p 9 < p 7) :=
    h 3 (by decide) (by decide)
  have w4 : (p 11 < p 7 ∧ p 7 < p 6) ∨ (p 13 < p 10 ∧ p 10 < p 8) :=
    h 4 (by decide) (by decide)
  have w5 : (p 12 < p 8 ∧ p 8 < p 7) ∨ (p 14 < p 11 ∧ p 11 < p 9) :=
    h 5 (by decide) (by decide)
  have w6 : (p 13 < p 9 ∧ p 9 < p 8) ∨ (p 15 < p 12 ∧ p 12 < p 10) :=
    h 6 (by decide) (by decide)
  have w7 : (p 14 < p 10 ∧ p 10 < p 9) ∨ (p 16 < p 13 ∧ p 13 < p 11) :=
    h 7 (by decide) (by decide)
  have w8 : (p 15 < p 11 ∧ p 11 < p 10) ∨ (p 17 < p 14 ∧ p 14 < p 12) :=
    h 8 (by decide) (by decide)
  have f1_0 : p 5 < p 4 → p 4 < p 3 → p 3 < p 2 → False := free 5 4
  have f1_1 : p 6 < p 5 → p 5 < p 4 → p 4 < p 3 → False := free 6 5
  have f1_2 : p 7 < p 6 → p 6 < p 5 → p 5 < p 4 → False := free 7 6
  have f1_3 : p 8 < p 7 → p 7 < p 6 → p 6 < p 5 → False := free 8 7
  have f1_4 : p 9 < p 8 → p 8 < p 7 → p 7 < p 6 → False := free 9 8
  have f1_5 : p 10 < p 9 → p 9 < p 8 → p 8 < p 7 → False := free 10 9
  have f1_6 : p 11 < p 10 → p 10 < p 9 → p 9 < p 8 → False := free 11 10
  have f2_0 : p 10 < p 8 → p 8 < p 6 → p 6 < p 4 → False := free 10 8
  have f2_1 : p 11 < p 9 → p 9 < p 7 → p 7 < p 5 → False := free 11 9
  have f2_2 : p 12 < p 10 → p 10 < p 8 → p 8 < p 6 → False := free 12 10
  have f2_3 : p 13 < p 11 → p 11 < p 9 → p 9 < p 7 → False := free 13 11
  have f2_4 : p 14 < p 12 → p 12 < p 10 → p 10 < p 8 → False := free 14 12
  have f3_0 : p 12 < p 9 → p 9 < p 6 → p 6 < p 3 → False := free 12 9
  have f3_1 : p 13 < p 10 → p 10 < p 7 → p 7 < p 4 → False := free 13 10
  have f3_2 : p 14 < p 11 → p 11 < p 8 → p 8 < p 5 → False := free 14 11
  have f3_3 : p 15 < p 12 → p 12 < p 9 → p 9 < p 6 → False := free 15 12
  have f3_4 : p 16 < p 13 → p 13 < p 10 → p 10 < p 7 → False := free 16 13
  have f3_5 : p 17 < p 14 → p 14 < p 11 → p 11 < p 8 → False := free 17 14
  clear h free
  grind only

private theorem five_chain (r : ℤ → ℕ) (inj : Function.Injective r) :
    ∃ i j k : ℤ, 0 ≤ i ∧ i < j ∧ j < k ∧ k ≤ 4 ∧
      ((r i < r j ∧ r j < r k) ∨ (r k < r j ∧ r j < r i)) := by
  by_contra! h
  have n01 : r 0 ≠ r 1 := inj.ne (by decide)
  have h012 := h 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have h013 := h 0 1 3 (by decide) (by decide) (by decide) (by decide)
  have h014 := h 0 1 4 (by decide) (by decide) (by decide) (by decide)
  have n02 : r 0 ≠ r 2 := inj.ne (by decide)
  have h023 := h 0 2 3 (by decide) (by decide) (by decide) (by decide)
  have h024 := h 0 2 4 (by decide) (by decide) (by decide) (by decide)
  have n03 : r 0 ≠ r 3 := inj.ne (by decide)
  have h034 := h 0 3 4 (by decide) (by decide) (by decide) (by decide)
  have n04 : r 0 ≠ r 4 := inj.ne (by decide)
  have n12 : r 1 ≠ r 2 := inj.ne (by decide)
  have h123 := h 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h124 := h 1 2 4 (by decide) (by decide) (by decide) (by decide)
  have n13 : r 1 ≠ r 3 := inj.ne (by decide)
  have h134 := h 1 3 4 (by decide) (by decide) (by decide) (by decide)
  have n14 : r 1 ≠ r 4 := inj.ne (by decide)
  have n23 : r 2 ≠ r 3 := inj.ne (by decide)
  have h234 := h 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have n24 : r 2 ≠ r 4 := inj.ne (by decide)
  have n34 : r 3 ≠ r 4 := inj.ne (by decide)

  clear h inj
  grind only

/-- Even allowing failed tests, the sparse pair cannot cover all successful
windows on the two orientations of any grid. Only positions −3 through 21
are inspected. Apply to the ranks supplied by `grid_free`. -/
theorem shifted_pair_escape {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p) :
    ∃ c s : ℤ, ((0 ≤ c ∧ c ≤ 8 ∧ s = 1) ∨ (6 ≤ c ∧ c ≤ 22 ∧ s = -1)) ∧
      RayDrop (fun i => p (c+i*s)) 9 ∧ ¬ ShellPair (fun i => p (c+i*s)) := by
  obtain ⟨t,ht,ht',miss⟩ := nine_word_escape free
  by_cases yes : RayDrop (fun i => p (t+i)) 9
  · exact ⟨t,1,Or.inl ⟨ht,ht',rfl⟩,by simpa using yes,by simpa using miss⟩
  have rev : FourFree (fun i => p (t+14-i)) := by
    intro a b
    have h := free (t+14-a) (t+14-b)
    rw [show 2*(t+14-b)-(t+14-a) = t+14-(2*b-a) by omega,
        show 3*(t+14-b)-2*(t+14-a) = t+14-(3*b-2*a) by omega] at h
    exact h
  obtain ⟨u,hu,hu',back⟩ := nine_word_escape rev
  refine ⟨t+14-u,-1,Or.inr ⟨by omega,by omega,rfl⟩,?_,?_⟩
  · let m := max 1 (5-u)
    obtain ⟨i,j,k,hi,hj,hk,hl,chain⟩ := five_chain (fun i => p (t+m+i))
      (fun _ _ e => add_left_cancel (inj e))
    rcases chain with up | down
    · refine ⟨14-u-m-k,14-u-m-j,14-u-m-i,by omega,by omega,by omega,by omega,?_⟩
      simp only [mul_neg_one]
      have e (x : ℤ) : t+14-u + -(14-u-m-x) = t+m+x := by omega
      rw [e, e, e]
      exact up
    · apply False.elim
      apply yes
      exact ⟨m+i,m+j,m+k,by omega,by omega,by omega,by omega,by simpa [add_assoc] using down⟩
  · have eq : (fun i : ℤ => p (t+14-u+i*(-1))) = (fun i => p (t+14-(u+i))) := by
      funext i
      congr 1
      omega
    rw [eq]
    exact back

end Erdos195
