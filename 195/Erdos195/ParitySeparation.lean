module

public import Erdos195.ParityCenter

@[expose] public section

namespace Erdos195

/-- Half the span of the earlier leading points grows by at least the
distance travelled by the trailing points. A new extreme must occur
strictly between them. -/
theorem center_growth {f : ℕ ≃ ℤ} {a b c : ℤ} (hb : b%2 ≠ a%2)
    (bc : f.symm b < f.symm c) (B : CenteredPrefix f a b) (C : CenteredPrefix f a c) :
    ∃ l u l' u' : ℤ, l+u = 2*b ∧ l'+u' = 2*c ∧
      3*|b| ≤ u-l ∧ u-l+2*|c-b| ≤ u'-l' ∧
      (∀ x, x%2 = a%2 → f.symm x < f.symm b → l ≤ x ∧ x ≤ u) ∧
      ∃ x : ℤ, x%2 = a%2 ∧ f.symm b < f.symm x ∧ f.symm x < f.symm c ∧
        (x < l ∨ u < x) := by
  obtain ⟨l,u,hl,hu,el,eu,eq,wide,prev⟩ := B
  obtain ⟨v,w,hv,hw,ev,ew,eq',_,next⟩ := C
  have le := (next l hl (el.trans bc)).1
  have ge := (next u hu (eu.trans bc)).2
  refine ⟨l,u,v,w,eq,eq',wide,by rw [abs_eq_max_neg]; omega,prev,?_⟩
  have ne : b ≠ c := fun h => bc.ne (congrArg f.symm h)
  rcases lt_or_gt_of_ne ne with h|h
  · refine ⟨w,hw,?_,ew,.inr (by omega)⟩
    apply lt_of_le_of_ne _ (f.symm.injective.ne (by omega))
    exact le_of_not_gt fun e => by have := prev w hw e; omega
  · refine ⟨v,hv,?_,ev,.inl (by omega)⟩
    apply lt_of_le_of_ne _ (f.symm.injective.ne (by omega))
    exact le_of_not_gt fun e => by have := prev v hv e; omega

/-- Adjacent pairs recur arbitrarily late in each of the two parities. -/
def RecurringParityPairs (f : ℕ ≃ ℤ) : Prop :=
  ∀ r : ℤ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ f n % 2 = r%2 ∧ f (n+1) % 2 = r%2

/-- Recurring pairs exclude the centered-prefix alternative. Every outer
witness then dominates every inner witness across the two parities. -/
theorem cross_gap_of_recurring_pairs {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (pairs : RecurringParityPairs f) (N K : ℕ) : ∃ n, CrossGap f N K n := by
  by_contra miss
  obtain ⟨a,T,hT,centers⟩ := parity_centers hno miss
  have big (i : ℕ) (hi : rankGrowth f T.toNat < i) : T < |f i| := by
    by_contra! h
    rw [abs_eq_max_neg] at h
    have g := le_rankGrowth_of_mem_Icc f (x := f i) (r := T.toNat) (by omega)
    rw [f.symm_apply_apply] at g
    omega
  obtain ⟨n,late,b,c⟩ := pairs (a+1) (rankGrowth f T.toNat)
  have hb : f n % 2 ≠ a%2 := by omega
  have bc : f.symm (f n) < f.symm (f (n+1)) := by simp
  obtain ⟨_,_,_,_,_,_,_,_,_,x,_,e,g,_⟩ := center_growth hb bc
    (centers _ hb (big n late)) (centers _ (by omega) (big (n+1) (by omega)))
  rw [f.symm_apply_apply] at e g
  omega

/-- A conditional obstruction to 4-AP avoidance with joint magnitude
control. The bound only has to hold for one of the four comparisons
at each cut. -/
theorem monotone_four_of_pair_control {f : ℕ ≃ ℤ} (pairs : RecurringParityPairs f)
    (N K : ℕ) (control : ∀ n, ¬ CrossGap f N K n) : HasMonotoneAP f 4 := by
  by_contra hno
  obtain ⟨n,h⟩ := cross_gap_of_recurring_pairs hno pairs N K
  exact control n h

end Erdos195
