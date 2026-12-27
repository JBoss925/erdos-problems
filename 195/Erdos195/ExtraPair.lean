module

public import Erdos195.ForcedDigraph

@[expose] public section
namespace Erdos195

/-- Before each even marker the earlier odds form a symmetric set. -/
def ReflectOdds (f : ℕ ≃ ℤ) : Prop :=
  ∀ b x : ℤ, x%2 = 1 → f.symm x < f.symm (2*b) → f.symm (4*b-x) < f.symm (2*b)

/-- No odd pair is inserted except those required to reflect the
earlier set at the new marker. The two markers are actual values. -/
def MinimalOddStep (f : ℕ ≃ ℤ) (a b : ℤ) : Prop :=
  ∀ x : ℤ, x%2 = 1 → f.symm x < f.symm b →
    f.symm x < f.symm a ∨ f.symm (2*b-x) < f.symm a

/-- The first two short APs orient 9 and 11. This orders markers
18 and 22, whose reflections force 15. Closing 3,9,15 then forces
the whole pair 21,23 at marker 22. -/
theorem feedback_extra_pair {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    (reflect : ReflectOdds f)
    (dbl : f.symm 9 < f.symm 11 → f.symm 18 < f.symm 22)
    (a : f.symm 1 < f.symm 3) (b : f.symm 3 < f.symm 5)
    (h97 : f.symm 9 < f.symm 7) (d : f.symm 7 < f.symm 18)
    (e : f.symm 3 < f.symm 9) (g : f.symm 9 < f.symm 15) :
    f.symm 9 < f.symm 11 ∧ f.symm 18 < f.symm 22 ∧
    f.symm 15 < f.symm 22 ∧ f.symm 21 < f.symm 15 ∧ f.symm 23 < f.symm 22 := by
  have h75 : f.symm 7 < f.symm 5 := closed_three_ap_law avoid a b (by decide)
  have h911 : f.symm 9 < f.symm 11 := by
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show (9:ℤ) ≠ 11 by decide)) with h|h
    · exact h
    · exact False.elim (h75.asymm (closed_three_ap_law avoid h h97 (by decide)))
  have h := dbl h911
  have h29 : f.symm 29 < f.symm 18 := reflect 9 7 (by decide) d
  have h15 : f.symm 15 < f.symm 22 := reflect 11 29 (by decide) (h29.trans h)
  have h21 : f.symm 21 < f.symm 15 := closed_three_ap_law avoid e g (by decide)
  exact ⟨h911,h,h15,h21,reflect 11 21 (by decide) (h21.trans h15)⟩

/-- Starting with just 1 and 3 before 2, a doubling-invariant
reflection construction cannot keep adding only the forced odds.
Already one of four transitions must introduce an extra pair. -/
theorem feedback_minimal_obstruction {f : ℕ ≃ ℤ} (reflect : ReflectOdds f)
    (dbl : ∀ x y : ℤ, f.symm x < f.symm y → f.symm (2*x) < f.symm (2*y))
    (a : f.symm 1 < f.symm 3) (b : f.symm 3 < f.symm 2)
    (seed : ∀ x : ℤ, x%2 = 1 → f.symm x < f.symm 2 → x = 1 ∨ x = 3)
    (m6 : MinimalOddStep f 2 6) (m4 : MinimalOddStep f 6 4)
    (m18 : MinimalOddStep f 4 18) (m22 : MinimalOddStep f 18 22) :
    HasMonotoneAP f 4 := by
  by_contra avoid
  have s6 (x : ℤ) (odd : x%2 = 1) (lt : f.symm x < f.symm 6) :
      x = 1 ∨ x = 3 ∨ x = 9 ∨ x = 11 := by
    rcases m6 _ odd lt with h|h
    · have := seed x odd h
      omega
    · have := seed (2*6-x) (by omega) h
      omega
  have s4 (x : ℤ) (odd : x%2 = 1) (lt : f.symm x < f.symm 4) : -3 ≤ x ∧ x ≤ 11 := by
    rcases m4 _ odd lt with h|h
    · have := s6 x odd h
      omega
    · have := s6 (2*4-x) (by omega) h
      omega
  have s18 (x : ℤ) (odd : x%2 = 1) (lt : f.symm x < f.symm 18) : x ≤ 11 ∨ 25 ≤ x := by
    rcases m18 _ odd lt with h|h
    · have := s4 x odd h
      omega
    · have := s4 (2*18-x) (by omega) h
      omega
  have h26 : f.symm 2 < f.symm 6 := dbl _ _ a
  have h64 : f.symm 6 < f.symm 4 := dbl _ _ b
  have h29 : f.symm 2 < f.symm 9 := by
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (f.symm.injective.ne (by decide))
    have := seed 9 (by decide) h
    omega
  have later (x : ℤ) (odd : x%2 = 1) (ne : x ≠ 1 ∧ x ≠ 3 ∧ x ≠ 9 ∧ x ≠ 11) :
      f.symm 6 < f.symm x := by
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (f.symm.injective.ne (by omega))
    have := s6 x odd h
    omega
  have h96 : f.symm 9 < f.symm 6 := reflect 3 3 (by decide) (b.trans h26)
  have h74 : f.symm 7 < f.symm 4 :=
    reflect 2 1 (by decide) (a.trans (b.trans (h26.trans h64)))
  have h418 : f.symm 4 < f.symm 18 := dbl 2 9 h29
  obtain ⟨_,_,h15,h21,_⟩ := feedback_extra_pair avoid reflect (dbl 9 11)
    a ((b.trans h26).trans (later 5 (by decide) (by decide)))
    (h96.trans (later 7 (by decide) (by decide))) (h74.trans h418) (b.trans h29)
    (h96.trans (later 15 (by decide) (by decide)))
  rcases m22 21 (by decide) (h21.trans h15) with h|h
  · have := s18 21 (by decide) h
    omega
  · have := s18 23 (by decide) h
    omega

end Erdos195
