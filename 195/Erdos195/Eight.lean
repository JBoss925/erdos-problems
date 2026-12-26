module

public import Erdos195.RecordOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Every binary string of length eight contains a constant triple
or the pattern 0011 on equally spaced positions. -/
private theorem eight_bits (c : ℕ → Bool)
    (triple : ∀ i s : ℕ, 0 < s → i+2*s ≤ 7 →
      ¬ (c i = c (i+s) ∧ c (i+s) = c (i+2*s)))
    (quad : ∀ i s : ℕ, 0 < s → i+3*s ≤ 7 →
      ¬ (c i = false ∧ c (i+s) = false ∧ c (i+2*s) = true ∧ c (i+3*s) = true)) :
    False := by
  have check : ∀ a b c d e f g h : Bool,
      ((a == b && b == c) ||
       (b == c && c == d) ||
       (c == d && d == e) ||
       (d == e && e == f) ||
       (e == f && f == g) ||
       (f == g && g == h) ||
       (a == c && c == e) ||
       (b == d && d == f) ||
       (c == e && e == g) ||
       (d == f && f == h) ||
       (a == d && d == g) ||
       (b == e && e == h) ||
       (a == false && b == false && c == true && d == true) ||
       (b == false && c == false && d == true && e == true) ||
       (c == false && d == false && e == true && f == true) ||
       (d == false && e == false && f == true && g == true) ||
       (e == false && f == false && g == true && h == true) ||
       (a == false && c == false && e == true && g == true) ||
       (b == false && d == false && f == true && h == true)) = true := by decide +kernel
  have test := check (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] at test
  rcases test with bad|bad|bad|bad|bad|bad|bad|bad|bad|bad|bad|bad|bad|bad|bad|bad|bad|bad|bad
  · exact triple 0 1 (by decide) (by decide) bad
  · exact triple 1 1 (by decide) (by decide) bad
  · exact triple 2 1 (by decide) (by decide) bad
  · exact triple 3 1 (by decide) (by decide) bad
  · exact triple 4 1 (by decide) (by decide) bad
  · exact triple 5 1 (by decide) (by decide) bad
  · exact triple 0 2 (by decide) (by decide) bad
  · exact triple 1 2 (by decide) (by decide) bad
  · exact triple 2 2 (by decide) (by decide) bad
  · exact triple 3 2 (by decide) (by decide) bad
  · exact triple 0 3 (by decide) (by decide) bad
  · exact triple 1 3 (by decide) (by decide) bad
  · exact quad 0 1 (by decide) (by decide) ⟨bad.1.1.1,bad.1.1.2,bad.1.2,bad.2⟩
  · exact quad 1 1 (by decide) (by decide) ⟨bad.1.1.1,bad.1.1.2,bad.1.2,bad.2⟩
  · exact quad 2 1 (by decide) (by decide) ⟨bad.1.1.1,bad.1.1.2,bad.1.2,bad.2⟩
  · exact quad 3 1 (by decide) (by decide) ⟨bad.1.1.1,bad.1.1.2,bad.1.2,bad.2⟩
  · exact quad 4 1 (by decide) (by decide) ⟨bad.1.1.1,bad.1.1.2,bad.1.2,bad.2⟩
  · exact quad 0 2 (by decide) (by decide) ⟨bad.1.1.1,bad.1.1.2,bad.1.2,bad.2⟩
  · exact quad 1 2 (by decide) (by decide) ⟨bad.1.1.1,bad.1.1.2,bad.1.2,bad.2⟩

/-- Along either ray, eight terms already force a point that is neither
record type once the starting magnitude exceeds 3/2 of the step.
A triple of outward records can be extended on the right and a triple
of cover records on the left. The remaining binary patterns force a
four-term progression with two records of each kind. -/
theorem nonrecord_on_eight {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (a d : ℤ) (ray : (0 < d ∧ 3*d < 2*a) ∨ (d < 0 ∧ 2*a < 3*d)) :
    ∃ i : ℕ, i ≤ 7 ∧ ¬ OutwardRecord f (a+i*d) ∧ ¬ CoverRecord f (a+i*d) := by
  classical
  by_contra! all
  let c := fun i : ℕ => decide (¬ OutwardRecord f (a+i*d))
  have out (i : ℕ) (hi : c i = false) : OutwardRecord f (a+i*d) :=
    of_not_not (of_decide_eq_false hi)
  have cov (i : ℕ) (bi : i ≤ 7) (hi : c i = true) : CoverRecord f (a+i*d) :=
    all i bi (of_decide_eq_true hi)
  have geo (i s : ℕ) (hs : 0 < s) (sb : s ≤ 3) :
      (0 < (s : ℤ)*d ∧ (s : ℤ)*d < 2*(a+i*d)) ∨
      ((s : ℤ)*d < 0 ∧ 2*(a+i*d) < (s : ℤ)*d) := by
    have pos : (0 : ℤ) < s := by omega
    have bound : (s : ℤ) ≤ 3 := by omega
    rcases ray with h|h
    · left
      exact ⟨mul_pos pos h.1, by linarith [mul_le_mul_of_nonneg_right bound h.1.le, mul_nonneg (Int.natCast_nonneg i) h.1.le]⟩
    · right
      exact ⟨mul_neg_of_pos_of_neg pos h.1, by linarith [mul_le_mul_of_nonpos_right bound h.1.le, mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg i) h.1.le]⟩
  have e1 (i s : ℕ) : a+↑(i+s)*d = a+i*d+s*d := by push_cast; ring
  have e2 (i s : ℕ) : a+↑(i+2*s)*d = a+i*d+2*(s*d) := by push_cast; ring
  have e3 (i s : ℕ) : a+↑(i+3*s)*d = a+i*d+3*(s*d) := by push_cast; ring
  rw [hasMonotoneAP_four_iff] at hno
  apply eight_bits c
  · rintro i s hs hi ⟨h1,h2⟩
    have := geo i s hs (by omega)
    apply hno
    cases h : c i with
    | false =>
      have o0 := out i h
      have o1 := out _ (h1.symm.trans h)
      have o2 := out _ (h2.symm.trans (h1.symm.trans h))
      rw [e1] at o1
      rw [e2] at o2
      exact ⟨a+i*d,s*d,by omega,o0 _ (by omega),o1 _ (by omega),o2 _ (by omega)⟩
    | true =>
      have c0 := cov i (by omega) h
      have c1 := cov (i+s) (by omega) (h1.symm.trans h)
      have c2 := cov (i+2*s) hi (h2.symm.trans (h1.symm.trans h))
      rw [e1] at c1
      rw [e2] at c2
      let y := a+i*d
      let t := (s : ℤ)*d
      refine ⟨y-t,t,by unfold t; omega,?_⟩
      rw [sub_add_cancel,show y-t+2*t = y+t by ring,show y-t+3*t = y+2*t by ring]
      exact ⟨c0 _ (by unfold y t; simp only [abs_eq_max_neg]; omega),
        c1 _ (by unfold y; simp only [abs_eq_max_neg]; omega),
        c2 _ (by unfold y t; simp only [abs_eq_max_neg]; omega)⟩
  · rintro i s hs hi ⟨h0,h1,h2,h3⟩
    have := geo i s hs (by omega)
    have o0 := out _ h0
    have o1 := out _ h1
    have c3 := cov (i+3*s) hi h3
    rw [e1] at o1
    rw [e3] at c3
    apply hno
    exact ⟨a+i*d,s*d,by omega,o0 _ (by omega),o1 _ (by omega),
      c3 _ (by simp only [abs_eq_max_neg]; omega)⟩

/-- Starting two steps later removes the distance condition, including
for progressions beginning at zero in either direction. -/
theorem nonrecord_on_ten {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (a d : ℤ) (ray : (0 ≤ a ∧ 0 < d) ∨ (a ≤ 0 ∧ d < 0)) :
    ∃ i : ℕ, 2 ≤ i ∧ i ≤ 9 ∧ ¬ OutwardRecord f (a+i*d) ∧ ¬ CoverRecord f (a+i*d) := by
  obtain ⟨i,hi,neither⟩ := nonrecord_on_eight hno (a+2*d) d (by omega)
  refine ⟨i+2,by omega,by omega,?_⟩
  rw [show a+↑(i+2)*d = a+2*d+i*d by push_cast; ring]
  exact neither

end Erdos195
