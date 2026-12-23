module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Erdos195

/-- Two scales in any positive open interval can be iterated equally many
times to give a ratio in any prescribed open subinterval of (0,1).
Choose their ratio above A/B so that the first power below B still exceeds A. -/
theorem scale_overlap {A B u v : ℝ} (ha : 0 < A) (hab : A < B) (hb : B < 1)
    (hu : 0 < u) (huv : u < v) :
    ∃ p q : ℝ, u < p ∧ p < q ∧ q < v ∧
      ∃ k : ℕ, A * q^k < p^k ∧ p^k < B * q^k := by
  obtain ⟨q, huq, hqv⟩ := exists_between huv
  have hq := hu.trans huq
  have hB := ha.trans hab
  have hratio : A / B < 1 := (div_lt_one hB).mpr hab
  have hgap : max u (A / B * q) < q :=
    max_lt huq (mul_lt_of_lt_one_left hq hratio)
  obtain ⟨p, hp, hpq⟩ := exists_between hgap
  obtain ⟨hup, hlow⟩ := max_lt_iff.mp hp
  have hpos : 0 < p / q := div_pos (hu.trans hup) hq
  have hstep : A < p / q * B := (div_lt_iff₀ hB).mp ((lt_div_iff₀ hq).mpr hlow)
  have hex : ∃ n : ℕ, (p / q)^n < B :=
    exists_pow_lt_of_lt_one hB ((div_lt_one hq).mpr hpq)
  refine ⟨p, q, hup, hpq, hqv, Nat.find hex, ?_⟩
  have hupper := Nat.find_spec hex
  have hlower : A < (p / q) ^ Nat.find hex := by
    have hn : 0 < Nat.find hex := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, pow_zero] at hupper
      exact (not_lt.mpr hb.le) hupper
    have hprev : B ≤ (p / q) ^ (Nat.find hex - 1) :=
      le_of_not_gt (Nat.find_min hex (Nat.sub_lt hn Nat.one_pos))
    have h := hstep.trans_le (mul_le_mul_of_nonneg_left hprev hpos.le)
    rwa [← pow_succ', Nat.sub_add_cancel hn] at h
  rw [div_pow] at hlower hupper
  exact ⟨(lt_div_iff₀ (pow_pos hq _)).mp hlower,
    (div_lt_iff₀ (pow_pos hq _)).mp hupper⟩

end Erdos195
