module

public import Erdos195.FiveCost
public import Erdos195.TwoBandsCost
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos195

/-- Each tail has a scale with a violation at one of three prescribed radii.
No hypothesis on the intervening deadlines is required. -/
theorem three_radius_violation {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {a b : ℕ} (slope : 157*a < 424*b) (K L : ℕ) :
    ∃ m ≥ L, ∃ r ∈ ({75*m,90*m,108*m} : Finset ℕ), a*r + K < b*rankGrowth f r := by
  obtain ⟨N,h⟩ := bands_cost hno
  obtain ⟨m,hm,cost⟩ := weighted_cover_cost hno
    (N := N+L+10*K+232*b+1) (fun m hm => h m (by omega)) (2*b)
  refine ⟨m,by omega,?_⟩
  by_contra! no
  have x := no (75*m) (by simp)
  have y := no (90*m) (by simp)
  have z := no (108*m) (by simp)
  have step := Nat.mul_le_mul_right m (show 157*a+1 ≤ 424*b by omega)
  linarith only [step,cost,x,y,z,hm,Nat.zero_le N,Nat.zero_le L]

/-- The deadline test needs only eventual bounds on the specified radii. -/
theorem finite_window_cover_obstruction {B : ℕ → ℕ} (hB : Monotone B)
    {a b : ℕ} (slope : 157*a < 424*b) (K L : ℕ)
    (bound : ∀ m ≥ L, ∀ r ∈ ({75*m,90*m,108*m} : Finset ℕ), b*B r ≤ a*r + K) :
    ∃ R, ¬ FitsWindow B R := by
  by_contra! h
  obtain ⟨f,hno,hf⟩ := (fits_all_iff hB).mp h
  obtain ⟨m,hm,r,mem,lt⟩ := three_radius_violation hno slope K L
  exact lt.not_ge ((Nat.mul_le_mul_left b (hf r)).trans (bound m hm r mem))

/-- Even arbitrarily large deadlines elsewhere cannot repair a deficient pair. -/
theorem finite_window_pair_obstruction {B : ℕ → ℕ} (hB : Monotone B) (k : ℕ)
    (bad : B k + B (3*k) < 8*k + 3*(k-2-3*k/5)) : ∃ R, ¬ FitsWindow B R := by
  by_contra! h
  obtain ⟨f,hno,hf⟩ := (fits_all_iff hB).mp h
  exact bad.not_ge ((paired_deadlines hno k).trans (Nat.add_le_add (hf _) (hf _)))

end Erdos195
