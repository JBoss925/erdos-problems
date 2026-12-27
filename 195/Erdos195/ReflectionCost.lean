module

public import Erdos195.ExtraPair
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- Follow the translation produced by two reflections up to its first
exit from the earlier odd set. The exit still precedes the later center. -/
private theorem first_exit {f : ℕ ≃ ℤ} (sym : ReflectOdds f)
    {a b x : ℤ} (ab : f.symm (2*a) < f.symm (2*b))
    (odd : x%2 = 1) (inside : f.symm x < f.symm (2*a)) :
    ∃ y : ℤ, f.symm (2*a) < f.symm y ∧ f.symm y < f.symm (2*b) ∧
      4*(b-a) ∣ y-x := by
  let d := 4*(b-a)
  let z (n : ℕ) := x+d*n
  have ne : d ≠ 0 := by
    have := f.symm.injective.ne_iff.mp ab.ne
    unfold d
    omega
  have inj : Function.Injective z := by
    intro i j e
    exact_mod_cast (mul_left_cancel₀ ne (add_left_cancel e) : (i : ℤ) = j)
  have exits : ∃ n, ¬ f.symm (z n) < f.symm (2*a) := by
    by_contra! h
    apply Set.infinite_range_of_injective (f.symm.injective.comp inj)
    exact (Set.finite_Iio (f.symm (2*a))).subset (by rintro _ ⟨i,rfl⟩; exact h i)
  let n := Nat.find exits
  have went : ¬ f.symm (z n) < f.symm (2*a) := Nat.find_spec exits
  have pos : 0 < n := by
    by_contra! h
    have : z n = x := by simp [z,show n = 0 by omega]
    exact went (this.symm ▸ inside)
  have prev := not_not.mp (Nat.find_min exits (show n-1 < n by omega))
  have step : z n = 4*b-(4*a-z (n-1)) := by
    unfold z d
    rw [Nat.cast_sub pos,Nat.cast_one]
    ring
  have parity (i : ℕ) : z i%2 = 1 := by
    unfold z d
    rw [mul_assoc]
    omega
  have lt := sym a _ (parity _) prev
  have hi := sym b _ (by have := parity (n-1); omega) (lt.trans ab)
  rw [← step] at hi
  have diff : 2*a ≠ z n := by have := parity n; omega
  refine ⟨z n,lt_of_le_of_ne (le_of_not_gt went) (f.symm.injective.ne diff),hi,?_⟩
  exact ⟨n,by unfold z d; ring⟩

/-- A long fixed block of odd predecessors gives a rank gap proportional
to the distance between even centers, truncated at the block size.
This needs only reflection, without a hypothesis of AP avoidance. -/
theorem reflection_rank_gap {f : ℕ ≃ ℤ} (sym : ReflectOdds f)
    (K : ℕ) (a b : ℤ) (ab : f.symm (2*a) < f.symm (2*b))
    (seed : ∀ i : ℕ, i < 2*K → f.symm (2*i+1) < f.symm (2*a)) :
    f.symm (2*a) + 1 + 2*min K (b-a).natAbs ≤ f.symm (2*b) := by
  classical
  let m := 2*min K (b-a).natAbs
  have step (i : ℕ) (hi : i < m) := first_exit sym ab
    (show (2*(i : ℤ)+1)%2 = 1 by omega) (seed i (by unfold m at hi; omega))
  choose! y hy using step
  have bound : (Finset.range m).card ≤ (Finset.Ioo (f.symm (2*a)) (f.symm (2*b))).card := by
    apply Finset.card_le_card_of_injOn (fun i => f.symm (y i))
    · intro i hi
      obtain ⟨l,r,_⟩ := hy i (Finset.mem_range.mp hi)
      exact Finset.mem_Ioo.mpr ⟨l,r⟩
    · intro i hi j hj eq
      have h := f.symm.injective eq
      have u := Finset.mem_range.mp hi
      have v := Finset.mem_range.mp hj
      have d := Int.dvd_sub (hy i u).2.2 (hy j v).2.2
      rw [h] at d
      have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
        rw [Int.natAbs_mul]
        change _ < 4*(b-a).natAbs
        unfold m at u v
        omega)
      omega
  rw [Finset.card_range,Nat.card_Ioo] at bound
  unfold m at bound
  omega

end Erdos195
