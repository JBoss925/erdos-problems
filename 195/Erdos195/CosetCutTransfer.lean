module

public import Erdos195.FirstRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Choose the orientation of a coset so that the last point of the first
completed run has positive coordinate. -/
theorem oriented_first_run (f : ℕ ≃ ℤ) (q r : ℤ) (k : ℕ) (hk : 2 ≤ k) (T D : ℤ)
    (hD : (k : ℤ) ≤ D) :
    ∃ m x : ℤ, (m = q ∨ m = -q) ∧ T ≤ x ∧
      let p := fun z : ℤ => f.symm (m*z+r)
      (∃ A : ℕ → ℤ, NarrowRun k T D A ∧
        ∀ i : ℕ, i < k → p (A i) ≤ p x ∧ x ≤ |A i| + D) ∧
      ∀ B : ℕ → ℤ, NarrowRun k T D B → ¬ (∀ i : ℕ, i < k → p (B i) < p x) := by
  have flip {A : ℕ → ℤ} (h : NarrowRun k T D A) : NarrowRun k T D (fun i => -A i) := by
    obtain ⟨⟨z,d,hd,he⟩,lo,diam⟩ := h
    refine ⟨⟨-z,-d,neg_ne_zero.mpr hd,fun i => by dsimp only; rw [he]; ring⟩,
      fun i hi => by simpa using lo i hi,?_⟩
    intro i j hi hj
    rw [neg_sub_neg]
    exact diam j i hj hi
  obtain ⟨x,hx,seed,first⟩ := first_run (fun z => f.symm (q*z+r)) k hk T D hD
  by_cases hp : 0 ≤ x
  · rw [abs_of_nonneg hp] at hx seed
    exact ⟨q,x,.inl rfl,hx,seed,first⟩
  rw [abs_of_neg (lt_of_not_ge hp)] at hx seed
  obtain ⟨A,hA,h⟩ := seed
  refine ⟨-q,-x,.inr rfl,hx,⟨_,flip hA,?_⟩,?_⟩
  · intro i hi
    simpa using h i hi
  · intro B hB h
    apply first _ (flip hB)
    intro i hi
    simpa using h i hi

/-- Two nonconstant APs in a given coset, fully separated in time and magnitude.
The first sequence is the smaller, later one. -/
def SeparatedRuns (f : ℕ ≃ ℤ) (q r : ℤ) (N : ℕ) (K : ℤ) (k : ℕ) (t : ℕ)
    (A B : ℕ → ℤ) : Prop :=
  (∃ a d : ℤ, d ≠ 0 ∧ ∀ i : ℕ, A i = a+i*d) ∧
  (∃ b e : ℤ, e ≠ 0 ∧ ∀ i : ℕ, B i = b+i*e) ∧
  (∀ i, q ∣ A i-r ∧ q ∣ B i-r) ∧
  ∀ i j : ℕ, i < k → j < k →
    N < f.symm (B j) ∧ f.symm (B j) ≤ t ∧ t < f.symm (A i) ∧ 4*|A i|+K < |B j|

/-- A single slack threshold absorbs any prescribed prefix and the translation
of the coset. -/
theorem lift_separated_runs (f : ℕ ≃ ℤ) (q r : ℤ) (hq : q ≠ 0) (N : ℕ) (K : ℤ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ (k : ℕ) (m : ℤ), (m = q ∨ m = -q) →
      ∀ (t : ℕ) (A B : ℕ → ℤ),
      (∃ a d : ℤ, d ≠ 0 ∧ ∀ i : ℕ, A i = a+i*d) →
      (∃ b e : ℤ, e ≠ 0 ∧ ∀ i : ℕ, B i = b+i*e) →
      (∀ i j : ℕ, i < k → j < k →
        f.symm (m*B j+r) ≤ t ∧ t < f.symm (m*A i+r) ∧ 4*|A i|+M < |B j|) →
      SeparatedRuns f q r N K k t (fun i => m*A i+r) (fun j => m*B j+r) := by
  let R := (Finset.range (N+1)).sup (fun i => (f i).natAbs)
  let M := (R : ℤ) + |K| + 5*|r|
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M,hM,?_⟩
  rintro k m hm t A B ⟨a,d,hd,hA⟩ ⟨b,e,he,hB⟩ cross
  have hm0 : m ≠ 0 := by rcases hm with rfl|rfl <;> simp [hq]
  have dvd (z : ℤ) : q ∣ m*z+r-r := by
    rw [add_sub_cancel_right]
    rcases hm with rfl|rfl <;> simp
  refine ⟨⟨m*a+r,m*d,mul_ne_zero hm0 hd,fun i => by dsimp only; rw [hA]; ring⟩,
    ⟨m*b+r,m*e,mul_ne_zero hm0 he,fun i => by dsimp only; rw [hB]; ring⟩,
    fun i => ⟨dvd _,dvd _⟩,?_⟩
  intro i j hi hj
  obtain ⟨early,late,gap⟩ := cross i j hi hj
  have hm1 : 1 ≤ |m| := abs_pos.mpr hm0
  have prod := mul_lt_mul_of_pos_left gap (abs_pos.mpr hm0)
  have lo := abs_sub (m*B j+r) r
  rw [add_sub_cancel_right, abs_mul] at lo
  have up := abs_add_le (m*A i) r
  rw [abs_mul] at up
  have bound : 4*|m*A i+r| + R + |K| < |m*B j+r| := by
    have big := mul_le_mul_of_nonneg_right hm1 hM
    unfold M at big prod
    linarith
  refine ⟨?_,early,late,by linarith [le_abs_self K, Int.natCast_nonneg R]⟩
  by_contra! h
  have hmax : (f (f.symm (m*B j+r))).natAbs ≤ R :=
    Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
  rw [f.apply_symm_apply] at hmax
  have hz : |m*B j+r| ≤ R := by rw [← Int.natCast_natAbs]; exact_mod_cast hmax
  linarith [abs_nonneg K,abs_nonneg (m*A i+r)]

end Erdos195
