module

public import Erdos195.ShellOrder
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos195

/-- The allowed steps are indexed by their exact valuation and signed odd part. -/
def HitsSteps (f : ℕ ≃ ℤ) (S : ℕ → ℤ → Prop) : Prop :=
  ∃ (a : ℤ) (n : ℕ) (q : ℤ), q%2 = 1 ∧ S n q ∧
    let d := 2^n*q
    f.symm a < f.symm (a+d) ∧ f.symm (a+d) < f.symm (a+2*d) ∧
      f.symm (a+2*d) < f.symm (a+3*d)

private theorem boundary_listing (B : ℕ → ℤ) (pos : ∀ j, 0 < B j)
    (grow : ∀ j, 8*B j ≤ B (j+1)) (S : ℕ → ℤ → Prop)
    (gap : ∀ j n q, q%2 = 1 → S n q → (2 : ℤ)^n ≤ 2*B j →
      3*|2^n*q| + B j < B (j+1) ∨ B (j+1)+B j ≤ |2^n*q|) :
    ∃ f : ℕ ≃ ℤ, ¬ HitsSteps f S := by
  have mono : Monotone B := monotone_nat_of_le_succ fun i => by
    have := pos i
    have := grow i
    omega
  have gt (i : ℕ) : (i : ℤ) < B i := by
    induction i with
    | zero => simpa using pos 0
    | succ i ih => have := grow i; omega
  have existsIndex (x : ℤ) : ∃ i : ℕ, |x| < B (i+1) := by
    refine ⟨x.natAbs,?_⟩
    have := gt (x.natAbs+1)
    have := Int.natCast_natAbs x
    omega
  let m (x : ℤ) := Nat.find (existsIndex x)
  have up (x : ℤ) : |x| < B (m x+1) := Nat.find_spec (existsIndex x)
  have lo (x : ℤ) (h : 0 < m x) : B (m x) ≤ |x| := by
    have t := Nat.find_min (existsIndex x) (show m x - 1 < m x by omega)
    rw [Nat.sub_add_cancel h] at t
    exact le_of_not_gt t
  let pref (j n : ℕ) : ℤ := ((j : ℤ) + m (2^n / 2))%2
  have bits (j n : ℕ) : pref j n = 0 ∨ pref j n = 1 := Int.emod_two_eq_zero_or_one _
  have flip (n j : ℕ) : pref (j+1) n = 1-pref j n := by unfold pref; omega
  have zero (n j : ℕ) (l : 2*B j < (2 : ℤ)^n) (u : (2 : ℤ)^n < 2*B (j+1)) :
      pref j n = 0 := by
    let t := (2 : ℤ)^n / 2
    have eq : |t| = t := abs_of_nonneg (by unfold t; have := pos j; omega)
    have same : m t = j := by
      rcases lt_trichotomy (m t) j with h|h|h
      · have : B (m t+1) ≤ B j := mono h
        have := up t
        unfold t at *
        omega
      · exact h
      · have : B (j+1) ≤ B (m t) := mono h
        have := lo t (by omega)
        unfold t at *
        omega
    change ((j : ℤ)+m t)%2 = 0
    rw [same]
    omega
  have finite (j : ℕ) : {x | m x ≤ j}.Finite := by
    apply (Set.finite_Icc (-B (j+1)) (B (j+1))).subset
    intro x hx
    have h : |x| < B (j+1) := (up x).trans_le (mono (Nat.succ_le_succ hx))
    have := le_abs_self x
    have := neg_le_abs x
    exact ⟨by omega,by omega⟩
  obtain ⟨f,ord⟩ := shell_listing m pref bits finite
  refine ⟨f,?_⟩
  rintro ⟨a,n,q,odd,mem,h⟩
  apply dyadic_shell_obstruction (a := a) pos grow (fun j => gap j n q odd mem)
    up lo (flip n) (zero n) odd rfl
  intro i il iu
  rw [show a+(i+1)*(2^n*q) = a+i*(2^n*q)+2^n*q by ring]
  apply ord n _ _ q odd rfl
  dsimp only at h
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · simpa using h.1
  · simpa [two_mul,add_assoc] using h.2.1
  · rw [show a+2*(2^n*q)+2^n*q = a+3*(2^n*q) by ring]
    exact h.2.2

/-- Every family of steps forcing a monotone four-term progression must
already meet all sufficiently large factor-three windows using only a
bounded set of valuations. The additive margin is fixed for the family. -/
theorem universal_steps_spectrum (S : ℕ → ℤ → Prop) (force : ∀ f, HitsSteps f S) :
    ∃ R : ℤ, 0 < R ∧ ∀ X : ℤ, 8*R ≤ 3*X+R →
      ∃ (n : ℕ) (q : ℤ), q%2 = 1 ∧ S n q ∧ (2 : ℤ)^n ≤ 2*R ∧
        X ≤ |2^n*q| ∧ |2^n*q| < 3*X+2*R := by
  by_contra! fail
  have pick (R : ℤ) : ∃ T : ℤ, 8*R ≤ T ∧ ∀ n q, q%2 = 1 → S n q →
      (2 : ℤ)^n ≤ 2*R → 3*|2^n*q|+R < T ∨ T+R ≤ |2^n*q| := by
    by_cases h : 0 < R
    · obtain ⟨X,hx,avoid⟩ := fail R h
      refine ⟨3*X+R,hx,?_⟩
      intro n q odd mem le
      have := avoid n q odd mem le
      omega
    · exact ⟨8*R,le_rfl,fun n _ _ _ le => False.elim
        ((by positivity : (0 : ℤ) < 2^n).not_ge (by omega))⟩
  choose next hnext using pick
  let B (j : ℕ) := next^[j] 1
  have step (j : ℕ) : B (j+1) = next (B j) := Function.iterate_succ_apply' _ _ _
  have grow (j : ℕ) : 8*B j ≤ B (j+1) := by rw [step]; exact (hnext _).1
  have pos (j : ℕ) : 0 < B j := by
    induction j with
    | zero => exact Int.zero_lt_one
    | succ j ih => have := grow j; omega
  obtain ⟨f,miss⟩ := boundary_listing B pos grow S (fun j => by rw [step]; exact (hnext _).2)
  exact miss (force f)

/-- One actual listing simultaneously avoids the selected signed steps
at every valuation, with no growth restriction on the cutoffs. -/
theorem finite_fiber_escape (Q : ℕ → ℕ) :
    ∃ f : ℕ ≃ ℤ, ¬ HitsSteps f (fun n q => q.natAbs ≤ Q n) := by
  by_contra! force
  obtain ⟨R,hr,g⟩ := universal_steps_spectrum _ force
  let M := (Finset.range ((2*R).toNat+1)).sup Q
  obtain ⟨n,q,_,hq,p,l,_⟩ := g (2*R*(M+1)+8*R) (by nlinarith [Int.natCast_nonneg M])
  have nn : (n : ℤ) < 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  have le : q.natAbs ≤ M := hq.trans (Finset.le_sup (f := Q) (Finset.mem_range.mpr (by omega)))
  have absq : |q| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast le
  have e := mul_le_mul p absq (abs_nonneg _) (by omega)
  rw [abs_mul,abs_of_pos (by positivity : (0 : ℤ) < 2^n)] at l
  linarith

end Erdos195
