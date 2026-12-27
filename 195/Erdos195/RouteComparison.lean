module

public import Erdos195.StepSpectrum
public import Erdos195.ShellAnnulus
public import Erdos195.ReflectionCost
public import Erdos195.MassProfile

@[expose] public section
namespace Erdos195

/-- Even testing every starting point, both directions, and every scale
with a finite menu of odd parts cannot prove the mass conjecture. -/
theorem restricted_mass_escape (Q : ℕ → ℕ) {C : ℝ} (hc : 1 ≤ C) :
    ∃ w : ℤ → ℝ, (∀ x, 0 < w x) ∧ Summable w ∧
      ∀ (a : ℤ) (n : ℕ) (q : ℤ), q%2 = 1 → q.natAbs ≤ Q n →
        let d := 2^n*q
        C*w a < w (a+d) ∨ C*w (a+d) < w (a+2*d) ∨ C*w (a+2*d) < w (a+3*d) := by
  obtain ⟨f,miss⟩ := finite_fiber_escape Q
  obtain ⟨w,pos,sum,rise⟩ := geometric_mass_encoding f hc
  refine ⟨w,pos,sum,?_⟩
  intro a n q odd small d
  have ne : d ≠ 0 := mul_ne_zero (by positivity) (by omega)
  by_contra! h
  exact miss ⟨a,n,q,odd,small,rise _ _ (by omega) h.1,rise _ _ (by omega) h.2.1,
    rise _ _ (by omega) h.2.2⟩

/-- The shell ordering and feedback reflection cannot be imposed on the
same listing. A single odd step in the second transition suffices. -/
theorem shell_not_reflecting {B : ℕ → ℤ} {m : ℤ → ℕ} {pref : ℕ → ℕ → ℤ}
    {f : ℕ ≃ ℤ} (pos : ∀ i, 0 < B i) (grow : ∀ i, 8 * B i ≤ B (i+1))
    (up : ∀ x, |x| < B (m x+1)) (lo : ∀ x, 0 < m x → B (m x) ≤ |x|)
    (flip : ∀ i, pref (i+1) 0 = 1-pref i 0)
    (bits : ∀ i, pref i 0 = 0 ∨ pref i 0 = 1)
    (order : ∀ (k : ℕ) (x d q : ℤ), q%2 = 1 → d = 2^k*q →
      f.symm x < f.symm (x+d) → m x ≤ m (x+d) ∧
        (m x = m (x+d) → centeredDigit k x = pref (m x) k)) :
    ¬ ReflectOdds f := by
  intro sym
  have := pos 0
  have : 8 * B 0 ≤ B 1 := grow 0
  have : 8 * B 1 ≤ B 2 := grow 1
  let d := 2*(B 2/2)-1
  have odd : d%2 = 1 := by unfold d; omega
  obtain ⟨a,_,u,v,w⟩ := shell_annulus pos grow up lo flip bits order (j := 1)
    (by decide) (by norm_num; omega) odd (show d = 2^0*d by simp)
    (by norm_num; unfold d; omega) (by norm_num; unfold d; omega)
  have block (x : ℤ) (h : x%2 = 1) (e : f.symm x < f.symm (x+d)) :
      f.symm (x+2*d) < f.symm (x+d) := by
    have t := sym ((x+d)/2) x h
    rw [show 2*((x+d)/2) = x+d by omega,show 4*((x+d)/2)-x = x+2*d by omega] at t
    exact t e
  by_cases h : a%2 = 1
  · exact v.asymm (block a h u)
  · have t := block (a+d) (by omega)
    rw [show a+d+d = a+2*d by omega,show a+d+2*d = a+3*d by omega] at t
    exact w.asymm (t v)

end Erdos195
