module

public import Erdos195.SwitchAnchors
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- On each successful positive step, select any decreasing triple in the
first nine positions. Values on failed steps are unrestricted. -/
def ValidRaySelector (f : ℕ ≃ ℤ) (a : ℤ) (pick : ℤ → ℤ × ℤ × ℤ) : Prop :=
  ∀ d : ℤ, 0 < d →
    let p := fun l : ℤ => f.symm (a+l*d)
    RayDrop p 9 →
    let (i,j,k) := pick d
    1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ 9 ∧ p k < p j ∧ p j < p i

/-- In every coset, a whole subclass of anchors forces changes even between
consecutive successful steps restricted to multiples of the modulus. -/
theorem coset_switches {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {m : ℤ} (hm : 0 < m) (b : ℤ) :
    ∃ r : Fin 50400, ∀ a : ℤ, a%50400 = r.val →
      ∀ pick : ℤ → ℤ × ℤ × ℤ, ValidRaySelector f (m*a+b) pick → ∀ N : ℕ,
        let hit := fun d : ℤ => RayDrop (fun l => f.symm (m*a+b+l*d)) 9
        ∃ d e : ℤ, (N : ℤ) < d ∧ d < e ∧ m ∣ d ∧ m ∣ e ∧
          hit d ∧ hit e ∧ pick d ≠ pick e ∧
          ∀ v : ℤ, d < v → v < e → m ∣ v → ¬ hit v := by
  obtain ⟨g,hg,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hm.ne' b
  obtain ⟨r,sw⟩ := switch_residue hg
  refine ⟨r,?_⟩
  intro a ha pick valid N hit
  have cmp (d i j : ℤ) :
      g.symm (a+i*d) < g.symm (a+j*d) ↔
        f.symm (m*a+b+i*(m*d)) < f.symm (m*a+b+j*(m*d)) := by
    have eq (l : ℤ) : m*(a+l*d)+b = m*a+b+l*(m*d) := by ring
    rw [iso,eq,eq]
  have lift (d : ℤ) : RayDrop (fun l => g.symm (a+l*d)) 9 ↔ hit (m*d) := by
    unfold hit RayDrop
    simp only [cmp]
  have good : ValidRaySelector g a (fun d => pick (m*d)) := by
    intro d hd p h
    have ok := valid (m*d) (mul_pos hm hd) ((lift d).mp h)
    obtain ⟨i,j,k,hp⟩ : ∃ i j k, pick (m*d) = (i,j,k) := ⟨_,_,_,rfl⟩
    simp only [hp,p,cmp] at ok ⊢
    exact ok
  obtain ⟨d,e,nd,de,hd,he,ne,gap⟩ :=
    consecutive_switches (sw a ha) (fun d => pick (m*d)) good N
  refine ⟨m*d,m*e,nd.trans_le (le_mul_of_one_le_left (by omega) hm),
    mul_lt_mul_of_pos_left de hm,dvd_mul_right _ _,dvd_mul_right _ _,
    (lift d).mp hd,(lift e).mp he,ne,?_⟩
  rintro _ lo hi ⟨v,rfl⟩ h
  exact gap v (lt_of_mul_lt_mul_left lo hm.le) (lt_of_mul_lt_mul_left hi hm.le)
    ((lift v).mpr h)

/-- One pair of distinct choices defeats all candidate periods up to n at
once, even if periodicity is required only between successful steps. The
offset b is arbitrary, so every block of 50400 anchors spaced n! apart
contains such an anchor. -/
theorem simultaneous_period_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (n : ℕ) (b : ℤ) :
    ∃ r : Fin 50400, ∀ a : ℤ, a%50400 = r.val →
      ∀ pick : ℤ → ℤ × ℤ × ℤ, ValidRaySelector f ((n.factorial : ℤ)*a+b) pick →
        ∀ N : ℕ,
        let hit := fun d : ℤ => RayDrop (fun l => f.symm ((n.factorial : ℤ)*a+b+l*d)) 9
        ∃ d e : ℤ, (N : ℤ) < d ∧ d < e ∧ hit d ∧ hit e ∧ pick d ≠ pick e ∧
          ∀ q : ℕ, 0 < q → q ≤ n → (q : ℤ) ∣ d ∧ (q : ℤ) ∣ e := by
  have pos : 0 < (n.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos n
  obtain ⟨r,sw⟩ := coset_switches hno pos b
  refine ⟨r,?_⟩
  intro a ha pick valid N hit
  obtain ⟨d,e,nd,de,md,me,hd,he,ne,_⟩ := sw a ha pick valid N
  refine ⟨d,e,nd,de,hd,he,ne,?_⟩
  intro q hq qn
  have dv : (q : ℤ) ∣ (n.factorial : ℤ) := by exact_mod_cast Nat.dvd_factorial hq qn
  exact ⟨dv.trans md,dv.trans me⟩

end Erdos195
