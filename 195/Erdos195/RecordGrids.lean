module

public import Erdos195.Record65
public import Erdos195.RecordWindows
public import Erdos195.Obstructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- In the grid with step m centered at the positive record x, the
coefficient 65 always represents x. No radial hypothesis is needed. -/
theorem record_grid_inversion {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {x : ℤ} (hx : 0 < x) (hr : OutwardRecord f x) {m : ℤ} (hm : 0 < m) :
    ∃ a b : ℤ, |a| ≤ 390 ∧ |b| ≤ 390 ∧ 4 * |a| < |b| ∧
      f.symm (m*b + (x-65*m)) < f.symm (m*a + (x-65*m)) := by
  obtain ⟨g,hg,iso⟩ :=
    exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hm.ne' (x-65*m)
  have hrec : ∀ y : ℤ, 65 < y → g.symm 65 < g.symm y := by
    intro y hy
    apply (iso 65 y).mpr
    rw [show m*65 + (x-65*m) = x by ring]
    exact hr _ (.inl ⟨hx.le, by nlinarith⟩)
  by_contra hn
  apply Record65.contradiction hg (by norm_num : (4 : ℝ) < 389 / 97) _ hrec
  intro a b hw h
  have hgap : 4 * |a| < |b| := by exact_mod_cast h
  rcases lt_or_gt_of_ne (g.symm.injective.ne (show a ≠ b by intro hEq; rw [hEq] at hgap; have := abs_nonneg b; omega)) with h' | h'
  · exact h'
  · exact (hn ⟨a,b,hw.1,hw.2,hgap,(iso b a).mp h'⟩).elim

/-- A block of sufficiently many consecutive grid choices contains a progression
with the same pair of coefficients. The bound W is uniform in the listing,
the record, and even the assignment of positive steps. -/
theorem repeated_grid_inversions (k : ℕ) (hk : 1 ≤ k) :
    ∃ W : ℕ, ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ x : ℤ, 0 < x → OutwardRecord f x →
      ∀ m : ℕ → ℤ, (∀ i, i < W → 0 < m i) →
      ∃ a b : ℤ, |a| ≤ 390 ∧ |b| ≤ 390 ∧ 4 * |a| < |b| ∧
        ∃ s d : ℕ, 0 < d ∧ s + k*d < W ∧ ∀ j : ℕ, j < k →
          let t := m (s+j*d)
          f.symm (t*b + (x-65*t)) < f.symm (t*a + (x-65*t)) := by
  classical
  obtain ⟨W,hW⟩ := van_der_waerden k hk (781*781) (by decide)
  refine ⟨W, ?_⟩
  intro f hno x hx hr m hm
  let t (i : ℕ) := max (m i) 1
  choose a b ha hb hg hi using fun i : ℕ =>
    record_grid_inversion hno hx hr (show 0 < t i by unfold t; omega)
  let c (i : ℕ) : Fin (781*781) :=
    ⟨(a i+390).toNat * 781 + (b i+390).toNat, by
      have := abs_le.mp (ha i)
      have := abs_le.mp (hb i)
      omega⟩
  obtain ⟨s,d,hd,hs,hc⟩ := hW c
  refine ⟨a s,b s,ha s,hb s,hg s,s,d,hd,hs,?_⟩
  intro j hj
  have hjw : s+j*d < W := by nlinarith
  have he := congrArg Fin.val (hc j hj)
  dsimp [c] at he
  have ha₁ := abs_le.mp (ha s)
  have hb₁ := abs_le.mp (hb s)
  have ha₂ := abs_le.mp (ha (s+j*d))
  have hb₂ := abs_le.mp (hb (s+j*d))
  have ea : a (s+j*d) = a s := by omega
  have eb : b (s+j*d) = b s := by omega
  have ht : t (s+j*d) = m (s+j*d) := max_eq_left (hm _ hjw)
  simpa only [ht,ea,eb] using hi (s+j*d)

end Erdos195
