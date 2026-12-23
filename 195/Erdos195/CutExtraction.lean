module

public import Erdos195.GridRuns
public import Erdos195.PairCut
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

private theorem subrun {k L W s d : ℕ} (hd : 0 < d) (hs : s+L*d < W)
    {P : ℕ → Prop} (h : IndexRun k L (fun i => P (s+i*d))) : IndexRun k W P := by
  obtain ⟨u,v,hv,hb,hp⟩ := h
  refine ⟨s+u*d,v*d,by positivity,?_,?_⟩
  · have := mul_lt_mul_of_pos_right hb hd
    rw [add_mul, mul_assoc] at this
    omega
  · intro i hi
    simpa only [add_mul, mul_assoc, add_assoc] using hp i hi

/-- Extract two separated nonconstant progressions from a repeated
comparison. The first completed run rules out a constant inner column
and replaces a constant outer column. -/
theorem extract_cut (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : ℕ, k ≤ L ∧ ∀ (W : ℕ) (p : ℤ → ℕ) (x T M : ℤ), Function.Injective p →
    0 ≤ M → 100000*((W : ℤ)+(M+455*W)+1) < x → T ≤ x →
    (∃ A : ℕ → ℤ, NarrowRun k T (455*W) A ∧
      ∀ i : ℕ, i < k → p (A i) ≤ p x ∧ x ≤ |A i| + 455*W) →
    (∀ B : ℕ → ℤ, NarrowRun k T (455*W) B → ¬ (∀ i : ℕ, i < k → p (B i) < p x)) →
    ∀ a b : ℤ, |a| ≤ 390 → |b| ≤ 390 →
    (4*|a| < |b| ∨ (a = 65 ∧ 65 < b)) →
    IndexRun L W (fun i => p (gridPoint x i b) < p (gridPoint x i a)) →
    ∃ t : ℕ, ∃ A B : ℕ → ℤ, NarrowRun k 0 (455*W) A ∧ NarrowRun k 0 (455*W) B ∧
      ∀ i j : ℕ, i < k → j < k →
        p (B j) ≤ t ∧ t < p (A i) ∧ 4*|A i| + M < |B j| := by
  obtain ⟨L,hL,split⟩ := pair_cut k hk
  refine ⟨L,hL,?_⟩
  intro W p x T M hp hm hx hT seed first a b ha hb alt run
  have hm' : 0 ≤ M+455*(W : ℤ) := by omega
  have xp : 0 < x := by omega
  have pivot (i : ℕ) : gridPoint x i 65 = x := by simp [gridPoint]
  have short : IndexRun k W (fun i => p (gridPoint x i b) < p (gridPoint x i a)) := by
    obtain ⟨s,d,hd,hs,h⟩ := run
    exact ⟨s,d,hd,by nlinarith,fun i hi => h i (by omega)⟩
  have ne : a ≠ 65 := by
    intro he
    subst a
    have bo : 65 < |b| := by
      rcases alt with h | h
      · norm_num at h; omega
      · exact h.2.trans_le (le_abs_self _)
    obtain ⟨B,hB,loc⟩ := grid_run (x := x) hb (by rintro rfl; norm_num at bo) short
    apply first B ⟨hB.1,?_,hB.2.2⟩
    · intro i hi
      obtain ⟨j,_,h,he⟩ := loc i hi
      rw [he]; rwa [pivot] at h
    · intro i hi
      obtain ⟨j,hj,_,he⟩ := loc i hi
      rw [he]
      exact hT.trans (grid_outside hm' hx hj bo).le
  have gap := alt.resolve_right (fun h => ne h.1)
  by_cases eb : b = 65
  · subst b
    obtain ⟨A,hA,loc⟩ := grid_run (x := x) ha ne short
    obtain ⟨B,hB,hbefore⟩ := seed
    refine ⟨p x,A,B,hA,⟨hB.1,fun i _ => abs_nonneg _,hB.2.2⟩,?_⟩
    intro i j hi hj
    obtain ⟨u,hu,h,he⟩ := loc i hi
    rw [pivot] at h
    rw [he]
    have hg := grid_geometry hm' hx hu hu ha hb gap
    rw [pivot,abs_of_pos xp] at hg
    exact ⟨(hbefore j hj).1,h,by have := (hbefore j hj).2; omega⟩
  obtain ⟨s,d,hd,hs,hle⟩ := run
  obtain ⟨t,early,late⟩ := split (fun i => p (gridPoint x (s+i*d) a))
    (fun i => p (gridPoint x (s+i*d) b)) (by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel (grid_inj x b eb (hp hij)))) hle
  obtain ⟨A,hA,locA⟩ := grid_run (x := x) ha ne
    (subrun hd hs (P := fun i => t < p (gridPoint x i a)) late)
  obtain ⟨B,hB,locB⟩ := grid_run (x := x) hb eb
    (subrun hd hs (P := fun i => p (gridPoint x i b) ≤ t) early)
  refine ⟨t,A,B,hA,hB,?_⟩
  intro i j hi hj
  obtain ⟨u,hu,hu',ea⟩ := locA i hi
  obtain ⟨v,hv,hv',eb'⟩ := locB j hj
  rw [ea,eb']
  exact ⟨hv',hu',by have := grid_geometry hm' hx hu hv ha hb gap; omega⟩

end Erdos195
