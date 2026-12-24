module

public import Erdos195.ParityCut

@[expose] public section

namespace Erdos195

/-- Near half of a parity record, four consecutive values of its parity
are still missing. One adjacent rank increase points away from the origin
when its step is transferred to any prescribed point p. -/
theorem midpoint_rise {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {L b p : ℤ}
    (late : ∀ z : ℤ, L < |z| → rankGrowth f 20 < f.symm z)
    (hb : 100*(L+10) < |b|) (hL : 0 ≤ L)
    (hr : ∀ z : ℤ, z%2 = b%2 → |b| < |z| → f.symm b < f.symm z) :
    ∃ y z : ℤ, y%2 = b%2 ∧ z%2 = b%2 ∧ 2*|y| ≤ |b|+20 ∧ 2*|z| ≤ |b|+20 ∧
      f.symm b < f.symm y ∧ f.symm y < f.symm z ∧ |z-y| ≤ 20 ∧ |p| < |p+2*(z-y)| := by
  have missing (y : ℤ) (he : y%2 = b%2) (ha : -20 ≤ 2*y-b ∧ 2*y-b ≤ 20) :
      2*|y| ≤ |b|+20 ∧ f.symm b < f.symm y := by
    have hy : L < |y| ∧ 2*|y| ≤ |b|+20 ∧ b ≠ y ∧ |b| < |2*b-y| := by
      simp only [abs_eq_max_neg] at hb ⊢
      omega
    refine ⟨hy.2.1,?_⟩
    rcases lt_or_gt_of_ne (f.symm.injective.ne hy.2.2.1) with h|h
    · exact h
    have h₁ := (le_rankGrowth_of_mem_Icc f (r := 20) (x := 2*y-b) (by omega)).trans_lt
      (late y hy.1)
    exact False.elim <| lt_asymm (hr (2*b-y) (by omega) hy.2.2.2)
      (closed_three_ap_law hno h₁ h (by omega))
  let x := b/2 + (b-b/2)%2
  let d : ℤ := if 0 ≤ p then 2 else -2
  have hd : d = 2 ∨ d = -2 := by unfold d; split <;> simp
  have grow : |p| < |p+2*d| := by
    unfold d
    simp only [abs_eq_max_neg]
    split <;> omega
  have rise : ∃ y : ℤ, (y = x ∨ y = x+d ∨ y = x+2*d) ∧ f.symm y < f.symm (y+d) := by
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show x ≠ x+d by omega)) with h₁|h₁
    · exact ⟨x,.inl rfl,h₁⟩
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show x+d ≠ x+2*d by omega)) with h₂|h₂
    · exact ⟨x+d,.inr (.inl rfl),by rwa [show x+d+d = x+2*d by omega]⟩
    rcases lt_or_gt_of_ne (f.symm.injective.ne (show x+2*d ≠ x+3*d by omega)) with h₃|h₃
    · exact ⟨x+2*d,.inr (.inr rfl),by rwa [show x+2*d+d = x+3*d by omega]⟩
    have h := closed_three_ap_law hno h₃ h₂ (by omega)
    rw [show 2*(x+d)-(x+2*d) = x by omega] at h
    exact (lt_asymm h₁ h).elim
  obtain ⟨y,hy,h⟩ := rise
  unfold x at hy
  have he : y%2 = b%2 := by omega
  have he' : (y+d)%2 = b%2 := by omega
  obtain ⟨a,g⟩ := missing y he (by omega)
  exact ⟨y,y+d,he,he',a,(missing (y+d) he' (by omega)).1,g,h,by rw [add_sub_cancel_left,abs_eq_max_neg]; omega,by simpa using grow⟩

end Erdos195
