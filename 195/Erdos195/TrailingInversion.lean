module

public import Erdos195.FactorFourCut

@[expose] public section

namespace Erdos195

/-- In the parity opposite to a, a late point b follows a point q
whose magnitude exceeds four times that of b by arbitrary slack. -/
theorem trailing_inversion {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (a T : ℤ) :
    ∃ b q : ℤ, b%2 ≠ a%2 ∧ q%2 = b%2 ∧ T < |b| ∧ 4*|b|+T < |q| ∧
      f.symm q < f.symm b := by
  obtain ⟨_,cut⟩ := factor_four_cut 2 le_rfl
  obtain ⟨t,A,B,⟨_,_,res,sep⟩,_⟩ :=
    cut hno 2 (a+1) (by decide) (rankGrowth f T.toNat) T
  obtain ⟨ha,hb⟩ := res 0
  obtain ⟨late,early,after,gap⟩ := sep 0 0 (by decide) (by decide)
  refine ⟨A 0,B 0,by omega,by omega,?_,gap,early.trans_lt after⟩
  by_contra! h
  rw [abs_eq_max_neg] at h
  exact (late.trans (early.trans_lt after)).not_ge
    (le_rankGrowth_of_mem_Icc f (r := T.toNat) (x := A 0) (by omega))

end Erdos195
