module

public import Erdos195.MassProfile
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos195

/-- The change in mass across an interval of n unit edges. -/
noncomputable def blockFlux (w : ℤ → ℝ) (x : ℤ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (w (x+j+1) - w (x+j))

theorem blockFlux_eq (w : ℤ → ℝ) (x : ℤ) (n : ℕ) :
    blockFlux w x n = w (x+n) - w x := by
  simpa [blockFlux,add_assoc] using Finset.sum_range_sub (fun j : ℕ => w (x+j)) n

/-- As the left endpoint varies, each row of block sums is absolutely
summable and has total zero, even though its sign pattern is constrained. -/
theorem blockFlux_zero {w : ℤ → ℝ} (h : Summable w) (n : ℕ) :
    HasSum (fun x => blockFlux w x n) 0 := by
  let e := Equiv.addRight (n : ℤ)
  have hs := (h.comp_injective e.injective).hasSum.sub h.hasSum
  rw [show (∑' x, (w ∘ e) x) = ∑' x, w x from e.tsum_eq w,sub_self] at hs
  simp only [blockFlux_eq]
  exact hs

/-- A weak common sign includes zero on either side. -/
def ThreeBlockSign (w : ℤ → ℝ) : Prop :=
  ∃ x : ℤ, ∃ n : ℕ, 0 < n ∧
    ((blockFlux w x n ≤ 0 ∧ blockFlux w (x+n) n ≤ 0 ∧ blockFlux w (x+n+n) n ≤ 0) ∨
     (0 ≤ blockFlux w x n ∧ 0 ≤ blockFlux w (x+n) n ∧ 0 ≤ blockFlux w (x+n+n) n))

theorem block_sign_iff (w : ℤ → ℝ) : ThreeBlockSign w ↔ MassChain 1 w := by
  simp only [ThreeBlockSign,MassChain,blockFlux_eq,sub_nonpos,sub_nonneg,one_mul]
  constructor
  · rintro ⟨x,n,hn,h|h⟩
    · refine ⟨x,n,by omega,?_⟩
      rw [show x+2*(n : ℤ) = x+n+n by omega,show x+3*(n : ℤ) = x+n+n+n by omega]
      exact h
    · refine ⟨x+n+n+n,-(n : ℤ),by omega,?_⟩
      rw [show x+n+n+n+ -(n : ℤ) = x+n+n by omega,
          show x+n+n+n+2* -(n : ℤ) = x+n by omega,
          show x+n+n+n+3* -(n : ℤ) = x by omega]
      exact ⟨h.2.2,h.2.1,h.1⟩
  · rintro ⟨x,d,hd,a,b,c⟩
    rcases lt_or_gt_of_ne hd with l|r
    · refine ⟨x+3*d,d.natAbs,by omega,.inr ?_⟩
      rw [show x+3*d+d.natAbs = x+2*d by omega,show x+2*d+d.natAbs = x+d by omega,
          show x+d+d.natAbs = x by omega]
      exact ⟨c,b,a⟩
    · refine ⟨x,d.natAbs,by omega,.inl ?_⟩
      rw [Int.natAbs_of_nonneg r.le,show x+d+d = x+2*d by omega,
          show x+2*d+d = x+3*d by omega]
      exact ⟨a,b,c⟩

/-- The problem as a common-sign question for three adjacent equal blocks
of the discrete derivative of a positive summable sequence. -/
theorem answer_four_iff_block_sign :
    Erdos195Answer 4 ↔ ∀ w : ℤ → ℝ, (∀ x, 0 < w x) → Summable w → ThreeBlockSign w := by
  simp only [block_sign_iff]
  exact answer_four_iff_mass le_rfl

end Erdos195
