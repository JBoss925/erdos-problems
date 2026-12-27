module

public import Erdos195.NineRays

@[expose] public section
namespace Erdos195

private def sampleRank (x : ℤ) : ℕ :=
  [11,16,6,14,13,3,12,9,0,1,10,2,4,15,5,7,8].getD (x+8).toNat 17

private def shade (x : ℤ) : Bool := decide (9 ≤ sampleRank x ∧ sampleRank x ≠ 11)

private theorem sample_check : ∀ i j : Fin 17,
    let x := (i.val : ℤ)-8
    let y := (j.val : ℤ)-8
    (sampleRank x = sampleRank y → x = y) ∧
    (x ≠ 0 → sampleRank 0 < sampleRank x) ∧
    (sampleRank x < sampleRank y → shade x = shade y → |x| ≤ |y|) ∧
    (|3*y-2*x| ≤ 8 → sampleRank x < sampleRank y →
      sampleRank y < sampleRank (2*y-x) → sampleRank (2*y-x) < sampleRank (3*y-2*x) → False) := by
  decide +kernel

/-- The bilateral nine-position bound is sharp locally. The witness even
excludes decreasing triples that alternate between the two sides. -/
theorem eight_countermodel :
    ∃ p : ℤ → ℕ, (∀ x y, |x| ≤ 8 → |y| ≤ 8 → p x = p y → x = y) ∧
      (∀ x, |x| ≤ 8 → x ≠ 0 → p 0 < p x) ∧
      (∀ x y, |x| ≤ 8 → |y| ≤ 8 → |3*y-2*x| ≤ 8 →
        p x < p y → p y < p (2*y-x) → p (2*y-x) < p (3*y-2*x) → False) ∧
      ∀ x y z, |x| < |y| → |y| < |z| → |z| ≤ 8 → p z < p y → p y < p x → False := by
  have check (x y : ℤ) (hx : |x| ≤ 8) (hy : |y| ≤ 8) :
      (sampleRank x = sampleRank y → x = y) ∧
      (x ≠ 0 → sampleRank 0 < sampleRank x) ∧
      (sampleRank x < sampleRank y → shade x = shade y → |x| ≤ |y|) ∧
      (|3*y-2*x| ≤ 8 → sampleRank x < sampleRank y →
        sampleRank y < sampleRank (2*y-x) → sampleRank (2*y-x) < sampleRank (3*y-2*x) → False) := by
    simp only [abs_eq_max_neg] at hx hy
    have h := sample_check ⟨(x+8).toNat,by omega⟩ ⟨(y+8).toNat,by omega⟩
    dsimp only at h
    rwa [show ((x+8).toNat : ℤ)-8 = x by omega,show ((y+8).toNat : ℤ)-8 = y by omega] at h
  refine ⟨sampleRank,fun x y hx hy => (check x y hx hy).1,
    fun x hx => (check x x hx hx).2.1,fun x y hx hy => (check x y hx hy).2.2.2,?_⟩
  intro x y z xy yz hz zy yx
  have hy := yz.le.trans hz
  have hx := xy.le.trans hy
  have a : shade z ≠ shade y := fun e => yz.not_ge ((check z y hz hy).2.2.1 zy e)
  have b : shade y ≠ shade x := fun e => xy.not_ge ((check y x hy hx).2.2.1 yx e)
  have c : shade z ≠ shade x := fun e =>
    (xy.trans yz).not_ge ((check z x hz hx).2.2.1 (zy.trans yx) e)
  cases ez : shade z <;> cases ey : shade y <;> cases ex : shade x <;> simp_all

end Erdos195
