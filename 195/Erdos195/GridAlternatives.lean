module

public import Erdos195.Record65
public import Erdos195.GridGeometry
public import Erdos195.PairCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- If the center is not a record, a failed record comparison is itself
a useful inversion. Only indices up to 390 occur in the certificate. -/
private theorem grid_alternative {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {q : ℤ} (hq : q ≠ 0) (r x : ℤ) (i : ℕ) (hi : 0 < x/65-i-1) :
    let p := fun z : ℤ => f.symm (q*z+r)
    ∃ a b : ℤ, |a| ≤ 390 ∧ |b| ≤ 390 ∧
      (4*|a| < |b| ∨ (a = 65 ∧ 65 < b)) ∧ p (gridPoint x i b) < p (gridPoint x i a) := by
  let t := x/65-(i : ℤ)-1
  obtain ⟨g,hg,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno
    (mul_ne_zero hq (ne_of_gt hi)) (q*(x-65*t)+r)
  have he (z : ℤ) : q*(x/65-i-1)*z + (q*(x-65*t)+r) = q*gridPoint x i z+r := by
    unfold t gridPoint
    ring
  dsimp only
  by_contra hn
  apply Record65.finite_contradiction hg (by norm_num : (4 : ℝ) < 389/97)
  · intro a b hw h
    have gap : 4*|a| < |b| := by exact_mod_cast h
    have hne : a ≠ b := by
      intro heq
      rw [heq] at gap
      have := abs_nonneg b
      omega
    apply lt_of_le_of_ne _ (g.symm.injective.ne hne)
    apply le_of_not_gt
    intro hba
    have h' := (iso b a).mp hba
    rw [he,he] at h'
    exact hn ⟨a,b,hw.1,hw.2,.inl gap,h'⟩
  · intro b lo hi'
    apply lt_of_le_of_ne _ (g.symm.injective.ne lo.ne)
    apply le_of_not_gt
    intro hba
    have h' := (iso b 65).mp hba
    rw [he,he] at h'
    exact hn ⟨65,b,by decide,by apply abs_le.mpr; omega,.inr ⟨rfl,lo⟩,h'⟩

/-- A uniform progression of grid steps has a fixed violated comparison. -/
theorem grid_alternatives (L : ℕ) (hL : 1 ≤ L) :
    ∃ W : ℕ, L ≤ W ∧ ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ q r x : ℤ, q ≠ 0 → 65*((W : ℤ)+2) < x →
      let p := fun z : ℤ => f.symm (q*z+r)
      ∃ a b : ℤ, |a| ≤ 390 ∧ |b| ≤ 390 ∧
        (4*|a| < |b| ∨ (a = 65 ∧ 65 < b)) ∧
        IndexRun L W (fun i => p (gridPoint x i b) < p (gridPoint x i a)) := by
  classical
  obtain ⟨W,hW⟩ := van_der_waerden L hL (781*781) (by decide)
  obtain ⟨s₀,d₀,hd₀,hs₀,_⟩ := hW (fun _ => 0)
  refine ⟨W,by nlinarith,?_⟩
  intro f hno q r x hq hx
  let n (i : ℕ) := min i W
  choose a b ha hb hg hi using fun i : ℕ => grid_alternative hno hq r x (n i)
    (by have := min_le_right i W; unfold n; omega)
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
  simpa only [n,min_eq_left hjw.le,ea,eb] using hi (s+j*d)

end Erdos195
