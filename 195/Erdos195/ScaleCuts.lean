module

public import Erdos195.AnnularRuns
public import Erdos195.EqualStride
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A finite equal-step rank partition suffices to put both progressions
on a single late cut at any sufficiently large prescribed dilation.
The coordinate interval is independent of the chosen class and listing. -/
theorem scale_cuts_of_partition (k L : ℕ) (hL : 0 < L)
    (partition : ∀ p : ℕ → ℕ, Function.Injective p →
      ∃ a b d t : ℕ, 0 < d ∧ a+k*d < L ∧ b+k*d < L ∧
      (∀ i : ℕ, i < k → p (a+i*d) ≤ t) ∧ ∀ i : ℕ, i < k → t < p (b+i*d))
    (hk : 0 < k) :
    ∃ W : ℕ, ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ q r : ℤ, q ≠ 0 → ∀ (N : ℕ) (K : ℤ), ∃ T : ℤ, ∀ t : ℤ, T < t →
      ∃ u v d : ℤ, ∃ n : ℕ, 0 < d ∧ d ≤ W ∧
        SeparatedRuns f q r N K k n (fun i => q*(u+i*d)+r) (fun i => q*(v+i*d)+r) ∧
        ∀ i j : ℕ, i < k → j < k →
          t < 2*|u+i*d| ∧ |v+j*d| ≤ 1060001*t ∧
          4*|u+i*d|+(t-6*W) < |v+j*d| := by
  obtain ⟨W,pairs⟩ := annular_pairs L hL
  refine ⟨W,?_⟩
  intro f hno q r hq N K
  obtain ⟨M,hm,lift⟩ := lift_separated_runs f q r hq N K
  refine ⟨12*(W : ℤ)+M,?_⟩
  intro t ht
  obtain ⟨a,b,ha₀,_,hb,gap,s,e,he,hs,inv⟩ := pairs hno q r t hq (by omega)
  let p (i : ℕ) := f.symm (q*(t*b+((s+i*e : ℕ) : ℤ))+r)
  have hp : Function.Injective p := by
    intro i j h
    have eq := mul_left_cancel₀ hq (add_right_cancel (f.symm.injective h))
    exact Nat.eq_of_mul_eq_mul_right he (by omega)
  obtain ⟨l,h,d,n,hd,hl,hh,early,late⟩ := partition p hp
  let u := t*a+((s+h*e : ℕ) : ℤ)
  let v := t*b+((s+l*e : ℕ) : ℤ)
  let D : ℤ := (d : ℤ)*e
  have pos : 0 < D := by unfold D; positivity
  have bound : D ≤ W := by
    have hdL : d < L := by nlinarith
    have hdW : d*e ≤ W := by nlinarith
    unfold D; exact_mod_cast hdW
  have eqA (i : ℕ) : u+i*D = t*a+((s+(h+i*d)*e : ℕ) : ℤ) := by
    unfold u D; push_cast; ring
  have eqB (j : ℕ) : v+j*D = t*b+((s+(l+j*d)*e : ℕ) : ℤ) := by
    unfold v D; push_cast; ring
  have inside (z : ℕ) (hz : z < L) : s+z*e < W := by nlinarith
  have geom (i j : ℕ) (hi : i < k) (hj : j < k) :
      t < 2*|u+i*D| ∧ |v+j*D| ≤ 1060001*t ∧ 4*|u+i*D|+(t-6*W) < |v+j*D| := by
    rw [eqA,eqB]
    exact annular_bounds (inside _ (by nlinarith)) (inside _ (by nlinarith))
      (by omega) ha₀ hb gap
  refine ⟨u,v,D,n,pos,bound,?_,geom⟩
  apply lift k q (.inl rfl) n (fun i => u+i*D) (fun i => v+i*D)
    ⟨u,D,pos.ne',fun _ => rfl⟩ ⟨v,D,pos.ne',fun _ => rfl⟩
  intro i j hi hj
  refine ⟨?_,?_,by have := (geom i j hi hj).2.2; omega⟩
  · rw [eqB]
    exact early j hj
  · rw [eqA]
    exact (late i hi).trans (inv _ (by nlinarith))

/-- Every sufficiently large prescribed scale in each coset admits a single
late cut separating parallel length-k progressions by a factor greater
than four. The stride bound depends only on k. -/
theorem parallel_scale_cuts (k : ℕ) (hk : 0 < k) :
    ∃ W : ℕ, ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ q r : ℤ, q ≠ 0 → ∀ (N : ℕ) (K : ℤ), ∃ T : ℤ, ∀ t : ℤ, T < t →
      ∃ u v d : ℤ, ∃ n : ℕ, 0 < d ∧ d ≤ W ∧
        SeparatedRuns f q r N K k n (fun i => q*(u+i*d)+r) (fun i => q*(v+i*d)+r) ∧
        ∀ i j : ℕ, i < k → j < k →
          t < 2*|u+i*d| ∧ |v+j*d| ≤ 1060001*t ∧
          4*|u+i*d|+(t-6*W) < |v+j*d| := by
  obtain ⟨L,hL,partition⟩ := equal_stride_cut k hk
  exact scale_cuts_of_partition k L hL partition hk

end Erdos195
