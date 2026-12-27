module

public import Erdos195.RecordScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- An outward record at index eight or nine cannot miss a drop either.
The forced fourth term at 11 lies before both of them. -/
theorem missing_eleven {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i) (no : ¬ RayDrop p 9) :
    p 11 < p 8 ∧ p 8 < p 9 := by
  obtain ⟨h21,_,h54,_⟩ := nine_missing inj free (early 1 (by decide))
    (early 2 (by decide)) (early 3 (by decide)) no
  have up := ray_drop_step (n := 9) (p := p) (fun _ _ _ lt _ => inj.ne lt.ne) no
  have miss := missing_order inj free early (d := 1) (by decide)
    (by simpa only [ScaleDrop,mul_one] using no)
  have lt : p 8 < p 7 := miss.seven
  exact ⟨lt_of_le_of_ne (le_of_not_gt (free 2 5 (up 1 2 5 (by decide) h21)
    (up 4 5 8 (by decide) h54))) (inj.ne (by decide)),up 7 8 9 (by decide) lt⟩

/-- When a scale fails, the half-step grid succeeds and its comparisons
at the even indices 2,6,8 go in increasing order. -/
theorem half_step_repair {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i)
    (no : ¬ RayDrop (fun j => p (2*j)) 9) :
    RayDrop p 9 ∧ p 2 < p 6 ∧ p 6 < p 8 := by
  have hit := (nine_doubled inj free (fun i hi _ => early i (by omega))).resolve_right no
  have miss := missing_order inj free early (d := 2) (by decide)
    (by simpa only [ScaleDrop,mul_comm] using no)
  have a : p 12 < p 6 := miss.six
  have b : p 12 < p 8 := by
    have q := grid_safe inj free early (d := 2) (by decide)
    obtain ⟨iq,fq,hq⟩ := q
    have fail : ¬ ScaleDrop p 2 := by simpa only [ScaleDrop,mul_comm] using no
    exact (nine_missing_local (p := fun i => p (i*2)) iq fq
      (hq 1 (by decide) (by decide)) (hq 2 (by decide) (by decide))
      (hq 3 (by decide) (by decide)) fail).2.2.2
  refine ⟨hit,lt_of_le_of_ne (le_of_not_gt ?_) (inj.ne (by decide)),
    lt_of_le_of_ne (le_of_not_gt ?_) (inj.ne (by decide))⟩
  · exact fun e => no ⟨1,3,6,by decide,by decide,by decide,by decide,a,e⟩
  · exact fun e => no ⟨3,4,6,by decide,by decide,by decide,by decide,b,e⟩

/-- A single triple used whenever the nine-position test succeeds. -/
def CommonOnHits (p : ℤ → ℕ) (i j k : ℤ) : Prop :=
  RayDrop p 9 → p k < p j ∧ p j < p i

/-- A record at n prevents n from being either of the first two
indices if this grid succeeds. -/
private theorem avoid_index {p : ℤ → ℕ} {i j k n : ℤ}
    (ij : i < j) (jk : j < k) (hit : RayDrop p 9)
    (use : CommonOnHits p i j k) (rec : ∀ l, n < l → p n < p l) :
    i ≠ n ∧ j ≠ n := by
  constructor
  · rintro rfl
    exact (rec _ ij).asymm (use hit).2
  · rintro rfl
    exact (rec _ jk).asymm (use hit).1

def recordSteps : Finset ℤ := {1680,840,560,420,280,240,210,140}

/-- All successful grids through the same record, including half steps,
leave just four choices for a common triple. -/
theorem four_candidates {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i)
    (rec : ∀ l : ℤ, 1680 < l → p 1680 < p l)
    {i j k : ℤ} (lo : 1 ≤ i) (ij : i < j) (jk : j < k) (hi : k ≤ 9)
    (same : ∀ d ∈ recordSteps, CommonOnHits (fun l => p (l*d)) i j k) :
    (i = 2 ∧ j = 5 ∧ (k = 7 ∨ k = 9)) ∨ (i = 5 ∧ j = 6 ∧ (k = 7 ∨ k = 9)) := by
  have scale (n d : ℤ) (pos : 0 < d) (eq : n*d = 1680) :
      let q := fun l => p (l*d)
      Function.Injective q ∧ FourFree q ∧ (∀ l : ℤ, l ≠ 0 → q 0 < q l) ∧
        ∀ l, n < l → q n < q l := by
    refine ⟨fun _ _ e => mul_right_cancel₀ pos.ne' (inj e),?_,?_,?_⟩
    · intro a b ab bc cd
      apply free (a*d) (b*d) ab
      · rwa [show 2*(b*d)-a*d = (2*b-a)*d by ring]
      · rwa [show 2*(b*d)-a*d = (2*b-a)*d by ring,show 3*(b*d)-2*(a*d) = (3*b-2*a)*d by ring]
    · intro l ne
      dsimp only
      rw [zero_mul]
      exact early _ (mul_ne_zero ne pos.ne')
    · intro l lt
      dsimp only
      rw [eq]
      exact rec _ (eq ▸ mul_lt_mul_of_pos_right lt pos)
  have bar (n d : ℤ) (mem : d ∈ recordSteps) (pos : 0 < d) (eq : n*d = 1680)
      (idx : n = 1 ∨ n = 3 ∨ n = 4 ∨ n = 7 ∨ n = 8) : i ≠ n ∧ j ≠ n := by
    obtain ⟨iq,fq,eq0,r⟩ := scale n d pos eq
    apply avoid_index ij jk _ (same d mem) r
    by_cases h : n = 8
    · subst n
      exact Classical.byContradiction fun no =>
        (missing_eleven iq fq eq0 no).1.asymm (r 11 (by decide))
    exact hit_at_record_index iq fq eq0 (by omega) r
  have e1 := bar 1 1680 (by decide) (by decide) (by decide) (by decide)
  have e3 := bar 3 560 (by decide) (by decide) (by decide) (by decide)
  have e4 := bar 4 420 (by decide) (by decide) (by decide) (by decide)
  have e7 := bar 7 240 (by decide) (by decide) (by decide) (by decide)
  have e8 := bar 8 210 (by decide) (by decide) (by decide) (by decide)
  have pair (n d : ℤ) (mem : d ∈ recordSteps) (mem2 : 2*d ∈ recordSteps) (pos : 0 < d) (eq : n*(2*d) = 1680) (atN : i = n ∨ j = n) :
      p (k*d) < p (j*d) ∧ p (j*d) < p (i*d) ∧ p (2*d) < p (6*d) ∧ p (6*d) < p (8*d) := by
    obtain ⟨_,_,_,r⟩ := scale n (2*d) (by omega) eq
    have no : ¬ RayDrop (fun l => p (l*(2*d))) 9 := by
      intro hit
      have := avoid_index ij jk hit (same (2*d) mem2) r
      omega
    obtain ⟨ip,fp,ep,_⟩ := scale (2*n) d pos (by rw [← eq]; ring)
    obtain ⟨hit,u,v⟩ := half_step_repair ip fp ep (by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using no)
    exact ⟨(same d mem hit).1,(same d mem hit).2,u,v⟩
  by_cases h : i = 2
  · have z := pair 2 420 (by decide) (by decide) (by decide) (by decide) (.inl h)
    subst i
    have nj : j ≠ 6 := by rintro rfl; omega
    have nk : k ≠ 6 := by rintro rfl; omega
    have ne : k ≠ 8 := by rintro rfl; omega
    omega
  have hj : j = 6 := by omega
  have z := pair 6 140 (by decide) (by decide) (by decide) (by decide) (.inr hj)
  subst j
  have ne : k ≠ 8 := by rintro rfl; omega
  omega

end Erdos195
