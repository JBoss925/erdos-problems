module

public import Erdos195.RecordScales

@[expose] public section
namespace Erdos195

/-- Every drop in this window escapes the family of triples starting
at 1, or starting at 2 and ending before 9. -/
def BoundaryEscape (p : ℤ → ℕ) : Prop :=
  RayDrop p 9 ∧ ∀ i j k : ℤ, 1 ≤ i → i < j → j < k → k ≤ 9 →
    p k < p j → p j < p i → 3 ≤ i ∨ (i = 2 ∧ k = 9)

/-- Put the earliest point at zero and an outward record at one.
Moving the window by one trades an early start for a forced final endpoint. -/
theorem record_window_escape {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i)
    (record : ∀ j : ℤ, 1 < j → p 1 < p j) :
    BoundaryEscape (fun i => p (i-1)) ∨ BoundaryEscape p := by
  by_cases hit : RayDrop (fun i => p (i-1)) 9
  · left
    refine ⟨hit,?_⟩
    intro i j k lo ij jk hi u v
    left
    by_contra! small
    rcases show i = 1 ∨ i = 2 by omega with rfl|rfl
    · exact v.asymm (early (j-1) (by omega))
    · exact v.asymm (record (j-1) (by omega))
  right
  refine ⟨hit_at_record_index inj free early (.inl rfl) record,?_⟩
  intro i j k lo ij jk hi u v
  have ne : i ≠ 1 := by
    rintro rfl
    exact v.asymm (record j ij)
  have last : k = 9 := by
    by_contra h
    apply hit
    refine ⟨i+1,j+1,k+1,by omega,by omega,by omega,by omega,?_⟩
    simpa using (show p k < p j ∧ p j < p i from ⟨u,v⟩)
  omega

/-- A hypothetical avoiding listing defeats the entire 43-triple family
at arbitrarily large positive steps, at one of two neighboring anchors. -/
theorem large_boundary_escape {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (N : ℕ) :
    let a := f 0
    ∃ d : ℤ, (N : ℤ) < d ∧ OutwardRecord f (a+d) ∧
      (BoundaryEscape (fun i => f.symm (a+(i-1)*d)) ∨
       BoundaryEscape (fun i => f.symm (a+i*d))) := by
  intro a
  obtain ⟨_,out⟩ := frequent_record_residue f 1 (by decide)
  obtain ⟨x,hx,recx,_⟩ := out (|a|+N)
  have := le_abs_self a
  have := abs_nonneg a
  let d := x-a
  have hd : (N : ℤ) < d := by unfold d; omega
  have eq : a+d = x := by unfold d; omega
  obtain ⟨inj,free⟩ := grid_free hno a d (by omega)
  refine ⟨d,hd,eq.symm ▸ recx,record_window_escape inj free ?_ ?_⟩
  · intro i hi
    have ne := inj.ne hi
    simp only [zero_mul,add_zero] at ne ⊢
    unfold a at ne ⊢
    rw [f.symm_apply_apply] at ne ⊢
    omega
  · intro j hj
    have h := mul_lt_mul_of_pos_right hj (by omega : 0 < d)
    rw [one_mul] at h ⊢
    rw [eq]
    exact recx _ (.inl (by omega))

end Erdos195
