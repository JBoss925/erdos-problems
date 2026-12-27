module

public import Erdos195.Bilateral
public import Erdos195.EdgeEscape
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- A fixed choice of offsets, independent of the origin and direction. -/
structure DropOffsets where
  i : ℤ
  j : ℤ
  k : ℤ

def DropOffsets.atRay (A : DropOffsets) (p : ℤ → ℕ) (t s : ℤ) : Prop :=
  p (t+A.k*s) < p (t+A.j*s) ∧ p (t+A.j*s) < p (t+A.i*s)

private theorem propagate_pair {p : ℤ → ℕ} {A B : DropOffsets}
    (cover : ∀ t : ℤ, -48 ≤ t → t ≤ 48 → ∀ s : ℤ, s = 1 ∨ s = -1 →
      A.atRay p t s ∨ B.atRay p t s)
    (ha : 0 ≤ A.i ∧ A.i < A.j ∧ A.j < A.k ∧ A.k ≤ 12)
    (hb : 0 ≤ B.i ∧ B.i < B.j ∧ B.j < B.k ∧ B.k ≤ 12)
    (t : ℤ) (lo : -24 ≤ t) (hi : t ≤ 24) (h : A.atRay p t 1)
    (l : ℤ) (hl : l = A.j ∨ l = A.k) :
    A.atRay p (t+A.i+l-B.i-B.j) 1 := by
  simp only [DropOffsets.atRay, mul_one] at h
  have back : B.atRay p (t+A.i+l) (-1) := by
    rcases cover (t+A.i+l) (by omega) (by omega) (-1) (.inr rfl) with x|x
    · simp only [DropOffsets.atRay, mul_neg_one] at x
      rcases hl with rfl|rfl
      · rw [show t+A.i+A.j + -A.j = t+A.i by omega,
            show t+A.i+A.j + -A.i = t+A.j by omega] at x
        exact False.elim (h.2.asymm x.2)
      · rw [show t+A.i+A.k + -A.k = t+A.i by omega,
            show t+A.i+A.k + -A.i = t+A.k by omega] at x
        exact False.elim ((h.1.trans h.2).asymm (x.1.trans x.2))
    · exact x
  rcases cover (t+A.i+l-B.i-B.j) (by omega) (by omega) 1 (.inl rfl) with x|x
  · exact x
  · simp only [DropOffsets.atRay, mul_one, mul_neg_one] at x back
    rw [show t+A.i+l-B.i-B.j+B.j = t+A.i+l + -B.i by omega,
        show t+A.i+l-B.i-B.j+B.i = t+A.i+l + -B.j by omega] at x
    exact False.elim (back.2.asymm x.2)

private theorem pair_cycle {p : ℤ → ℕ} (free : FourFree p) {A B : DropOffsets}
    (cover : ∀ t : ℤ, -48 ≤ t → t ≤ 48 → ∀ s : ℤ, s = 1 ∨ s = -1 →
      A.atRay p t s ∨ B.atRay p t s)
    (ha : 0 ≤ A.i ∧ A.i < A.j ∧ A.j < A.k ∧ A.k ≤ 12)
    (hb : 0 ≤ B.i ∧ B.i < B.j ∧ B.j < B.k ∧ B.k ≤ 12)
    (start : A.atRay p 0 1) : False := by
  have step := propagate_pair cover ha hb
  have x := step 0 (by decide) (by decide) start A.j (.inl rfl)
  have y := step 0 (by decide) (by decide) start A.k (.inr rfl)
  let t := 0+A.i+A.j-B.i-B.j+A.i+A.j-B.i-B.j
  let d := A.k-A.j
  have e (v w : ℤ) (h : A.atRay p v 1) (eq : v = t+w*d) :
      p (t+A.j+(w+1)*d) < p (t+A.j+w*d) := by
    have z := h.1
    rw [eq, mul_one, mul_one, show t+w*d+A.k = t+A.j+(w+1)*d by unfold d; ring,
        show t+w*d+A.j = t+A.j+w*d by ring] at z
    exact z
  have a := e _ 0 (step _ (by omega) (by omega) x A.j (.inl rfl)) (by ring)
  have b := e _ 1 (step _ (by omega) (by omega) x A.k (.inr rfl)) (by unfold t d; ring)
  have c := e _ 2 (step _ (by omega) (by omega) y A.k (.inr rfl)) (by unfold t d; ring)
  have bad := free _ _ c
  rw [show 2*(t+A.j+2*d)-(t+A.j+(2+1)*d) = t+A.j+1*d by ring,
      show 3*(t+A.j+2*d)-2*(t+A.j+(2+1)*d) = t+A.j+0*d by ring] at bad
  exact bad b a

/-- Two fixed triples cannot cover all signed shifts, even with no
restriction on how the choice varies between windows. -/
theorem pair_reflection_escape {p : ℤ → ℕ} (free : FourFree p) (A B : DropOffsets)
    (ha : 0 ≤ A.i ∧ A.i < A.j ∧ A.j < A.k ∧ A.k ≤ 12)
    (hb : 0 ≤ B.i ∧ B.i < B.j ∧ B.j < B.k ∧ B.k ≤ 12) :
    ∃ t s : ℤ, -48 ≤ t ∧ t ≤ 48 ∧ (s = 1 ∨ s = -1) ∧
      ¬ A.atRay p t s ∧ ¬ B.atRay p t s := by
  by_contra! h
  have cover : ∀ t : ℤ, -48 ≤ t → t ≤ 48 → ∀ s : ℤ, s = 1 ∨ s = -1 →
      A.atRay p t s ∨ B.atRay p t s := by
    intro t lo hi s hs
    exact or_iff_not_imp_left.mpr (h t s lo hi hs)
  rcases cover 0 (by decide) (by decide) 1 (.inl rfl) with a|b
  · exact pair_cycle free cover ha hb a
  · exact pair_cycle free (fun t l r s hs => (cover t l r s hs).symm) hb ha b

/-- Every 121 consecutive grid positions (−60 through 60
inclusive) force a third choice with both gaps at most three at width thirteen. -/
theorem third_thirteen_pattern {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (a d : ℤ) (hd : d ≠ 0) (A B : DropOffsets)
    (ha : 0 ≤ A.i ∧ A.i < A.j ∧ A.j < A.k ∧ A.k ≤ 12)
    (hb : 0 ≤ B.i ∧ B.i < B.j ∧ B.j < B.k ∧ B.k ≤ 12) :
    let p := fun i : ℤ => f.symm (a+i*d)
    ∃ t s : ℤ, -48 ≤ t ∧ t ≤ 48 ∧ (s = 1 ∨ s = -1) ∧
      ¬ A.atRay p t s ∧ ¬ B.atRay p t s ∧
      ∃ C : DropOffsets, 0 ≤ C.i ∧ C.i < C.j ∧ C.j < C.k ∧ C.k ≤ 12 ∧
        C.j ≤ C.i+3 ∧ C.k ≤ C.j+3 ∧ C.atRay p t s := by
  intro p
  obtain ⟨t,s,l,r,hs,x,y⟩ := pair_reflection_escape (grid_free hno a d hd).2 A B ha hb
  obtain ⟨inj,free⟩ := grid_free hno (a+t*d-s*d) (s*d) (mul_ne_zero (by omega) hd)
  obtain ⟨i,j,k,lo,ij,jk,hk,g,h,u,v⟩ := short_triple_thirteen inj free
  refine ⟨t,s,l,r,hs,x,y,⟨i-1,j-1,k-1⟩,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try dsimp only; omega
  have eq (z : ℤ) : p (t+(z-1)*s) = f.symm (a+t*d-s*d+z*(s*d)) := by unfold p; ring_nf
  change p (t+(k-1)*s) < p (t+(j-1)*s) ∧ p (t+(j-1)*s) < p (t+(i-1)*s)
  rw [eq,eq,eq]
  exact ⟨u,v⟩

/-- Every two-pattern cover of successful width-nine tests must have
a failure surrounded by nine opposite successes. Recenter the grid to
force this configuration in each block of 97 possible failure anchors. -/
theorem pair_forces_failure_run {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (A B : DropOffsets)
    (ha : 1 ≤ A.i ∧ A.i < A.j ∧ A.j < A.k ∧ A.k ≤ 9)
    (hb : 1 ≤ B.i ∧ B.i < B.j ∧ B.j < B.k ∧ B.k ≤ 9)
    (cover : ∀ t s : ℤ, s = 1 ∨ s = -1 → RayDrop (fun i => p (t+i*s)) 9 →
      A.atRay p t s ∨ B.atRay p t s) :
    ∃ t s : ℤ, -48 ≤ t ∧ t ≤ 48 ∧ (s = 1 ∨ s = -1) ∧
      ¬ RayDrop (fun i => p (t+i*s)) 9 ∧
      ∀ u : ℤ, 6 ≤ u → u ≤ 14 → RayDrop (fun i => p (t+u*s+i*(-s))) 9 := by
  obtain ⟨t,s,l,r,hs,x,y⟩ := pair_reflection_escape free A B (by omega) (by omega)
  have miss : ¬ RayDrop (fun i => p (t+i*s)) 9 :=
    fun hit => (cover t s hs hit).elim x y
  refine ⟨t,s,l,r,hs,miss,?_⟩
  intro u lo hi
  rcases hs with rfl|rfl
  · simp only [mul_one, mul_neg_one, ← sub_eq_add_neg] at miss ⊢
    exact (overlap_hit inj t (t+u) (by omega) (by omega)).resolve_left miss
  · simp only [neg_neg, mul_one, mul_neg_one, ← sub_eq_add_neg] at miss ⊢
    exact (overlap_hit inj (t-u) t (by omega) (by omega)).resolve_right miss

end Erdos195
