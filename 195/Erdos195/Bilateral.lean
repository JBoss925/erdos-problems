module

public import Erdos195.RecordFan
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- A decreasing subsequence of length three among the first n positive indices.
The indices need not be equally spaced. -/
def RayDrop (p : ℤ → ℕ) (n : ℤ) : Prop :=
  ∃ i j k : ℤ, 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n ∧ p k < p j ∧ p j < p i

/-- Local comparisons used on a grid of radius nine. -/
def NineDistinct (p : ℤ → ℕ) : Prop :=
  ∀ i j : ℤ, |i| ≤ 9 → |j| ≤ 9 → i ≠ j → p i ≠ p j

def NineFree (p : ℤ → ℕ) : Prop :=
  ∀ a b : ℤ, |a| ≤ 9 → |3*b-2*a| ≤ 9 →
    p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False

theorem ray_drop_step {p : ℤ → ℕ} {n : ℤ} (inj : ∀ i j : ℤ, 1 ≤ i → i < j → j ≤ n → p i ≠ p j)
    (no : ¬ RayDrop p n) (i j k : ℤ) (h : 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ n)
    (drop : p j < p i) : p j < p k :=
  lt_of_le_of_ne (le_of_not_gt fun e => no ⟨i,j,k,h.1,h.2.1,h.2.2.1,h.2.2.2,e,drop⟩)
    (inj j k (by omega) h.2.2.1 h.2.2.2)

/-- A missing triple on nine positions forces position two ahead of
both neighbors of the origin, even the one on the opposite ray. -/
theorem nine_missing_local {p : ℤ → ℕ} (inj : NineDistinct p) (free : NineFree p)
    (h1 : p 0 < p 1) (h2 : p 0 < p 2) (h3 : p 0 < p 3) (no : ¬ RayDrop p 9) :
    p 2 < p 1 ∧ p 2 < p (-1) ∧ p 5 < p 4 ∧ p 6 < p 4 := by
  have lt (i j : ℤ) (ne : |i| ≤ 9 ∧ |j| ≤ 9 ∧ i ≠ j) (h : ¬ p j < p i) : p i < p j :=
    lt_of_le_of_ne (le_of_not_gt h) (inj i j ne.1 ne.2.1 ne.2.2)
  have up := ray_drop_step (n := 9) (p := p) (fun i j _ _ _ =>
    inj i j (by rw [abs_eq_max_neg]; omega) (by rw [abs_eq_max_neg]; omega) (by omega)) no
  have h21 : p 2 < p 1 := by
    apply lt 2 1 (by decide)
    intro h12
    have h32 := lt 3 2 (by decide) (free 0 1 (by decide) (by decide) h1 h12)
    have h34 := up 2 3 4 (by decide) h32
    have h36 := up 2 3 6 (by decide) h32
    have h96 := lt 9 6 (by decide) (free 0 3 (by decide) (by decide) h3 h36)
    have h46 := lt 4 6 (by decide) fun e => h96.asymm (up 4 6 9 (by decide) e)
    have h56 := lt 5 6 (by decide) fun e => h96.asymm (up 5 6 9 (by decide) e)
    have h54 := lt 5 4 (by decide) fun e => free 3 4 (by decide) (by decide) h34 e h56
    have h24 := lt 2 4 (by decide) fun e => h54.asymm (up 2 4 5 (by decide) e)
    exact free 0 2 (by decide) (by decide) h2 h24 h46
  have h23 := up 1 2 3 (by decide) h21
  have h24 := up 1 2 4 (by decide) h21
  have h25 := up 1 2 5 (by decide) h21
  have h64 := lt 6 4 (by decide) (free 0 2 (by decide) (by decide) h2 h24)
  have h34 := lt 3 4 (by decide) fun e => h64.asymm (up 3 4 6 (by decide) e)
  have h54 := lt 5 4 (by decide) (free 2 3 (by decide) (by decide) h23 h34)
  refine ⟨h21,lt 2 (-1) (by decide) ?_,h54,h64⟩
  intro e
  exact free (-1) 2 (by decide) (by decide) e h25 (up 4 5 8 (by decide) h54)

theorem nine_missing {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (h1 : p 0 < p 1) (h2 : p 0 < p 2) (h3 : p 0 < p 3) (no : ¬ RayDrop p 9) :
    p 2 < p 1 ∧ p 2 < p (-1) ∧ p 5 < p 4 ∧ p 6 < p 4 :=
  nine_missing_local (fun _ _ _ _ => inj.ne) (fun a b _ _ => free a b) h1 h2 h3 no

/-- The extra two positions remove all hypotheses on the opposite ray. -/
theorem eleven_anchored {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (h1 : p 0 < p 1) (h2 : p 0 < p 2) (h3 : p 0 < p 3) : RayDrop p 11 := by
  by_contra no
  have short : ¬ RayDrop p 9 := by
    rintro ⟨i,j,k,hi,ij,jk,hk,e,g⟩
    exact no ⟨i,j,k,hi,ij,jk,by omega,e,g⟩
  obtain ⟨h21,_,h54,h64⟩ := nine_missing inj free h1 h2 h3 short
  have h25 := ray_drop_step (fun _ _ _ lt _ => inj.ne lt.ne) no 1 2 5 (by decide) h21
  have h56 := ray_drop_step (fun _ _ _ lt _ => inj.ne lt.ne) no 4 5 6 (by decide) h54
  have h58 := ray_drop_step (fun _ _ _ lt _ => inj.ne lt.ne) no 4 5 8 (by decide) h54
  have h67 := ray_drop_step (fun _ _ _ lt _ => inj.ne lt.ne) no 4 6 7 (by decide) h64
  have h78 : p 7 < p 8 := by
    apply lt_of_le_of_ne _ (inj.ne (by decide))
    exact le_of_not_gt fun e => free 2 5 h25 h58 (ray_drop_step (fun _ _ _ lt _ => inj.ne lt.ne) no 7 8 11 (by decide) e)
  exact free 5 6 h56 h67 h78

theorem grid_free {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (a d : ℤ) (hd : d ≠ 0) :
    Function.Injective (fun i : ℤ => f.symm (a+i*d)) ∧ FourFree (fun i => f.symm (a+i*d)) := by
  refine ⟨fun _ _ e => mul_right_cancel₀ hd (add_left_cancel (f.symm.injective e)),?_⟩
  intro i j h l r
  apply (fourFree_symm_iff f).mpr hno (a+i*d) (a+j*d) h
  · rwa [show 2*(a+j*d)-(a+i*d) = a+(2*j-i)*d by ring]
  · rwa [show 2*(a+j*d)-(a+i*d) = a+(2*j-i)*d by ring,
      show 3*(a+j*d)-2*(a+i*d) = a+(3*j-2*i)*d by ring]

/-- Any finite interval of anchors shares arbitrarily large steps with a
descending triple on each side, all entries occurring after the given prefix. -/
theorem bilateral_fans {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (H N : ℕ) :
    ∃ x : ℤ, (N : ℤ) < |x| ∧ ∀ a : ℤ, |a| ≤ (H : ℤ) →
      ∀ d ∈ ({x-a,a-x} : Finset ℤ),
        (∀ j : ℤ, 1 ≤ j → N < f.symm (a+j*d)) ∧ RayDrop (fun j => f.symm (a+j*d)) 9 := by
  classical
  obtain ⟨R,far⟩ := escape_prefix f (N+rankGrowth f H)
  let L := R+N+4*H+1
  have ex : ∃ n : ℕ, (L : ℤ) < |f n| := ⟨f.symm ((L : ℤ)+1),by
    rw [f.apply_symm_apply,abs_eq_max_neg]; omega⟩
  let x := f (Nat.find ex)
  have hx : (L : ℤ) < |x| := Nat.find_spec ex
  have first (y : ℤ) (hy : (L : ℤ) < |y|) : f.symm x ≤ f.symm y := by
    unfold x
    rw [f.symm_apply_apply]
    exact Nat.find_min' ex (by simpa using hy)
  unfold L at hx
  refine ⟨x,by omega,?_⟩
  intro a ha d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  have big (j : ℤ) (hj : 1 ≤ j) : R < |a+j*d| := by
    have le := mul_le_mul_of_nonneg_right hj (abs_nonneg d)
    rw [one_mul,← abs_of_pos (show 0 < j by omega),← abs_mul] at le
    simp only [abs_eq_max_neg] at le ha hx ⊢
    omega
  have early (j : ℤ) (hj : 1 ≤ j) : f.symm (a+0*d) < f.symm (a+j*d) := by
    have := le_rankGrowth_of_mem_Icc f (abs_le.mp ha)
    have := far _ (big j hj)
    rw [zero_mul,add_zero]
    omega
  have ne : d ≠ 0 := by simp only [abs_eq_max_neg] at ha hx; omega
  obtain ⟨inj,free⟩ := grid_free hno a d ne
  refine ⟨fun j hj => lt_of_le_of_lt (Nat.le_add_right _ _) (far _ (big j hj)),?_⟩
  by_contra no
  obtain ⟨e,g,_⟩ := nine_missing inj free (early 1 (by decide)) (early 2 (by decide))
    (early 3 (by decide)) no
  have le := first (a+2*d) (by
    unfold L
    simp only [abs_eq_max_neg] at ha hx ⊢
    omega)
  rcases hd with rfl|rfl
  · rw [show a+1*(x-a) = x by ring] at e
    exact e.not_ge le
  · rw [show a+(-1)*(a-x) = x by ring] at g
    exact g.not_ge le

end Erdos195
