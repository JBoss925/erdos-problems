module

public import Erdos195.MedianTriples
public import Erdos195.FirstAligned
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- Four equally spaced rows, with all comparisons between rows fixed
by three cuts. The fourth row precedes the entire third row. -/
def ParallelFour (p : ℤ → ℕ) (k N : ℕ) : Prop :=
  ∃ (a d s : ℤ) (u v w : ℕ), 0 < a ∧ 0 < s ∧ a+k*s+N < d ∧
    ∀ i : ℕ, i < k →
      N < p (a+i*s) ∧ p (a+i*s) ≤ u ∧
      u < p (a+d+i*s) ∧ p (a+d+i*s) ≤ v ∧
      v < p (a+3*d+i*s) ∧ p (a+3*d+i*s) ≤ w ∧ w < p (a+2*d+i*s)

/-- Reflect any fourth-row entry through any third-row entry. The
reflected index is in the longer second row. Its backward extension
lands in the initial window, forcing the comparison. -/
private theorem parallel_core {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    {k N u v : ℕ} (hk : 0 < k) {t e j h W : ℤ}
    (hw : 0 < W) (he : 0 < e) (ew : e ≤ W) (hj : 0 ≤ j) (jw : j ≤ W)
    (pad : 5*(k : ℤ)*W+W < h) (far : 2*h+N < t)
    (first : ∀ x : ℤ, h-(5*k*W+W) ≤ x → x ≤ 2*h → N < p x ∧ p x ≤ u)
    (after : ∀ x : ℤ, t ≤ x → u < p x)
    (blocks : ∀ i : ℕ, i < 3*k → p (h+(t+i*e)) ≤ v ∧
      v < p (h+(2*t+j+i*e)) ∧ v < p (h+(3*t+2*j+i*e))) :
    ParallelFour p k N := by
  let a := h+k*e-j
  let d := t+j
  have kw : 0 ≤ (k : ℤ)*W := by positivity
  have hpos : 0 < h := by linarith
  have ke := mul_le_mul_of_nonneg_left ew (Int.natCast_nonneg k)
  have kn : 0 ≤ (k : ℤ)*e := by positivity
  have step (i : ℕ) (hi : i < k) : 0 ≤ (i : ℤ)*e ∧ (i : ℤ)*e ≤ k*e :=
    ⟨by positivity,mul_le_mul_of_nonneg_right (by omega) he.le⟩
  have row (i : ℕ) (hi : i < k) : p (a+d+i*e) ≤ v ∧
      v < p (a+2*d+i*e) ∧ v < p (a+3*d+i*e) := by
    have b := blocks (k+i) (by omega)
    rw [show a+d+i*e = h+(t+↑(k+i)*e) by unfold a d; push_cast; ring,
        show a+2*d+i*e = h+(2*t+j+↑(k+i)*e) by unfold a d; push_cast; ring,
        show a+3*d+i*e = h+(3*t+2*j+↑(k+i)*e) by unfold a d; push_cast; ring]
    exact b
  have reverse (i l : ℕ) (hi : i < k) (hl : l < k) :
      p (a+3*d+i*e) < p (a+2*d+l*e) := by
    let n := k+2*l-i
    have idx : (n : ℤ) = k+2*(l : ℤ)-i := by unfold n; omega
    have b := (blocks n (by unfold n; omega)).1
    let B := h+(t+n*e)
    let C := a+2*d+l*e
    have expr : 2*B-C = h-j+(k+3*(l : ℤ)-2*i)*e := by
      unfold B C a d
      rw [idx]
      ring
    have ha := step i hi
    have hb := step l hl
    have early := (first (2*B-C) (by rw [expr]; linarith) (by rw [expr]; linarith)).2
    have mid : u < p B := after _ (by
      unfold B
      have : 0 ≤ (n : ℤ)*e := by positivity
      omega)
    have late : v < p C := (row l hl).2.1
    have h1 : p (2*B-C) < p B := early.trans_lt mid
    have h2 : p B < p C := b.trans_lt late
    have rev := free _ _ h1
    rw [show 2*B-(2*B-C) = C by ring,show 3*B-2*(2*B-C) = 2*C-B by ring] at rev
    have eq : a+3*d+i*e = 2*C-B := by unfold B C a d; rw [idx]; ring
    rw [eq]
    exact lt_of_le_of_ne (le_of_not_gt (rev h2)) (by
      intro bad
      have := inj bad
      exact (ne_of_lt h2) (congrArg p (by omega)))
  let w := (Finset.range k).sup (fun i : ℕ => p (a+3*d+i*e))
  refine ⟨a,d,e,u,v,w,by unfold a; linarith,he,by unfold a d; linarith,?_⟩
  intro i hi
  have bound := step i hi
  obtain ⟨gt,le⟩ := first (a+i*e) (by unfold a; linarith) (by unfold a; linarith)
  have high := after (a+d+i*e) (by unfold a d; linarith)
  have last := (row i hi).2.2
  refine ⟨gt,le,high,(row i hi).1,last,Finset.le_sup
    (f := fun l : ℕ => p (a+3*d+l*e)) (Finset.mem_range.mpr hi),?_⟩
  exact (Finset.sup_lt_iff (Nat.zero_le v |>.trans_lt (row i hi).2.1)).mpr
    (fun l hl => reverse l i (Finset.mem_range.mp hl) hi)

/-- Every affine ray of a putative avoider contains arbitrarily long
parallel rows in strict block order 1,2,4,3 after every prefix. -/
theorem parallel_four_rows {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {q : ℤ} (hq : q ≠ 0) (r : ℤ) (k N : ℕ) (hk : 0 < k) :
    ParallelFour (fun x => f.symm (q*x+r)) k N := by
  obtain ⟨W,hw,find⟩ := first_run_blocks (3*k) (by omega)
  let p := fun x : ℤ => f.symm (q*x+r)
  have inj : Function.Injective p := fun _ _ eq =>
    mul_left_cancel₀ hq (add_right_cancel (f.symm.injective eq))
  have free : FourFree p := by
    intro a b ab bc cd
    apply (fourFree_symm_iff f).mpr hno (q*a+r) (q*b+r) ab
    · rwa [show 2*(q*b+r)-(q*a+r) = q*(2*b-a)+r by ring]
    · rwa [show 2*(q*b+r)-(q*a+r) = q*(2*b-a)+r by ring,
        show 3*(q*b+r)-2*(q*a+r) = q*(3*b-2*a)+r by ring]
  have escape (M : ℕ) : ∃ D : ℤ, 0 ≤ D ∧ ∀ x : ℤ, D < x → M < p x := by
    obtain ⟨D,far⟩ := escape_prefix f M
    refine ⟨(D : ℤ)+|r|,add_nonneg (by omega) (abs_nonneg _),?_⟩
    intro x hx
    apply far
    have tri := abs_sub (q*x+r) r
    rw [add_sub_cancel_right,abs_mul] at tri
    have := le_mul_of_one_le_left (abs_nonneg x) (show 1 ≤ |q| from abs_pos.mpr hq)
    have := le_abs_self x
    omega
  obtain ⟨D,hD,late⟩ := escape N
  let h := D+5*(k : ℤ)*W+W+1
  have kw : 0 ≤ 5*(k : ℤ)*W := by positivity
  have hp : 0 < h := by unfold h; omega
  let u := (Finset.Icc (0 : ℤ) (2*h)).sup p
  obtain ⟨M,hM,after⟩ := escape u
  obtain ⟨t,e,j,he,ew,hj,jw,ht,v,rows⟩ :=
    find (fun x => p (h+x)) (fun _ _ eq => add_left_cancel (inj eq)) (M+2*h+N) (by omega)
  have pos : 0 ≤ 100*((3*k : ℕ) : ℤ)*e := by positivity
  apply parallel_core inj free hk hw he ew hj jw (h := h) (by unfold h; omega)
    (by omega : 2*h+N < t) (u := u) _ _ rows
  · intro x lo hi
    have dx : D < x := by unfold h at lo; omega
    exact ⟨late _ dx,Finset.le_sup (f := p) (Finset.mem_Icc.mpr ⟨by omega,hi⟩)⟩
  · exact fun x hx => after _ (by omega)

end Erdos195
