module

public import Erdos195.ShortThirteen
public import Erdos195.SwitchWord

@[expose] public section
namespace Erdos195

/-- Two oppositely directed windows with at least five common positions
cannot both lack a descending triple. -/
theorem overlap_hit {p : ℤ → ℕ} (inj : Function.Injective p) (a b : ℤ)
    (lo : 6 ≤ b-a) (hi : b-a ≤ 14) :
    RayDrop (fun i => p (a+i)) 9 ∨ RayDrop (fun i => p (b-i)) 9 := by
  let m := max (a+1) (b-9)
  obtain ⟨i,j,k,ii,ij,jk,kk,chain⟩ := five_chain (fun i => p (m+i))
    (fun _ _ e => add_left_cancel (inj e))
  rcases chain with up | down
  · right
    refine ⟨b-(m+k),b-(m+j),b-(m+i),by omega,by omega,by omega,by omega,?_⟩
    simpa only [sub_sub_cancel] using up
  · left
    refine ⟨m+i-a,m+j-a,m+k-a,by omega,by omega,by omega,by omega,?_⟩
    simpa only [add_sub_cancel] using down

/-- No fixed pair of offsets descends in every successful signed window.
This eliminates any collection of triples sharing two offsets. A forward hit
would block the reflected edge, forcing nine forward hits by overlap.
Repeating on selected hits gives three adjacent copies of the edge. -/
theorem fixed_edge_escape {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (i j : ℤ) (hi : 1 ≤ i) (ij : i < j) (hj : j ≤ 9) :
    ∃ t s : ℤ, -22 ≤ t ∧ t ≤ 26 ∧ (s = 1 ∨ s = -1) ∧
      RayDrop (fun l => p (t+l*s)) 9 ∧ p (t+i*s) < p (t+j*s) := by
  by_contra! cover
  have forward (t : ℤ) (lo : -22 ≤ t) (up : t ≤ 26) (hit : RayDrop (fun l => p (t+l)) 9) :
      p (t+j) < p (t+i) := by
    have le := cover t 1 lo up (.inl rfl) (by simpa using hit)
    simp only [mul_one] at le
    exact lt_of_le_of_ne le (inj.ne (by omega))
  have grow (t : ℤ) (lo : -11 ≤ t) (up : t ≤ 9) (hit : RayDrop (fun l => p (t+l)) 9)
      (u : ℤ) (h : 6 ≤ u) (h' : u ≤ 14) :
      RayDrop (fun l => p (t+i+j-u+l)) 9 := by
    apply (overlap_hit inj (t+i+j-u) (t+i+j) (by omega) (by omega)).resolve_right
    intro back
    have le := cover (t+i+j) (-1) (by omega) (by omega) (.inr rfl)
      (by simpa only [mul_neg_one,sub_eq_add_neg] using back)
    rw [show t+i+j+i*(-1) = t+j by omega, show t+i+j+j*(-1) = t+i by omega] at le
    exact (forward t (by omega) (by omega) hit).not_ge le
  obtain ⟨t,ht,ht',hit⟩ := five_shifts_hit inj free
  let x := t+i+j-14+i+j-14
  let d := j-i
  have edge (v : ℤ) (hv : 0 ≤ v) (hv' : v ≤ d) :
      p (x+2*v+j) < p (x+2*v+i) := by
    have first := grow t (by omega) (by omega) hit (14-v) (by omega) (by omega)
    have second := grow _ (by omega) (by omega) first (14-v) (by omega) (by omega)
    rw [show t+i+j-(14-v)+i+j-(14-v) = x+2*v by omega] at second
    exact forward _ (by omega) (by omega) second
  have left := edge 0 (by decide) (by omega)
  have right := edge d (by omega) (by omega)
  have middle := grow _ (by omega) (by omega)
    (grow t (by omega) (by omega) hit 14 (by decide) (by decide)) (14-d) (by omega) (by omega)
  rw [show t+i+j-14+i+j-(14-d) = x+d by omega] at middle
  have mid := forward _ (by omega) (by omega) middle
  have no := free (x+2*d+j) (x+2*d+i) right
  rw [show 2*(x+2*d+i)-(x+2*d+j) = x+d+i by omega,
      show 3*(x+2*d+i)-2*(x+2*d+j) = x+2*0+i by omega,
      show x+2*d+i = x+d+j by omega] at no
  rw [show x+2*0+j = x+d+i by omega] at left
  exact no mid left

end Erdos195
