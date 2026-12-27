module

public import Erdos195.Thirteen
public import Erdos195.Bilateral

@[expose] public section
namespace Erdos195

/-- Every thirteen positions contain a descent of length three
whose two gaps are at most three. -/
theorem short_triple_thirteen {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p) :
    ∃ i j k : ℤ, 1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ 13 ∧ j ≤ i+3 ∧ k ≤ j+3 ∧
      p k < p j ∧ p j < p i := by
  let r (i : ℕ) := p (1+i)
  have distinct (i j : ℕ) (ij : i < j) (_ : j ≤ 12) : r i ≠ r j := inj.ne (by omega)
  rcases thirteen_short_alternative r distinct with
    ⟨i,d,_,_,_,a,b,c⟩ | ⟨i,j,k,ij,jk,hk,g,h,u,v⟩
  · exfalso
    have no := free _ _ a
    rw [show 2*(1+↑(i+d) : ℤ)-(1+i) = 1+↑(i+2*d) by omega,
        show 3*(1+↑(i+d) : ℤ)-2*(1+i) = 1+↑(i+3*d) by omega] at no
    exact no b c
  · exact ⟨1+i,1+j,1+k,by omega,by omega,by omega,by omega,by omega,by omega,u,v⟩

/-- Among five consecutive anchors there is always a successful
width-nine window, in either prescribed orientation. -/
theorem five_shifts_hit {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p) :
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ 4 ∧ RayDrop (fun i => p (t+i)) 9 := by
  obtain ⟨i,j,k,lo,ij,jk,hi,g,h,u,v⟩ := short_triple_thirteen inj free
  let t := max 0 (k-9)
  refine ⟨t,by omega,by omega,i-t,j-t,k-t,by omega,by omega,by omega,by omega,?_⟩
  simpa only [add_sub_cancel] using (show p k < p j ∧ p j < p i from ⟨u,v⟩)

/-- Nine consecutive anchors contain a run of three successful windows.
A single short triple fits in all three. -/
theorem three_hits_in_nine {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p) :
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ 6 ∧ ∀ u : ℤ, t ≤ u → u ≤ t+2 → RayDrop (fun i => p (u+i)) 9 := by
  have shifted : FourFree (fun i => p (2+i)) := by
    intro a b
    have h := free (2+a) (2+b)
    rw [show 2*(2+b)-(2+a) = 2+(2*b-a) by omega,
        show 3*(2+b)-2*(2+a) = 2+(3*b-2*a) by omega] at h
    exact h
  obtain ⟨i,j,k,lo,ij,jk,hi,g,h,r,s⟩ :=
    short_triple_thirteen (fun _ _ e => add_left_cancel (inj e)) shifted
  let t := max 0 (k-7)
  refine ⟨t,by omega,by omega,?_⟩
  intro u hu hu'
  refine ⟨2+i-u,2+j-u,2+k-u,by omega,by omega,by omega,by omega,?_⟩
  simpa only [add_sub_cancel] using (show p (2+k) < p (2+j) ∧ p (2+j) < p (2+i) from ⟨r,s⟩)

end Erdos195
