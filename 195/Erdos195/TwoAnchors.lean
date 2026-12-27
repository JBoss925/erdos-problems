module

public import Erdos195.SuccessChanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- Last among the positive integers up to x. -/
def PositiveLast (f : ℕ ≃ ℤ) (x : ℤ) : Prop :=
  ∀ y : ℤ, 0 < y → y < x → f.symm y < f.symm x

private theorem frequent_last (f : ℕ ≃ ℤ) :
    ∃ r : Fin 30, ∀ L : ℤ, ∃ x : ℤ, L < x ∧ PositiveLast f x ∧ x%30 = r.val := by
  classical
  by_contra! bad
  choose cap h using bad
  let M := Finset.univ.sup (fun r => (cap r).toNat)
  let B := rankGrowth f M + 2
  obtain ⟨x,hx,top⟩ := Finset.exists_max_image (Finset.Icc (1 : ℤ) B) f.symm
    ⟨1,Finset.mem_Icc.mpr (by unfold B; omega)⟩
  have xb := Finset.mem_Icc.mp hx
  have high : (M : ℤ) < x := by
    by_contra! low
    have le := le_rankGrowth_of_mem_Icc f (r := M) (x := x) (by omega)
    have sub : (Finset.Icc (1 : ℤ) B).image f.symm ⊆ Finset.range (rankGrowth f M+1) := by
      intro i hi
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((top y hy).trans le))
    have size := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ f.symm.injective,Finset.card_range,Int.card_Icc] at size
    unfold B at size
    omega
  let r : Fin 30 := ⟨(x%30).toNat,by omega⟩
  have le : (cap r).toNat ≤ M := Finset.le_sup (f := fun r => (cap r).toNat)
    (Finset.mem_univ r)
  exact h r x (by omega) (fun y hy lt => lt_of_le_of_ne
    (top y (Finset.mem_Icc.mpr (by omega))) (f.symm.injective.ne lt.ne))
    (by unfold r; simp only; omega)

/-- At an inward record, indices 5 and 6 must succeed. A failure would
place that index before 4. -/
private theorem inner_hit {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (first : ∀ i : ℤ, i ≠ 0 → p 0 < p i)
    {j : ℤ} (idx : j = 5 ∨ j = 6) (lt : p 4 < p j) : RayDrop p 9 := by
  by_contra no
  obtain ⟨_,_,h5,h6⟩ := nine_missing inj free (first 1 (by decide))
    (first 2 (by decide)) (first 3 (by decide)) no
  rcases idx with rfl|rfl <;> omega

/-- Eight grids through an outward record and two through an inward
record cannot share any one triple even if every failed grid is discarded.
Both anchors are fixed, at most fifteen apart, and all steps exceed N. -/
theorem two_anchor_changes {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ a b : ℤ, 0 ≤ a ∧ a < 1680 ∧ |a-b| ≤ 15 ∧ ∀ N : ℕ, ∃ t u : ℤ,
      (N : ℤ) < t ∧ (N : ℤ) < u ∧
      OutwardRecord f (a+1680*t) ∧ PositiveLast f (b+30*u) ∧
      ∀ i j k : ℤ, 1 ≤ i → i < j → j < k → k ≤ 9 →
        ∃ c d : ℤ, ((c = a ∧ ∃ m ∈ recordSteps, d = m*t) ∨
          (c = b ∧ (d = 5*u ∨ d = 6*u))) ∧ (N : ℤ) < d ∧
          let p := fun l : ℤ => f.symm (c+l*d)
          RayDrop p 9 ∧ (p i < p j ∨ p j < p k) := by
  obtain ⟨r,out⟩ := frequent_record_residue f 1680 (by decide)
  obtain ⟨s,inside⟩ := frequent_last f
  let a := (r.val : ℤ)
  let b := a-15+((s.val : ℤ)-a+15)%30
  have ha : 0 ≤ a ∧ a < 1680 := by unfold a; omega
  have hb : |a-b| ≤ 15 := by unfold b; rw [abs_eq_max_neg]; omega
  have bm : b%30 = s.val := by unfold b; omega
  refine ⟨a,b,ha.1,ha.2,hb,fun N => ?_⟩
  obtain ⟨R,far⟩ := escape_prefix f (f.symm a + f.symm b)
  let L := (N : ℤ)+R+2000
  obtain ⟨x,hx,ox,mx⟩ := out (1680*L+a)
  obtain ⟨y,hy,ly,my⟩ := inside (30*L+b)
  let t := (x-a)/1680
  let u := (y-b)/30
  have ex : a+1680*t = x := by unfold t a; omega
  have ey : b+30*u = y := by unfold u; omega
  have ht : L < t := by omega
  have hu : L < u := by omega
  unfold L at ht hu
  refine ⟨t,u,by omega,by omega,ex.symm ▸ ox,ey.symm ▸ ly,?_⟩
  intro i j k lo ij jk hi
  have first (c d : ℤ) (hc : c = a ∨ c = b) (hd : (R : ℤ)+2000 < d) :
      ∀ l : ℤ, l ≠ 0 → f.symm (c+0*d) < f.symm (c+l*d) := by
    intro l ne
    rw [zero_mul,add_zero]
    have tri := abs_sub (c+l*d) c
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by omega : 0 < d)] at tri
    have := le_mul_of_one_le_left (by omega : 0 ≤ d) (show 1 ≤ |l| from abs_pos.mpr ne)
    have cap : |c| ≤ 2000 := by simp only [abs_eq_max_neg] at hb ⊢; omega
    have e := far (c+l*d) (by omega)
    rcases hc with rfl|rfl <;> omega
  by_contra! fail
  have use (c d : ℤ) (sel : (c = a ∧ ∃ m ∈ recordSteps, d = m*t) ∨
          (c = b ∧ (d = 5*u ∨ d = 6*u))) (large : (N : ℤ) < d) :
      CommonOnHits (fun l => f.symm (c+l*d)) i j k := by
    intro hit
    have bad := fail c d sel large
    have inj := (grid_free hno c d (by omega)).1
    exact ⟨lt_of_le_of_ne (le_of_not_gt fun e => bad ⟨hit,.inr e⟩) (inj.ne jk.ne'),
      lt_of_le_of_ne (le_of_not_gt fun e => bad ⟨hit,.inl e⟩) (inj.ne ij.ne')⟩
  obtain ⟨inj,free⟩ := grid_free hno a t (by omega)
  have recordLift (l : ℤ) (hl : 1680 < l) : f.symm (a+1680*t) < f.symm (a+l*t) := by
    rw [ex]
    have := mul_lt_mul_of_pos_right hl (show 0 < t by omega)
    exact ox _ (.inl (by omega))
  have options := four_candidates inj free (first a t (.inl rfl) (by omega)) recordLift lo ij jk hi
    (fun m hm => by
      have pos : 1 ≤ m := by
        simp only [recordSteps,Finset.mem_insert,Finset.mem_singleton] at hm
        omega
      have large := le_mul_of_one_le_left (by omega : 0 ≤ t) pos
      simpa only [mul_assoc] using use a (m*t) (.inl ⟨rfl,m,hm,rfl⟩) (by omega))
  have idx : j = 5 ∨ j = 6 := by omega
  obtain ⟨d,sel,eq⟩ : ∃ d : ℤ, (d = 5*u ∨ d = 6*u) ∧ b+j*d = y := by
    rcases idx with rfl|rfl
    · exact ⟨6*u,.inr rfl,by omega⟩
    · exact ⟨5*u,.inl rfl,by omega⟩
  have before (l : ℤ) (hl : 1 ≤ l ∧ l < j) : f.symm (b+l*d) < f.symm (b+j*d) := by
    rw [eq]
    apply ly
    · have := le_mul_of_one_le_left (by omega : 0 ≤ d) hl.1
      rw [abs_eq_max_neg] at hb
      omega
    · have := mul_lt_mul_of_pos_right hl.2 (by omega : 0 < d)
      omega
  obtain ⟨ib,fb⟩ := grid_free hno b d (by omega)
  have hit := inner_hit ib fb (first b d (.inr rfl) (by omega)) idx (before 4 (by omega))
  exact (before i ⟨lo,ij⟩).asymm (use b d (.inr ⟨rfl,sel⟩) (by omega) hit).2

end Erdos195
