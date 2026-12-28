module

public import Erdos195.ShellVote
import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section
namespace Erdos195

/-- A possible center of reflection of all comparisons between the two parities. -/
def ParityAxis (f : ℕ ≃ ℤ) (t : ℤ) : Prop :=
  ∀ x y : ℤ, x%2 ≠ y%2 → f.symm x < f.symm y →
    f.symm (2*t-x) < f.symm (2*t-y)

/-- Even this restricted form of reflection has a unique center, if any.
Two centers would translate opposite-parity comparisons arbitrarily far. -/
theorem parity_axis_unique {f : ℕ ≃ ℤ} {a b : ℤ}
    (ha : ParityAxis f a) (hb : ParityAxis f b) : a = b := by
  by_contra ne
  have move (x y : ℤ) (o : x%2 ≠ y%2) (l : f.symm x < f.symm y) (n : ℕ) :
      f.symm (x+n*(2*(b-a))) < f.symm (y+n*(2*(b-a))) := by
    induction n with
    | zero => simpa using l
    | succ n ih =>
      have r := ha _ _ (by omega) ih
      have s := hb _ _ (by omega) r
      rw [show x+↑(n+1)*(2*(b-a)) = 2*b-(2*a-(x+n*(2*(b-a)))) by push_cast; ring,
          show y+↑(n+1)*(2*(b-a)) = 2*b-(2*a-(y+n*(2*(b-a)))) by push_cast; ring]
      exact s
  obtain ⟨R,far⟩ := escape_prefix f (max (f.symm 0) (f.symm 1))
  let z : ℤ := (R+2 : ℕ)*(2*(b-a) : ℤ)
  have big : (R : ℤ)+2 ≤ |z| := by
    unfold z
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((R+2 : ℕ) : ℤ))]
    have h : 1 ≤ |2*(b-a)| := by
      have := abs_pos.mpr (show 2*(b-a) ≠ 0 by omega)
      omega
    push_cast
    exact le_mul_of_one_le_right (by positivity) h
  have p : z%2 = 0 := by unfold z; push_cast; ring_nf; omega
  have tri := abs_sub_le (0 : ℤ) 1 z
  norm_num at tri
  have l := far (1-z) (by omega)
  have r := move 0 (1-z) (by omega) (by omega) (R+2)
  change f.symm (0+z) < f.symm (1-z+z) at r
  have := far z (by omega)
  rw [zero_add,sub_add_cancel] at r
  omega

theorem shell_parity_axis {f : ℕ ≃ ℤ} (s : ShellModel f) : ParityAxis f 0 := by
  have mono : Monotone s.B := monotone_nat_of_le_succ fun i => by
    have := s.pos i
    have := s.grow i
    omega
  have eq (x y : ℤ) (e : |x| = |y|) : s.m x ≤ s.m y := by
    by_contra! h
    have := (mono (show s.m y+1 ≤ s.m x from h)).trans (s.lo x (by omega))
    have := s.up y
    omega
  have cmp (x y : ℤ) (o : x%2 ≠ y%2) (l : f.symm x < f.symm y) :
      s.m x ≤ s.m y ∧ (s.m x = s.m y → x%2 = s.pref (s.m x) 0) := by
    have h := s.order 0 x (y-x) (y-x) (by omega) (by simp)
    rw [show x+(y-x) = y by omega] at h
    refine ⟨(h l).1,fun e => ?_⟩
    have p := (h l).2 e
    unfold centeredDigit at p
    norm_num at p
    omega
  intro x y o l
  simp only [mul_zero,zero_sub]
  by_contra! bad
  have r := lt_of_le_of_ne bad (f.symm.injective.ne (show -y ≠ -x by omega))
  obtain ⟨a,b⟩ := cmp x y o l
  obtain ⟨c,d⟩ := cmp (-y) (-x) (by omega) r
  have u := eq (-x) x (abs_neg _)
  have v := eq y (-y) (abs_neg _).symm
  have t := b (by omega)
  have w := d (by omega)
  rw [show s.m (-y) = s.m x by omega] at w
  omega

def shiftListing (f : ℕ ≃ ℤ) (t : ℤ) : ℕ ≃ ℤ := f.trans (Equiv.subRight t)

theorem shiftListing_rank (f : ℕ ≃ ℤ) (t x : ℤ) :
    (shiftListing f t).symm x = f.symm (t+x) := by
  change f.symm (x+t) = _
  rw [add_comm]

theorem shiftListing_bad (f : ℕ ≃ ℤ) (t : ℤ) (L : ℕ) :
    BadLength (shiftListing f t) L ↔ BadLength f L := by
  simp only [BadLength,shiftListing_rank,← add_assoc]
  constructor
  · rintro ⟨a,d,h,w⟩
    exact ⟨t+a,d,h,w⟩
  · rintro ⟨a,d,h,w⟩
    exact ⟨a-t,d,h,by rwa [add_sub_cancel]⟩

/-- At most one translate retains the parity symmetry about zero. -/
theorem shiftListing_axis {f : ℕ ≃ ℤ} {t : ℤ}
    (h : ParityAxis (shiftListing f t) 0) : ParityAxis f t := by
  intro x y o l
  have e := h (x-t) (y-t) (by omega)
  simp only [shiftListing_rank,add_sub_cancel] at e
  rw [show 2*t-x = t+(2*0-(x-t)) by omega, show 2*t-y = t+(2*0-(y-t)) by omega]
  exact e l


/-- Complementary voters can agree unanimously on any given finite set
and each violate origin-centered parity reflection. They may still be
translated shell orders, and the family depends on the finite set. -/
theorem complementary_finite_agreement (W : Finset ℤ) :
    ∃ F : ℕ → (ℕ ≃ ℤ), StrictMono (fun i => (F i).symm 0) ∧ (∀ i, ¬ ParityAxis (F i) 0) ∧
      (∀ i j x y, x ∈ W → y ∈ W →
        ((F i).symm x < (F i).symm y ↔ (F j).symm x < (F j).symm y)) ∧
      ∀ L i j, BadLength (F i) L → BadLength (F j) L → i = j := by
  classical
  obtain ⟨G,_,disj⟩ := disjoint_bad_lengths (fun _ => 0)
  have pick (i : ℕ) : ∃ t, (2*i ≤ (G i).symm t ∧ (G i).symm t ≤ 2*i+1) ∧
      ¬ ParityAxis (shiftListing (G i) t) 0 := by
    by_contra! all
    have a := shiftListing_axis (all (G i (2*i)) (by simp))
    have b := shiftListing_axis (all (G i (2*i+1)) (by simp))
    have := (G i).injective (parity_axis_unique a b)
    omega
  choose t bounds bad using pick
  let H (i : ℕ) := shiftListing (G i) (t i)
  let C (i : ℕ) := fun x y : W => decide ((H i).symm x < (H i).symm y)
  obtain ⟨u,hu⟩ := Finite.exists_infinite_fiber C
  let e := Nat.Subtype.orderIsoOfNat (C ⁻¹' {u})
  have eq (i : ℕ) : C (e i).val = u := (e i).property
  refine ⟨fun i => H (e i).val,?_,fun i => bad _,?_,?_⟩
  · intro i j ij
    have ord : (e i).val < (e j).val := e.strictMono ij
    have := bounds (e i).val
    have := bounds (e j).val
    simp only [H,shiftListing_rank,add_zero]
    omega
  · intro i j x y hx hy
    have l := congrFun (congrFun ((eq i).trans (eq j).symm) ⟨x,hx⟩) ⟨y,hy⟩
    simpa [C] using l
  · intro L i j a b
    exact e.injective (Subtype.ext (disj L _ _
      ((shiftListing_bad _ _ _).mp a) ((shiftListing_bad _ _ _).mp b)))

end Erdos195
