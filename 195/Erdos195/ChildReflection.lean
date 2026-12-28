module

public import Erdos195.ExtraPair

@[expose] public section
namespace Erdos195

/-- The points in a specified residue class seen strictly before b. -/
def seenModFour (f : ℕ ≃ ℤ) (b c : ℤ) : Finset ℤ :=
  ((Finset.range (f.symm b)).image f).filter fun x => x%4 = c

private theorem seen_iff {f : ℕ ≃ ℤ} {b c x : ℤ} :
    x ∈ seenModFour f b c ↔ f.symm x < f.symm b ∧ x%4 = c := by
  simp [seenModFour,Finset.mem_image,← Equiv.eq_symm_apply]

/-- A successful reflection inside the odd child, using residue c as
the class to reflect and the other odd residue as the center. -/
def ChildMirror (f : ℕ ≃ ℤ) (c x : ℤ) : Prop :=
  ∀ y : ℤ, y%4 = c → f.symm y < f.symm x → f.symm (2*x-y) < f.symm x

private theorem mirror_even {f : ℕ ≃ ℤ} {c x : ℤ}
    (hc : c = 1 ∨ c = 3) (hx : x%4 = 4-c) (mir : ChildMirror f c x) :
    (seenModFour f x c).card = 2*((seenModFour f x c).card/2) := by
  let S := seenModFour f x c
  have inv (y : ℤ) (hy : y ∈ S) : 2*x-y ∈ S ∧ y ≠ x := by
    obtain ⟨a,b⟩ := seen_iff.mp hy
    exact ⟨seen_iff.mpr ⟨mir y b a,by omega⟩,by omega⟩
  have halves : (S.filter (fun y => y < x)).card =
      (S.filter (fun y => ¬ y < x)).card := by
    apply Finset.card_bij' (fun y _ => 2*x-y) (fun y _ => 2*x-y)
    · intro y hy
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨(inv _ a).1,by omega⟩
    · intro y hy
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hy
      have := (inv _ a).2
      exact Finset.mem_filter.mpr ⟨(inv _ a).1,by omega⟩
    · intros; omega
    · intros; omega
  have := Finset.card_filter_add_card_filter_not (s := S) (fun y => y < x)
  change S.card = 2*(S.card/2)
  omega

private theorem mirror_center {f : ℕ ≃ ℤ} {c x : ℤ} {S : Finset ℤ}
    (hx : x%4 = 4-c) (mir : ChildMirror f c x)
    (eq : S = seenModFour f x c) (ne : S.Nonempty) :
    S.min' ne + S.max' ne = 2*x := by
  have inv (y : ℤ) (hy : y ∈ S) : 2*x-y ∈ S := by
    rw [eq] at hy ⊢
    obtain ⟨a,b⟩ := seen_iff.mp hy
    exact seen_iff.mpr ⟨mir y b a,by omega⟩
  have := S.min'_le _ (inv _ (S.max'_mem ne))
  have := S.le_max' _ (inv _ (S.min'_mem ne))
  omega

/-- At a parent cut symmetric in an even center, at most half of the
earlier child centers can reflect a nonempty opposite residue class.
Holes in the symmetric sets are unrestricted. -/
theorem child_mirror_bound {f : ℕ ≃ ℤ} {b c : ℤ}
    (hc : c = 1 ∨ c = 3) (parent : ∀ x : ℤ, x%2 = 1 → f.symm x < f.symm (2*b) →
      f.symm (4*b-x) < f.symm (2*b))
    (T : Finset ℤ) (good : ∀ x ∈ T, x ∈ seenModFour f (2*b) (4-c) ∧
      ChildMirror f c x ∧ (seenModFour f x c).Nonempty) :
    2*T.card ≤ (seenModFour f (2*b) (4-c)).card := by
  have sub {x y : ℤ} (le : f.symm x ≤ f.symm y) :
      seenModFour f x c ⊆ seenModFour f y c := by
    intro z h
    obtain ⟨a,p⟩ := seen_iff.mp h
    exact seen_iff.mpr ⟨a.trans_le le,p⟩
  have balance : (seenModFour f (2*b) c).card ≤ (seenModFour f (2*b) (4-c)).card := by
    apply Finset.card_le_card_of_injOn (fun x => 4*b-x)
    · intro x hx
      dsimp only
      obtain ⟨a,p⟩ := seen_iff.mp hx
      exact seen_iff.mpr ⟨parent _ (by omega) a,by omega⟩
    · intro x _ y _ eq
      dsimp only at eq
      omega
  have bound : T.card ≤ (Finset.Icc 1 ((seenModFour f (2*b) c).card/2)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (seenModFour f x c).card/2)
    · intro x h
      dsimp only
      obtain ⟨g,m,n⟩ := good x h
      obtain ⟨l,r⟩ := seen_iff.mp g
      have := Finset.card_le_card (sub l.le)
      have := Finset.card_pos.mpr n
      have := mirror_even hc r m
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro x h y k eq
      dsimp only at eq
      obtain ⟨g,m,n⟩ := good x h
      obtain ⟨g',m',_⟩ := good y k
      have a := (seen_iff.mp g).2
      have d := (seen_iff.mp g').2
      have e := mirror_even hc a m
      have e' := mirror_even hc d m'
      have same : seenModFour f x c = seenModFour f y c := by
        rcases le_total (f.symm x) (f.symm y) with l|l
        · exact Finset.eq_of_subset_of_card_le (sub l) (by omega)
        · exact (Finset.eq_of_subset_of_card_le (sub l) (by omega)).symm
      have := mirror_center a m rfl n
      have := mirror_center d m' same n
      omega
  rw [Nat.card_Icc] at bound
  omega

/-- Either proposed orientation of the second level fails arbitrarily
late. There are monotone triples of step 2 modulo 4 in the odd child
with arbitrarily late middle terms and prescribed endpoint residues. -/
theorem reflected_child_triple {f : ℕ ≃ ℤ} (reflect : ReflectOdds f)
    {c : ℤ} (hc : c = 1 ∨ c = 3) (N : ℕ) :
    ∃ x y : ℤ, N < f.symm x ∧ x%4 = 4-c ∧ y%4 = c ∧
      f.symm y < f.symm x ∧ f.symm x < f.symm (2*x-y) := by
  classical
  let m := N + f.symm c + 1
  let S := (Finset.range (2*m+1)).image (fun i : ℕ => 4*i+(4-c : ℤ))
  have inj : Function.Injective (fun i : ℕ => 4*i+(4-c : ℤ)) := by
    intro i j e
    dsimp only at e
    omega
  have size : S.card = 2*m+1 := by
    unfold S
    rw [Finset.card_image_of_injective _ inj,Finset.card_range]
  let L := S.sup f.symm
  obtain ⟨b,big⟩ : ∃ b : ℤ, L < f.symm (2*b) := by
    by_contra! small
    apply Set.infinite_range_of_injective (f := fun b : ℤ => f.symm (2*b))
      (fun _ _ eq => by have := f.symm.injective eq; omega)
    exact (Set.finite_Iic L).subset (by rintro _ ⟨b,rfl⟩; exact small b)
  let U := seenModFour f (2*b) (4-c)
  have many : S.card ≤ U.card := by
    apply Finset.card_le_card
    intro x hx
    refine seen_iff.mpr ⟨(Finset.le_sup (f := f.symm) hx).trans_lt big,?_⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    omega
  by_contra! avoid
  let T := U.filter fun x => m ≤ f.symm x
  have good (x : ℤ) (h : x ∈ T) :
      x ∈ U ∧ ChildMirror f c x ∧ (seenModFour f x c).Nonempty := by
    obtain ⟨mem,high⟩ := Finset.mem_filter.mp h
    have res := (seen_iff.mp mem).2
    unfold m at high
    refine ⟨mem,?_,⟨c,seen_iff.mpr ⟨by omega,by omega⟩⟩⟩
    intro y r l
    exact lt_of_le_of_ne (avoid x y (by omega) res r l) (f.symm.injective.ne (by omega))
  have bound : 2*T.card ≤ U.card := child_mirror_bound hc (reflect b) T good
  have few : (U.filter fun x => ¬ m ≤ f.symm x).card ≤ (Finset.range m).card :=
    Finset.card_le_card_of_injOn f.symm (fun _ h => Finset.mem_range.mpr
      (lt_of_not_ge (Finset.mem_filter.mp h).2)) f.symm.injective.injOn
  rw [Finset.card_range] at few
  have := Finset.card_filter_add_card_filter_not (s := U) (fun x => m ≤ f.symm x)
  unfold T at bound
  omega

end Erdos195
