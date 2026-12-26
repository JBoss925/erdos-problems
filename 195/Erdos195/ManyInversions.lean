module

public import Erdos195.Thirteen
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- With at most H forbidden neighbors per point, some thirteen-term
progression of step in [D,2D) avoids every directed forbidden pair.
An offending pair and its two indices recover the start and step. -/
theorem sparse_thirteen (a : ℤ) (D H : ℕ) (big : 507*H < D)
    (bad : ℤ → Finset ℤ) (bound : ∀ y, (bad y).card ≤ H) :
    ∃ b d : ℤ, a ≤ b ∧ b+12*d < a+36*D ∧ D ≤ d ∧ d < 2*D ∧
      ∀ i j : ℕ, i ≤ 12 → j ≤ 12 → i ≠ j → b+j*d ∉ bad (b+i*d) := by
  classical
  let Grid := Fin (12*D) × Fin D
  let b := fun g : Grid => a + (g.1.val : ℤ)
  let d := fun g : Grid => (D : ℤ) + g.2.val
  let v := fun (g : Grid) (i : ℕ) => b g + i*d g
  have geo (g : Grid) : a ≤ b g ∧ b g+12*d g < a+36*D ∧ D ≤ d g ∧ d g < 2*D := by
    have := g.1.isLt
    have := g.2.isLt
    unfold b d
    omega
  by_contra! fail
  have pick (g : Grid) : ∃ i j : ℕ, i ≤ 12 ∧ j ≤ 12 ∧ i ≠ j ∧ v g j ∈ bad (v g i) :=
    fail _ _ (geo g).1 (geo g).2.1 (geo g).2.2.1 (geo g).2.2.2
  choose i j hi hj ne hit using pick
  have loc (g : Grid) : a ≤ v g (i g) ∧ v g (i g) < a+36*D := by
    obtain ⟨lo,up,pos,_⟩ := geo g
    unfold v
    have := mul_le_mul_of_nonneg_right (show (i g : ℤ) ≤ 12 by exact_mod_cast hi g)
      (show 0 ≤ d g by omega)
    have := mul_nonneg (Int.natCast_nonneg (i g)) (show 0 ≤ d g by omega)
    omega
  let tag (y : ℤ) (w : ↥(bad y)) : Fin H :=
    ⟨((bad y).equivFin w).val,lt_of_lt_of_le (Fin.isLt _) (bound y)⟩
  have uniq {y y' x x' : ℤ} (hx : x ∈ bad y) (hx' : x' ∈ bad y')
      (eq : y = y') (e : tag y ⟨x,hx⟩ = tag y' ⟨x',hx'⟩) : x = x' := by
    subst y'
    have ee : (bad y).equivFin ⟨x,hx⟩ = (bad y).equivFin ⟨x',hx'⟩ := by
      apply Fin.ext
      exact congrArg (Fin.val (n := H)) e
    exact congrArg Subtype.val ((bad y).equivFin.injective ee)
  let encode (g : Grid) : Fin 13 × Fin 13 × Fin (36*D) × Fin H :=
    (⟨i g,Nat.lt_succ_of_le (hi g)⟩,⟨j g,Nat.lt_succ_of_le (hj g)⟩,
      ⟨(v g (i g)-a).toNat,by have := loc g; omega⟩,tag _ ⟨_,hit g⟩)
  have inj : Function.Injective encode := by
    intro g h eq
    simp only [encode,Prod.mk.injEq,Fin.mk.injEq] at eq
    obtain ⟨ei,ej,ep,et⟩ := eq
    have ey : v g (i g) = v h (i h) := by have := loc g; have := loc h; omega
    have ex := uniq (hit g) (hit h) ey et
    unfold v at ey ex
    rw [ei] at ey
    rw [ej] at ex
    have ed : d g = d h := by
      apply mul_left_cancel₀ (show (i h : ℤ)-j h ≠ 0 by have := ne h; omega)
      linarith only [ey,ex]
    rw [ed] at ey
    unfold b at ey
    unfold d at ed
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have card := Fintype.card_le_of_injective encode inj
  simp only [Grid,Fintype.card_prod,Fintype.card_fin] at card
  nlinarith [Nat.mul_lt_mul_of_pos_left big (show 0 < D by omega)]

/-- Every interval of 36D values contains more than H distinct points
with more than H inversions on each side, all spanning at least D.
Here D need only exceed 1014H. -/
theorem many_two_sided_inversions {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (a : ℤ) (D H : ℕ) (big : 1014*H < D) :
    let I := Finset.Ico a (a+36*D)
    H < (I.filter fun y : ℤ =>
      H < (I.filter fun x : ℤ => x+D ≤ y ∧ f.symm y < f.symm x).card ∧
      H < (I.filter fun z : ℤ => y+D ≤ z ∧ f.symm z < f.symm y).card).card := by
  classical
  intro I
  let L := fun y : ℤ => I.filter fun x : ℤ => x+D ≤ y ∧ f.symm y < f.symm x
  let R := fun y : ℤ => I.filter fun z : ℤ => y+D ≤ z ∧ f.symm z < f.symm y
  let S := I.filter fun y : ℤ => H < (L y).card ∧ H < (R y).card
  change H < S.card
  by_contra! small
  let clip := fun t : Finset ℤ => if t.card ≤ H then t else ∅
  let bad := fun y => S ∪ (if (L y).card ≤ H then L y else clip (R y))
  have bound (y : ℤ) : (bad y).card ≤ 2*H := by
    unfold bad
    apply (Finset.card_union_le _ _).trans
    unfold clip
    split_ifs <;> first | omega | simp only [Finset.card_empty]; omega
  obtain ⟨b,d,lo,hi,hd,_,safe⟩ := sparse_thirteen a D (2*H) (by omega) bad bound
  obtain ⟨i,j,k,ij,jk,hk,kj,ji⟩ := decreasing_triple_on_thirteen hno b d (by omega)
  have mem (u : ℕ) (hu : u ≤ 12) : b+u*d ∈ I := by
    apply Finset.mem_Ico.mpr
    have := mul_le_mul_of_nonneg_right (show (u : ℤ) ≤ 12 by omega) (by omega : 0 ≤ d)
    have := mul_nonneg (Int.natCast_nonneg u) (show 0 ≤ d by omega)
    omega
  have step (u v : ℕ) (lt : u < v) : b+u*d+D ≤ b+v*d := by
    have := mul_le_mul_of_nonneg_right (show (u : ℤ)+1 ≤ v by omega) (show 0 ≤ d by omega)
    linarith
  have left : b+i*d ∈ L (b+j*d) :=
    Finset.mem_filter.mpr ⟨mem _ (by omega),step i j ij,ji⟩
  have right : b+k*d ∈ R (b+j*d) :=
    Finset.mem_filter.mpr ⟨mem _ hk,step j k jk,kj⟩
  have largeL : H < (L (b+j*d)).card := by
    by_contra! le
    apply safe j i (by omega) (by omega) ij.ne.symm
    exact Finset.mem_union_right _ (by rw [ite_eq_left le]; exact left)
  have largeR : H < (R (b+j*d)).card := by
    by_contra! le
    apply safe j k (by omega) hk jk.ne
    exact Finset.mem_union_right _ (by simp only [clip,ite_eq_right largeL.not_ge,ite_eq_left le]; exact right)
  apply safe i j (by omega) (by omega) ij.ne
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem _ (by omega),largeL,largeR⟩)

/-- The middle points also survive a rank tolerance of H in both
directions. Each side has too many witnesses to fit in H slots. -/
theorem separated_inversion_triples {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (a : ℤ) (D H : ℕ) (big : 1014*H < D) :
    ∃ S : Finset ℤ, H < S.card ∧ ∀ y ∈ S, ∃ x z : ℤ,
      a ≤ x ∧ x+D ≤ y ∧ y+D ≤ z ∧ z < a+36*D ∧
      f.symm z + H < f.symm y ∧ f.symm y + H < f.symm x := by
  classical
  let I := Finset.Ico a (a+36*D)
  let L := fun y : ℤ => I.filter fun x : ℤ => x+D ≤ y ∧ f.symm y < f.symm x
  let R := fun y : ℤ => I.filter fun z : ℤ => y+D ≤ z ∧ f.symm z < f.symm y
  refine ⟨I.filter (fun y => H < (L y).card ∧ H < (R y).card),
    many_two_sided_inversions hno a D H big,?_⟩
  intro y hy
  obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp hy
  have left : ∃ x ∈ L y, f.symm y + H < f.symm x := by
    by_contra! small
    have le : (L y).card ≤ (Finset.Ioc (f.symm y) (f.symm y + H)).card := by
      apply Finset.card_le_card_of_injOn f.symm _ f.symm.injective.injOn
      intro x hx
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hx).2.2,small x hx⟩
    rw [Nat.card_Ioc] at le
    omega
  have right : ∃ z ∈ R y, f.symm z + H < f.symm y := by
    by_contra! small
    have le : (R y).card ≤ (Finset.Ico (f.symm y - H) (f.symm y)).card := by
      apply Finset.card_le_card_of_injOn f.symm _ f.symm.injective.injOn
      intro z hz
      exact Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr (small z hz),
        (Finset.mem_filter.mp hz).2.2⟩
    rw [Nat.card_Ico] at le
    omega
  obtain ⟨x,hx,sx⟩ := left
  obtain ⟨z,hz,sz⟩ := right
  obtain ⟨mx,xy,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨mz,yz,_⟩ := Finset.mem_filter.mp hz
  exact ⟨x,z,(Finset.mem_Ico.mp mx).1,xy,yz,(Finset.mem_Ico.mp mz).2,sz,sx⟩

end Erdos195
