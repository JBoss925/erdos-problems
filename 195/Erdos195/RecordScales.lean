module

public import Erdos195.ScaleCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- One residue class contains arbitrarily distant outward records. -/
theorem frequent_record_residue (f : ℕ ≃ ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ r : Fin m, ∀ L : ℤ, ∃ x : ℤ, L < x ∧ OutwardRecord f x ∧ x%m = r.val := by
  classical
  by_contra! bad
  choose cap h using bad
  let M := Finset.univ.sup (fun r => (cap r).toNat)
  obtain ⟨x,hx,out⟩ := exists_outward_record f M true
  simp only [ite_true] at hx
  have nn := Int.emod_nonneg x (show (m : ℤ) ≠ 0 by omega)
  have lt := Int.emod_lt_of_pos x (show 0 < (m : ℤ) by omega)
  let r : Fin m := ⟨(x%m).toNat,by omega⟩
  have le : (cap r).toNat ≤ M := Finset.le_sup (f := fun r => (cap r).toNat)
    (Finset.mem_univ r)
  exact h r x (by omega) out (by unfold r; simp only; omega)

/-- At a record occupying position 1, 3, 4 or 7, the missing-scale
inequalities would put a more distant entry before the record. -/
theorem hit_at_record_index {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (early : ∀ i : ℤ, i ≠ 0 → p 0 < p i)
    {i : ℤ} (idx : i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 7)
    (record : ∀ j : ℤ, i < j → p i < p j) : RayDrop p 9 := by
  by_contra no
  have miss : MissOrder p 1 := missing_order inj free early (by decide) (by
    simpa only [ScaleDrop,mul_one] using no)
  rcases idx with rfl|rfl|rfl|rfl
  · exact miss.near.asymm (record 2 (by decide))
  · exact miss.six.asymm (record 6 (by decide))
  · exact (nine_missing inj free (early 1 (by decide)) (early 2 (by decide))
        (early 3 (by decide)) no).2.2.2.asymm (record 6 (by decide))
  · exact miss.seven.asymm (record 8 (by decide))

/-- One fixed anchor and seven commensurable scales. At scale 420t/i,
point i is the same outward record for every i. No triple can work at
all seven scales, even though four named scales necessarily have drops. -/
theorem incompatible_shared_scales {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ a : ℤ, 0 ≤ a ∧ a < 420 ∧ ∀ N : ℕ, ∃ t : ℤ, (N : ℤ) < t ∧
      OutwardRecord f (a+420*t) ∧
      ∀ i : ℤ, 1 ≤ i → i ≤ 7 →
        let d := (420/i)*t
        let p := fun j : ℤ => f.symm (a+j*d)
        a+i*d = a+420*t ∧ (∀ j : ℤ, i < j → p i < p j) ∧
        ((i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 7) → RayDrop p 9) := by
  obtain ⟨r,h⟩ := frequent_record_residue f 420 (by decide)
  let a := (r.val : ℤ)
  have ha : 0 ≤ a ∧ a < 420 := by unfold a; omega
  refine ⟨a,ha.1,ha.2,fun N => ?_⟩
  obtain ⟨R,far⟩ := escape_prefix f (f.symm a)
  obtain ⟨x,big,out,mod⟩ := h (420*((N : ℤ)+R+421)+a)
  let t := x/420
  have eq : a+420*t = x := by unfold t a; omega
  have ht : (N : ℤ)+R+421 < t := by omega
  refine ⟨t,by omega,eq.symm ▸ out,?_⟩
  intro i lo hi d p
  have div : i*(420/i) = 420 ∧ 1 ≤ 420/i := by
    have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have de : a+i*d = a+420*t := by unfold d; rw [← mul_assoc,div.1]
  have dt : t ≤ d := le_mul_of_one_le_left (by omega) div.2
  have later (j : ℤ) (ij : i < j) : p i < p j := by
    unfold p
    rw [de,eq]
    have := mul_lt_mul_of_pos_right ij (show 0 < d by omega)
    exact out _ (Or.inl (by omega))
  refine ⟨de,later,fun idx => ?_⟩
  obtain ⟨inj,free⟩ := grid_free hno a d (by omega)
  apply hit_at_record_index inj free _ idx later
  intro j ne
  rw [zero_mul,add_zero]
  apply far
  have tri := abs_sub (a+j*d) a
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (by omega : 0 < d),abs_of_nonneg ha.1] at tri
  have := le_mul_of_one_le_left (by omega : 0 ≤ d) (show 1 ≤ |j| from abs_pos.mpr ne)
  omega

/-- At the same anchor, every candidate triple fails arbitrarily late.
If either of its first two indices is 1, 3, 4 or 7, the failure can
be witnessed at a scale that still has a different descending triple. -/
theorem no_eventual_shared_triple {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ a : ℤ, 0 ≤ a ∧ a < 420 ∧ ∀ N : ℕ, ∀ i j k : ℤ, 1 ≤ i → i < j → j < k → k ≤ 9 →
      ∃ d : ℤ, (N : ℤ) < d ∧
        let p := fun l : ℤ => f.symm (a+l*d)
        (p i < p j ∨ p j < p k) ∧
        ((i ∈ ({1,3,4,7} : Finset ℤ) ∨ j ∈ ({1,3,4,7} : Finset ℤ)) → RayDrop p 9) := by
  obtain ⟨a,lo,hi,h⟩ := incompatible_shared_scales hno
  refine ⟨a,lo,hi,?_⟩
  intro N i j k start ij jk stop
  obtain ⟨t,ht,_,family⟩ := h N
  have big (l : ℤ) (bounds : 1 ≤ l ∧ l ≤ 7) : (N : ℤ) < (420/l)*t := by
    have le : 1 ≤ 420/l := (Int.le_ediv_iff_mul_le bounds.1).mpr (by omega)
    exact ht.trans_le (le_mul_of_one_le_left (by omega) le)
  by_cases hj : j ∈ ({1,3,4,7} : Finset ℤ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    obtain ⟨_,later,hit⟩ := family j (by omega) (by omega)
    exact ⟨_,big j (by omega),Or.inr (later k jk),fun _ => hit hj⟩
  obtain ⟨_,later,hit⟩ := family i start (by omega)
  refine ⟨_,big i (by omega),Or.inl (later j ij),fun e => hit ?_⟩
  simpa only [Finset.mem_insert,Finset.mem_singleton] using e.resolve_right hj

end Erdos195
