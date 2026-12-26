module

public import Erdos195.Thirteen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- In every interval of length 13D, one middle point in each class
modulo D has a larger predecessor and a smaller successor in that interval.
Both value differences are at least D and all three values are congruent. -/
theorem column_triples {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (a : ℤ) (D : ℕ) (hD : 0 < D) :
    ∃ S : Finset ℤ, S.card = D ∧
      (∀ r : ℤ, ∃ y ∈ S, (D : ℤ) ∣ y-r) ∧
      ∀ y ∈ S, ∃ x z : ℤ, a ≤ x ∧ x+D ≤ y ∧ y+D ≤ z ∧ z < a+13*D ∧
        (D : ℤ) ∣ y-x ∧ (D : ℤ) ∣ z-y ∧
        f.symm z < f.symm y ∧ f.symm y < f.symm x := by
  classical
  have pos : (0 : ℤ) < D := by omega
  choose i j k ij jk bound first last using
    fun r : ℕ => decreasing_triple_on_thirteen hno (a+r) D pos.ne'
  let mid := fun r : ℕ => a+r+j r*(D : ℤ)
  have rem (r : ℕ) (hr : r < D) : (mid r-a) % (D : ℤ) = r := by
    unfold mid
    rw [show a+r+j r*(D : ℤ)-a = r+j r*(D : ℤ) by omega,
      Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨(Finset.range D).image mid, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn,Finset.card_range]
    intro r hr s hs eq
    have h := rem r (Finset.mem_range.mp hr)
    rw [eq,rem s (Finset.mem_range.mp hs)] at h
    omega
  · intro r
    let u := (r-a) % (D : ℤ)
    have lo : 0 ≤ u := Int.emod_nonneg _ pos.ne'
    have hi : u < D := Int.emod_lt_of_pos _ pos
    refine ⟨mid u.toNat,Finset.mem_image.mpr ⟨u.toNat,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
    refine ⟨(j u.toNat : ℤ) - (r-a)/(D : ℤ),?_⟩
    have eu : (u.toNat : ℤ) = (r-a) % (D : ℤ) := Int.toNat_of_nonneg lo
    unfold mid
    rw [eu]
    linarith [Int.emod_add_mul_ediv (r-a) (D : ℤ)]
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
    have lt : (r : ℤ) < D := by exact_mod_cast Finset.mem_range.mp hr
    have step (s t : ℕ) (h : s < t) : (s : ℤ)*D+D ≤ (t : ℤ)*D := by
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by omega) pos.le
    refine ⟨a+r+i r*(D : ℤ),a+r+k r*(D : ℤ),?_,?_,?_,?_,?_,?_,first r,last r⟩
    · have := mul_nonneg (Int.natCast_nonneg (i r)) pos.le
      omega
    · unfold mid
      linarith [step _ _ (ij r)]
    · unfold mid
      linarith [step _ _ (jk r)]
    · have hk : (k r : ℤ) ≤ 12 := by exact_mod_cast bound r
      linarith [mul_le_mul_of_nonneg_right hk pos.le]
    · exact ⟨(j r : ℤ)-i r,by unfold mid; ring⟩
    · exact ⟨(k r : ℤ)-j r,by unfold mid; ring⟩

end Erdos195
