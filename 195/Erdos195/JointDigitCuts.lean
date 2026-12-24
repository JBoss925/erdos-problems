module

public import Erdos195.DyadicWindows
import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

namespace Erdos195

open Filter

/-- One finite exceptional set works for all demands. Outside it any
finite selection of digit positions shares one cut and one stride. -/
theorem joint_digit_cuts {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (B : ℕ) (hB : 2 ≤ B) :
    ∃ R : ℕ, ∀ S : Finset ℕ, (∀ r ∈ S, R ≤ r) →
      ∀ k N : ℕ, ∀ K : ℤ, ∃ n : ℕ, ∃ d : ℤ, ∀ r ∈ S, DigitCutAt f k B r N K n d := by
  classical
  obtain ⟨H,pool⟩ := digit_cut_budget
  choose n d loss nn bound good using fun l : ℕ =>
    pool (l+1) (by omega) hno l l B hB l
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let ok (r l : ℕ) := DigitCutAt f (l+1) B r l l (n l) (d l)
  let bad := {r : ℕ | ¬ ∀ᶠ l in (U : Filter ℕ), ok r l}
  have above (j : ℕ) : ∀ᶠ l in (U : Filter ℕ), j ≤ l :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  have fin : bad.Finite := by
    by_contra inf
    obtain ⟨m,hm⟩ := exists_nat_gt (H*B)
    obtain ⟨S,sub,card⟩ := Set.Infinite.exists_subset_card_eq inf m
    have miss : ∀ᶠ l in (U : Filter ℕ), ∀ r ∈ S, ¬ ok r l := by
      apply (eventually_all_finset S).mpr
      intro r hr
      have dich : ∀ᶠ l in (U : Filter ℕ), ok r l ∨ ¬ ok r l :=
        Eventually.of_forall (fun l => Classical.em _)
      exact (Ultrafilter.eventually_or.mp dich).resolve_left (sub hr)
    obtain ⟨l,hl,hbig⟩ := (miss.and (above (S.sup id + 1))).exists
    let e (r : S) : Fin l := ⟨r.val, lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) r.property)) hbig⟩
    have inj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Fin.val h)
    have mass : (m : ℝ) / B ≤ H := by
      calc
        _ = ∑ _ : ↥S, 1/(B : ℝ) := by simp [card,div_eq_mul_inv]
        _ ≤ ∑ r : ↥S, loss l (e r) := Finset.sum_le_sum fun r _ =>
          le_of_not_gt (fun h => hl r.val r.property (good l (e r) h))
        _ = ∑ r ∈ Finset.univ.image e, loss l r := (Finset.sum_image inj.injOn).symm
        _ ≤ ∑ r, loss l r := Finset.sum_le_univ_sum_of_nonneg (nn l)
        _ ≤ H := bound l
    have pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
    exact (not_lt.mpr ((div_le_iff₀ pos).mp mass)) hm
  obtain ⟨b,hb⟩ := fin.bddAbove
  refine ⟨b+1,?_⟩
  intro S hS k N K
  have all : ∀ᶠ l in (U : Filter ℕ), ∀ r ∈ S, ok r l := by
    apply (eventually_all_finset S).mpr
    intro r hr
    by_contra hn
    exact (not_lt.mpr (hb (show r ∈ bad from hn))) (hS r hr)
  obtain ⟨l,hl,big⟩ := (all.and (above (k+N+K.toNat))).exists
  refine ⟨n l,d l,?_⟩
  intro r hr
  obtain ⟨hd,div,u,v,res,sep⟩ := hl r hr
  refine ⟨hd,div,u,v,res,?_⟩
  intro a b i j hi hj
  obtain ⟨late,before,after,gap⟩ := sep a b i j (by omega) (by omega)
  exact ⟨lt_of_le_of_lt (by omega : N ≤ l) late,before,after,by omega⟩

end Erdos195
