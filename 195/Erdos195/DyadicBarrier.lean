module

public import Erdos195.OddBarrier

@[expose] public section

namespace Erdos195.Adenwalla

private theorem same_block {x y : ℤ} (hx : 15 < adenRank x)
    (hxy : adenRank x < adenRank y) (hmag : |y| < |x|) :
    blockIdx x = blockIdx y := by
  have bx := inBlock_blockIdx (x := x) (by rintro rfl; rw [adenRank_zero] at hx; omega)
    (by rintro rfl; rw [adenRank_neg_one] at hx; omega)
  have by' := inBlock_blockIdx (x := y) (by rintro rfl; rw [adenRank_zero] at hxy; omega)
    (by rintro rfl; rw [adenRank_neg_one] at hxy; omega)
  apply le_antisymm
  · by_contra! h
    have hy := (adenRank_inBlock_bounds by').2.trans_le (blockOffset_lt_of_lt by'.1 h)
    exact (hy.trans_le (adenRank_inBlock_bounds bx).1).not_ge hxy.le
  · by_contra! h
    have ht := bx.2.2.trans_le ((Nat.pow_le_pow_right (n := 8) (by omega)
      (show blockIdx x ≤ blockIdx y - 1 by omega)).trans by'.2.1)
    rw [abs_eq_max_neg, abs_eq_max_neg] at hmag
    unfold magNat at ht
    split_ifs at ht <;> omega

private theorem parity_order (m : ℕ) (r s : Fin 8)
    (h : resRank m r ≤ resRank m s) :
    if m % 2 = 1 then r.val % 2 ≤ s.val % 2 else s.val % 2 ≤ r.val % 2 := by
  unfold resRank at h
  split_ifs at h ⊢ <;> fin_cases r <;> fin_cases s <;> revert h <;> decide

private theorem no_even_cut (f : ℕ ≃ ℤ)
    (iso : ∀ x y, f.symm x < f.symm y ↔ adenRank x < adenRank y)
    (k q N : ℕ) (K : ℤ) (hk : 0 < k) (hq : Even q) (hN : f.symm (-1) ≤ N)
    (hK : 0 ≤ K) : ¬ FullCut f k q N K := by
  rintro ⟨n,d,hd,hdiv,u,v,terms,cross⟩
  have hp : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega] at hdiv
    simp at hdiv
    omega
  have two : (2 : ℤ) ∣ q := by exact_mod_cast even_iff_two_dvd.mp hq
  let a : Fin q := ⟨0,hp⟩
  let b : Fin q := ⟨1,by omega⟩
  have pair (i j : Fin q) :
      blockIdx (v i) = blockIdx (u j) ∧
      (if blockIdx (v i) % 2 = 1 then v i % 2 ≤ u j % 2 else u j % 2 ≤ v i % 2) := by
    obtain ⟨late,early,after,gap⟩ := cross i j 0 0 hk hk
    simp only [Nat.cast_zero,zero_mul,add_zero] at late early after gap
    have hx := (iso _ _).mp (hN.trans_lt late)
    rw [adenRank_neg_one] at hx
    have hxy := (iso _ _).mp (early.trans_lt after)
    have eq := same_block hx hxy (by have := abs_nonneg (u j); omega)
    refine ⟨eq,?_⟩
    have bx := inBlock_blockIdx (x := v i) (by
      intro e; rw [e,adenRank_zero] at hx; omega) (by
      intro e; rw [e,adenRank_neg_one] at hx; omega)
    have by' := inBlock_blockIdx (x := u j) (by
      intro e; rw [e,adenRank_zero] at hxy; omega) (by
      intro e; rw [e,adenRank_neg_one] at hxy; omega)
    rw [← eq] at by'
    rw [adenRank_of_inBlock bx,adenRank_of_inBlock by'] at hxy
    have ht := parity_order _ _ _ (posInBlock_lt_imp_resRank_le bx.1 bx by' (by omega))
    simp only at ht
    split_ifs at ht ⊢ <;> omega
  have eq := (pair a a).1.trans (pair b a).1.symm
  have ab := (pair a b).2
  have ba := (pair b a).2
  rw [eq] at ab
  have ua : (2 : ℤ) ∣ u a - 0 := two.trans (terms a).1
  have va : (2 : ℤ) ∣ v a - 0 := two.trans (terms a).2
  have ub : (2 : ℤ) ∣ u b - 1 := two.trans (terms b).1
  have vb : (2 : ℤ) ∣ v b - 1 := two.trans (terms b).2
  split_ifs at ab ba <;> omega

/-- For Adenwalla's five-free listing, the late synchronized cut moduli
are exactly the odd numbers, even for length one and zero slack. -/
theorem exists_five_free_cut_iff_odd :
    ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 5 ∧
      ∀ k q N : ℕ, ∀ K : ℤ, 0 < k → f.symm (-1) ≤ N → 0 ≤ K →
        (FullCut f k q N K ↔ Odd q) := by
  obtain ⟨f,iso⟩ := exists_equiv_order_iso_of_injective adenRank adenRank_injective
  refine ⟨f,five_free_of_order_iso f iso,?_⟩
  intro k q N K hk hN hK
  constructor
  · intro cut
    exact Nat.not_even_iff_odd.mp fun hq => no_even_cut f iso k q N K hk hq hN hK cut
  · intro hq
    obtain ⟨n,h⟩ := odd_cut f iso k q N K hq
    exact ⟨n,_,h⟩

end Erdos195.Adenwalla
