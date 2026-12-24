module

public import Erdos195.PrimeCuts
public import Erdos195.UpperBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195.Adenwalla

private theorem rank_sep {m : ℕ} {x y : ℤ}
    (hx : inBlock m x) (hy : inBlock m y)
    (h : resRank m ⟨(x % 8).toNat, by omega⟩ <
      resRank m ⟨(y % 8).toNat, by omega⟩) : adenRank x < adenRank y := by
  rcases lt_trichotomy (adenRank x) (adenRank y) with hl|he|hg
  · exact hl
  · obtain rfl := adenRank_injective he
    exact False.elim (lt_irrefl _ h)
  · rw [adenRank_of_inBlock hx, adenRank_of_inBlock hy] at hg
    exact False.elim (h.not_ge (posInBlock_lt_imp_resRank_le hx.1 hy hx (by omega)))

private theorem starts (q : ℕ) (hq : Odd q) (t r : ℤ) (hr : 0 ≤ r) (hr' : r < 8) :
    ∃ u : Fin q → ℤ, ∀ a, (q : ℤ) ∣ u a - a.val ∧
      ∀ i : ℕ, let z := u a + i * (8 * (q : ℤ))
               z % 8 = r ∧ t ≤ z ∧ z < t + (i+1 : ℤ) * (8 * q) := by
  have hq' : 0 < (q : ℤ) := by obtain ⟨l,hl⟩ := hq; omega
  have co : q.Coprime 8 := (Nat.coprime_two_right.mpr hq).pow_right 3
  let x (a : Fin q) := Nat.chineseRemainder co a.val r.toNat
  let d := 8 * (q : ℤ)
  have hd : 0 < d := by unfold d; omega
  refine ⟨fun a => t + ((x a).val - t) % d, ?_⟩
  intro a
  have hx := Nat.modEq_iff_dvd.mp (x a).property.1.symm
  have hy := Nat.modEq_iff_dvd.mp (x a).property.2.symm
  have eq := Int.emod_add_mul_ediv ((x a).val - t) d
  let l := ((x a).val - t) / d
  have he : t + ((x a).val - t) % d = (x a).val - d*l := by unfold l; omega
  constructor
  · dsimp only
    rw [he, show ((x a).val : ℤ) - d*l - a.val = ((x a).val - a.val : ℤ) - d*l by ring]
    exact dvd_sub hx (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  intro i
  dsimp only
  have h₁ := Int.emod_nonneg ((x a).val - t) hd.ne'
  have h₂ := Int.emod_lt_of_pos ((x a).val - t) hd
  change _ ∧ t ≤ _ + (i : ℤ)*d ∧ _ + (i : ℤ)*d < t + (i+1 : ℤ)*d
  refine ⟨?_, by nlinarith, by nlinarith⟩
  rw [he]
  obtain ⟨b,hb⟩ := hy
  have heq : ((x a).val : ℤ) - d*l + i * (8 * (q : ℤ)) =
      r + 8 * (b - q*l + i*q) := by
    unfold d
    push_cast at hb
    rw [Int.toNat_of_nonneg hr] at hb
    linarith
  rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr hr']

theorem odd_cut (f : ℕ ≃ ℤ)
    (iso : ∀ x y, f.symm x < f.symm y ↔ adenRank x < adenRank y)
    (k q N : ℕ) (K : ℤ) (hq : Odd q) :
    ∃ n, CutAt f k q N K n (8 * q) := by
  have hq' : 0 < (q : ℤ) := by obtain ⟨l,hl⟩ := hq; omega
  let M := adenRank (f N) + K.toNat + 32*k*q + 10
  let m := 2*M + 3
  let B : ℤ := ↑(8 ^ (m-1) : ℕ)
  have big : M < B := by
    have h : m-1 < 8^(m-1) := Nat.lt_pow_self (by decide)
    unfold B
    unfold m at *
    omega
  have size : (adenRank (f N) : ℤ) + K.toNat + 32*k*q + 10 < B := by
    unfold M at big
    push_cast at big
    exact big
  have pos : 10 < B := by unfold M at big; omega
  have odd : m % 2 = 1 := by unfold m; omega
  have blk (x : ℤ) (lo : B ≤ x) (hi : x < 8*B) : inBlock m x := by
    have hm : 1 ≤ m := by unfold m; omega
    have pow : (8 : ℕ)^m = 8 * 8^(m-1) := by
      simpa [Nat.sub_add_cancel hm] using pow_succ' (8 : ℕ) (m-1)
    unfold B at lo hi
    unfold inBlock magNat
    rw [pow, ite_eq_left (show 0 ≤ x by omega)]
    omega
  have mid := blk (B+4) (by omega) (by omega)
  have md : (B+4) % 8 = 4 := by
    have hm : 2 ≤ m := by unfold m; omega
    have pow : (8 : ℕ)^(m-1) = 8 * 8^(m-2) := by
      rw [← pow_succ', show m-2+1 = m-1 by omega]
    unfold B
    omega
  obtain ⟨u,hu⟩ := starts q hq B 7 (by decide) (by decide)
  obtain ⟨v,hv⟩ := starts q hq (6*B) 0 (by decide) (by decide)
  refine ⟨f.symm (B+4),by omega,dvd_mul_left _ _,u,v,
    fun a => ⟨(hu a).1,(hv a).1⟩,?_⟩
  intro a b i j hi hj
  obtain ⟨um,ul,uh⟩ := (hu b).2 i
  obtain ⟨vm,vl,vh⟩ := (hv a).2 j
  have bound (s : ℕ) (hs : s < k) :
      (s+1 : ℤ) * (8 * q) ≤ 8*(k : ℤ)*q := by
    have hl : (s : ℤ)+1 ≤ k := by omega
    nlinarith
  have bi := bound i hi
  have bj := bound j hj
  have bu := blk _ ul (by linarith)
  have bv := blk _ (show B ≤ v a + j*(8*(q : ℤ)) by omega) (by linarith)
  refine ⟨?_,((iso _ _).mpr (rank_sep bv mid ?_)).le,(iso _ _).mpr (rank_sep mid bu ?_),?_⟩
  · rw [← f.symm_apply_apply N, iso, adenRank_of_inBlock bv]
    have off : blockOffset m = 2 * 8^(m-1) := by unfold m; rfl
    rw [off]
    unfold B at size
    omega
  · simp only [resRank,odd,ite_true,vm,md]
    exact Nat.zero_lt_succ 0
  · simp only [resRank,odd,ite_true,um,md]
    exact (by decide : 1 < 7)
  · rw [abs_of_pos (by linarith : 0 < u b + i*(8*(q : ℤ))),
        abs_of_pos (by linarith : 0 < v a + j*(8*(q : ℤ)))]
    linarith [Int.self_le_toNat K]

theorem five_free_of_order_iso (f : ℕ ≃ ℤ)
    (iso : ∀ x y, f.symm x < f.symm y ↔ adenRank x < adenRank y) :
    ¬ HasMonotoneAP f 5 := by
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  rintro ⟨a,d,hd,h⟩
  have h0 := (iso _ _).mp (h 0 (by omega))
  have h1 := (iso _ _).mp (h 1 (by omega))
  have h2 := (iso _ _).mp (h 2 (by omega))
  have h3 := (iso _ _).mp (h 3 (by omega))
  norm_num at h0 h1 h2 h3
  exact adenRank_no_5AP a d hd ⟨h0,h1,h2,h3⟩

/-- Adenwalla's listing avoids monotone five-term progressions while realizing
synchronized inversions modulo every odd number, including arbitrary odd prime
products. The stride depends only on the modulus. -/
theorem exists_five_free_odd_cuts :
    ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 5 ∧
      ∀ k q N : ℕ, ∀ K : ℤ, Odd q → ∃ n, CutAt f k q N K n (8 * q) := by
  obtain ⟨f,iso⟩ := exists_equiv_order_iso_of_injective adenRank adenRank_injective
  exact ⟨f,five_free_of_order_iso f iso,odd_cut f iso⟩

end Erdos195.Adenwalla
