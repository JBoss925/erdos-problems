module

public import Erdos195.ScaleCycle
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos195

private theorem finite_run (C : Type) [Fintype C] [Nonempty C] (k : ℕ) (hk : 0 < k) :
    ∃ W : ℕ, ∀ c : ℕ → C, HasMonoAP c k W := by
  obtain ⟨W,hW⟩ := van_der_waerden k hk (Fintype.card C) Fintype.card_pos
  refine ⟨W,fun c => ?_⟩
  obtain ⟨s,d,hd,hs,h⟩ := hW (fun i => Fintype.equivFin C (c i))
  exact ⟨s,d,hd,hs,fun j hj => (Fintype.equivFin C).injective (h j hj)⟩

/-- First stabilize whole columns, then extract a progression of rows. -/
theorem finite_rectangle (C : Type) [Fintype C] [Nonempty C] (k : ℕ) (hk : 0 < k) :
    ∃ W V : ℕ, ∀ c : ℕ → ℕ → C,
      ∃ s d t e : ℕ, 0 < d ∧ 0 < e ∧ s+k*d < W ∧ t+k*e < V ∧
        ∀ i j : ℕ, i < k → j < k → c (s+i*d) (t+j*e) = c s t := by
  obtain ⟨W,rows⟩ := finite_run C k hk
  obtain ⟨V,cols⟩ := finite_run (Fin W → C) k hk
  refine ⟨W,V,fun c => ?_⟩
  obtain ⟨t,e,he,ht,col⟩ := cols (fun j i => c i.val j)
  obtain ⟨s,d,hd,hs,row⟩ := rows (fun i => c i t)
  refine ⟨s,d,t,e,hd,he,hs,ht,?_⟩
  intro i j hi hj
  exact (congrFun (col j hj) ⟨s+i*d,by nlinarith⟩).trans (row i hi)

private abbrev Board := Fin 73 → Fin 73 → Bool

private def board (p : ℤ → ℕ) : Board :=
  fun i j => decide (p ((i.val : ℤ)-36) < p ((j.val : ℤ)-36))

private theorem board_agree {p q : ℤ → ℕ} (h : board p = board q)
    (x y : ℤ) (hx : |x| ≤ 36) (hy : |y| ≤ 36) : p x < p y ↔ q x < q y := by
  simp only [abs_eq_max_neg] at hx hy
  have e := congrFun (congrFun h ⟨(x+36).toNat,by omega⟩) ⟨(y+36).toNat,by omega⟩
  simp only [board,show ((x+36).toNat : ℤ)-36 = x by omega,
    show ((y+36).toNat : ℤ)-36 = y by omega] at e
  exact decide_eq_decide.mp e

/-- A square array indexed by an arithmetic progression of anchors and
an arithmetic progression of exponents. All grids have identical rank
comparisons out to radius 36. One shared dyadic multiplier works in both
directions, so the very same two triples can be used throughout. -/
theorem scale_rectangle {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (k N : ℕ) (hk : 0 < k) :
    ∃ W V : ℕ, ∀ B : ℕ, ∃ a s t e : ℕ, 0 < s ∧ 0 < e ∧
      a+k*s < W ∧ B ≤ t ∧ t+k*e < t+V ∧
      let p := fun (i j : ℕ) (x : ℤ) =>
        f.symm ((↑(a+i*s) : ℤ) + x*2^(t+j*e))
      (BothDrop (p 0 0) 1 ∨ BothDrop (p 0 0) 2 ∨ BothDrop (p 0 0) 4) ∧
      ∀ i j : ℕ, i < k → j < k →
        (∀ x : ℤ, N < p i j x) ∧
        ∀ x y : ℤ, |x| ≤ 36 → |y| ≤ 36 →
          (p i j x < p i j y ↔ p 0 0 x < p 0 0 y) := by
  obtain ⟨W,V,rect⟩ := finite_rectangle Board k hk
  obtain ⟨D,out⟩ := escape_prefix f N
  let H := D+1+W
  obtain ⟨R,far⟩ := escape_prefix f (rankGrowth f H + N)
  refine ⟨H,V,fun B => ?_⟩
  let L := B+R+H+1
  let q := fun (i j : ℕ) (x : ℤ) => f.symm ((↑(D+1+i) : ℤ) + x*2^(L+j))
  have late (i j : ℕ) (hi : i < W) (x : ℤ) (hx : x ≠ 0) :
      rankGrowth f H + N < q i j x := by
    apply far
    have big : (L+j : ℕ) < (2 : ℕ)^(L+j) := Nat.lt_two_pow_self
    have cast : ((L+j : ℕ) : ℤ) < (2 : ℤ)^(L+j) := by exact_mod_cast big
    have le := le_mul_of_one_le_left (show 0 ≤ (2 : ℤ)^(L+j) by positivity)
      (show 1 ≤ |x| from abs_pos.mpr hx)
    have tri := abs_sub ((↑(D+1+i) : ℤ) + x*2^(L+j)) (↑(D+1+i) : ℤ)
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (show 0 ≤ (2 : ℤ)^(L+j) by positivity),
      abs_of_nonneg (Int.natCast_nonneg _)] at tri
    unfold L H at *
    omega
  obtain ⟨a,s,t,e,hs,he,ha,ht,h⟩ := rect (fun i j => board (q i j))
  have aw : a < W := by omega
  have early (x : ℤ) (hx : x ≠ 0) : q a t 0 < q a t x := by
    have first := le_rankGrowth_of_mem_Icc f (r := H) (x := (↑(D+1+a) : ℤ))
      (by unfold H; omega)
    have last := late a t aw x hx
    simp only [q,zero_mul,add_zero] at last ⊢
    omega
  obtain ⟨inj,free⟩ := grid_free hno (↑(D+1+a) : ℤ) (2^(L+t)) (by positivity)
  have hit := dyadic_bilateral (p := q a t) inj free early (d := 1) (by decide)
  refine ⟨D+1+a,s,L+t,e,hs,he,by unfold H; omega,by unfold L; omega,by omega,?_⟩
  dsimp only
  constructor
  · simpa only [Nat.zero_mul,Nat.add_zero,mul_one,q] using hit
  intro i j hi hj
  have iw : a+i*s < W := by nlinarith
  rw [Nat.add_assoc (D+1) a (i*s), Nat.add_assoc L t (j*e)]
  simp only [Nat.zero_mul,Nat.add_zero]
  refine ⟨?_,board_agree (h i j hi hj)⟩
  intro x
  change N < q (a+i*s) (t+j*e) x
  by_cases hx : x = 0
  · subst x
    simp only [q,zero_mul,add_zero]
    exact out _ (by rw [abs_eq_max_neg]; omega)
  exact (Nat.le_add_left _ _).trans_lt (late _ _ iw x hx)

end Erdos195
