module

public import Erdos195.PrimeCuts
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Erdos195

open Finset

abbrev PrimeBox (S : Finset Nat.Primes) := (p : ↥S) → Fin p.val.val

/-- Two sets of residue tuples whose progressions lie on opposite sides
of a common cut and have a common positive stride. -/
structure CutWindow (f : ℕ ≃ ℤ) (S : Finset Nat.Primes) (l : ℕ) where
  E : Finset (PrimeBox S)
  F : Finset (PrimeBox S)
  n : ℕ
  d : ℤ
  u : PrimeBox S → ℤ
  v : PrimeBox S → ℤ
  hd : 0 < d
  div : ∀ i : S, (i.val.val : ℤ) ∣ d
  terms : ∀ x (i : S), (i.val.val : ℤ) ∣ u x-(x i).val ∧ (i.val.val : ℤ) ∣ v x-(x i).val
  cross : ∀ x ∈ E, ∀ y ∈ F, ∀ i j : ℕ, i < l+1 → j < l+1 →
    l < f.symm (v x+j*d) ∧ f.symm (v x+j*d) ≤ n ∧ n < f.symm (u y+i*d) ∧
      4*|u y+i*d|+l < |v x+j*d|

/-- Both halves of the cut occupy a positive fraction of the product,
uniformly in the prime set and the demand. -/
theorem cut_windows {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Nat.Primes) (l : ℕ), ∃ w : CutWindow f S l,
      (Fintype.card (PrimeBox S) : ℝ) ≤ C * w.E.card ∧
      (Fintype.card (PrimeBox S) : ℝ) ≤ C * w.F.card := by
  classical
  obtain ⟨C,hc,localCuts⟩ := uniform_colored_cuts
  refine ⟨(C : ℝ)*2,by positivity,?_⟩
  intro S l
  let m (i : S) := i.val.val
  have hm (i : S) : (m i).Prime := i.val.property
  obtain ⟨Q,hQ,hd,box,hbox⟩ := residue_box m hm
    (fun _ _ h => Subtype.ext (Subtype.ext h))
  obtain ⟨label,cut,pivot⟩ := localCuts (l+1) (by omega) hno Q hQ l l
  let color := label ∘ box
  let p := cut ∘ box
  let X := PrimeBox S
  let : Nonempty X := ⟨fun i => ⟨0,(hm i).pos⟩⟩
  let n := Fintype.card X
  have hn : 0 < n := Fintype.card_pos
  have hdiv : C*((n-1)/C) < n :=
    (Nat.mul_div_le (n-1) C).trans_lt (by omega)
  obtain ⟨c,_,hsize⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (t := univ) (f := color) (n := (n-1)/C)
    (fun _ _ => mem_univ _) (by simpa [n,X] using hdiv)
  let T := univ.filter (fun x => color x = c)
  have hT : n ≤ C*T.card := by
    have h : (n-1)/C < T.card := hsize
    have := (Nat.div_lt_iff_lt_mul hc).mp h
    rw [mul_comm] at this
    omega
  obtain ⟨t,he,hl⟩ := median_split T p
  let E := T.filter (fun x => p x ≤ t)
  let F := T.filter (fun x => t ≤ p x)
  have bound (U : Finset X) (h : T.card ≤ 2*U.card) :
      (Fintype.card X : ℝ) ≤ (C : ℝ)*2*U.card := by
    rw [mul_assoc]
    exact_mod_cast hT.trans (Nat.mul_le_mul_left C h)
  have hpos : 0 < T.card := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hT; omega)
  have hE : E.Nonempty := card_pos.mp (by unfold E; omega)
  obtain ⟨z,hz,hmax⟩ := exists_max_image E p hE
  have ht := (mem_filter.mp hz).2
  obtain ⟨a,D,u,v,hD,hq,terms,cross⟩ := pivot (box z)
  refine ⟨⟨E,F,a,D,u ∘ box,v ∘ box,hD,fun i => (hd i).trans hq,?_,?_⟩,
    bound E he,bound F hl⟩
  · intro x i
    exact ⟨by simpa [m] using dvd_add ((hd i).trans (terms (box x)).1) (hbox x i),
      by simpa [m] using dvd_add ((hd i).trans (terms (box x)).2) (hbox x i)⟩
  intro x hx y hy i j hi hj
  have same : color x = color y := ((mem_filter.mp (mem_filter.mp hx).1).2).trans
    (mem_filter.mp (mem_filter.mp hy).1).2.symm
  exact cross (box x) (box y) same (hmax x hx) (ht.trans (mem_filter.mp hy).2) i j hi hj

end Erdos195
