module

public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

open Finset

/-- Each missed projection loses at least a fraction 1/m of the
available tuples at that coordinate. -/
private theorem projection_loss {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (S : Finset (∀ i, Fin (m i)))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (loss : ∀ i, w i ≠ 0 → w i = 1/(m i : ℝ) ∧
      ∃ a : Fin (m i), ∀ x ∈ S, x i ≠ a) :
    (1 + ∑ i, w i) * S.card ≤ (Fintype.card (∀ i, Fin (m i)) : ℝ) := by
  classical
  let R (i : ι) := S.image (fun x => x i)
  let embed (x : S) : ∀ i, ↥(R i) :=
    fun i => ⟨x.val i,mem_image_of_mem _ x.property⟩
  have inj : Function.Injective embed := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have size := Fintype.card_le_of_injective embed inj
  simp only [Fintype.card_coe,Fintype.card_pi] at size
  have step (i : ι) : (1+w i) * (R i).card ≤ (m i : ℝ) := by
    have hle : (R i).card ≤ m i := by simpa using card_le_univ (R i)
    by_cases h : w i = 0
    · rw [h,add_zero,one_mul]; exact_mod_cast hle
    obtain ⟨he,a,ha⟩ := loss i h
    have hlt : (R i).card < m i := by
      have hne : a ∉ R i := by
        intro hmem
        obtain ⟨x,hx,hex⟩ := mem_image.mp hmem
        exact ha x hx hex
      simpa using card_lt_card (ssubset_iff_of_subset (subset_univ (R i)) |>.mpr
        ⟨a,mem_univ _,hne⟩)
    have hb : ((R i).card : ℝ)+1 ≤ m i := by exact_mod_cast hlt
    have hp : (0 : ℝ) < m i := by exact_mod_cast hm i
    have ha : (1/(m i : ℝ)) * (R i).card ≤ 1 := by
      rw [one_div,inv_mul_le_iff₀ hp]; linarith
    rw [he,add_mul,one_mul]; linarith
  have aux (s : Finset ι) : 1 + ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1+w i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,prod_insert hi]
      have h := sum_nonneg (s := s) (fun j _ => hw j)
      nlinarith [mul_nonneg (hw i) h, mul_le_mul_of_nonneg_left ih (hw i)]
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin,Nat.cast_prod]
  calc
    _ ≤ (∏ i, (1+w i)) * ∏ i, ((R i).card : ℝ) :=
      mul_le_mul (aux _) (by exact_mod_cast size) (by positivity)
        (prod_nonneg fun i _ => by linarith [hw i])
    _ ≤ _ := by
      rw [← prod_mul_distrib]
      exact prod_le_prod₀ (fun i _ => mul_nonneg (by linarith [hw i]) (by positivity))
        (fun i _ => step i)

private theorem median_split {α : Type} (S : Finset α) (p : α → ℕ) :
    ∃ t : ℕ, S.card ≤ 2*(S.filter (fun x => p x ≤ t)).card ∧
      S.card ≤ 2*(S.filter (fun x => t ≤ p x)).card := by
  classical
  have hex : ∃ t, S.card ≤ 2*(S.filter (fun x => p x ≤ t)).card := by
    refine ⟨S.sup p,?_⟩
    rw [filter_true_of_mem (fun x hx => le_sup (f := p) hx)]
    omega
  let t := Nat.find hex
  refine ⟨t,Nat.find_spec hex,?_⟩
  by_cases ht : t = 0
  · simp [ht]; omega
  have h := Nat.find_min hex (show t-1 < t by omega)
  have h' := card_filter_add_card_filter_not (s := S) (fun x => p x ≤ t-1)
  have he : S.filter (fun x => ¬p x ≤ t-1) = S.filter (fun x => t ≤ p x) :=
    filter_congr (fun _ _ => by omega)
  rw [he] at h'
  omega

/-- Many coordinates force one on which both halves of a single color
project surjectively. The label p may tie and the median belongs to both halves. -/
theorem shared_projection {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) {C : ℕ} (hc : 0 < C)
    (mass : 4*(C : ℝ) < ∑ i, 1/(m i : ℝ))
    (color : (∀ i, Fin (m i)) → Fin C) (p : (∀ i, Fin (m i)) → ℕ) :
    ∃ i : ι, ∃ c : Fin C, ∃ t : ℕ, ∀ a : Fin (m i),
      (∃ x, color x = c ∧ x i = a ∧ p x ≤ t) ∧
      (∃ y, color y = c ∧ y i = a ∧ t ≤ p y) := by
  classical
  let X := ∀ i, Fin (m i)
  let : Nonempty X := ⟨fun i => ⟨0,hm i⟩⟩
  let n := Fintype.card X
  have hn : 0 < n := Fintype.card_pos
  have hdiv : C*((n-1)/C) < n :=
    (Nat.mul_div_le (n-1) C).trans_lt (by omega)
  obtain ⟨c,_,hsize⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := univ) (t := univ) (f := color) (n := (n-1)/C)
    (fun _ _ => mem_univ _) (by simpa [n,X] using hdiv)
  let S := univ.filter (fun x => color x = c)
  have hd : n ≤ C*S.card := by
    have h : (n-1)/C < S.card := hsize
    have := (Nat.div_lt_iff_lt_mul hc).mp h
    rw [mul_comm] at this
    omega
  obtain ⟨t,he,hl⟩ := median_split S p
  let E := S.filter (fun x => p x ≤ t)
  let F := S.filter (fun x => t ≤ p x)
  let cost (U : Finset X) (i : ι) : ℝ :=
    if ∃ a : Fin (m i), ∀ x ∈ U, x i ≠ a then 1/(m i : ℝ) else 0
  have bound (U : Finset X) (h : S.card ≤ 2*U.card) : ∑ i, cost U i ≤ 2*(C : ℝ) := by
    have h1 := projection_loss m hm U (cost U)
      (by intro i; unfold cost; split <;> positivity)
      (by
        intro i
        unfold cost
        split
        · exact fun _ => ⟨rfl,by assumption⟩
        · exact fun h => (h rfl).elim)
    have h2 : (Fintype.card X : ℝ) ≤ (C : ℝ)*(2*U.card) := by
      exact_mod_cast hd.trans (Nat.mul_le_mul_left C h)
    have up : 0 < (U.card : ℝ) := by
      exact_mod_cast (show 0 < U.card by by_contra! hz; have : S.card = 0 := by omega
                                         rw [this,mul_zero] at hd; omega)
    change (1 + ∑ i, cost U i) * U.card ≤ (Fintype.card X : ℝ) at h1
    apply le_of_mul_le_mul_right _ up
    linarith
  by_contra! hbad
  have both (i : ι) : 1/(m i : ℝ) ≤ cost E i + cost F i := by
    obtain ⟨a,h⟩ := hbad i c t
    have miss : (∃ a : Fin (m i), ∀ x ∈ E, x i ≠ a) ∨
        (∃ a : Fin (m i), ∀ x ∈ F, x i ≠ a) := by
      by_cases ex : ∃ x ∈ E, x i = a
      · obtain ⟨x,hx,eq⟩ := ex
        simp only [E,S,mem_filter,mem_univ,true_and] at hx
        right
        refine ⟨a,?_⟩
        intro y hy ey
        simp only [F,S,mem_filter,mem_univ,true_and] at hy
        exact (not_lt.mpr hy.2) (h ⟨x,hx.1,eq,hx.2⟩ y hy.1 ey)
      · exact .inl ⟨a,fun x hx e => ex ⟨x,hx,e⟩⟩
    unfold cost
    rcases miss with h|h <;> rw [ite_eq_left h] <;> split <;> linarith [show 0 ≤ 1/(m i : ℝ) by positivity]
  have sum := sum_le_sum (s := univ) (fun i _ => both i)
  rw [sum_add_distrib] at sum
  linarith [bound E he,bound F hl]

end Erdos195
