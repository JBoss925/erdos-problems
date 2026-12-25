module

public import Erdos195.ParityCenter
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

variable {f : ℕ ≃ ℤ} {a T : ℤ} {K : ℕ}

/-- Reflection works closer to the center when the threshold is enlarged.
If the reflected point is small, magnitude precedence applies directly. -/
private theorem close_reflection (hno : ¬ HasMonotoneAP f 4) (hT : K ≤ T)
    (order : ∀ b : ℤ, b%2 ≠ a%2 → T < |b| →
      ∀ x : ℤ, x%2 = a%2 → 11*|x|+K < 10*|b| → f.symm x < f.symm b)
    {b x : ℤ} (hb : b%2 ≠ a%2) (big : 100*(T+10) < |b|) (hx : x%2 = a%2)
    (early : f.symm x < f.symm b) (far : |b| ≤ 5*|x-b|) :
    f.symm (2*b-x) < f.symm b := by
  by_cases small : 11*|2*b-x|+K < 10*|b|
  · exact order b hb (by omega) _ (by omega) small
  have bounds : T < |3*b-2*x| ∧ 11*|2*b-x|+K < 10*|3*b-2*x| := by
    simp only [abs_eq_max_neg] at small big far ⊢
    omega
  have h := order (3*b-2*x) (by omega) bounds.1 (2*b-x) (by omega) bounds.2
  rcases lt_or_gt_of_ne (f.symm.injective.ne (show 2*b-x ≠ b by omega)) with e|e
  · exact e
  rw [show 3*b-2*x = 2*(2*b-x)-b by omega] at h
  exact (lt_asymm h (closed_three_ap_law hno early e (by omega))).elim

private theorem shell_early (hno : ¬ HasMonotoneAP f 4) (hT : K ≤ T)
    (order : ∀ b : ℤ, b%2 ≠ a%2 → T < |b| →
      ∀ x : ℤ, x%2 = a%2 → 11*|x|+K < 10*|b| → f.symm x < f.symm b)
    {b x : ℤ} (hb : b%2 ≠ a%2) (big : 100*(T+10) < |b|) (hx : x%2 = a%2)
    (far : |b| ≤ 5*|x-b|) (near : 5*|x-b| ≤ 4*|b|) :
    f.symm x < f.symm b := by
  by_cases small : 11*|x|+K < 10*|b|
  · exact order b hb (by omega) _ hx small
  have e := order b hb (by omega) (2*b-x) (by omega) (by
    simp only [abs_eq_max_neg] at big small near far ⊢; omega)
  have h := close_reflection hno hT order hb big (by omega) e (by
    simp only [abs_eq_max_neg] at far ⊢; omega)
  rwa [show 2*b-(2*b-x) = x by omega] at h

/-- A leading point beyond the earlier center in the direction of travel
forces a new point of its class modulo twice the displacement. -/
private theorem new_point (hno : ¬ HasMonotoneAP f 4) (hT : K ≤ T)
    (order : ∀ b : ℤ, b%2 ≠ a%2 → T < |b| →
      ∀ x : ℤ, x%2 = a%2 → 11*|x|+K < 10*|b| → f.symm x < f.symm b)
    {b c x : ℤ} (hb : b%2 ≠ a%2) (hc : c%2 ≠ a%2)
    (big : 100*(T+10) < |b|) (large : 100*(T+10) < |c|)
    (bc : f.symm b < f.symm c) (hx : x%2 = a%2) (early : f.symm x < f.symm c)
    (far : if b < c then |b| ≤ 5*(x-b) else |b| ≤ 5*(b-x)) :
    ∃ i ∈ Finset.Ioo (f.symm b) (f.symm c), 2*(c-b) ∣ f i-x := by
  classical
  let S := (Finset.range (f.symm c)).filter (fun i => f i % 2 = a%2 ∧ 2*(c-b) ∣ f i-x)
  let v (z : ℤ) := if b < c then z else -z
  have mem : f.symm x ∈ S := by simp [S,early,hx]
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image S (fun i => v (f i)) ⟨_,mem⟩
  obtain ⟨hi,par,div⟩ := Finset.mem_filter.mp hi
  have ne : b ≠ c := fun h => bc.ne (congrArg f.symm h)
  refine ⟨i,Finset.mem_Ioo.mpr ⟨?_,Finset.mem_range.mp hi⟩,div⟩
  by_contra! h
  have before : f.symm (f i) < f.symm b := by
    apply lt_of_le_of_ne (by simpa using h)
    exact f.symm.injective.ne (by omega)
  have bound : v x ≤ v (f i) := by simpa using top _ mem
  have both : |b| ≤ 5*|f i-b| ∧ |c| ≤ 5*|2*b-f i-c| := by
    unfold v at bound
    simp only [abs_eq_max_neg] at far ⊢
    split_ifs at bound far <;> omega
  have r := close_reflection hno hT order hb big par before both.1
  have e := close_reflection hno hT order hc large (by omega) (r.trans bc) both.2
  let z := 2*c-(2*b-f i)
  have dz : 2*(c-b) ∣ z-x := by
    rw [show z-x = 2*(c-b)+(f i-x) by unfold z; ring]
    exact dvd_add (dvd_refl _) div
  have hz : f.symm z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr e, by
    rw [f.apply_symm_apply]; exact ⟨by unfold z; omega,dz⟩⟩
  have impossible : v z ≤ v (f i) := by simpa using top _ hz
  unfold v z at impossible
  split_ifs at impossible <;> omega

/-- In the absence of cross separation, the listing restricted to late
trailing points is Lipschitz in rank. Distinct residue classes modulo
twice the displacement require distinct intermediate ranks. -/
theorem trailing_distance (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a T : ℤ, 0 ≤ T ∧ ∀ b c : ℤ, b%2 ≠ a%2 → c%2 ≠ a%2 →
      T < |b| → T < |c| → f.symm b < f.symm c →
      |c-b| ≤ 8*((f.symm c : ℤ)- f.symm b-1) := by
  classical
  obtain ⟨a,T,hT,order⟩ := parity_precedence hno miss
  refine ⟨a,100*(T+10),by omega,?_⟩
  intro b c hb hc big large bc
  let t := if |b| ≤ |c| then c else b
  have spec : t = b ∨ t = c := by unfold t; split <;> simp
  have bigger : |b| ≤ |t| ∧ |c| ≤ |t| := by unfold t; split <;> omega
  have ht : t%2 ≠ a%2 := by rcases spec with h|h <;> omega
  have diff : b ≠ c := fun h => bc.ne (congrArg f.symm h)
  let m := ((|c-b|+7)/8).toNat
  let d (i : ℕ) : ℤ := 2*(|t|/8)+1+2*i
  let x (i : ℕ) := if b < c then t+d i else t-d i
  have seek (i : ℕ) (hi : i < m) :
      ∃ j ∈ Finset.Ioo (f.symm b) (f.symm c), 2*(c-b) ∣ f j-x i := by
    have size : |t| ≤ 5*d i ∧ 5*d i ≤ 4*|t| := by
      unfold d; unfold m at hi
      simp only [abs_eq_max_neg] at big bigger hi ⊢
      omega
    have hx : x i % 2 = a%2 := by unfold x d; split <;> omega
    have mag : |x i-t| = d i := by
      unfold x; rw [abs_eq_max_neg]; split <;> omega
    have e := shell_early hno hT order ht (by omega) hx (by omega) (by omega)
    apply new_point hno hT order hb hc big large bc hx
    · rcases spec with h|h
      · rw [h] at e; exact e.trans bc
      · rwa [h] at e
    · unfold x
      rcases spec with h|h <;> split_ifs <;> omega
  choose! j mem div using seek
  have card : (Finset.range m).card ≤ (Finset.Ioo (f.symm b) (f.symm c)).card := by
    apply Finset.card_le_card_of_injOn j (fun i hi => mem i (Finset.mem_range.mp hi))
    intro i hi k hk he
    have si := Finset.mem_range.mp hi
    have sk := Finset.mem_range.mp hk
    have di := div i si
    rw [he] at di
    have hdiv := dvd_sub di (div k sk)
    have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
      unfold m at si sk
      unfold x d
      rw [abs_eq_max_neg] at si sk
      split_ifs <;> omega)
    unfold x d at eq
    split_ifs at eq <;> omega
  rw [Finset.card_range,Nat.card_Ioo] at card
  unfold m at card
  omega

end Erdos195
