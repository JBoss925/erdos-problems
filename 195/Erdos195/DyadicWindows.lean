module

public import Erdos195.PrimeCuts

@[expose] public section

namespace Erdos195

/-- All digit values in position r of base B occur on each side of a common cut.
For B = 2^s these are blocks of s consecutive binary digits. -/
def DigitCutAt (f : ℕ ≃ ℤ) (k B r N : ℕ) (K : ℤ) (n : ℕ) (d : ℤ) : Prop :=
  0 < d ∧ (B : ℤ)^(r+1) ∣ d ∧ ∃ u v : Fin B → ℤ,
    (∀ a, u a / (B : ℤ)^r % B = a.val ∧ v a / (B : ℤ)^r % B = a.val) ∧
    ∀ a b : Fin B, ∀ i j : ℕ, i < k → j < k →
      N < f.symm (v a+j*d) ∧ f.symm (v a+j*d) ≤ n ∧ n < f.symm (u b+i*d) ∧
        4*|u b+i*d|+K < |v a+j*d|

private theorem digit_box (B : ℕ) (hB : 2 ≤ B) (L : ℕ) :
    ∃ box : (Fin L → Fin B) → Fin (B^L),
      ∀ x (i : Fin L), ((box x).val : ℤ) / (B : ℤ)^i.val % B = (x i).val := by
  induction L with
  | zero => exact ⟨fun _ => ⟨0,by simp⟩,fun _ i => Fin.elim0 i⟩
  | succ L ih =>
    obtain ⟨box,hbox⟩ := ih
    let tail (x : Fin (L+1) → Fin B) := box (fun i => x i.succ)
    have bound (x : Fin (L+1) → Fin B) :
        (x 0).val + B * (tail x).val < B^(L+1) := by
      rw [pow_succ']
      have h := Nat.mul_le_mul_left B (tail x).isLt
      rw [Nat.mul_succ] at h
      have := (x 0).isLt
      omega
    refine ⟨fun x => ⟨_,bound x⟩,?_⟩
    intro x i
    simp only [Nat.cast_add,Nat.cast_mul]
    have h : ((x 0).val : ℤ) < B := by exact_mod_cast (x 0).isLt
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) h
    · rw [Fin.val_succ,pow_succ',← Int.ediv_ediv_of_nonneg (by positivity : (0 : ℤ) ≤ B),
        Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by positivity) h,zero_add]
      exact hbox (fun i => x i.succ) j

/-- A step divisible by the place value above the block preserves its digit. -/
theorem digit_eq_of_dvd {B r : ℕ} (hB : 2 ≤ B) {x y : ℤ}
    (h : (B : ℤ)^(r+1) ∣ y - x) :
    y / (B : ℤ)^r % B = x / (B : ℤ)^r % B := by
  obtain ⟨z,hz⟩ := h
  rw [sub_eq_iff_eq_add',pow_succ,mul_assoc] at hz
  rw [hz,Int.add_mul_ediv_left _ _ (by positivity),Int.add_mul_emod_self_left]

/-- Only a bounded number of base-B blocks can fail to project fully
on either side of one cut. The bound is uniform in the number of blocks. -/
theorem digit_cut_budget :
    ∃ H : ℝ, ∀ k : ℕ, 0 < k → ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ (N : ℕ) (K : ℤ) (B : ℕ), 2 ≤ B → ∀ L : ℕ,
        ∃ (n : ℕ) (d : ℤ) (loss : Fin L → ℝ), (∀ i, 0 ≤ loss i) ∧
          (∑ i, loss i) ≤ H ∧ ∀ i : Fin L, loss i < 1/(B : ℝ) →
            DigitCutAt f k B i.val N K n d := by
  classical
  obtain ⟨C,hC,localCuts⟩ := uniform_colored_cuts
  refine ⟨4*C,?_⟩
  intro k hk f hno N K B hB L
  obtain ⟨box,hbox⟩ := digit_box B hB L
  obtain ⟨color,cut,pivot⟩ := localCuts k hk hno (B^L) (by positivity) N K
  obtain ⟨c,z,loss,nn,bound,cover⟩ := shared_projection_budget (fun _ : Fin L => B)
    (fun _ => by omega) hC (color ∘ box) (cut ∘ box)
  obtain ⟨n,D,u,v,hD,hdiv,terms,cross⟩ := pivot (box z)
  rw [Nat.cast_pow] at hdiv
  refine ⟨n,D,loss,nn,bound,?_⟩
  intro p hp
  have hd := pow_dvd_pow (B : ℤ) (show p.val+1 ≤ L from p.isLt)
  choose X hX using fun a => (cover p hp a).1
  choose Y hY using fun a => (cover p hp a).2
  let lo (a : Fin B) := box (X a)
  let hi (a : Fin B) := box (Y a)
  have same (a b : Fin B) : color (lo a) = color (hi b) :=
    (hX a).1.trans (hY b).1.symm
  refine ⟨hD,hd.trans hdiv,fun b => u (hi b),fun a => v (lo a),?_,?_⟩
  · intro a
    have h₁ := hbox (Y a) p
    have h₂ := hbox (X a) p
    rw [(hY a).2.1] at h₁
    rw [(hX a).2.1] at h₂
    have hd' : (B : ℤ)^(p.val+1) ∣ (↑(B^L) : ℤ) := by rw [Nat.cast_pow]; exact hd
    exact ⟨(digit_eq_of_dvd hB (hd'.trans (terms (hi a)).1)).trans h₁,
      (digit_eq_of_dvd hB (hd'.trans (terms (lo a)).2)).trans h₂⟩
  intro a b i j h₁ h₂
  exact cross (lo a) (hi b) (same a b) (hX a).2.2 (hY b).2.2 i j h₁ h₂

end Erdos195
