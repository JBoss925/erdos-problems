module

public import Erdos195.RankVariation
public import Erdos195.ParitySeparation
import Erdos195.LeadingBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

private theorem ray_avoids {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (s : ℤ) :
    AvoidsFour (fun i => f.symm (s+2*i)) := by
  intro a d hd h
  apply hno
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  dsimp only at h
  rcases h with h|h
  · refine ⟨s+2*a,2*d,by omega,?_⟩
    intro j hj
    convert h j hj using 2 <;> push_cast <;> ring
  · refine ⟨s+2*(a+3*(d : ℤ)),-(2*(d : ℤ)),by omega,?_⟩
    intro j hj
    have e : ((2-j : ℕ) : ℤ) = 2-j := by omega
    convert h (2-j) (by omega) using 2 <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,e] <;> ring

theorem rank_le_of_prefix_abs_le (f : ℕ ≃ ℤ) (b : ℤ) (M : ℕ)
    (bound : ∀ x, f.symm x < f.symm b → |x| ≤ M) : f.symm b ≤ 2*M+1 := by
  have h : (Finset.range (f.symm b)).card ≤ (Finset.Icc (-(M : ℤ)) M).card := by
    apply Finset.card_le_card_of_injOn f _ f.injective.injOn
    intro i hi
    have hh := bound (f i) (by simpa using Finset.mem_range.mp hi)
    rw [abs_eq_max_neg] at hh
    exact Finset.mem_Icc.mpr (by omega)
  rw [Finset.card_range,Int.card_Icc] at h
  omega

/-- The centered intervals cannot have bounded aspect ratio. For each
prescribed C, a late center b has an earlier leading point beyond C|b|. -/
theorem wide_center {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a : ℤ, ∀ C T : ℕ, ∃ b : ℤ, b%2 ≠ a%2 ∧ T < |b| ∧ CenteredPrefix f a b ∧
      ∃ x : ℤ, x%2 = a%2 ∧ f.symm x < f.symm b ∧ (C:ℤ)*|b|+T < |x| := by
  obtain ⟨a,U,hu,center⟩ := parity_centers hno miss
  obtain ⟨d,V,hv,dist⟩ := trailing_distance hno miss
  obtain ⟨e,blocks⟩ := leading_blocks hno miss
  obtain ⟨i,late,block⟩ := blocks 2 (rankGrowth f (max U V).toNat)
  have big (j : ℕ) (h : i ≤ j) : max U V < |f j| := by
    by_contra! h'
    rw [abs_eq_max_neg] at h'
    have g := le_rankGrowth_of_mem_Icc f (x := f j) (r := (max U V).toNat) (by omega)
    rw [f.symm_apply_apply] at g
    omega
  have e₁ := block 0 (by decide)
  have e₂ := block 1 (by decide)
  rw [Nat.add_zero] at e₁
  have b₁ := big i le_rfl
  have b₂ := big (i+1) (by omega)
  have step : f.symm (f i) < f.symm (f (i+1)) := by simp
  have ea : e%2 = a%2 := by
    by_contra ne
    obtain ⟨_,_,_,_,_,_,_,_,_,x,_,p,q,_⟩ := center_growth (by omega : f i%2 ≠ a%2) step
      (center _ (by omega) (by omega)) (center _ (by omega) (by omega))
    rw [f.symm_apply_apply] at p q
    omega
  have ed : e%2 = d%2 := by
    by_contra ne
    have h := dist _ _ (by omega) (by omega) (by omega) (by omega) step
    rw [f.symm_apply_apply,f.symm_apply_apply,abs_eq_max_neg] at h
    exact f.injective.ne (show i ≠ i+1 by omega) (by omega)
  refine ⟨a,?_⟩
  intro C T
  let S := U.toNat + V.toNat + T + 10
  let s : ℤ := 2*S + (a+1)%2
  let b (n : ℕ) := s+2*n
  let p (n : ℕ) := f.symm (b n)
  have spec (n : ℕ) : b n%2 ≠ a%2 ∧ S ≤ b n ∧ |b n| = b n := by
    unfold b s
    rw [abs_eq_max_neg]
    omega
  have inj : Function.Injective p := by
    intro x y h
    have : b x = b y := f.symm.injective h
    unfold b at this
    omega
  have hd (x y : ℕ) : x ≤ y + 8*((p x-p y)+(p y-p x)) := by
    have one (j k : ℕ) (h : p j < p k) : |b k-b j| ≤ 8*((p k : ℤ)-p j-1) := by
      have := spec j
      have := spec k
      unfold S at *
      exact dist _ _ (by omega) (by omega) (by omega) (by omega) h
    rcases lt_trichotomy (p x) (p y) with h|h|h
    · have hh := one _ _ h
      unfold b at hh
      rw [abs_eq_max_neg] at hh
      omega
    · exact by have := inj h; omega
    · have hh := one _ _ h
      unfold b at hh
      rw [abs_eq_max_neg] at hh
      omega
  obtain ⟨n,over⟩ := rank_variation p inj (ray_avoids hno s) hd (4*C) (2*(C*s.toNat+S)+1)
  have hn := spec n
  have hs : U ≤ S ∧ T ≤ S := by unfold S; omega
  refine ⟨b n,hn.1,by unfold S at *; omega,center _ hn.1 (by unfold S at *; omega),?_⟩
  let M := C*s.toNat+S+2*C*n
  have hm : (M : ℤ) = C*|b n|+S := by
    have pos : 0 ≤ s := by unfold s; omega
    unfold M
    rw [hn.2.2]
    unfold b
    push_cast
    rw [Int.toNat_of_nonneg pos]
    ring
  by_contra! no
  have bound (x : ℤ) (hx : f.symm x < f.symm (b n)) : |x| ≤ M := by
    by_cases h : x%2 = a%2
    · have := no x h hx
      omega
    by_cases sm : |x| ≤ U
    · have : S ≤ M := by unfold M; omega
      omega
    obtain ⟨l,u,hl,hu',el,eu,eq,_,_⟩ := center x h (by omega)
    have lo := no l hl (el.trans hx)
    have hi := no u hu' (eu.trans hx)
    rw [abs_eq_max_neg] at lo hi ⊢
    omega
  have := rank_le_of_prefix_abs_le f (b n) M bound
  change 4*C*n + (2*(C*s.toNat+S)+1) < f.symm (b n) at over
  unfold M at this
  nlinarith

end Erdos195
