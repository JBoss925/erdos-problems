module

public import Erdos195.RadialPair

@[expose] public section
namespace Erdos195

/-- Four inward progressions force rises 20 → 22 → 23 and 26 → 27 → 29.
A crossing from 23 to 26 then completes the outward progression 20,23,26,29. -/
theorem band_force_twelve {p : ℤ → ℕ} (inj : Function.Injective p) (free : FourFree p)
    (a : p 28 < p 27) (b : p 24 < p 22) (c : p 24 < p 23) (d : p 20 < p 18)
    (e : p 22 < p 21) (f : p 31 < p 29) (g : p 26 < p 25) (h : p 27 < p 25)
    (cross : p 23 < p 26) : False := by
  have left (x y : ℤ) (ne : x ≠ y) (no : p y < p x → False) : p x < p y :=
    lt_of_le_of_ne (le_of_not_gt no) (inj.ne ne)
  have l := left 20 22 (by decide) (fun u => free 24 22 b u d)
  have r := left 22 23 (by decide) (fun u => free 24 23 c u e)
  have s := left 26 27 (by decide) (fun u => free 28 27 a u g)
  have t := left 27 29 (by decide) (fun u => free 31 29 f u h)
  exact free 20 23 (l.trans r) cross (s.trans t)

/-- A forced disagreement with the larger-magnitude-first and zero-centered
digit orders. The interval stays on one side of B. The gap determines s
uniquely, by parity, as s ranges through 1 modulo 4. -/
def BandDisagreement (f : ℕ ≃ ℤ) (B s x y : ℤ) : Prop :=
  B-7*s ≤ y ∧ y < x ∧ x ≤ B+6*s ∧ (x < B ∨ B ≤ y) ∧
  ((x-y = s ∧ centeredDigit 0 x = 0) ∨ (x-y = 2*s ∧ centeredDigit 1 x = 0)) ∧
  f.symm y < f.symm x

/-- A single crossing comparison forces a disagreement at one of two
prescribed lengths, without assuming any other radial cuts. -/
theorem band_forced_disagreement {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    {B s : ℤ} (hb : B%4 = 1) (hs : s%4 = 1) (pos : 0 < s)
    (cross : f.symm (B-2*s) < f.symm (B+s)) :
    ∃ x y, BandDisagreement f B s x y := by
  let t (i : ℤ) := B + (i-25)*s
  have inj : Function.Injective (fun i => f.symm (t i)) := by
    intro i j eq
    have h := mul_right_cancel₀ pos.ne' (add_left_cancel (f.symm.injective eq) :
      (i-25)*s = (j-25)*s)
    omega
  have free : FourFree (fun i => f.symm (t i)) := by
    intro i j p q r
    apply (fourFree_symm_iff f).mpr avoid (t i) (t j) p
    · rwa [show 2*t j-t i = t (2*j-i) by unfold t; ring]
    · rwa [show 2*t j-t i = t (2*j-i) by unfold t; ring,
        show 3*t j-2*t i = t (3*j-2*i) by unfold t; ring]
  by_contra no
  have ord (x y : ℤ) (lo : B-7*s ≤ y) (lt : y < x) (hi : x ≤ B+6*s)
      (side : x < B ∨ B ≤ y)
      (gap : (x-y = s ∧ centeredDigit 0 x = 0) ∨ (x-y = 2*s ∧ centeredDigit 1 x = 0)) :
      f.symm x < f.symm y := by
    rcases lt_or_gt_of_ne (f.symm.injective.ne lt.ne) with h|h
    · exact False.elim (no ⟨x,y,lo,lt,hi,side,gap,h⟩)
    exact h
  apply band_force_twelve inj free
  all_goals dsimp only [t]; norm_num
  all_goals first
    | exact cross
    | apply ord <;> norm_num [centeredDigit] <;> omega

/-- A cut at B forces at least N disagreements with distinct gaps in
the two adjacent factor-five bands whenever 35N ≤ B and B = 1 mod 4. -/
theorem many_band_disagreements {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    {B : ℤ} (hb : B%4 = 1) (N : ℕ) (large : 35*(N:ℤ) ≤ B)
    (cut : ∀ a b : ℤ, 0 ≤ a → a < B → B ≤ b → f.symm a < f.symm b) :
    ∃ x y : Fin N → ℤ, Function.Injective (fun i => x i-y i) ∧
      ∀ i, B ≤ 5*y i ∧ x i < 5*B ∧ BandDisagreement f B (4*(i.val:ℤ)+1) (x i) (y i) := by
  have ex (i : Fin N) : ∃ x y, BandDisagreement f B (4*(i.val:ℤ)+1) x y := by
    have := i.isLt
    exact band_forced_disagreement avoid hb (by omega) (by omega)
      (cut _ _ (by omega) (by omega) (by omega))
  choose x y h using ex
  refine ⟨x,y,?_,?_⟩
  · intro i j eq
    have a := (h i).2.2.2.2.1
    have b := (h j).2.2.2.2.1
    apply Fin.ext
    dsimp only at eq
    omega
  · intro i
    have := i.isLt
    have lo := (h i).1
    have hi := (h i).2.2.1
    exact ⟨by omega,by omega,h i⟩

end Erdos195
