module

public import Erdos195.Basic
public import Erdos195.UpperBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — Márquez's Two-Ray Equivalence (`three_iff_no_cross`) & Gap-Collapse

This module completes the sufficiency direction of Abraham Ledesma Márquez's exact two-ray
no-crossing-rectangle equivalence (Corridor VI) and establishes the Inverse-Coordinate
Gap-Collapse equivalence (Corridor V / `skolemized-pi01-rank-trees`):

1. **Márquez Two-Ray Sufficiency & Full Equivalence (`erdos195Answer_three_iff_noCross`)**:
   - `outgoing_ahead`: Every injective ray `A : ℕ → ℕ` has an unconditional outgoing `Ahead`
     demand from every `x : ℕ` to any ray `B`.
   - `threshold` & `clock`: Canonical monotone threshold and interleaving clock built from
     `NoCross A B`.
   - `fourFree_mergeRank`: Parity-separated clock merge `2 * clock_A(x)` vs `2 * clock_B(y) + 1`
     is injective and `FourFree`.
   - `erdos195Answer_three_iff_noCross`:
     `Erdos195Answer 3 ↔ ∃ A B : Ray, Function.Injective A ∧ Function.Injective B ∧ Clean A ∧ Clean B ∧ NoCross A B`.
2. **Twin-Ray Diagonal Specialization**:
   - `noCross_self_iff`: `NoCross A A ↔ ∀ x y : ℕ, Ahead A A x y → A x < A y`.
   - `twinRay_sufficiency`: Any injective `Clean` ray `A` with `NoCross A A` implies
     `Erdos195Answer 3`.
3. **Inverse-Coordinate Gap-Collapse (`skolemized-pi01-rank-trees`)**:
   - `exists_equiv_order_iso_le_of_injective`: Order compression via `Nat.nth` never increases
     ranks (`f.symm x ≤ p x` for all `x : ℤ`).
   - `gap_collapse_rankGrowth`: An injective `FourFree` rank function `p : ℤ → ℕ` with
     `p x ≤ g x.natAbs` (for monotone `g`) collapses to a 4-AP-free bijection `f : ℕ ≃ ℤ` with
     `rankGrowth f r ≤ g r` for all `r`.
   - `rankGrowth_le_iff_exists_injective_rank`: Exact equivalence between bounded `rankGrowth`
     4-AP-free bijections and bounded injective `FourFree` rankings.
-/

@[expose] public section

namespace Erdos195

namespace TwoRay

/-- Any injective ray `A : ℕ → ℕ` eventually exceeds any given threshold `n : ℕ`. -/
theorem exists_bound_of_injective (A : Ray) (hA : Function.Injective A) (n : ℕ) :
    ∃ M : ℕ, ∀ z : ℕ, M ≤ z → n < A z := by
  induction n with
  | zero =>
    by_cases h0 : ∃ z₀ : ℕ, A z₀ = 0
    · obtain ⟨z₀, hz₀⟩ := h0
      refine ⟨z₀ + 1, fun z hz => ?_⟩
      have hne : A z ≠ 0 := fun h => by
        have := hA (h.trans hz₀.symm)
        omega
      omega
    · refine ⟨0, fun z _ => ?_⟩
      have hne : A z ≠ 0 := fun h => h0 ⟨z, h⟩
      omega
  | succ k ih =>
    obtain ⟨M₁, hM₁⟩ := ih
    by_cases hk : ∃ z₁ : ℕ, A z₁ = k + 1
    · obtain ⟨z₁, hz₁⟩ := hk
      refine ⟨max M₁ (z₁ + 1), fun z hz => ?_⟩
      have hgt : k < A z := hM₁ z (le_trans (le_max_left _ _) hz)
      have hne : A z ≠ k + 1 := fun h => by
        have := hA (h.trans hz₁.symm)
        have : z₁ + 1 ≤ z := le_trans (le_max_right _ _) hz
        omega
      omega
    · refine ⟨M₁, fun z hz => ?_⟩
      have hgt : k < A z := hM₁ z hz
      have hne : A z ≠ k + 1 := fun h => hk ⟨z, h⟩
      omega

/-- Every tail `{z : ℕ | K ≤ z}` has an element attaining the minimum value of `A`. -/
theorem exists_min_tail (A : Ray) (K : ℕ) :
    ∃ z₀ : ℕ, K ≤ z₀ ∧ ∀ z : ℕ, K ≤ z → A z₀ ≤ A z := by
  classical
  have hne : ∃ m : ℕ, ∃ z : ℕ, K ≤ z ∧ A z = m := ⟨A K, K, le_rfl, rfl⟩
  obtain ⟨z₀, hz₀K, hz₀eq⟩ := Nat.find_spec hne
  refine ⟨z₀, hz₀K, fun z hz => ?_⟩
  rw [hz₀eq]
  exact Nat.find_min' hne ⟨z, hz, rfl⟩

/-- **Márquez's Outgoing Demand Lemma**: For any injective ray `A`, any `x : ℕ`, and ANY ray `B`,
there exists `y : ℕ` such that `Ahead A B x y` holds (via the `(1+3)` disjunct). -/
theorem outgoing_ahead (A B : Ray) (hA : Function.Injective A) (x : ℕ) :
    ∃ y : ℕ, Ahead A B x y := by
  obtain ⟨M, hM⟩ := exists_bound_of_injective A hA (A x)
  let K : ℕ := max M (2 * x + 1)
  obtain ⟨z₀, hz₀K, hz₀min⟩ := exists_min_tail A K
  let y : ℕ := z₀ - (2 * x + 1)
  have hz₀_ge_M : M ≤ z₀ := le_trans (le_max_left _ _) hz₀K
  have hz₀_ge_2x1 : 2 * x + 1 ≤ z₀ := le_trans (le_max_right _ _) hz₀K
  have h1 : x + (x + y + 1) = z₀ := by omega
  have h2_ge : K ≤ x + 2 * (x + y + 1) := by omega
  have h2_ne : z₀ ≠ x + 2 * (x + y + 1) := by omega
  have hlt1 : A x < A (x + (x + y + 1)) := by
    rw [h1]
    exact hM z₀ hz₀_ge_M
  have hle2 : A z₀ ≤ A (x + 2 * (x + y + 1)) := hz₀min _ h2_ge
  have hne2 : A z₀ ≠ A (x + 2 * (x + y + 1)) := fun h => h2_ne (hA h)
  have hlt2 : A (x + (x + y + 1)) < A (x + 2 * (x + y + 1)) := by
    rw [h1]
    omega
  exact ⟨y, Or.inl ⟨hlt1, hlt2⟩⟩

/-- Symmetry of Márquez's `NoCross` relation. -/
theorem noCross_symm {A B : Ray} (hnc : NoCross A B) : NoCross B A :=
  fun y y' x x' hy hx hyx hxy => hnc x x' y y' hx hy hxy hyx

/-- Upward-closed crossing demand: some `x'` with `A x ≤ A x'` demands to precede `y`. -/
def Demand (A B : Ray) (x y : ℕ) : Prop :=
  ∃ x' : ℕ, A x ≤ A x' ∧ Ahead A B x' y

theorem exists_demand_val (A B : Ray) (hA : Function.Injective A) (x : ℕ) :
    ∃ m : ℕ, ∃ y : ℕ, Demand A B x y ∧ B y = m := by
  obtain ⟨y, hy⟩ := outgoing_ahead A B hA x
  exact ⟨B y, y, ⟨x, le_rfl, hy⟩, rfl⟩

/-- Canonical finite rank threshold `τ_A(x) = min { B y | Demand A B x y }`. -/
noncomputable def threshold (A B : Ray) (hA : Function.Injective A) (x : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_demand_val A B hA x)

theorem threshold_spec (A B : Ray) (hA : Function.Injective A) (x : ℕ) :
    ∃ y : ℕ, Demand A B x y ∧ B y = threshold A B hA x := by
  classical
  exact Nat.find_spec (exists_demand_val A B hA x)

theorem threshold_le_of_demand {A B : Ray} (hA : Function.Injective A) {x y : ℕ}
    (hd : Demand A B x y) : threshold A B hA x ≤ B y := by
  classical
  exact Nat.find_min' (exists_demand_val A B hA x) ⟨y, hd, rfl⟩

theorem threshold_mono {A B : Ray} (hA : Function.Injective A) {x₁ x₂ : ℕ}
    (hle : A x₁ ≤ A x₂) : threshold A B hA x₁ ≤ threshold A B hA x₂ := by
  obtain ⟨y, ⟨x', hx', hy⟩, hy_eq⟩ := threshold_spec A B hA x₂
  rw [← hy_eq]
  exact threshold_le_of_demand hA ⟨x', le_trans hle hx', hy⟩

/-- Canonical interleaving clock on ray `A`: `clock A B hA x = A x + threshold A B hA x`. -/
noncomputable def clock (A B : Ray) (hA : Function.Injective A) (x : ℕ) : ℕ :=
  A x + threshold A B hA x

theorem clock_lt_of_lt {A B : Ray} (hA : Function.Injective A) {x₁ x₂ : ℕ}
    (hlt : A x₁ < A x₂) : clock A B hA x₁ < clock A B hA x₂ := by
  unfold clock
  have hmono := threshold_mono (B := B) hA (le_of_lt hlt)
  omega

theorem clock_lt_iff {A B : Ray} (hA : Function.Injective A) (x₁ x₂ : ℕ) :
    clock A B hA x₁ < clock A B hA x₂ ↔ A x₁ < A x₂ := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have : x₁ = x₂ := hA heq.symm
      subst this
      exact lt_irrefl _ h
    · have := clock_lt_of_lt (B := B) hA hgt
      omega
  · exact clock_lt_of_lt hA

theorem clock_lt_of_ahead {A B : Ray} (hA : Function.Injective A) (hB : Function.Injective B)
    (hnc : NoCross A B) {x y : ℕ} (hxy : Ahead A B x y) :
    clock A B hA x < clock B A hB y := by
  unfold clock
  have h1 : threshold A B hA x ≤ B y := threshold_le_of_demand hA ⟨x, le_rfl, hxy⟩
  obtain ⟨x₀, ⟨y', hy', hy'x₀⟩, hx₀_eq⟩ := threshold_spec B A hB y
  have h2 : A x < A x₀ := by
    by_contra hle
    push Not at hle
    exact hnc x₀ x y y' hle hy' hxy hy'x₀
  rw [← hx₀_eq]
  omega

/-- Parity-separated merged rank function on `ℤ`: even ranks for `x ≥ 0`, odd ranks for
`-1 - y < 0`. This breaks any residual clock ties while strictly preserving all within-ray
orders and all cross-ray `Ahead` inequalities. -/
noncomputable def mergeRank (A B : Ray) (hA : Function.Injective A) (hB : Function.Injective B)
    (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * clock A B hA z.toNat
  else 2 * clock B A hB (-1 - z).toNat + 1

theorem mergeRank_nonneg (A B : Ray) (hA : Function.Injective A) (hB : Function.Injective B)
    (x : ℕ) : mergeRank A B hA hB (x : ℤ) = 2 * clock A B hA x := by
  simp [mergeRank]

theorem mergeRank_neg (A B : Ray) (hA : Function.Injective A) (hB : Function.Injective B)
    (y : ℕ) : mergeRank A B hA hB (-1 - (y : ℤ)) = 2 * clock B A hB y + 1 := by
  unfold mergeRank
  split_ifs with h
  · omega
  · have hto : (-1 - (-1 - (y : ℤ))).toNat = y := by omega
    rw [hto]

theorem mergeRank_lt_nonneg_iff (A B : Ray) (hA : Function.Injective A) (hB : Function.Injective B)
    (x₁ x₂ : ℕ) :
    mergeRank A B hA hB (x₁ : ℤ) < mergeRank A B hA hB (x₂ : ℤ) ↔ A x₁ < A x₂ := by
  rw [mergeRank_nonneg, mergeRank_nonneg]
  have hiff := clock_lt_iff (B := B) hA x₁ x₂
  omega

theorem mergeRank_lt_neg_iff (A B : Ray) (hA : Function.Injective A) (hB : Function.Injective B)
    (y₁ y₂ : ℕ) :
    mergeRank A B hA hB (-1 - (y₁ : ℤ)) < mergeRank A B hA hB (-1 - (y₂ : ℤ)) ↔ B y₁ < B y₂ := by
  rw [mergeRank_neg, mergeRank_neg]
  have hiff := clock_lt_iff (B := A) hB y₁ y₂
  omega

theorem mergeRank_lt_of_ahead_pos {A B : Ray} (hA : Function.Injective A)
    (hB : Function.Injective B) (hnc : NoCross A B) {x y : ℕ} (hxy : Ahead A B x y) :
    mergeRank A B hA hB (x : ℤ) < mergeRank A B hA hB (-1 - (y : ℤ)) := by
  rw [mergeRank_nonneg, mergeRank_neg]
  have hlt := clock_lt_of_ahead hA hB hnc hxy
  omega

theorem mergeRank_lt_of_ahead_neg {A B : Ray} (hA : Function.Injective A)
    (hB : Function.Injective B) (hnc : NoCross A B) {y x : ℕ} (hyx : Ahead B A y x) :
    mergeRank A B hA hB (-1 - (y : ℤ)) < mergeRank A B hA hB (x : ℤ) := by
  rw [mergeRank_neg, mergeRank_nonneg]
  have hlt := clock_lt_of_ahead hB hA (noCross_symm hnc) hyx
  omega

theorem mergeRank_injective (A B : Ray) (hA : Function.Injective A) (hB : Function.Injective B) :
    Function.Injective (mergeRank A B hA hB) := by
  intro z₁ z₂ h
  unfold mergeRank at h
  split_ifs at h with h1 h2 h2
  · have hc : clock A B hA z₁.toNat = clock A B hA z₂.toNat := by omega
    have hlt1 : ¬ (A z₁.toNat < A z₂.toNat) := fun hlt => by
      have := (clock_lt_iff (B := B) hA z₁.toNat z₂.toNat).mpr hlt; omega
    have hlt2 : ¬ (A z₂.toNat < A z₁.toNat) := fun hlt => by
      have := (clock_lt_iff (B := B) hA z₂.toNat z₁.toNat).mpr hlt; omega
    have heq : z₁.toNat = z₂.toNat := hA (by omega)
    omega
  · omega
  · omega
  · have hc : clock B A hB (-1 - z₁).toNat = clock B A hB (-1 - z₂).toNat := by omega
    have hlt1 : ¬ (B (-1 - z₁).toNat < B (-1 - z₂).toNat) := fun hlt => by
      have := (clock_lt_iff (B := A) hB (-1 - z₁).toNat (-1 - z₂).toNat).mpr hlt; omega
    have hlt2 : ¬ (B (-1 - z₂).toNat < B (-1 - z₁).toNat) := fun hlt => by
      have := (clock_lt_iff (B := A) hB (-1 - z₂).toNat (-1 - z₁).toNat).mpr hlt; omega
    have heq : (-1 - z₁).toNat = (-1 - z₂).toNat := hB (by omega)
    omega

/-- **Sufficiency Core**: If `A, B` are injective, `Clean`, and satisfy `NoCross A B`, then
`mergeRank A B hA hB` satisfies `FourFree`. -/
theorem fourFree_mergeRank {A B : Ray} (hA : Function.Injective A) (hB : Function.Injective B)
    (hCleanA : Clean A) (hCleanB : Clean B) (hnc : NoCross A B) :
    FourFree (mergeRank A B hA hB) := by
  intro a b h01 h12 h23
  set p := mergeRank A B hA hB
  set c := 2 * b - a
  set e := 3 * b - 2 * a
  have hab : a ≠ b := by
    intro h; subst h; exact lt_irrefl _ h01
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · -- Increasing arithmetic progression: a < b < c < e
    set d : ℕ := (b - a).toNat
    have hd_pos : 0 < d := by omega
    have hd_eq : (d : ℤ) = b - a := by omega
    by_cases ha0 : 0 ≤ a
    · -- All four terms ≥ 0
      set x : ℕ := a.toNat
      have ea : a = (x : ℤ) := by omega
      have eb : b = ((x + d : ℕ) : ℤ) := by push_cast; omega
      have ec : c = ((x + 2 * d : ℕ) : ℤ) := by push_cast; omega
      have ee : e = ((x + 3 * d : ℕ) : ℤ) := by push_cast; omega
      rw [ea, eb] at h01
      rw [eb, ec] at h12
      rw [ec, ee] at h23
      exact (hCleanA x d hd_pos).1
        ⟨(mergeRank_lt_nonneg_iff A B hA hB _ _).mp h01,
         (mergeRank_lt_nonneg_iff A B hA hB _ _).mp h12,
         (mergeRank_lt_nonneg_iff A B hA hB _ _).mp h23⟩
    · by_cases hb0 : 0 ≤ b
      · -- (1 + 3): a < 0 ≤ b < c < e
        set y : ℕ := (-1 - a).toNat
        set x : ℕ := b.toNat
        have ea : a = -1 - (y : ℤ) := by omega
        have eb : b = (x : ℤ) := by omega
        have hd_xy : d = x + y + 1 := by omega
        have ec : c = ((x + (x + y + 1) : ℕ) : ℤ) := by push_cast; omega
        have ee : e = ((x + 2 * (x + y + 1) : ℕ) : ℤ) := by push_cast; omega
        rw [eb, ec] at h12
        rw [ec, ee] at h23
        have hahead : Ahead A B x y := Or.inl
          ⟨(mergeRank_lt_nonneg_iff A B hA hB _ _).mp h12,
           (mergeRank_lt_nonneg_iff A B hA hB _ _).mp h23⟩
        have hba : p b < p a := by
          rw [ea, eb]
          exact mergeRank_lt_of_ahead_pos hA hB hnc hahead
        omega
      · by_cases hc0 : 0 ≤ c
        · -- (2 + 2): a < b < 0 ≤ c < e
          set y : ℕ := (-1 - b).toNat
          set x : ℕ := c.toNat
          have eb : b = -1 - (y : ℤ) := by omega
          have ec : c = (x : ℤ) := by omega
          have hd_xy : d = x + y + 1 := by omega
          have ea : a = -1 - ((y + (x + y + 1) : ℕ) : ℤ) := by push_cast; omega
          have ee : e = ((x + (x + y + 1) : ℕ) : ℤ) := by push_cast; omega
          rw [ea, eb] at h01
          rw [ec, ee] at h23
          have hahead : Ahead A B x y := Or.inr (Or.inl
            ⟨(mergeRank_lt_neg_iff A B hA hB _ _).mp h01,
             (mergeRank_lt_nonneg_iff A B hA hB _ _).mp h23⟩)
          have hcb : p c < p b := by
            rw [eb, ec]
            exact mergeRank_lt_of_ahead_pos hA hB hnc hahead
          omega
        · by_cases he0 : 0 ≤ e
          · -- (3 + 1): a < b < c < 0 ≤ e
            set y : ℕ := (-1 - c).toNat
            set x : ℕ := e.toNat
            have ec : c = -1 - (y : ℤ) := by omega
            have ee : e = (x : ℤ) := by omega
            have hd_xy : d = x + y + 1 := by omega
            have eb : b = -1 - ((y + (x + y + 1) : ℕ) : ℤ) := by push_cast; omega
            have ea : a = -1 - ((y + 2 * (x + y + 1) : ℕ) : ℤ) := by push_cast; omega
            rw [ea, eb] at h01
            rw [eb, ec] at h12
            have hahead : Ahead A B x y := Or.inr (Or.inr
              ⟨(mergeRank_lt_neg_iff A B hA hB _ _).mp h01,
               (mergeRank_lt_neg_iff A B hA hB _ _).mp h12⟩)
            have hec : p e < p c := by
              rw [ec, ee]
              exact mergeRank_lt_of_ahead_pos hA hB hnc hahead
            omega
          · -- All four terms < 0
            set y : ℕ := (-1 - e).toNat
            have ee : e = -1 - (y : ℤ) := by omega
            have ec : c = -1 - ((y + d : ℕ) : ℤ) := by push_cast; omega
            have eb : b = -1 - ((y + 2 * d : ℕ) : ℤ) := by push_cast; omega
            have ea : a = -1 - ((y + 3 * d : ℕ) : ℤ) := by push_cast; omega
            rw [ea, eb] at h01
            rw [eb, ec] at h12
            rw [ec, ee] at h23
            exact (hCleanB y d hd_pos).2
              ⟨(mergeRank_lt_neg_iff A B hA hB _ _).mp h01,
               (mergeRank_lt_neg_iff A B hA hB _ _).mp h12,
               (mergeRank_lt_neg_iff A B hA hB _ _).mp h23⟩
  · -- Decreasing arithmetic progression: a > b > c > e
    set d : ℕ := (a - b).toNat
    have hd_pos : 0 < d := by omega
    have hd_eq : (d : ℤ) = a - b := by omega
    by_cases he0 : 0 ≤ e
    · -- All four terms ≥ 0
      set x : ℕ := e.toNat
      have ee : e = (x : ℤ) := by omega
      have ec : c = ((x + d : ℕ) : ℤ) := by push_cast; omega
      have eb : b = ((x + 2 * d : ℕ) : ℤ) := by push_cast; omega
      have ea : a = ((x + 3 * d : ℕ) : ℤ) := by push_cast; omega
      rw [ea, eb] at h01
      rw [eb, ec] at h12
      rw [ec, ee] at h23
      exact (hCleanA x d hd_pos).2
        ⟨(mergeRank_lt_nonneg_iff A B hA hB _ _).mp h01,
         (mergeRank_lt_nonneg_iff A B hA hB _ _).mp h12,
         (mergeRank_lt_nonneg_iff A B hA hB _ _).mp h23⟩
    · by_cases hc0 : 0 ≤ c
      · -- (3 + 1) descending: a > b > c ≥ 0 > e
        set x : ℕ := c.toNat
        set y : ℕ := (-1 - e).toNat
        have ec : c = (x : ℤ) := by omega
        have ee : e = -1 - (y : ℤ) := by omega
        have hd_xy : d = y + x + 1 := by omega
        have eb : b = ((x + (y + x + 1) : ℕ) : ℤ) := by push_cast; omega
        have ea : a = ((x + 2 * (y + x + 1) : ℕ) : ℤ) := by push_cast; omega
        rw [ea, eb] at h01
        rw [eb, ec] at h12
        have hahead : Ahead B A y x := Or.inr (Or.inr
          ⟨(mergeRank_lt_nonneg_iff A B hA hB _ _).mp h01,
           (mergeRank_lt_nonneg_iff A B hA hB _ _).mp h12⟩)
        have hec : p e < p c := by
          rw [ec, ee]
          exact mergeRank_lt_of_ahead_neg hA hB hnc hahead
        omega
      · by_cases hb0 : 0 ≤ b
        · -- (2 + 2) descending: a > b ≥ 0 > c > e
          set x : ℕ := b.toNat
          set y : ℕ := (-1 - c).toNat
          have eb : b = (x : ℤ) := by omega
          have ec : c = -1 - (y : ℤ) := by omega
          have hd_xy : d = y + x + 1 := by omega
          have ea : a = ((x + (y + x + 1) : ℕ) : ℤ) := by push_cast; omega
          have ee : e = -1 - ((y + (y + x + 1) : ℕ) : ℤ) := by push_cast; omega
          rw [ea, eb] at h01
          rw [ec, ee] at h23
          have hahead : Ahead B A y x := Or.inr (Or.inl
            ⟨(mergeRank_lt_nonneg_iff A B hA hB _ _).mp h01,
             (mergeRank_lt_neg_iff A B hA hB _ _).mp h23⟩)
          have hcb : p c < p b := by
            rw [eb, ec]
            exact mergeRank_lt_of_ahead_neg hA hB hnc hahead
          omega
        · by_cases ha0 : 0 ≤ a
          · -- (1 + 3) descending: a ≥ 0 > b > c > e
            set x : ℕ := a.toNat
            set y : ℕ := (-1 - b).toNat
            have ea : a = (x : ℤ) := by omega
            have eb : b = -1 - (y : ℤ) := by omega
            have hd_xy : d = y + x + 1 := by omega
            have ec : c = -1 - ((y + (y + x + 1) : ℕ) : ℤ) := by push_cast; omega
            have ee : e = -1 - ((y + 2 * (y + x + 1) : ℕ) : ℤ) := by push_cast; omega
            rw [eb, ec] at h12
            rw [ec, ee] at h23
            have hahead : Ahead B A y x := Or.inl
              ⟨(mergeRank_lt_neg_iff A B hA hB _ _).mp h12,
               (mergeRank_lt_neg_iff A B hA hB _ _).mp h23⟩
            have hba : p b < p a := by
              rw [ea, eb]
              exact mergeRank_lt_of_ahead_neg hA hB hnc hahead
            omega
          · -- All four terms < 0
            set y : ℕ := (-1 - a).toNat
            have ea : a = -1 - (y : ℤ) := by omega
            have eb : b = -1 - ((y + d : ℕ) : ℤ) := by push_cast; omega
            have ec : c = -1 - ((y + 2 * d : ℕ) : ℤ) := by push_cast; omega
            have ee : e = -1 - ((y + 3 * d : ℕ) : ℤ) := by push_cast; omega
            rw [ea, eb] at h01
            rw [eb, ec] at h12
            rw [ec, ee] at h23
            exact (hCleanB y d hd_pos).1
              ⟨(mergeRank_lt_neg_iff A B hA hB _ _).mp h01,
               (mergeRank_lt_neg_iff A B hA hB _ _).mp h12,
               (mergeRank_lt_neg_iff A B hA hB _ _).mp h23⟩

end TwoRay

/-! ## Headline Two-Ray Theorems -/

/-- **Márquez's Exact Two-Ray Equivalence (`three_iff_no_cross`)**:
`Erdos195Answer 3` holds if and only if there exist two injective, `Clean` rays `A, B : ℕ → ℕ`
satisfying `NoCross A B`. -/
theorem erdos195Answer_three_iff_noCross :
    Erdos195Answer 3 ↔
      ∃ A B : Ray,
        Function.Injective A ∧ Function.Injective B ∧
        Clean A ∧ Clean B ∧ NoCross A B := by
  rw [erdos195Answer_three_iff]
  constructor
  · rintro ⟨f, hno⟩
    exact ⟨posRay f, negRay f, twoRay_of_fourFree f hno⟩
  · rintro ⟨A, B, hA, hB, hCleanA, hCleanB, hnc⟩
    rw [exists_equiv_avoiding_four_iff]
    exact ⟨TwoRay.mergeRank A B hA hB,
      TwoRay.mergeRank_injective A B hA hB,
      TwoRay.fourFree_mergeRank hA hB hCleanA hCleanB hnc⟩

/-- **Diagonal / Twin-Ray Characterization**: On equal rays `A = B`, `NoCross A A` simplifies
directly to `∀ x y, Ahead A A x y → A x < A y`. -/
theorem noCross_self_iff (A : Ray) :
    NoCross A A ↔ ∀ x y : ℕ, Ahead A A x y → A x < A y := by
  constructor
  · intro hnc x y hxy
    by_contra hle
    push Not at hle
    exact hnc y x y x hle hle hxy hxy
  · intro h x x' y y' hx hy hxy hyx
    have h1 := h x' y hxy
    have h2 := h y' x hyx
    omega

/-- **Twin-Ray Sufficiency Corollary**: A single injective, `Clean` ray `A : ℕ → ℕ` satisfying
`NoCross A A` (equivalently `∀ x y, Ahead A A x y → A x < A y`) suffices to prove
`Erdos195Answer 3`. -/
theorem twinRay_sufficiency (A : Ray) (hA : Function.Injective A) (hClean : Clean A)
    (hnc : NoCross A A) : Erdos195Answer 3 :=
  erdos195Answer_three_iff_noCross.mpr ⟨A, A, hA, hA, hClean, hClean, hnc⟩

/-! ## Inverse-Coordinate Gap-Collapse (`skolemized-pi01-rank-trees`) -/

/-- **Rank-Shrinking Order Compression**: Compressing any injective ranking `p : ℤ → ℕ` via
`Nat.nth` into a bijection `f : ℕ ≃ ℤ` both preserves strict order AND satisfies
`f.symm x ≤ p x` for every `x : ℤ` (collapsing gaps never increases ranks). -/
theorem exists_equiv_order_iso_le_of_injective (p : ℤ → ℕ) (hp : Function.Injective p) :
    ∃ f : ℕ ≃ ℤ,
      (∀ x y : ℤ, f.symm x < f.symm y ↔ p x < p y) ∧
      (∀ x : ℤ, f.symm x ≤ p x) := by
  classical
  let S : Set ℕ := Set.range p
  have hSinf : S.Infinite := Set.infinite_range_of_injective hp
  have hnth_mono : StrictMono (Nat.nth (· ∈ S)) := Nat.nth_strictMono hSinf
  have hnth_range : Set.range (Nat.nth (· ∈ S)) = S := Nat.range_nth_of_infinite hSinf
  have hmem : ∀ n : ℕ, ∃ z : ℤ, p z = Nat.nth (· ∈ S) n := fun n => by
    have h1 : Nat.nth (· ∈ S) n ∈ Set.range (Nat.nth (· ∈ S)) := ⟨n, rfl⟩
    rw [hnth_range] at h1
    exact h1
  let fwd : ℕ → ℤ := fun n => (hmem n).choose
  have hfwd_spec : ∀ n : ℕ, p (fwd n) = Nat.nth (· ∈ S) n := fun n => (hmem n).choose_spec
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · intro n₁ n₂ h
      have h1 : Nat.nth (· ∈ S) n₁ = Nat.nth (· ∈ S) n₂ := by
        rw [← hfwd_spec n₁, ← hfwd_spec n₂, h]
      exact hnth_mono.injective h1
    · intro z
      have hzS : p z ∈ Set.range (Nat.nth (· ∈ S)) := by
        rw [hnth_range]
        exact ⟨z, rfl⟩
      obtain ⟨n, hn⟩ := hzS
      refine ⟨n, hp ?_⟩
      rw [hfwd_spec n, hn]
  let f : ℕ ≃ ℤ := Equiv.ofBijective fwd hfwd_bij
  have hp_eq : ∀ x : ℤ, p x = Nat.nth (· ∈ S) (f.symm x) := fun x => by
    have h1 : fwd (f.symm x) = x := f.apply_symm_apply x
    conv_lhs => rw [← h1]
    exact hfwd_spec (f.symm x)
  refine ⟨f, fun x y => ?_, fun x => ?_⟩
  · rw [hp_eq x, hp_eq y]
    exact hnth_mono.lt_iff_lt.symm
  · rw [hp_eq x]
    exact hnth_mono.id_le (f.symm x)

/-- **Inverse-Coordinate Gap-Collapse Lemma**: Any injective `FourFree` ranking `p : ℤ → ℕ`
bounded by a monotone modulus `g : ℕ → ℕ` (`p x ≤ g x.natAbs`) collapses to a genuine
monotone-4-AP-free bijection `f : ℕ ≃ ℤ` satisfying `rankGrowth f r ≤ g r` for all `r : ℕ`. -/
theorem gap_collapse_rankGrowth {p : ℤ → ℕ} {g : ℕ → ℕ}
    (hp : Function.Injective p) (hfree : FourFree p)
    (hg : Monotone g) (hbd : ∀ x : ℤ, p x ≤ g x.natAbs) :
    ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 ∧ ∀ r : ℕ, rankGrowth f r ≤ g r := by
  obtain ⟨f, hiso, hle⟩ := exists_equiv_order_iso_le_of_injective p hp
  refine ⟨f, (fourFree_symm_iff f).mp ?_, fun r => ?_⟩
  · intro a b h0 h1 h2
    exact hfree a b ((hiso _ _).mp h0) ((hiso _ _).mp h1) ((hiso _ _).mp h2)
  · unfold rankGrowth
    apply Finset.sup_le
    intro x hx
    rw [Finset.mem_Icc] at hx
    have habs : x.natAbs ≤ r := by omega
    exact le_trans (hle x) (le_trans (hbd x) (hg habs))

/-- **Exact Bounded-Rank Equivalence (`skolemized-pi01-rank-trees`)**: For any monotone rank
modulus `g : ℕ → ℕ`, a 4-AP-free bijection `f : ℕ ≃ ℤ` with `rankGrowth f r ≤ g r` exists iff
an injective `FourFree` ranking `p : ℤ → ℕ` with `p x ≤ g x.natAbs` exists. -/
theorem rankGrowth_le_iff_exists_injective_rank {g : ℕ → ℕ} (hg : Monotone g) :
    (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 ∧ ∀ r : ℕ, rankGrowth f r ≤ g r) ↔
      ∃ p : ℤ → ℕ, Function.Injective p ∧ FourFree p ∧ ∀ x : ℤ, p x ≤ g x.natAbs := by
  constructor
  · rintro ⟨f, hno, hbd⟩
    refine ⟨f.symm, f.symm.injective, (fourFree_symm_iff f).mpr hno, fun x => ?_⟩
    have hx : -(x.natAbs : ℤ) ≤ x ∧ x ≤ (x.natAbs : ℤ) := by omega
    exact le_trans (le_rankGrowth_of_mem_Icc f hx) (hbd x.natAbs)
  · rintro ⟨p, hp, hfree, hbd⟩
    exact gap_collapse_rankGrowth hp hfree hg hbd

end Erdos195
