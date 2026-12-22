module

public import Erdos195.Statement
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — Foundational Theory, Equivalences, Lower Bound (`k ≥ 3`), and Interfaces

This module establishes the core baseline infrastructure for Erdős Problem #195 that downstream
proofs and explorations can import directly:

1. **Exact Index / Difference Equivalences**:
   - `list_isAPOfLength_iff_forward`: Over `ℤ`, DeepMind's `List.IsAPOfLength` simplifies to a
     forward progression `a, a + d, ..., a + (k - 1) * d` (`d : ℤ`).
   - `hasMonotoneAP_iff_strictMono_int`: `HasMonotoneAP f k` iff there exist `StrictMono` indices
     `idx : Fin k → ℕ` and `a d : ℤ` with `f (idx j) = a + j * d`.
   - `hasMonotoneAP_iff_strictMono_ne_zero`: For injective `f : ℕ → ℤ` and `2 ≤ k`, `d ≠ 0` is
     automatic.
   - `hasMonotoneAP_equiv_iff_rank`: For `f : ℕ ≃ ℤ` and `2 ≤ k`, characterization directly via
     the rank function `f.symm : ℤ → ℕ`.
   - Explicit specializations `hasMonotoneAP_three_iff`, `hasMonotoneAP_four_iff`,
     `hasMonotoneAP_five_iff`, and `FourFree` / `fourFree_symm_iff`.
2. **Monotonicity in `k`** (`HasMonotoneAP.mono_le`, `HasMonotoneAP.of_succ`,
   `erdos195Set_downward_closed`).
3. **Symmetry & Coset Invariances**:
   - Sign flip (`hasMonotoneAP_neg_iff`), translation (`hasMonotoneAP_add_const_iff`), nonzero
     scaling (`hasMonotoneAP_mul_const_iff`), subsequence inheritance (`HasMonotoneAP.comp_strictMono`).
   - **Injective Ranking Compression** (`exists_equiv_avoiding_iff_exists_injective_rank`):
     avoiding monotone `k`-APs (`k ≥ 2`) in a bijection `ℕ ≃ ℤ` is equivalent to avoiding them
     in an injective ranking `p : ℤ → ℕ` (compressed via `Nat.nth`).
   - **Coset Restriction Invariance** (`exists_equiv_avoiding_of_coset`): restricting a
     `k`-AP-free bijection `ℕ ≃ ℤ` to any infinite arithmetic progression `mℤ + r` (`m ≠ 0`)
     yields another `k`-AP-free bijection `ℕ ≃ ℤ`.
4. **Elementary Lower Bound (`k ≥ 3`)**:
   - `unavoidable_three`: Every bijection `f : ℕ ≃ ℤ` contains a monotone 3-term AP.
   - `three_mem_erdos195Set`: `3 ∈ Erdos195Set`.
5. **Recent 2026 Structural Interfaces**:
   - **Márquez's Two-Ray Decomposition** (`Ray`, `Clean`, `Ahead`, `NoCross`,
     `noCross_of_fourFree_equiv`): positive ray `A x = f.symm x` and negative ray
     `B y = f.symm (-1 - y)` are injective, `Clean`, and satisfy `NoCross A B`.
   - **Martini's Rank-Growth Function** (`rankGrowth f r = max_{x ∈ [-r, r]} f.symm x`) and
     foundational bounds (`rankGrowth_mono`, `le_rankGrowth_of_abs_le`, `two_mul_le_rankGrowth`).
-/

@[expose] public section

namespace Erdos195

/-! ## Section 1: Equivalences with Explicit Indices, Differences, and Rankings -/

/-- Over `ℤ`, a list is a `k`-term AP (in either forward or reverse order) iff it is a forward
progression `a, a + d, ..., a + (k - 1) * d` for some `a d : ℤ`. -/
theorem list_isAPOfLength_iff_forward {s : List ℤ} {k : ℕ} :
    s.IsAPOfLength k ↔ ∃ a d : ℤ, s = (List.range k).map (fun n : ℕ => a + (n : ℤ) * d) := by
  constructor
  · rintro ⟨a, d, h | h⟩
    · refine ⟨a, d, ?_⟩
      simpa [nsmul_eq_mul] using h
    · refine ⟨a + ((k - 1 : ℕ) : ℤ) * d, -d, ?_⟩
      rw [h]
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.length_map, List.length_reverse, List.length_range] at hi₁
        simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, nsmul_eq_mul]
        have hi_le : i ≤ k - 1 := by omega
        have hsub : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) :=
          Nat.cast_sub hi_le
        have hidx : k - 1 - i = (List.range k).length - 1 - i := by simp
        rw [← hidx, hsub]
        ring
  · rintro ⟨a, d, hs⟩
    refine ⟨a, d, Or.inl ?_⟩
    simpa [nsmul_eq_mul] using hs

/-- Characterization of `HasMonotoneAP f k` for `f : ℕ → ℤ` in terms of a strictly increasing
tuple of indices `idx : Fin k → ℕ` and integers `a, d : ℤ`. -/
theorem hasMonotoneAP_iff_strictMono_int {f : ℕ → ℤ} {k : ℕ} :
    HasMonotoneAP f k ↔
      ∃ (idx : Fin k → ℕ) (a d : ℤ),
        StrictMono idx ∧ ∀ j : Fin k, f (idx j) = a + (j.1 : ℤ) * d := by
  constructor
  · rintro ⟨l, hAP, hpw⟩
    obtain ⟨a, d, hmap⟩ := list_isAPOfLength_iff_forward.mp hAP
    have hlen : l.length = k := by
      have := congrArg List.length hmap
      simpa using this
    refine ⟨fun j => l[j.1]'(by omega), a, d, ?_, ?_⟩
    · intro i j hij
      exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1 (by omega) (by omega) hij
    · intro j
      have hget := congrArg (fun xs => xs[j.1]?) hmap
      simp only [List.getElem?_eq_getElem (by simp [hlen, j.2] : j.1 < (l.map f).length),
        List.getElem?_eq_getElem (by simp [j.2] : j.1 < ((List.range k).map (fun n : ℕ => a + (n : ℤ) * d)).length),
        List.getElem_map, List.getElem_range, Option.some.injEq] at hget
      exact hget
  · rintro ⟨idx, a, d, hmono, hf⟩
    refine ⟨List.ofFn idx, ?_, ?_⟩
    · apply list_isAPOfLength_iff_forward.mpr
      refine ⟨a, d, ?_⟩
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.length_map, List.length_ofFn] at hi₁
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
        exact hf ⟨i, hi₁⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact hmono (show (⟨i, hi⟩ : Fin k) < ⟨j, hj⟩ from hij)

/-- For an injective sequence `f : ℕ → ℤ` and `k ≥ 2`, the common difference `d` of any monotone
`k`-AP is automatically nonzero. -/
theorem hasMonotoneAP_iff_strictMono_ne_zero {f : ℕ → ℤ} (hf_inj : Function.Injective f)
    {k : ℕ} (hk : 2 ≤ k) :
    HasMonotoneAP f k ↔
      ∃ (idx : Fin k → ℕ) (a d : ℤ),
        d ≠ 0 ∧ StrictMono idx ∧ ∀ j : Fin k, f (idx j) = a + (j.1 : ℤ) * d := by
  rw [hasMonotoneAP_iff_strictMono_int]
  constructor
  · rintro ⟨idx, a, d, hmono, hf⟩
    refine ⟨idx, a, d, ?_, hmono, hf⟩
    intro hd
    have h01 : idx ⟨0, by omega⟩ < idx ⟨1, by omega⟩ :=
      hmono (show (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ from Nat.zero_lt_one)
    have h0 := hf ⟨0, by omega⟩
    have h1 := hf ⟨1, by omega⟩
    simp only [hd, mul_zero, add_zero] at h0 h1
    have heq : idx ⟨0, by omega⟩ = idx ⟨1, by omega⟩ := hf_inj (h0.trans h1.symm)
    omega
  · rintro ⟨idx, a, d, _, hmono, hf⟩
    exact ⟨idx, a, d, hmono, hf⟩

/-- Any function `f : ℕ → ℤ` trivially contains monotone APs of length `0` and `1`. -/
theorem hasMonotoneAP_zero (f : ℕ → ℤ) : HasMonotoneAP f 0 := by
  rw [hasMonotoneAP_iff_strictMono_int]
  exact ⟨Fin.elim0, 0, 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

theorem hasMonotoneAP_one (f : ℕ → ℤ) : HasMonotoneAP f 1 := by
  rw [hasMonotoneAP_iff_strictMono_int]
  refine ⟨fun _ => 0, f 0, 0, ?_, ?_⟩
  · intro i j hij
    omega
  · intro j
    simp

/-- Rank-function characterization of `HasMonotoneAP f k` for a bijection `f : ℕ ≃ ℤ` (`k ≥ 2`). -/
theorem hasMonotoneAP_equiv_iff_rank (f : ℕ ≃ ℤ) {k : ℕ} (hk : 2 ≤ k) :
    HasMonotoneAP f k ↔
      ∃ a d : ℤ, d ≠ 0 ∧
        ∀ j : ℕ, j + 1 < k →
          f.symm (a + (j : ℤ) * d) < f.symm (a + ((j + 1 : ℕ) : ℤ) * d) := by
  rw [hasMonotoneAP_iff_strictMono_ne_zero f.injective hk]
  constructor
  · rintro ⟨idx, a, d, hd, hmono, hf⟩
    refine ⟨a, d, hd, fun j hj => ?_⟩
    have h1 : f.symm (a + (j : ℤ) * d) = idx ⟨j, by omega⟩ := by
      rw [← hf ⟨j, by omega⟩, Equiv.symm_apply_apply]
    have h2 : f.symm (a + ((j + 1 : ℕ) : ℤ) * d) = idx ⟨j + 1, hj⟩ := by
      rw [← hf ⟨j + 1, hj⟩, Equiv.symm_apply_apply]
    rw [h1, h2]
    exact hmono (show (⟨j, by omega⟩ : Fin k) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
  · rintro ⟨a, d, hd, hstep⟩
    refine ⟨fun j => f.symm (a + (j.1 : ℤ) * d), a, d, hd, ?_, fun j => f.apply_symm_apply _⟩
    have hlt : ∀ {i j : ℕ}, i < j → j < k →
        f.symm (a + (i : ℤ) * d) < f.symm (a + (j : ℤ) * d) := by
      intro i j hij hj
      induction j with
      | zero => omega
      | succ n ih =>
        by_cases hin : i = n
        · subst hin
          exact hstep i hj
        · have hin' : i < n := by omega
          exact (ih hin' (by omega)).trans (hstep n hj)
    intro i j hij
    exact hlt hij j.2

/-- Concrete 3-term specialization for bijections `f : ℕ ≃ ℤ`. -/
theorem hasMonotoneAP_three_iff (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 3 ↔
      ∃ a d : ℤ, d ≠ 0 ∧
        f.symm a < f.symm (a + d) ∧ f.symm (a + d) < f.symm (a + 2 * d) := by
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  constructor
  · rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
      show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num] at h0 h1
    exact ⟨a, d, hd, h0, h1⟩
  · rintro ⟨a, d, hd, h0, h1⟩
    refine ⟨a, d, hd, fun j hj => ?_⟩
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · simpa using h0
    · simpa [show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num] using h1

/-- Concrete 4-term specialization for bijections `f : ℕ ≃ ℤ`. -/
theorem hasMonotoneAP_four_iff (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 4 ↔
      ∃ a d : ℤ, d ≠ 0 ∧
        f.symm a < f.symm (a + d) ∧
        f.symm (a + d) < f.symm (a + 2 * d) ∧
        f.symm (a + 2 * d) < f.symm (a + 3 * d) := by
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  constructor
  · rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
      show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num,
      show ((2 + 1 : ℕ) : ℤ) = 3 by norm_num] at h0 h1 h2
    exact ⟨a, d, hd, h0, h1, h2⟩
  · rintro ⟨a, d, hd, h0, h1, h2⟩
    refine ⟨a, d, hd, fun j hj => ?_⟩
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj' with rfl | rfl | rfl
    · simpa using h0
    · simpa [show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num] using h1
    · simpa [show ((2 + 1 : ℕ) : ℤ) = 3 by norm_num] using h2

/-- Concrete 5-term specialization for bijections `f : ℕ ≃ ℤ`. -/
theorem hasMonotoneAP_five_iff (f : ℕ ≃ ℤ) :
    HasMonotoneAP f 5 ↔
      ∃ a d : ℤ, d ≠ 0 ∧
        f.symm a < f.symm (a + d) ∧
        f.symm (a + d) < f.symm (a + 2 * d) ∧
        f.symm (a + 2 * d) < f.symm (a + 3 * d) ∧
        f.symm (a + 3 * d) < f.symm (a + 4 * d) := by
  rw [hasMonotoneAP_equiv_iff_rank f (by omega)]
  constructor
  · rintro ⟨a, d, hd, h⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    have h3 := h 3 (by omega)
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
      show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num,
      show ((2 + 1 : ℕ) : ℤ) = 3 by norm_num,
      show ((3 + 1 : ℕ) : ℤ) = 4 by norm_num] at h0 h1 h2 h3
    exact ⟨a, d, hd, h0, h1, h2, h3⟩
  · rintro ⟨a, d, hd, h0, h1, h2, h3⟩
    refine ⟨a, d, hd, fun j hj => ?_⟩
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl | rfl | rfl | rfl
    · simpa using h0
    · simpa [show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num] using h1
    · simpa [show ((2 + 1 : ℕ) : ℤ) = 3 by norm_num] using h2
    · simpa [show ((3 + 1 : ℕ) : ℤ) = 4 by norm_num] using h3

/-- Four-AP avoidance predicate on a ranking `p : ℤ → ℕ`: no two integers `a, b` satisfy
`p a < p b < p (2*b - a) < p (3*b - 2*a)` (note `p a < p b` automatically implies `a ≠ b`). -/
def FourFree (p : ℤ → ℕ) : Prop :=
  ∀ a b : ℤ, p a < p b → p b < p (2 * b - a) → p (2 * b - a) < p (3 * b - 2 * a) → False

/-- Exact equivalence between `FourFree f.symm` and `¬ HasMonotoneAP f 4`. -/
theorem fourFree_symm_iff (f : ℕ ≃ ℤ) :
    FourFree f.symm ↔ ¬ HasMonotoneAP f 4 := by
  rw [hasMonotoneAP_four_iff]
  constructor
  · rintro hfree ⟨a, d, _, h0, h1, h2⟩
    have h2b : 2 * (a + d) - a = a + 2 * d := by ring
    have h3b : 3 * (a + d) - 2 * a = a + 3 * d := by ring
    exact hfree a (a + d) h0 (by rwa [h2b]) (by rwa [h2b, h3b])
  · intro hno a b h0 h1 h2
    have hne : b - a ≠ 0 := by
      intro h
      have hab : a = b := by omega
      subst hab
      exact lt_irrefl _ h0
    refine hno ⟨a, b - a, hne, ?_, ?_, ?_⟩
    · simpa [add_sub_cancel] using h0
    · have : a + 2 * (b - a) = 2 * b - a := by ring
      simpa [add_sub_cancel, this] using h1
    · have h2' : a + 2 * (b - a) = 2 * b - a := by ring
      have h3' : a + 3 * (b - a) = 3 * b - 2 * a := by ring
      simpa [h2', h3'] using h2

/-! ## Section 2: Monotonicity in `k` -/

/-- If `f : ℕ → ℤ` contains a monotone `k`-AP and `m ≤ k`, then `f` contains a monotone `m`-AP. -/
theorem hasMonotoneAP_mono_le {f : ℕ → ℤ} {m k : ℕ} (hmk : m ≤ k) (h : HasMonotoneAP f k) :
    HasMonotoneAP f m := by
  rw [hasMonotoneAP_iff_strictMono_int] at h ⊢
  obtain ⟨idx, a, d, hmono, hf⟩ := h
  refine ⟨fun j => idx ⟨j.1, by omega⟩, a, d, ?_, fun j => hf ⟨j.1, by omega⟩⟩
  intro i j hij
  exact hmono (show (⟨i.1, by omega⟩ : Fin k) < ⟨j.1, by omega⟩ from hij)

/-- Monotonicity step: a monotone `(k + 1)`-AP contains a monotone `k`-AP. -/
theorem hasMonotoneAP_of_succ {f : ℕ → ℤ} {k : ℕ} (h : HasMonotoneAP f (k + 1)) :
    HasMonotoneAP f k :=
  hasMonotoneAP_mono_le (Nat.le_succ k) h

/-- `Erdos195Set` is downward-closed. -/
theorem erdos195Set_downward_closed {m k : ℕ} (hmk : m ≤ k) (hk : k ∈ Erdos195Set) :
    m ∈ Erdos195Set :=
  fun f => hasMonotoneAP_mono_le hmk (hk f)

/-! ## Section 3: Symmetry Invariances, Subsequence Inheritance, and Ranking Compression -/

/-- Sign-flip invariance: `f ↦ -f` preserves `HasMonotoneAP · k`. -/
theorem hasMonotoneAP_neg_iff (f : ℕ → ℤ) (k : ℕ) :
    HasMonotoneAP (fun n => -f n) k ↔ HasMonotoneAP f k := by
  simp only [hasMonotoneAP_iff_strictMono_int]
  constructor
  · rintro ⟨idx, a, d, hmono, hf⟩
    refine ⟨idx, -a, -d, hmono, fun j => ?_⟩
    have hj := hf j
    linarith
  · rintro ⟨idx, a, d, hmono, hf⟩
    refine ⟨idx, -a, -d, hmono, fun j => ?_⟩
    have hj := hf j
    linarith

/-- Translation invariance: `f ↦ f + c` preserves `HasMonotoneAP · k`. -/
theorem hasMonotoneAP_add_const_iff (f : ℕ → ℤ) (c : ℤ) (k : ℕ) :
    HasMonotoneAP (fun n => f n + c) k ↔ HasMonotoneAP f k := by
  simp only [hasMonotoneAP_iff_strictMono_int]
  constructor
  · rintro ⟨idx, a, d, hmono, hf⟩
    refine ⟨idx, a - c, d, hmono, fun j => ?_⟩
    have hj := hf j
    linarith
  · rintro ⟨idx, a, d, hmono, hf⟩
    refine ⟨idx, a + c, d, hmono, fun j => ?_⟩
    have hj := hf j
    linarith

/-- Nonzero scaling invariance: for `m ≠ 0`, `f ↦ m * f` preserves `HasMonotoneAP · k`. -/
theorem hasMonotoneAP_mul_const_iff (f : ℕ → ℤ) {m : ℤ} (hm : m ≠ 0) (k : ℕ) :
    HasMonotoneAP (fun n => m * f n) k ↔ HasMonotoneAP f k := by
  by_cases hk : k < 2
  · have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · simp [hasMonotoneAP_zero]
    · simp [hasMonotoneAP_one]
  · simp only [hasMonotoneAP_iff_strictMono_int]
    constructor
    · rintro ⟨idx, a, d, hmono, hf⟩
      refine ⟨idx, f (idx ⟨0, by omega⟩), f (idx ⟨1, by omega⟩) - f (idx ⟨0, by omega⟩), hmono,
        fun j => ?_⟩
      have h0 : m * f (idx ⟨0, by omega⟩) = a := by
        simpa using hf ⟨0, by omega⟩
      have h1 : m * f (idx ⟨1, by omega⟩) = a + d := by
        simpa using hf ⟨1, by omega⟩
      have hd : d = m * f (idx ⟨1, by omega⟩) - m * f (idx ⟨0, by omega⟩) := by linarith
      have hj := hf j
      have hmul : m * f (idx j) =
          m * (f (idx ⟨0, by omega⟩) + (j.1 : ℤ) * (f (idx ⟨1, by omega⟩) - f (idx ⟨0, by omega⟩))) := by
        calc m * f (idx j)
            = a + (j.1 : ℤ) * d := hj
          _ = m * f (idx ⟨0, by omega⟩) +
              (j.1 : ℤ) * (m * f (idx ⟨1, by omega⟩) - m * f (idx ⟨0, by omega⟩)) := by
                rw [← h0, hd]
          _ = m * (f (idx ⟨0, by omega⟩) +
              (j.1 : ℤ) * (f (idx ⟨1, by omega⟩) - f (idx ⟨0, by omega⟩))) := by ring
      exact mul_left_cancel₀ hm hmul
    · rintro ⟨idx, a, d, hmono, hf⟩
      refine ⟨idx, m * a, m * d, hmono, fun j => ?_⟩
      rw [hf j]
      ring

/-- Subsequence inheritance: if a strictly increasing subsequence `f ∘ g` has a monotone `k`-AP,
then `f` has a monotone `k`-AP. -/
theorem HasMonotoneAP.comp_strictMono {f : ℕ → ℤ} {g : ℕ → ℕ} {k : ℕ}
    (hg : StrictMono g) (h : HasMonotoneAP (f ∘ g) k) : HasMonotoneAP f k := by
  rw [hasMonotoneAP_iff_strictMono_int] at h ⊢
  obtain ⟨idx, a, d, hmono, hf⟩ := h
  exact ⟨g ∘ idx, a, d, hg.comp hmono, hf⟩

/-- Bijection-level sign-flip invariance. -/
theorem hasMonotoneAP_equiv_neg_iff (f : ℕ ≃ ℤ) (k : ℕ) :
    HasMonotoneAP (f.trans (Equiv.neg ℤ)) k ↔ HasMonotoneAP f k :=
  hasMonotoneAP_neg_iff f k

/-- Bijection-level translation invariance. -/
theorem hasMonotoneAP_equiv_addRight_iff (f : ℕ ≃ ℤ) (c : ℤ) (k : ℕ) :
    HasMonotoneAP (f.trans (Equiv.addRight c)) k ↔ HasMonotoneAP f k :=
  hasMonotoneAP_add_const_iff f c k

/-- **Order Compression Lemma**: Any injective ranking `p : ℤ → ℕ` can be compressed via
`Nat.nth` into a bijection `f : ℕ ≃ ℤ` inducing the exact same strict order on `ℤ`. -/
theorem exists_equiv_order_iso_of_injective (p : ℤ → ℕ) (hp : Function.Injective p) :
    ∃ f : ℕ ≃ ℤ, ∀ x y : ℤ, f.symm x < f.symm y ↔ p x < p y := by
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
  refine ⟨f, fun x y => ?_⟩
  have hpx : p x = Nat.nth (· ∈ S) (f.symm x) := by
    have h1 : fwd (f.symm x) = x := f.apply_symm_apply x
    conv_lhs => rw [← h1]
    exact hfwd_spec (f.symm x)
  have hpy : p y = Nat.nth (· ∈ S) (f.symm y) := by
    have h1 : fwd (f.symm y) = y := f.apply_symm_apply y
    conv_lhs => rw [← h1]
    exact hfwd_spec (f.symm y)
  rw [hpx, hpy]
  exact hnth_mono.lt_iff_lt.symm

/-- **Injective Ranking Compression Theorem**: For every `k ≥ 2`, there exists a bijection
`f : ℕ ≃ ℤ` avoiding monotone `k`-APs iff there exists an injective ranking `p : ℤ → ℕ`
avoiding strictly increasing `k`-APs. -/
theorem exists_equiv_avoiding_iff_exists_injective_rank {k : ℕ} (hk : 2 ≤ k) :
    (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f k) ↔
      ∃ p : ℤ → ℕ, Function.Injective p ∧
        ¬ ∃ a d : ℤ, d ≠ 0 ∧
          ∀ j : ℕ, j + 1 < k →
            p (a + (j : ℤ) * d) < p (a + ((j + 1 : ℕ) : ℤ) * d) := by
  constructor
  · rintro ⟨f, hno⟩
    refine ⟨f.symm, f.symm.injective, ?_⟩
    rwa [← hasMonotoneAP_equiv_iff_rank f hk]
  · rintro ⟨p, hp, hno⟩
    obtain ⟨f, hiso⟩ := exists_equiv_order_iso_of_injective p hp
    refine ⟨f, ?_⟩
    rw [hasMonotoneAP_equiv_iff_rank f hk]
    rintro ⟨a, d, hd, hstep⟩
    exact hno ⟨a, d, hd, fun j hj => (hiso _ _).mp (hstep j hj)⟩

/-- Specialization of ranking compression to `k = 4` (`FourFree` equivalence). -/
theorem exists_equiv_avoiding_four_iff :
    (∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4) ↔
      ∃ p : ℤ → ℕ, Function.Injective p ∧ FourFree p := by
  constructor
  · rintro ⟨f, hno⟩
    exact ⟨f.symm, f.symm.injective, (fourFree_symm_iff f).mpr hno⟩
  · rintro ⟨p, hp, hfree⟩
    obtain ⟨f, hiso⟩ := exists_equiv_order_iso_of_injective p hp
    refine ⟨f, (fourFree_symm_iff f).mp ?_⟩
    intro a b h0 h1 h2
    exact hfree a b ((hiso _ _).mp h0) ((hiso _ _).mp h1) ((hiso _ _).mp h2)

/-- **Coset Restriction Invariance**: If a bijection `f : ℕ ≃ ℤ` avoids monotone `k`-APs (`k ≥ 2`),
then restricting its order to any arithmetic progression `mℤ + r` (`m ≠ 0`) produces a bijection
`g : ℕ ≃ ℤ` that also avoids monotone `k`-APs (and preserves relative order on the coset). -/
theorem exists_equiv_avoiding_of_coset {f : ℕ ≃ ℤ} {k : ℕ} (hk : 2 ≤ k)
    (hno : ¬ HasMonotoneAP f k) {m : ℤ} (hm : m ≠ 0) (r : ℤ) :
    ∃ g : ℕ ≃ ℤ, ¬ HasMonotoneAP g k ∧
      ∀ x y : ℤ, g.symm x < g.symm y ↔ f.symm (m * x + r) < f.symm (m * y + r) := by
  let p : ℤ → ℕ := fun x => f.symm (m * x + r)
  have hp : Function.Injective p := by
    intro x y hxy
    have h1 : m * x + r = m * y + r := f.symm.injective hxy
    exact mul_left_cancel₀ hm (add_right_cancel h1)
  obtain ⟨g, hiso⟩ := exists_equiv_order_iso_of_injective p hp
  refine ⟨g, ?_, hiso⟩
  rw [hasMonotoneAP_equiv_iff_rank g hk]
  rintro ⟨a, d, hd, hstep⟩
  apply hno
  rw [hasMonotoneAP_equiv_iff_rank f hk]
  refine ⟨m * a + r, m * d, mul_ne_zero hm hd, fun j hj => ?_⟩
  have hlt := (hiso (a + (j : ℤ) * d) (a + ((j + 1 : ℕ) : ℤ) * d)).mp (hstep j hj)
  have hL : m * (a + (j : ℤ) * d) + r = (m * a + r) + (j : ℤ) * (m * d) := by ring
  have hR : m * (a + ((j + 1 : ℕ) : ℤ) * d) + r =
      (m * a + r) + ((j + 1 : ℕ) : ℤ) * (m * d) := by ring
  dsimp only [p] at hlt
  rw [hL, hR] at hlt
  exact hlt

/-! ## Section 4: Elementary Lower Bound (`k ≥ 3`) -/

/-- **Unavoidability of Monotone 3-APs**: Every bijection `f : ℕ ≃ ℤ` contains a monotone
3-term arithmetic progression.

Proof: let `a = f 0`, `b = f 1`, `d = b - a ≠ 0`, and `c = 2*b - a = a + 2*d`.
Since `c ≠ a = f 0` and `c ≠ b = f 1`, the index `m = f.symm c` satisfies `0 < 1 < m`,
giving the monotone 3-AP `(f 0, f 1, f m) = (a, a + d, a + 2*d)`. -/
theorem unavoidable_three (f : ℕ ≃ ℤ) : HasMonotoneAP f 3 := by
  rw [hasMonotoneAP_three_iff]
  let a : ℤ := f 0
  let b : ℤ := f 1
  have hab : a ≠ b := fun h => absurd (f.injective h) (by decide)
  refine ⟨a, b - a, sub_ne_zero.mpr hab.symm, ?_, ?_⟩
  · have h0 : f.symm a = 0 := f.symm_apply_apply 0
    have h1 : f.symm (a + (b - a)) = 1 := by
      have : a + (b - a) = b := by ring
      rw [this]
      exact f.symm_apply_apply 1
    omega
  · have h1 : f.symm (a + (b - a)) = 1 := by
      have : a + (b - a) = b := by ring
      rw [this]
      exact f.symm_apply_apply 1
    have hne0 : f.symm (a + 2 * (b - a)) ≠ 0 := by
      intro h
      have hc : a + 2 * (b - a) = a := by
        simpa [a] using congrArg f h
      exact hab (by omega)
    have hne1 : f.symm (a + 2 * (b - a)) ≠ 1 := by
      intro h
      have hc : a + 2 * (b - a) = b := by
        simpa [b] using congrArg f h
      exact hab (by omega)
    omega

/-- `3` belongs to DeepMind's `Erdos195Set`. -/
theorem three_mem_erdos195Set : 3 ∈ Erdos195Set :=
  unavoidable_three

/-! ## Section 5: Márquez's Two-Ray `NoCross` Interface & Martini's Rank-Growth Function -/

/-- A ray ranking `ℕ → ℕ` (representing the positive ray `x ↦ f.symm x` on `ℤ≥0` or the negative
ray `y ↦ f.symm (-1 - y)` on `ℤ<0`, following Ledesma Márquez 2026). -/
abbrev Ray : Type := ℕ → ℕ

/-- Internal monotone 4-AP avoidance on a single ray `A : ℕ → ℕ`. -/
def Clean (A : Ray) : Prop :=
  ∀ a d : ℕ, 0 < d →
    ¬ (A a < A (a + d) ∧ A (a + d) < A (a + 2 * d) ∧ A (a + 2 * d) < A (a + 3 * d)) ∧
    ¬ (A (a + 3 * d) < A (a + 2 * d) ∧ A (a + 2 * d) < A (a + d) ∧ A (a + d) < A a)

/-- Mixed-sign 4-AP forcing relation `Ahead A B x y` (with boundary-crossing step `h = x + y + 1`):
one of the three mixed-sign 4-AP patterns `(1+3)`, `(2+2)`, `(3+1)` forces `+x` to precede `-1-y`
in any merged 4-AP-free ordering of `ℤ`. -/
def Ahead (A B : Ray) (x y : ℕ) : Prop :=
  let h := x + y + 1
  (A x < A (x + h) ∧ A (x + h) < A (x + 2 * h)) ∨
  (B (y + h) < B y ∧ A x < A (x + h)) ∨
  (B (y + 2 * h) < B (y + h) ∧ B (y + h) < B y)

/-- Márquez's crossing-free rectangle condition between two rays `A, B : ℕ → ℕ`: no quadruple
`(x, x', y, y')` satisfies `A x ≤ A x'`, `B y ≤ B y'`, `Ahead A B x' y`, and `Ahead B A y' x`. -/
def NoCross (A B : Ray) : Prop :=
  ∀ x x' y y' : ℕ, A x ≤ A x' → B y ≤ B y' → Ahead A B x' y → Ahead B A y' x → False

/-- Positive ray extracted from a bijection `f : ℕ ≃ ℤ`. -/
def posRay (f : ℕ ≃ ℤ) : Ray := fun x => f.symm (x : ℤ)

/-- Negative ray extracted from a bijection `f : ℕ ≃ ℤ` (`y ↦ -1 - y`). -/
def negRay (f : ℕ ≃ ℤ) : Ray := fun y => f.symm (-1 - (y : ℤ))

/-- Necessity direction of Márquez's two-ray decomposition: any 4-AP-free bijection `f : ℕ ≃ ℤ`
induces injective, `Clean` positive and negative rays satisfying `NoCross`. -/
theorem twoRay_of_fourFree (f : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP f 4) :
    Function.Injective (posRay f) ∧ Function.Injective (negRay f) ∧
    Clean (posRay f) ∧ Clean (negRay f) ∧ NoCross (posRay f) (negRay f) := by
  have hfree : FourFree f.symm := (fourFree_symm_iff f).mpr hno
  have hpos_inj : Function.Injective (posRay f) := by
    intro x₁ x₂ h
    exact Int.ofNat.inj (f.symm.injective h)
  have hneg_inj : Function.Injective (negRay f) := by
    intro y₁ y₂ h
    have h1 := f.symm.injective h
    omega
  have hpos_clean : Clean (posRay f) := by
    intro a d _
    constructor
    · rintro ⟨h1, h2, h3⟩
      have ha1 : (a : ℤ) + (d : ℤ) = ((a + d : ℕ) : ℤ) := by push_cast; ring
      have ha2 : 2 * ((a + d : ℕ) : ℤ) - (a : ℤ) = ((a + 2 * d : ℕ) : ℤ) := by push_cast; ring
      have ha3 : 3 * ((a + d : ℕ) : ℤ) - 2 * (a : ℤ) = ((a + 3 * d : ℕ) : ℤ) := by push_cast; ring
      exact hfree (a : ℤ) ((a + d : ℕ) : ℤ) h1 (by rwa [ha2]) (by rwa [ha2, ha3])
    · rintro ⟨h1, h2, h3⟩
      have ha2 : 2 * ((a + 2 * d : ℕ) : ℤ) - ((a + 3 * d : ℕ) : ℤ) = ((a + d : ℕ) : ℤ) := by
        push_cast; ring
      have ha3 : 3 * ((a + 2 * d : ℕ) : ℤ) - 2 * ((a + 3 * d : ℕ) : ℤ) = (a : ℤ) := by
        push_cast; ring
      exact hfree ((a + 3 * d : ℕ) : ℤ) ((a + 2 * d : ℕ) : ℤ) h1
        (by rwa [ha2]) (by rwa [ha2, ha3])
  have hneg_clean : Clean (negRay f) := by
    intro a d _
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hb2 : 2 * (-1 - ((a + d : ℕ) : ℤ)) - (-1 - (a : ℤ)) = -1 - ((a + 2 * d : ℕ) : ℤ) := by
        push_cast; ring
      have hb3 : 3 * (-1 - ((a + d : ℕ) : ℤ)) - 2 * (-1 - (a : ℤ)) = -1 - ((a + 3 * d : ℕ) : ℤ) := by
        push_cast; ring
      exact hfree (-1 - (a : ℤ)) (-1 - ((a + d : ℕ) : ℤ)) h1
        (by rwa [hb2]) (by rwa [hb2, hb3])
    · rintro ⟨h1, h2, h3⟩
      have hb2 : 2 * (-1 - ((a + 2 * d : ℕ) : ℤ)) - (-1 - ((a + 3 * d : ℕ) : ℤ)) =
          -1 - ((a + d : ℕ) : ℤ) := by push_cast; ring
      have hb3 : 3 * (-1 - ((a + 2 * d : ℕ) : ℤ)) - 2 * (-1 - ((a + 3 * d : ℕ) : ℤ)) =
          -1 - (a : ℤ) := by push_cast; ring
      exact hfree (-1 - ((a + 3 * d : ℕ) : ℤ)) (-1 - ((a + 2 * d : ℕ) : ℤ)) h1
        (by rwa [hb2]) (by rwa [hb2, hb3])
  have hahead_pos : ∀ x y : ℕ, Ahead (posRay f) (negRay f) x y → posRay f x < negRay f y := by
    intro x y ha
    by_contra hle
    have hlt : negRay f y < posRay f x := by
      have hne : negRay f y ≠ posRay f x := by
        intro heq
        have := f.symm.injective heq
        omega
      omega
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e2 : 2 * (x : ℤ) - (-1 - (y : ℤ)) = ((x + (x + y + 1) : ℕ) : ℤ) := by push_cast; ring
      have e3 : 3 * (x : ℤ) - 2 * (-1 - (y : ℤ)) = ((x + 2 * (x + y + 1) : ℕ) : ℤ) := by
        push_cast; ring
      exact hfree (-1 - (y : ℤ)) (x : ℤ) hlt (by rwa [e2]) (by rwa [e2, e3])
    · have e2 : 2 * (-1 - (y : ℤ)) - (-1 - ((y + (x + y + 1) : ℕ) : ℤ)) = (x : ℤ) := by
        push_cast; ring
      have e3 : 3 * (-1 - (y : ℤ)) - 2 * (-1 - ((y + (x + y + 1) : ℕ) : ℤ)) =
          ((x + (x + y + 1) : ℕ) : ℤ) := by push_cast; ring
      exact hfree (-1 - ((y + (x + y + 1) : ℕ) : ℤ)) (-1 - (y : ℤ)) h1
        (by rwa [e2]) (by rwa [e2, e3])
    · have e2 : 2 * (-1 - ((y + (x + y + 1) : ℕ) : ℤ)) -
          (-1 - ((y + 2 * (x + y + 1) : ℕ) : ℤ)) = -1 - (y : ℤ) := by push_cast; ring
      have e3 : 3 * (-1 - ((y + (x + y + 1) : ℕ) : ℤ)) -
          2 * (-1 - ((y + 2 * (x + y + 1) : ℕ) : ℤ)) = (x : ℤ) := by push_cast; ring
      exact hfree (-1 - ((y + 2 * (x + y + 1) : ℕ) : ℤ))
        (-1 - ((y + (x + y + 1) : ℕ) : ℤ)) h1 (by rwa [e2]) (by rwa [e2, e3])
  have hahead_neg : ∀ y x : ℕ, Ahead (negRay f) (posRay f) y x → negRay f y < posRay f x := by
    intro y x ha
    by_contra hle
    have hlt : posRay f x < negRay f y := by
      have hne : posRay f x ≠ negRay f y := by
        intro heq
        have := f.symm.injective heq
        omega
      omega
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e2 : 2 * (-1 - (y : ℤ)) - (x : ℤ) = -1 - ((y + (y + x + 1) : ℕ) : ℤ) := by
        push_cast; ring
      have e3 : 3 * (-1 - (y : ℤ)) - 2 * (x : ℤ) = -1 - ((y + 2 * (y + x + 1) : ℕ) : ℤ) := by
        push_cast; ring
      exact hfree (x : ℤ) (-1 - (y : ℤ)) hlt (by rwa [e2]) (by rwa [e2, e3])
    · have e2 : 2 * (x : ℤ) - ((x + (y + x + 1) : ℕ) : ℤ) = -1 - (y : ℤ) := by
        push_cast; ring
      have e3 : 3 * (x : ℤ) - 2 * ((x + (y + x + 1) : ℕ) : ℤ) =
          -1 - ((y + (y + x + 1) : ℕ) : ℤ) := by push_cast; ring
      exact hfree ((x + (y + x + 1) : ℕ) : ℤ) (x : ℤ) h1 (by rwa [e2]) (by rwa [e2, e3])
    · have e2 : 2 * ((x + (y + x + 1) : ℕ) : ℤ) - ((x + 2 * (y + x + 1) : ℕ) : ℤ) =
          (x : ℤ) := by push_cast; ring
      have e3 : 3 * ((x + (y + x + 1) : ℕ) : ℤ) - 2 * ((x + 2 * (y + x + 1) : ℕ) : ℤ) =
          -1 - (y : ℤ) := by push_cast; ring
      exact hfree ((x + 2 * (y + x + 1) : ℕ) : ℤ) ((x + (y + x + 1) : ℕ) : ℤ) h1
        (by rwa [e2]) (by rwa [e2, e3])
  refine ⟨hpos_inj, hneg_inj, hpos_clean, hneg_clean, ?_⟩
  intro x x' y y' hx hy hxy hyx
  have h1 := hahead_pos x' y hxy
  have h2 := hahead_neg y' x hyx
  omega

/-- Martini's rank-growth function `T_f(r) = max_{x ∈ [-r, r]} f⁻¹(x)`. -/
def rankGrowth (f : ℕ ≃ ℤ) (r : ℕ) : ℕ :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).sup (fun x => f.symm x)

/-- Every integer `x` with `-r ≤ x ≤ r` has rank at most `rankGrowth f r`. -/
theorem le_rankGrowth_of_mem_Icc (f : ℕ ≃ ℤ) {r : ℕ} {x : ℤ}
    (hx : -(r : ℤ) ≤ x ∧ x ≤ (r : ℤ)) :
    f.symm x ≤ rankGrowth f r :=
  Finset.le_sup (f := fun z => f.symm z) (Finset.mem_Icc.mpr hx)

/-- `rankGrowth f` is monotone in `r`. -/
theorem rankGrowth_mono (f : ℕ ≃ ℤ) : Monotone (rankGrowth f) := by
  intro r₁ r₂ hr
  apply Finset.sup_mono
  intro x hx
  rw [Finset.mem_Icc] at hx ⊢
  omega

/-- Trivial pigeonhole lower bound: `2 * r ≤ rankGrowth f r` for every bijection `f : ℕ ≃ ℤ`. -/
theorem two_mul_le_rankGrowth (f : ℕ ≃ ℤ) (r : ℕ) : 2 * r ≤ rankGrowth f r := by
  let S : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hcardS : S.card = 2 * r + 1 := by
    simp only [S, Int.card_Icc]
    omega
  have hsub : S.image (fun x => f.symm x) ⊆ Finset.range (rankGrowth f r + 1) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_rankGrowth_of_mem_Icc f (Finset.mem_Icc.mp hx))
  have hcard_img : (S.image (fun x => f.symm x)).card = S.card :=
    Finset.card_image_of_injective S f.symm.injective
  have hle := Finset.card_le_card hsub
  rw [hcard_img, hcardS, Finset.card_range] at hle
  omega

end Erdos195
