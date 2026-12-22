module

public import Erdos273.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Erdős Problem #273 — Structural Laws & Elementary Obstruction Theorems

This module proves all 8 Tier-1 structural and obstruction theorems for Erdős Problem #273
(strict covering systems of `ℤ` with moduli `p - 1`, `p ≥ 5` prime), using purely elementary
algebraic, combinatorial, and finite-sum methods (zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `set_option` overrides):

1. **Mod-`r` Forbidden Residue Law** (`mod_prime_forbidden_residue`, `not_mod_three_eq_one`):
   For any prime `r` and `q : ℕ`, if `2 * q + 1` is prime and `r ∣ (2 * q + 1)`, then
   `2 * q + 1 = r` and `q = (r - 1) / 2`.
2. **Profinite Affine Automorphism Rigidity** (`profinite_affine_rigidity`,
   `no_reflection_symmetry`, `no_erdos273_reflection_symmetry`):
   Any `StrictCoveringSystem ℤ` invariant under `x ↦ u * x + b` (`u ≠ 1`) has a modulus
   `m ≤ |u - 1|`; hence no strict covering system with all moduli `≥ 3` (including every
   Erdős #273 solution and System O) can be reflection-invariant (`x ↦ b - x`).
3. **Exact Reciprocal-Sum & Parity Conservation Laws** (`covering_reciprocal_sum_ge_one`,
   `parity_conservation_ineq`, `parity_conservation_ge_three_fourths`,
   `parity_conservation_no_five_ge_one`):
   Every finite covering system of `ℤ` satisfies `∑ 1 / m_i ≥ 1`, and every Erdős #273 solution
   satisfies `2 * S_O + S_E_eff ≤ 2 * S_all`, forcing `∑_{p ≥ 7} 1 / (p - 1) ≥ 3 / 4`
   (equivalently `∑_{q ≥ 3} 1 / q ≥ 3 / 2`, or `≥ 1` resp. `≥ 2` if `p = 5` is absent).
4. **Unconditional Prime & Cardinality Bounds** (`erdos273_min_max_prime_71`,
   `erdos273_min_card_18`, `erdos273_no_five_min_max_prime_241`,
   `erdos273_no_five_min_card_50`):
   Every Erdős #273 solution has a prime `p ≥ 71` and at least `18` congruences (or `p ≥ 241`
   and at least `50` congruences if `p = 5` is omitted).
5. **5-Smooth Impossibility** (`no_erdos273_five_smooth`):
   No Erdős #273 solution has all `p_i - 1` being `5`-smooth (14 composite witnesses).
6. **Minimum Prime-Factor Support** (`omega_lcm_ge_four`):
   Every Erdős #273 solution has at least `4` distinct prime factors dividing `lcm_i (p_i - 1)`.
7. **Dirichlet `χ₃`-Character 3-Free Obstruction** (`three_free_omega_ge_eleven`):
   If `3 ∤ (p_i - 1)` for all congruences, then `lcm_i (p_i - 1)` has at least `11` distinct
   prime factors.
8. **Generalized Composite Leaf-Killing Disjointness** (`composite_kill_recover_K`,
   `composite_leaf_killing_disjoint`, `composite_leaf_kill_covers`):
   For `M ≥ 1` and `K ≥ 2`, `K = q / Nat.gcd q M` uniquely recovers `K`, so composite
   leaf-killing pools `P(M; K)` are pairwise disjoint across all `K ≥ 2`.
-/

@[expose] public section

namespace Erdos273

/-! ## Section 1: Mod-`r` Forbidden Residue Law -/

/-- **Mod-`r` Forbidden Residue Law**: If `r` and `2 * q + 1` are prime and `r ∣ (2 * q + 1)`,
then `2 * q + 1 = r` and `q = (r - 1) / 2`. -/
theorem mod_prime_forbidden_residue {r q : ℕ} (hr : r.Prime)
    (hp : (2 * q + 1).Prime) (hdvd : r ∣ (2 * q + 1)) :
    2 * q + 1 = r ∧ q = (r - 1) / 2 := by
  have heq : r = 2 * q + 1 := (Nat.prime_dvd_prime_iff_eq hr hp).mp hdvd
  exact ⟨heq.symm, by omega⟩

/-- Congruence form of `mod_prime_forbidden_residue`. -/
theorem mod_prime_forbidden_residue_modEq {r q : ℕ} (hr : r.Prime)
    (hp : (2 * q + 1).Prime) (hmod : 2 * q + 1 ≡ 0 [MOD r]) :
    2 * q + 1 = r ∧ q = (r - 1) / 2 :=
  mod_prime_forbidden_residue hr hp (Nat.dvd_of_mod_eq_zero hmod)

/-- For any `q ≥ 2` with `2 * q + 1` prime, `q % 3 ≠ 1` (since `q ≡ 1 (mod 3)` forces
`3 ∣ (2 * q + 1)`, hence `2 * q + 1 = 3`, `q = 1`). -/
theorem not_mod_three_eq_one {q : ℕ} (hq : 2 ≤ q) (hp : (2 * q + 1).Prime) :
    q % 3 ≠ 1 := by
  intro hmod
  have hdvd : 3 ∣ (2 * q + 1) := by omega
  have h := (mod_prime_forbidden_residue Nat.prime_three hp hdvd).1
  omega

/-! ## Section 2: Profinite Affine Automorphism Rigidity & Reflection Impossibility -/

/-- **Profinite Affine Automorphism Rigidity**: If a `StrictCoveringSystem ℤ` with moduli
`Ideal.span {(m i : ℤ)}` satisfies `(m i : ℤ) ∣ ((u - 1) * c.residue i + b)` for all `i`
with `u ≠ 1`, then some modulus satisfies `m i ≤ (u - 1).natAbs`. -/
theorem profinite_affine_rigidity (c : StrictCoveringSystem ℤ)
    (m : c.ι → ℕ) (hm : ∀ i, c.moduli i = Ideal.span {(m i : ℤ)})
    (u b : ℤ) (hu : u ≠ 1)
    (hfix : ∀ i, (m i : ℤ) ∣ ((u - 1) * c.residue i + b)) :
    ∃ i, m i ≤ (u - 1).natAbs := by
  set d : ℕ := (u - 1).natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hu)
  have hdZ_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  set y : ℤ := (b - 1) % (d : ℤ) + 1
  have hy_pos : (0 : ℤ) < y := by
    have h0 : 0 ≤ (b - 1) % (d : ℤ) := Int.emod_nonneg (b - 1) (ne_of_gt hdZ_pos)
    omega
  have hy_le : y ≤ (d : ℤ) := by
    have hlt : (b - 1) % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos (b - 1) hdZ_pos
    omega
  have hd_dvd : (d : ℤ) ∣ (y - b) := by
    refine ⟨-((b - 1) / (d : ℤ)), ?_⟩
    have hdiv := Int.mul_ediv_add_emod (b - 1) (d : ℤ)
    dsimp only [y]
    linarith
  have hu1_dvd : (u - 1) ∣ (y - b) := by
    rcases Int.natAbs_eq (u - 1) with heq | heq
    · rw [heq]; exact hd_dvd
    · obtain ⟨t, ht⟩ := hd_dvd
      refine ⟨-t, ?_⟩
      have hneg : u - 1 = -(d : ℤ) := by omega
      rw [hneg]
      linarith
  obtain ⟨x, hx⟩ := hu1_dvd
  have hcov : x ∈ ⋃ i, c.coset i := by
    rw [c.iUnion_cosets]
    exact Set.mem_univ x
  rw [Set.mem_iUnion] at hcov
  obtain ⟨i, hi⟩ := hcov
  have hmi_dvd_x : (m i : ℤ) ∣ (x - c.residue i) := by
    rw [CoveringSystem.coset, hm i] at hi
    exact (mem_coset_ideal_span_iff (m i) (c.residue i) x).mp hi
  have hmi_dvd_y : (m i : ℤ) ∣ y := by
    have h1 : (m i : ℤ) ∣ ((u - 1) * (x - c.residue i)) := dvd_mul_of_dvd_right hmi_dvd_x (u - 1)
    have h2 : (m i : ℤ) ∣ ((u - 1) * (x - c.residue i) + ((u - 1) * c.residue i + b)) :=
      dvd_add h1 (hfix i)
    have hy_eq : (u - 1) * (x - c.residue i) + ((u - 1) * c.residue i + b) = y := by linarith
    rwa [hy_eq] at h2
  have hmi_le_y : (m i : ℤ) ≤ y := Int.le_of_dvd hy_pos hmi_dvd_y
  exact ⟨i, by omega⟩

/-- Congruence-divisibility form of reflection impossibility: no `StrictCoveringSystem ℤ` with
all moduli `≥ 3` can have `(m i : ℤ) ∣ (b - 2 * c.residue i)` for all `i`. -/
theorem no_reflection_symmetry_of_dvd (c : StrictCoveringSystem ℤ)
    (m : c.ι → ℕ) (hm : ∀ i, c.moduli i = Ideal.span {(m i : ℤ)})
    (hm3 : ∀ i, 3 ≤ m i) (b : ℤ)
    (hfix : ∀ i, (m i : ℤ) ∣ (b - 2 * c.residue i)) : False := by
  have hfix' : ∀ i, (m i : ℤ) ∣ (((-1 : ℤ) - 1) * c.residue i + b) := by
    intro i
    have heq : ((-1 : ℤ) - 1) * c.residue i + b = b - 2 * c.residue i := by ring
    rw [heq]
    exact hfix i
  obtain ⟨i, hi⟩ := profinite_affine_rigidity c m hm (-1) b (by omega) hfix'
  have h3 := hm3 i
  have h2 : ((-1 : ℤ) - 1).natAbs = 2 := by decide
  omega

/-- **Geometric Reflection Impossibility**: No `StrictCoveringSystem ℤ` with all moduli `≥ 3`
can be invariant under any reflection `x ↦ b - x` of `ℤ`. -/
theorem no_reflection_symmetry (c : StrictCoveringSystem ℤ)
    (m : c.ι → ℕ) (hm : ∀ i, c.moduli i = Ideal.span {(m i : ℤ)})
    (hm3 : ∀ i, 3 ≤ m i) (b : ℤ)
    (hinv : ∀ i, ∃ j, (fun x : ℤ => b - x) '' c.coset i = c.coset j) : False := by
  apply no_reflection_symmetry_of_dvd c m hm hm3 b
  intro i
  obtain ⟨j, hj⟩ := hinv i
  have hri : c.residue i ∈ c.coset i := by
    rw [CoveringSystem.coset, hm i, mem_coset_ideal_span_iff]
    simp
  have hri_m : c.residue i + (m i : ℤ) ∈ c.coset i := by
    rw [CoveringSystem.coset, hm i, mem_coset_ideal_span_iff]
    simp
  have himg1 : b - c.residue i ∈ c.coset j := hj ▸ ⟨c.residue i, hri, rfl⟩
  have himg2 : b - (c.residue i + (m i : ℤ)) ∈ c.coset j :=
    hj ▸ ⟨c.residue i + (m i : ℤ), hri_m, rfl⟩
  rw [CoveringSystem.coset, hm j, mem_coset_ideal_span_iff] at himg1 himg2
  have hmj_dvd_mi : m j ∣ m i := by
    have hsub := dvd_sub himg1 himg2
    have heq : (b - c.residue i - c.residue j) - (b - (c.residue i + ↑(m i)) - c.residue j) =
        (m i : ℤ) := by ring
    rw [heq] at hsub
    exact Int.natCast_dvd_natCast.mp hsub
  have hrj : c.residue j ∈ c.coset j := by
    rw [CoveringSystem.coset, hm j, mem_coset_ideal_span_iff]
    simp
  have hrj_m : c.residue j + (m j : ℤ) ∈ c.coset j := by
    rw [CoveringSystem.coset, hm j, mem_coset_ideal_span_iff]
    simp
  rw [← hj] at hrj hrj_m
  obtain ⟨x1, hx1, hx1eq⟩ := hrj
  obtain ⟨x2, hx2, hx2eq⟩ := hrj_m
  rw [CoveringSystem.coset, hm i, mem_coset_ideal_span_iff] at hx1 hx2
  have hmi_dvd_mj : m i ∣ m j := by
    have hsub := dvd_sub hx1 hx2
    have heq : (x1 - c.residue i) - (x2 - c.residue i) = (m j : ℤ) := by linarith
    rw [heq] at hsub
    exact Int.natCast_dvd_natCast.mp hsub
  have hm_eq : m i = m j := Nat.dvd_antisymm hmi_dvd_mj hmj_dvd_mi
  have hij : i = j := c.injective_moduli (by rw [hm i, hm j, hm_eq])
  subst hij
  have heq : b - c.residue i - c.residue i = b - 2 * c.residue i := by ring
  rwa [heq] at himg1

/-- Corollary: No solution to Erdős Problem #273 can be invariant under any reflection
`x ↦ b - x` of `ℤ`. -/
theorem no_erdos273_reflection_symmetry (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)})
    (b : ℤ)
    (hinv : ∀ i, ∃ j, (fun x : ℤ => b - x) '' c.coset i = c.coset j) : False :=
  no_reflection_symmetry c (fun i => p i - 1) (fun i => (hp i).2.2)
    (fun i => by have := (hp i).2.1; omega) b hinv

/-! ## Section 3: Reciprocal-Sum Lower Bound & Exact Parity Conservation Law -/

private theorem card_filter_range_dvd_le (L m : ℕ) (r : ℤ) (hm : 0 < m) (hdvd : m ∣ L) :
    ((Finset.range L).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - r))).card ≤ L / m := by
  have hcard : (Finset.range (L / m)).card = L / m := Finset.card_range (L / m)
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun n => n / m) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.div_mul_cancel hdvd]; exact hn.1)
  · intro n₁ hn₁ n₂ hn₂ hdiv
    simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    have hsub : (m : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := by
      have h := dvd_sub hn₁.2 hn₂.2
      simpa [sub_sub_sub_cancel_right] using h
    have hmod_eq : n₁ % m = n₂ % m := by
      have h1 : (n₁ : ℤ) % (m : ℤ) = (n₂ : ℤ) % (m : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hsub)
      exact_mod_cast h1
    have h1 := Nat.div_add_mod n₁ m
    have h2 := Nat.div_add_mod n₂ m
    dsimp only at hdiv
    rw [← h1, ← h2, hdiv, hmod_eq]

/-- **Reciprocal-Sum Lower Bound**: Any finite covering of `ℤ` by congruence classes
`x ≡ r i (mod m i)` with `m i > 0` satisfies `∑ i ∈ I, (1 : ℚ) / m i ≥ 1`. -/
theorem covering_reciprocal_sum_ge_one {α : Type*} [DecidableEq α]
    (I : Finset α) (m : α → ℕ) (r : α → ℤ)
    (hm_pos : ∀ i ∈ I, 0 < m i)
    (hcover : ∀ x : ℤ, ∃ i ∈ I, (m i : ℤ) ∣ (x - r i)) :
    (1 : ℚ) ≤ ∑ i ∈ I, (1 : ℚ) / (m i) := by
  set L : ℕ := I.lcm m
  have hL_ne : L ≠ 0 := by
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨i, hi, hmi0⟩ := h0
    exact Nat.ne_of_gt (hm_pos i hi) hmi0
  have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_ne
  let A : α → Finset ℕ := fun i =>
    (Finset.range L).filter (fun n : ℕ => (m i : ℤ) ∣ ((n : ℤ) - r i))
  have hsub : Finset.range L ⊆ I.biUnion A := by
    intro n hn
    obtain ⟨i, hi, hdvd⟩ := hcover (n : ℤ)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hn, hdvd⟩⟩
  have hcard_le : L ≤ ∑ i ∈ I, (L / m i) := by
    calc L = (Finset.range L).card := (Finset.card_range L).symm
      _ ≤ (I.biUnion A).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ I, (A i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ I, (L / m i) :=
          Finset.sum_le_sum fun i hi =>
            card_filter_range_dvd_le L (m i) (r i) (hm_pos i hi) (Finset.dvd_lcm hi)
  have hQ : (L : ℚ) ≤ ∑ i ∈ I, ((L / m i : ℕ) : ℚ) := by exact_mod_cast hcard_le
  have hdiv_cast : ∀ i ∈ I, ((L / m i : ℕ) : ℚ) = (L : ℚ) * ((1 : ℚ) / (m i)) := by
    intro i hi
    have hdvd : m i ∣ L := Finset.dvd_lcm hi
    have hmi_ne : (m i : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hm_pos i hi)
    have hcast : ((L / m i : ℕ) : ℚ) * (m i : ℚ) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    field_simp [hmi_ne]
    linarith
  have hsum_eq : ∑ i ∈ I, ((L / m i : ℕ) : ℚ) = (L : ℚ) * ∑ i ∈ I, (1 : ℚ) / (m i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hdiv_cast
  rw [hsum_eq] at hQ
  have hLQ : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL_pos
  nlinarith

/-- Reciprocal-sum lower bound directly for `CoveringSystem ℤ`. -/
theorem coveringSystem_reciprocal_sum_ge_one (c : CoveringSystem ℤ)
    (m : c.ι → ℕ) (hm_pos : ∀ i, 0 < m i)
    (hm : ∀ i, c.moduli i = Ideal.span {(m i : ℤ)}) :
    let _ := c.fintypeIndex
    (1 : ℚ) ≤ ∑ i : c.ι, (1 : ℚ) / (m i) := by
  let _ := c.fintypeIndex
  classical
  refine covering_reciprocal_sum_ge_one Finset.univ m c.residue (fun i _ => hm_pos i) ?_
  intro x
  have hx : x ∈ ⋃ i, c.coset i := by rw [c.iUnion_cosets]; exact Set.mem_univ x
  rw [Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  rw [CoveringSystem.coset, hm i, mem_coset_ideal_span_iff] at hi
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- Helper: given a `StrictCoveringSystem ℤ` with even moduli `2 * q i` (`q i ≥ 2`), restricting
to parity class `b ∈ {0, 1}` yields `∑_{i ∈ S_b} 1 / q i ≥ 1`. -/
private theorem parity_slice_sum_ge_one (c : StrictCoveringSystem ℤ)
    (q : c.ι → ℕ) (hq_pos : ∀ i, 0 < q i)
    (hm : ∀ i, c.moduli i = Ideal.span {((2 * q i : ℕ) : ℤ)})
    (b : ℤ) (hb : b = 0 ∨ b = 1) :
    let _ := c.fintypeIndex
    let _ := Classical.decEq c.ι
    (1 : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i => c.residue i % 2 = b), (1 : ℚ) / (q i) := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  let Sb := Finset.univ.filter (fun i => c.residue i % 2 = b)
  refine covering_reciprocal_sum_ge_one Sb q (fun i => (c.residue i - b) / 2)
    (fun i _ => hq_pos i) ?_
  intro k
  have hx : 2 * k + b ∈ ⋃ i, c.coset i := by rw [c.iUnion_cosets]; exact Set.mem_univ _
  rw [Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  rw [CoveringSystem.coset, hm i, mem_coset_ideal_span_iff] at hi
  obtain ⟨t, ht⟩ := hi
  push_cast at ht
  have h2dvd : (2 : ℤ) ∣ (2 * k + b - c.residue i) := ⟨(q i : ℤ) * t, by linarith⟩
  obtain ⟨w, hw⟩ := h2dvd
  have hmod2 : c.residue i % 2 = b := by omega
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmod2⟩, ⟨t, ?_⟩⟩
  have hdiv2 : 2 * ((c.residue i - b) / 2) = c.residue i - b := by omega
  linarith

/-- Helper: if `i₀ ∈ S_b` has `q i₀ = 2` (i.e. modulus `4`), then restricting to the complementary
mod-4 class `4 * k + (c.residue i₀ + 2)` yields the exact `2×`-boosted effective lower bound
`∑_{i ∈ S_b, 3 ≤ q i} (if 2 ∣ q i then 2 / q i else 1 / q i) ≥ 1`. -/
private theorem parity_slice_eff_sum_ge_one (c : StrictCoveringSystem ℤ)
    (q : c.ι → ℕ) (hq2 : ∀ i, 2 ≤ q i)
    (hm : ∀ i, c.moduli i = Ideal.span {((2 * q i : ℕ) : ℤ)})
    (b : ℤ) (_hb : b = 0 ∨ b = 1)
    (i₀ : c.ι) (hi₀_mod : c.residue i₀ % 2 = b) (hi₀_q : q i₀ = 2) :
    let _ := c.fintypeIndex
    let _ := Classical.decEq c.ι
    (1 : ℚ) ≤
      ∑ i ∈ (Finset.univ.filter (fun i => c.residue i % 2 = b)).filter (fun i => 3 ≤ q i),
        if 2 ∣ q i then (2 : ℚ) / (q i) else (1 : ℚ) / (q i) := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  let Sb' := (Finset.univ.filter (fun i => c.residue i % 2 = b)).filter (fun i => 3 ≤ q i)
  let mEff : c.ι → ℕ := fun i => if 2 ∣ q i then q i / 2 else q i
  -- For odd `q i`, pick `u_i` with `4 * u_i ≡ 1 (mod q i)` via `Nat.gcdA 4 (q i)`.
  let rEff : c.ι → ℤ := fun i =>
    if 2 ∣ q i then (c.residue i - c.residue i₀ - 2) / 4
    else Nat.gcdA 4 (q i) * (c.residue i - c.residue i₀ - 2)
  have hmEff_pos : ∀ i ∈ Sb', 0 < mEff i := by
    intro i hi
    have h3 : 3 ≤ q i := (Finset.mem_filter.mp hi).2
    dsimp only [mEff]
    split <;> omega
  have hcov : ∀ k : ℤ, ∃ i ∈ Sb', (mEff i : ℤ) ∣ (k - rEff i) := by
    intro k
    let x : ℤ := 4 * k + (c.residue i₀ + 2)
    have hx : x ∈ ⋃ i, c.coset i := by rw [c.iUnion_cosets]; exact Set.mem_univ _
    rw [Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    rw [CoveringSystem.coset, hm i, mem_coset_ideal_span_iff] at hi
    obtain ⟨t, ht⟩ := hi
    dsimp only [x] at ht
    push_cast at ht
    have h2dvd : (2 : ℤ) ∣ (4 * k + (c.residue i₀ + 2) - c.residue i) :=
      ⟨(q i : ℤ) * t, by linarith⟩
    obtain ⟨w2, hw2⟩ := h2dvd
    have hmod2 : c.residue i % 2 = b := by omega
    have hne_i0 : i ≠ i₀ := by
      rintro rfl
      rw [hi₀_q] at ht
      omega
    have hq_ne2 : q i ≠ 2 := by
      intro hq_eq
      apply hne_i0
      apply c.injective_moduli
      rw [hm i, hm i₀, hq_eq, hi₀_q]
    have h3 : 3 ≤ q i := by have := hq2 i; omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmod2⟩, h3⟩, ?_⟩
    dsimp only [mEff, rEff]
    by_cases hev : 2 ∣ q i
    · simp only [hev, ↓reduceIte]
      obtain ⟨s, hs⟩ := hev
      have hs_eq : q i / 2 = s := by omega
      rw [hs_eq]
      have hsZ : (q i : ℤ) = 2 * (s : ℤ) := by exact_mod_cast hs
      rw [hsZ] at ht
      have hdiv4 : 4 ∣ (c.residue i - c.residue i₀ - 2) := by
        refine ⟨k - (s : ℤ) * t, ?_⟩
        linarith
      refine ⟨t, ?_⟩
      have h4eq : 4 * ((c.residue i - c.residue i₀ - 2) / 4) = c.residue i - c.residue i₀ - 2 := by
        omega
      linarith
    · simp only [hev, ↓reduceIte]
      have hcop : Nat.Coprime 4 (q i) := by
        have hodd : q i % 2 = 1 := by omega
        have h2 : Nat.Coprime 2 (q i) := Nat.prime_two.coprime_iff_not_dvd.mpr hev
        simpa [show (4 : ℕ) = 2 * 2 from rfl] using h2.mul_left h2
      have hbez : (4 : ℤ) * Nat.gcdA 4 (q i) + (q i : ℤ) * Nat.gcdB 4 (q i) = 1 := by
        have h := Nat.gcd_eq_gcd_ab 4 (q i)
        rw [hcop.gcd_eq_one] at h
        push_cast at h
        linarith
      have hqdvd : (q i : ℤ) ∣ (4 * k - (c.residue i - c.residue i₀ - 2)) := by
        refine ⟨2 * t, ?_⟩
        linarith
      obtain ⟨w, hw⟩ := hqdvd
      refine ⟨Nat.gcdA 4 (q i) * w + Nat.gcdB 4 (q i) * k, ?_⟩
      calc k - Nat.gcdA 4 (q i) * (c.residue i - c.residue i₀ - 2)
          = ((4 : ℤ) * Nat.gcdA 4 (q i) + (q i : ℤ) * Nat.gcdB 4 (q i)) * k -
              Nat.gcdA 4 (q i) * (c.residue i - c.residue i₀ - 2) := by rw [hbez, one_mul]
        _ = Nat.gcdA 4 (q i) * (4 * k - (c.residue i - c.residue i₀ - 2)) +
              (q i : ℤ) * (Nat.gcdB 4 (q i) * k) := by ring
        _ = (q i : ℤ) * (Nat.gcdA 4 (q i) * w + Nat.gcdB 4 (q i) * k) := by rw [hw]; ring
  have hsum := covering_reciprocal_sum_ge_one Sb' mEff rEff hmEff_pos hcov
  refine hsum.trans_eq ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have h3 : 3 ≤ q i := (Finset.mem_filter.mp hi).2
  dsimp only [mEff]
  by_cases hev : 2 ∣ q i
  · simp only [hev, ↓reduceIte]
    have hq_ne : (q i : ℚ) ≠ 0 := by exact_mod_cast (by omega : q i ≠ 0)
    have h2div : ((q i / 2 : ℕ) : ℚ) * 2 = (q i : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hev
    have hhalf_ne : ((q i / 2 : ℕ) : ℚ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h2div
      exact hq_ne h2div.symm
    field_simp [hq_ne, hhalf_ne]
    linarith
  · simp only [hev, ↓reduceIte]

/-- **Exact Parity Conservation Inequality (`2 * S_O + S_E ≤ 2 * S_all`)**:
For any disjoint split of a finite set of half-moduli `Q_ge3` into `Q_O` and `Q_E`,
`2 * (∑_{Q_O} 1/q) + ∑_{Q_E} (if 2 ∣ q then 2/q else 1/q) ≤ 2 * ∑_{Q_ge3} 1/q`. -/
theorem parity_conservation_ineq {α : Type*} [DecidableEq α]
    (Q_O Q_E : Finset α) (q : α → ℕ) (hdisj : Disjoint Q_O Q_E) :
    2 * (∑ i ∈ Q_O, (1 : ℚ) / (q i)) +
      (∑ i ∈ Q_E, if 2 ∣ q i then (2 : ℚ) / (q i) else (1 : ℚ) / (q i)) ≤
      2 * (∑ i ∈ Q_O ∪ Q_E, (1 : ℚ) / (q i)) := by
  rw [Finset.sum_union hdisj, mul_add]
  gcongr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · ring_nf; rfl
  · have hnn : (0 : ℚ) ≤ (1 : ℚ) / (q i) := by positivity
    linarith

/-- **Parity Conservation Law (Half-Moduli Form)**: For any solution to Erdős Problem #273,
the half-moduli `q i = (p i - 1) / 2 ≥ 3` satisfy `∑_{p i ≥ 7} (1 : ℚ) / q i ≥ 3 / 2`. -/
theorem parity_conservation_half_ge_three_halves (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    let _ := c.fintypeIndex
    let _ := Classical.decEq c.ι
    (3 : ℚ) / 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i => 7 ≤ p i), (1 : ℚ) / ((p i - 1) / 2 : ℕ) := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  let q : c.ι → ℕ := fun i => (p i - 1) / 2
  have h2q : ∀ i, 2 * q i = p i - 1 := by
    intro i
    obtain ⟨hpr, hge5, _⟩ := hp i
    have hodd : p i % 2 = 1 := by
      rcases hpr.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    dsimp only [q]
    omega
  have hq2 : ∀ i, 2 ≤ q i := by
    intro i
    have := (hp i).2.1
    have := h2q i
    omega
  have hq_pos : ∀ i, 0 < q i := fun i => by have := hq2 i; omega
  have hm : ∀ i, c.moduli i = Ideal.span {((2 * q i : ℕ) : ℤ)} := by
    intro i
    rw [h2q i]
    exact (hp i).2.2
  let S0 := Finset.univ.filter (fun i => c.residue i % 2 = 0)
  let S1 := Finset.univ.filter (fun i => c.residue i % 2 = 1)
  let S0' := S0.filter (fun i => 3 ≤ q i)
  let S1' := S1.filter (fun i => 3 ≤ q i)
  have hdisj : Disjoint S0' S1' := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    have h0 : c.residue i % 2 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi0).1).2
    have h1 : c.residue i % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2
    omega
  have hunion : S0' ∪ S1' = Finset.univ.filter (fun i => 7 ≤ p i) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0', S1', S0, S1]
    have h2qi := h2q i
    have hge5 := (hp i).2.1
    have hmod : c.residue i % 2 = 0 ∨ c.residue i % 2 = 1 := by omega
    constructor
    · rintro (⟨_, h3⟩ | ⟨_, h3⟩) <;> omega
    · intro h7
      rcases hmod with h0 | h1
      · left; exact ⟨h0, by omega⟩
      · right; exact ⟨h1, by omega⟩
  by_cases h5 : ∃ i₀ : c.ι, q i₀ = 2
  · obtain ⟨i₀, hi₀⟩ := h5
    have hmod_i0 : c.residue i₀ % 2 = 0 ∨ c.residue i₀ % 2 = 1 := by omega
    rcases hmod_i0 with h0 | h1
    · -- `p = 5` is in `S0`; `S1` has no `q = 2`
      have hS1_eq : S1' = S1 := by
        ext i
        simp only [Finset.mem_filter, and_iff_left_iff_imp, S1', S1]
        intro hi1
        have hne : i ≠ i₀ := by
          rintro rfl
          have : c.residue i % 2 = 1 := hi1.2
          omega
        have hqne : q i ≠ 2 := by
          intro hq_eq
          exact hne (c.injective_moduli (by rw [hm i, hm i₀, hq_eq, hi₀]))
        have := hq2 i
        omega
      have hO : (1 : ℚ) ≤ ∑ i ∈ S1', (1 : ℚ) / (q i) := by
        rw [hS1_eq]
        exact parity_slice_sum_ge_one c q hq_pos hm 1 (Or.inr rfl)
      have hE : (1 : ℚ) ≤ ∑ i ∈ S0', if 2 ∣ q i then (2 : ℚ) / (q i) else (1 : ℚ) / (q i) :=
        parity_slice_eff_sum_ge_one c q hq2 hm 0 (Or.inl rfl) i₀ h0 hi₀
      have hcons := parity_conservation_ineq S1' S0' q hdisj.symm
      rw [Finset.union_comm, hunion] at hcons
      linarith
    · -- `p = 5` is in `S1`; `S0` has no `q = 2`
      have hS0_eq : S0' = S0 := by
        ext i
        simp only [Finset.mem_filter, and_iff_left_iff_imp, S0', S0]
        intro hi0
        have hne : i ≠ i₀ := by
          rintro rfl
          have : c.residue i % 2 = 0 := hi0.2
          omega
        have hqne : q i ≠ 2 := by
          intro hq_eq
          exact hne (c.injective_moduli (by rw [hm i, hm i₀, hq_eq, hi₀]))
        have := hq2 i
        omega
      have hO : (1 : ℚ) ≤ ∑ i ∈ S0', (1 : ℚ) / (q i) := by
        rw [hS0_eq]
        exact parity_slice_sum_ge_one c q hq_pos hm 0 (Or.inl rfl)
      have hE : (1 : ℚ) ≤ ∑ i ∈ S1', if 2 ∣ q i then (2 : ℚ) / (q i) else (1 : ℚ) / (q i) :=
        parity_slice_eff_sum_ge_one c q hq2 hm 1 (Or.inr rfl) i₀ h1 hi₀
      have hcons := parity_conservation_ineq S0' S1' q hdisj
      rw [hunion] at hcons
      linarith
  · -- `p = 5` is absent altogether: both `S0` and `S1` have `∑ 1/q ≥ 1`, so sum `≥ 2 ≥ 3/2`
    push Not at h5
    have hS0_eq : S0' = S0 := by
      ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp, S0', S0]
      intro _; have := hq2 i; have := h5 i; omega
    have hS1_eq : S1' = S1 := by
      ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp, S1', S1]
      intro _; have := hq2 i; have := h5 i; omega
    have h0 := parity_slice_sum_ge_one c q hq_pos hm 0 (Or.inl rfl)
    have h1 := parity_slice_sum_ge_one c q hq_pos hm 1 (Or.inr rfl)
    dsimp only at h0 h1 ⊢
    rw [← hunion, Finset.sum_union hdisj, hS0_eq, hS1_eq]
    linarith

/-- **Parity Conservation Law (`∑_{p ≥ 7} 1/(p - 1) ≥ 3/4`)**: Every solution to Erdős #273
satisfies `∑_{p i ≥ 7} (1 : ℚ) / (p i - 1) ≥ 3 / 4`. -/
theorem parity_conservation_ge_three_fourths (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    let _ := c.fintypeIndex
    let _ := Classical.decEq c.ι
    (3 : ℚ) / 4 ≤
      ∑ i ∈ Finset.univ.filter (fun i => 7 ≤ p i), (1 : ℚ) / ((p i - 1 : ℕ) : ℚ) := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  have hhalf := parity_conservation_half_ge_three_halves c p hp
  dsimp only at hhalf ⊢
  have heq :
      ∑ i ∈ Finset.univ.filter (fun i => 7 ≤ p i), (1 : ℚ) / ((p i - 1 : ℕ) : ℚ) =
      (1 / 2 : ℚ) * ∑ i ∈ Finset.univ.filter (fun i => 7 ≤ p i),
        (1 : ℚ) / (((p i - 1) / 2 : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hpr, hge5, _⟩ := hp i
    have hodd : p i % 2 = 1 := by
      rcases hpr.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    have h2q : 2 * ((p i - 1) / 2) = p i - 1 := by omega
    have hcast : ((p i - 1 : ℕ) : ℚ) = 2 * (((p i - 1) / 2 : ℕ) : ℚ) := by exact_mod_cast h2q.symm
    rw [hcast]
    ring
  rw [heq]
  linarith

/-- Stronger Parity Conservation bound when `p = 5` is omitted: `∑_{p ≥ 7} 1 / (p - 1) ≥ 1`. -/
theorem parity_conservation_no_five_ge_one (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 7 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    let _ := c.fintypeIndex
    (1 : ℚ) ≤ ∑ i : c.ι, (1 : ℚ) / ((p i - 1 : ℕ) : ℚ) :=
  coveringSystem_reciprocal_sum_ge_one c.toCoveringSystem (fun i => p i - 1)
    (fun i => by have := (hp i).2.1; omega) (fun i => (hp i).2.2)

/-! ## Section 4: Unconditional Largest-Prime & Cardinality Lower Bounds -/

private theorem injective_prime_of_moduli (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    Function.Injective p := by
  intro i j hij
  apply c.injective_moduli
  rw [(hp i).2.2, (hp j).2.2, hij]

/-- The 16 primes in `[7, 67]` as a sorted list. -/
def primes7To67List : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

/-- The 49 primes in `[7, 239]` as a sorted list. -/
def primes7To239List : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
   151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239]

/-- The 16 primes in `[7, 67]`. -/
def primes7To67 : Finset ℕ := primes7To67List.toFinset

/-- The 49 primes in `[7, 239]`. -/
def primes7To239 : Finset ℕ := primes7To239List.toFinset

/-- Fast necessary condition for primality of `n ≥ 7`: either `n ∈ {7, 11, 13}` or none of
`2, 3, 5, 7, 11, 13` divides `n`. -/
private def passesSmallSieve (n : ℕ) : Bool :=
  (n == 7 || n == 11 || n == 13) ||
  (n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0)

private theorem passesSmallSieve_of_prime {x : ℕ} (hx : x.Prime) (h7 : 7 ≤ x) :
    passesSmallSieve x = true := by
  by_cases hsmall : x = 7 ∨ x = 11 ∨ x = 13
  · rcases hsmall with rfl | rfl | rfl <;> decide
  · push Not at hsmall
    have hndvd : ∀ p : ℕ, p.Prime → p ≠ x → x % p ≠ 0 := by
      intro p hp hne hmod
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hx).mp (Nat.dvd_of_mod_eq_zero hmod))
    have h2 : x % 2 = 1 := by have := hndvd 2 Nat.prime_two (by omega); omega
    have h3 : x % 3 ≠ 0 := hndvd 3 Nat.prime_three (by omega)
    have h5 : x % 5 ≠ 0 := hndvd 5 (by decide) (by omega)
    have h7' : x % 7 ≠ 0 := hndvd 7 (by decide) (Ne.symm hsmall.1)
    have h11 : x % 11 ≠ 0 := hndvd 11 (by decide) (Ne.symm hsmall.2.1)
    have h13 : x % 13 ≠ 0 := hndvd 13 (by decide) (Ne.symm hsmall.2.2)
    simp [passesSmallSieve, h2, h3, h5, h7', h11, h13]

/-- Structurally recursive range checker (shallow depth for `decide`). -/
private def checkInterval (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => f (lo + len) && checkInterval f lo len

private theorem checkInterval_sound (f : ℕ → Bool) (lo : ℕ) :
    ∀ len, checkInterval f lo len = true → ∀ n, lo ≤ n → n < lo + len → f n = true
  | 0, _, _, h1, h2 => by omega
  | len + 1, h, n, h1, h2 => by
      simp only [checkInterval, Bool.and_eq_true] at h
      by_cases hlast : n = lo + len
      · subst hlast; exact h.1
      · exact checkInterval_sound f lo len h.2 n h1 (by omega)

private theorem mem_primes7To67_of_prime {x : ℕ} (hx : x.Prime) (h7 : 7 ≤ x) (h70 : x ≤ 70) :
    x ∈ primes7To67 := by
  have hs := passesSmallSieve_of_prime hx h7
  have hchk : checkInterval (fun n => !passesSmallSieve n || decide (n ∈ primes7To67List)) 7 64 = true := by
    decide
  have hmem := checkInterval_sound _ 7 64 hchk x h7 (by omega)
  simp only [hs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
  exact List.mem_toFinset.mpr hmem

private theorem mem_primes7To239_of_prime {x : ℕ} (hx : x.Prime) (h7 : 7 ≤ x) (h240 : x ≤ 240) :
    x ∈ primes7To239 := by
  have hs := passesSmallSieve_of_prime hx h7
  have h1 : checkInterval (fun n => !passesSmallSieve n || decide (n ∈ primes7To239List)) 7 117 = true := by
    decide
  have h2 : checkInterval (fun n => !passesSmallSieve n || decide (n ∈ primes7To239List)) 124 117 = true := by
    decide
  have hmem : (!passesSmallSieve x || decide (x ∈ primes7To239List)) = true := by
    by_cases hlt : x < 124
    · exact checkInterval_sound _ 7 117 h1 x h7 hlt
    · exact checkInterval_sound _ 124 117 h2 x (by omega) (by omega)
  simp only [hs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
  exact List.mem_toFinset.mpr hmem

private theorem sum_inv_sub_one_toFinset (l : List ℕ) (hnd : l.Nodup) :
    ∑ x ∈ l.toFinset, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) =
      (l.map (fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1),
        List.map_cons, List.sum_cons, ih hnd.2]

private theorem sum_primes7To67_lt :
    ∑ x ∈ primes7To67, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) < 3 / 4 := by
  rw [primes7To67, sum_inv_sub_one_toFinset primes7To67List (by decide)]
  norm_num [primes7To67List]

private theorem sum_primes7To239_lt :
    ∑ x ∈ primes7To239, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) < 1 := by
  rw [primes7To239, sum_inv_sub_one_toFinset primes7To239List (by decide)]
  let c0 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
  let c1 : List ℕ := [43, 47, 53, 59, 61, 67, 71, 73, 79, 83]
  let c2 : List ℕ := [89, 97, 101, 103, 107, 109, 113, 127, 131, 137]
  let c3 : List ℕ := [139, 149, 151, 157, 163, 167, 173, 179, 181, 191]
  let c4 : List ℕ := [193, 197, 199, 211, 223, 227, 229, 233, 239]
  have hcat : primes7To239List = c0 ++ c1 ++ c2 ++ c3 ++ c4 := rfl
  rw [hcat]
  simp only [List.map_append, List.sum_append]
  have h0 : (c0.map (fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ))).sum < 6355 / 10000 := by norm_num [c0]
  have h1 : (c1.map (fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ))).sum < 1671 / 10000 := by norm_num [c1]
  have h2 : (c2.map (fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ))).sum < 922 / 10000 := by norm_num [c2]
  have h3 : (c3.map (fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ))).sum < 616 / 10000 := by norm_num [c3]
  have h4 : (c4.map (fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ))).sum < 420 / 10000 := by norm_num [c4]
  linarith

/-- Monotone-replacement lemma: if `B` consists of numbers `∈ [2, M]` and every element of `A \ B`
is `≥ M`, and `A.card ≤ B.card`, then `∑_{x ∈ A} 1/(x - 1) ≤ ∑_{y ∈ B} 1/(y - 1)`. -/
private theorem sum_inv_sub_one_le_of_card_le (A B : Finset ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hB_bounds : ∀ y ∈ B, 2 ≤ y ∧ y ≤ M)
    (hA_hi : ∀ x ∈ A \ B, M ≤ x)
    (hcard : A.card ≤ B.card) :
    ∑ x ∈ A, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) ≤ ∑ y ∈ B, (1 : ℚ) / ((y - 1 : ℕ) : ℚ) := by
  have hsplitA : A = (A ∩ B) ∪ (A \ B) := by ext x; by_cases hx : x ∈ B <;> simp [hx]
  have hsplitB : B = (A ∩ B) ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hdisjA : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisjB : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hcard_hi : (A \ B).card ≤ (B \ A).card := by
    have hA : A.card = (A ∩ B).card + (A \ B).card := by
      conv_lhs => rw [hsplitA]
      exact Finset.card_union_of_disjoint hdisjA
    have hB : B.card = (A ∩ B).card + (B \ A).card := by
      conv_lhs => rw [hsplitB]
      exact Finset.card_union_of_disjoint hdisjB
    omega
  have hM1_pos : (0 : ℚ) < ((M - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < M - 1)
  have hA_le : ∑ x ∈ A \ B, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) ≤
      ((A \ B).card : ℚ) * ((1 : ℚ) / ((M - 1 : ℕ) : ℚ)) := by
    calc ∑ x ∈ A \ B, (1 : ℚ) / ((x - 1 : ℕ) : ℚ)
        ≤ ∑ _x ∈ A \ B, (1 : ℚ) / ((M - 1 : ℕ) : ℚ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxM := hA_hi x hx
            have hle : ((M - 1 : ℕ) : ℚ) ≤ ((x - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : M - 1 ≤ x - 1)
            exact one_div_le_one_div_of_le hM1_pos hle
      _ = ((A \ B).card : ℚ) * ((1 : ℚ) / ((M - 1 : ℕ) : ℚ)) := by simp
  have hB_ge : ((B \ A).card : ℚ) * ((1 : ℚ) / ((M - 1 : ℕ) : ℚ)) ≤
      ∑ y ∈ B \ A, (1 : ℚ) / ((y - 1 : ℕ) : ℚ) := by
    calc ((B \ A).card : ℚ) * ((1 : ℚ) / ((M - 1 : ℕ) : ℚ))
        = ∑ _y ∈ B \ A, (1 : ℚ) / ((M - 1 : ℕ) : ℚ) := by simp
      _ ≤ ∑ y ∈ B \ A, (1 : ℚ) / ((y - 1 : ℕ) : ℚ) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyB := hB_bounds y (Finset.mem_sdiff.mp hy).1
            have hy1_pos : (0 : ℚ) < ((y - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < y - 1)
            have hle : ((y - 1 : ℕ) : ℚ) ≤ ((M - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : y - 1 ≤ M - 1)
            exact one_div_le_one_div_of_le hy1_pos hle
  have hmid : ((A \ B).card : ℚ) * ((1 : ℚ) / ((M - 1 : ℕ) : ℚ)) ≤
      ((B \ A).card : ℚ) * ((1 : ℚ) / ((M - 1 : ℕ) : ℚ)) := by
    gcongr
  conv_lhs => rw [hsplitA]
  conv_rhs => rw [hsplitB]
  rw [Finset.sum_union hdisjA, Finset.sum_union hdisjB]
  linarith

/-- **Unconditional Largest-Prime Bound (`p_max ≥ 71`)**: Every solution to Erdős Problem #273
contains a prime modulus `p - 1` with `p ≥ 71`. -/
theorem erdos273_min_max_prime_71 (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    ∃ i, 71 ≤ p i := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  by_contra hlt
  push Not at hlt
  have hlb := parity_conservation_ge_three_fourths c p hp
  have hinj := injective_prime_of_moduli c p hp
  let P7 := (Finset.univ.filter (fun i => 7 ≤ p i)).image p
  have hsum_eq :
      ∑ i ∈ Finset.univ.filter (fun i => 7 ≤ p i), (1 : ℚ) / ((p i - 1 : ℕ) : ℚ) =
      ∑ x ∈ P7, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) :=
    (Finset.sum_image (f := fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ)) (fun a _ b _ h => hinj h)).symm
  have hsub : P7 ⊆ primes7To67 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact mem_primes7To67_of_prime (hp i).1 (Finset.mem_filter.mp hi).2 (by have := hlt i; omega)
  have hub : ∑ x ∈ P7, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) ≤
      ∑ x ∈ primes7To67, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith [sum_primes7To67_lt]

/-- **No-`p=5` Largest-Prime Bound (`p_max ≥ 241`)**: Every Erdős #273 solution avoiding `p = 5`
contains a prime `p ≥ 241`. -/
theorem erdos273_no_five_min_max_prime_241 (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 7 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    ∃ i, 241 ≤ p i := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  by_contra hlt
  push Not at hlt
  have hlb := parity_conservation_no_five_ge_one c p hp
  have hinj := injective_prime_of_moduli c p (fun i => ⟨(hp i).1, by have := (hp i).2.1; omega, (hp i).2.2⟩)
  let P7 := Finset.univ.image p
  have hsum_eq : ∑ i : c.ι, (1 : ℚ) / ((p i - 1 : ℕ) : ℚ) =
      ∑ x ∈ P7, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) :=
    (Finset.sum_image (f := fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ)) (fun a _ b _ h => hinj h)).symm
  have hsub : P7 ⊆ primes7To239 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem_primes7To239_of_prime (hp i).1 (hp i).2.1 (by have := hlt i; omega)
  have hub : ∑ x ∈ P7, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) ≤
      ∑ x ∈ primes7To239, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  linarith [sum_primes7To239_lt]

/-- **No-`p=5` Minimum Cardinality Bound (`|S| ≥ 50`)**: Every Erdős #273 solution avoiding `p = 5`
has at least 50 congruences. -/
theorem erdos273_no_five_min_card_50 (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 7 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    50 ≤ @Fintype.card c.ι c.fintypeIndex := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  by_contra hlt
  push Not at hlt
  have hlb := parity_conservation_no_five_ge_one c p hp
  have hinj := injective_prime_of_moduli c p (fun i => ⟨(hp i).1, by have := (hp i).2.1; omega, (hp i).2.2⟩)
  let P7 := Finset.univ.image p
  have hcardP7 : P7.card = Fintype.card c.ι := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hcard49 : primes7To239.card = 49 := by decide
  have hB_bounds : ∀ y ∈ primes7To239, 2 ≤ y ∧ y ≤ 239 := by decide
  have hA_hi : ∀ x ∈ P7 \ primes7To239, 239 ≤ x := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx.1
    by_contra hle
    exact hx.2 (mem_primes7To239_of_prime (hp i).1 (hp i).2.1 (by omega))
  have hsum_eq : ∑ i : c.ι, (1 : ℚ) / ((p i - 1 : ℕ) : ℚ) =
      ∑ x ∈ P7, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) :=
    (Finset.sum_image (f := fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ)) (fun a _ b _ h => hinj h)).symm
  have hub := sum_inv_sub_one_le_of_card_le P7 primes7To239 239 (by omega)
    hB_bounds hA_hi (by omega)
  linarith [sum_primes7To239_lt]

/-- **Unconditional Minimum Cardinality Bound (`|S| ≥ 18`)**: Every solution to Erdős Problem #273
has at least 18 congruences. -/
theorem erdos273_min_card_18 (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    18 ≤ @Fintype.card c.ι c.fintypeIndex := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  by_cases h5 : ∃ i₀ : c.ι, p i₀ = 5
  · obtain ⟨i₀, hi₀⟩ := h5
    have hlb := parity_conservation_ge_three_fourths c p hp
    have hinj := injective_prime_of_moduli c p hp
    let F7 := Finset.univ.filter (fun i => 7 ≤ p i)
    let P7 := F7.image p
    have hcard_ge17 : 17 ≤ F7.card := by
      by_contra hlt
      push Not at hlt
      have hcardP7 : P7.card = F7.card := Finset.card_image_of_injective _ hinj
      have hcard16 : primes7To67.card = 16 := by decide
      have hB_bounds : ∀ y ∈ primes7To67, 2 ≤ y ∧ y ≤ 67 := by decide
      have hA_hi : ∀ x ∈ P7 \ primes7To67, 67 ≤ x := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx.1
        by_contra hle
        exact hx.2 (mem_primes7To67_of_prime (hp i).1 (Finset.mem_filter.mp hi).2 (by omega))
      have hsum_eq : ∑ i ∈ F7, (1 : ℚ) / ((p i - 1 : ℕ) : ℚ) =
          ∑ x ∈ P7, (1 : ℚ) / ((x - 1 : ℕ) : ℚ) :=
        (Finset.sum_image (f := fun x => (1 : ℚ) / ((x - 1 : ℕ) : ℚ)) (fun a _ b _ h => hinj h)).symm
      have hub := sum_inv_sub_one_le_of_card_le P7 primes7To67 67 (by omega)
        hB_bounds hA_hi (by omega)
      linarith [sum_primes7To67_lt]
    have hi0_not : i₀ ∉ F7 := by
      simp only [F7, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hsub : insert i₀ F7 ⊆ Finset.univ := Finset.subset_univ _
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hi0_not, Finset.card_univ] at hcard_le
    omega
  · push Not at h5
    have hge7 : ∀ i, 7 ≤ p i := by
      intro i
      obtain ⟨hpr, h5le, _⟩ := hp i
      have hne5 := h5 i
      have hne6 : p i ≠ 6 := fun h => by
        rw [h] at hpr
        exact (by decide : ¬ Nat.Prime 6) hpr
      omega
    have h50 := erdos273_no_five_min_card_50 c p (fun i => ⟨(hp i).1, hge7 i, (hp i).2.2⟩)
    omega

/-! ## Section 5 & 6: Smooth Euler Product Bound, `no_erdos273_five_smooth`, and `omega_lcm_ge_four` -/

private theorem geom_sum_mul_sub_one (x : ℚ) :
    ∀ K : ℕ, (∑ k ∈ Finset.range K, x ^ k) * (x - 1) = x ^ K - 1
  | 0 => by simp
  | K + 1 => by
      rw [Finset.sum_range_succ, add_mul, geom_sum_mul_sub_one x K, pow_succ]
      ring

private theorem geom_sum_inv_le (p K : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.range K, (1 / (p : ℚ)) ^ k ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have h1_lt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
  have hmul := geom_sum_mul_sub_one (1 / (p : ℚ)) K
  have hpow_nn : (0 : ℚ) ≤ (1 / (p : ℚ)) ^ K := by positivity
  have hsub_neg : (1 / (p : ℚ)) - 1 < 0 := by
    have : 1 / (p : ℚ) < 1 := (div_lt_one hp_pos).mpr h1_lt
    linarith
  have hmul_pos : (∑ k ∈ Finset.range K, (1 / (p : ℚ)) ^ k) * (1 - 1 / (p : ℚ)) =
      1 - (1 / (p : ℚ)) ^ K := by linarith
  have h1_sub_pos : (0 : ℚ) < 1 - 1 / (p : ℚ) := by linarith
  have hle1 : (∑ k ∈ Finset.range K, (1 / (p : ℚ)) ^ k) * (1 - 1 / (p : ℚ)) ≤ 1 := by linarith
  have hdiv_eq : 1 / (1 - 1 / (p : ℚ)) = (p : ℚ) / ((p : ℚ) - 1) := by
    have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp
  rw [← hdiv_eq]
  exact (le_div_iff₀ h1_sub_pos).mpr hle1

/-- **Finite Smooth Euler Product Upper Bound**: For any finite set of primes `S` and any finite
set `F` of positive `S`-smooth integers, `∑_{n ∈ F} (1 : ℚ) / n ≤ ∏_{r ∈ S} r / (r - 1)`. -/
theorem sum_inv_smooth_le_eulerProd (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) :
    ∀ F : Finset ℕ, (∀ n ∈ F, 0 < n ∧ n.primeFactors ⊆ S) →
      ∑ n ∈ F, (1 : ℚ) / (n : ℚ) ≤ ∏ r ∈ S, ((r : ℚ) / ((r : ℚ) - 1)) := by
  induction S using Finset.induction_on with
  | empty =>
      intro F hF
      have hsub : F ⊆ {1} := by
        intro n hn
        rw [Finset.mem_singleton]
        obtain ⟨hpos, hpf⟩ := hF n hn
        have hpf0 : n.primeFactors = ∅ := Finset.subset_empty.mp hpf
        by_contra hne1
        obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqdvd, Nat.ne_of_gt hpos⟩
        rw [hpf0] at hqmem
        exact Finset.notMem_empty q hqmem
      calc ∑ n ∈ F, (1 : ℚ) / (n : ℚ)
          ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℚ) / (n : ℚ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = 1 := by simp
        _ = ∏ r ∈ (∅ : Finset ℕ), ((r : ℚ) / ((r : ℚ) - 1)) := by simp
  | insert p S hp_not ih =>
      intro F hF
      have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S)
      have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      let K : ℕ := F.sup (fun n => n.factorization p) + 1
      let M : Finset ℕ := F.image (fun n => n / p ^ (n.factorization p))
      have hM : ∀ m ∈ M, 0 < m ∧ m.primeFactors ⊆ S := by
        intro m hm
        obtain ⟨n, hnF, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hn_pos, hn_pf⟩ := hF n hnF
        have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
        have hpow_pos : 0 < p ^ (n.factorization p) := pow_pos hp_prime.pos _
        have hm_pos : 0 < n / p ^ (n.factorization p) :=
          Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hpow_pos
        refine ⟨hm_pos, ?_⟩
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        obtain ⟨hq_pr, hq_dvd, _⟩ := hq
        have hq_dvd_n : q ∣ n := dvd_trans hq_dvd (Nat.div_dvd_of_dvd hdvd)
        have hq_mem : q ∈ insert p S :=
          hn_pf (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_n, Nat.ne_of_gt hn_pos⟩)
        rcases Finset.mem_insert.mp hq_mem with hqp | hqS
        · subst hqp
          have hpow1 : q ^ (n.factorization q + 1) ∣ n := by
            rw [pow_succ]
            have h := mul_dvd_mul_left (q ^ (n.factorization q)) hq_dvd
            rwa [Nat.mul_div_cancel' hdvd] at h
          have hle : n.factorization q + 1 ≤ n.factorization q :=
            (hq_pr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn_pos)).mp hpow1
          omega
        · exact hqS
      have hsub : F ⊆ ((Finset.range K) ×ˢ M).image (fun km : ℕ × ℕ => p ^ km.1 * km.2) := by
        intro n hnF
        refine Finset.mem_image.mpr ⟨(n.factorization p, n / p ^ (n.factorization p)), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨?_, Finset.mem_image.mpr ⟨n, hnF, rfl⟩⟩
          rw [Finset.mem_range]
          have hle : n.factorization p ≤ F.sup (fun x => x.factorization p) :=
            Finset.le_sup (f := fun x => x.factorization p) hnF
          omega
        · exact Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hih := ih hS' M hM
      have hgeom := geom_sum_inv_le p K hp_prime.two_le
      have hsumM_nn : (0 : ℚ) ≤ ∑ m ∈ M, (1 : ℚ) / (m : ℚ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by have := hp_prime.two_le; omega : 1 < p)
        linarith
      calc ∑ n ∈ F, (1 : ℚ) / (n : ℚ)
          ≤ ∑ n ∈ ((Finset.range K) ×ˢ M).image (fun km : ℕ × ℕ => p ^ km.1 * km.2),
              (1 : ℚ) / (n : ℚ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ ∑ km ∈ (Finset.range K) ×ˢ M, (1 : ℚ) / ((p ^ km.1 * km.2 : ℕ) : ℚ) :=
              Finset.sum_image_le_of_nonneg (f := fun n : ℕ => (1 : ℚ) / (n : ℚ))
                (fun _ _ => by positivity)
        _ = ∑ k ∈ Finset.range K, ∑ m ∈ M, (1 / (p : ℚ)) ^ k * ((1 : ℚ) / (m : ℚ)) := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
              push_cast
              ring
        _ = (∑ k ∈ Finset.range K, (1 / (p : ℚ)) ^ k) * (∑ m ∈ M, (1 : ℚ) / (m : ℚ)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ((p : ℚ) / ((p : ℚ) - 1)) * ∏ r ∈ S, ((r : ℚ) / ((r : ℚ) - 1)) :=
              mul_le_mul hgeom hih hsumM_nn (by positivity)
        _ = ∏ r ∈ insert p S, ((r : ℚ) / ((r : ℚ) - 1)) :=
              (Finset.prod_insert (f := fun r : ℕ => (r : ℚ) / ((r : ℚ) - 1)) hp_not).symm

/-- Helper: given a set `S` of primes and a finite set `W` of excluded `S`-smooth numbers
(none of which is a `q ≥ 3` with `2 * q + 1` prime), if `∏_{r ∈ S} r/(r-1) - ∑_{w ∈ W} 1/w < 3/2`,
then no Erdős #273 solution can have all `p_i - 1` being `S`-smooth. -/
private theorem no_erdos273_of_smooth_excluded (S W : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime)
    (hW_smooth : ∀ w ∈ W, 0 < w ∧ w.primeFactors ⊆ S)
    (hW_excl : ∀ w ∈ W, w ≤ 2 ∨ ¬ (2 * w + 1).Prime)
    (hbound : (∏ r ∈ S, ((r : ℚ) / ((r : ℚ) - 1))) - ∑ w ∈ W, (1 : ℚ) / (w : ℚ) < 3 / 2)
    (c : StrictCoveringSystem ℤ) (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)})
    (hsmooth : ∀ i, (p i - 1).primeFactors ⊆ S) : False := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  have hlb := parity_conservation_half_ge_three_halves c p hp
  have hinj_p := injective_prime_of_moduli c p hp
  let q : c.ι → ℕ := fun i => (p i - 1) / 2
  have h2q : ∀ i, 2 * q i = p i - 1 := by
    intro i
    obtain ⟨hpr, h5, _⟩ := hp i
    rcases hpr.eq_two_or_odd with h2 | hodd <;> [omega; (dsimp only [q]; omega)]
  have hinj_q : Function.Injective q := by
    intro i j hij
    apply hinj_p
    have h1 := h2q i; have h2 := h2q j; have h5i := (hp i).2.1; have h5j := (hp j).2.1
    omega
  let Q3 := (Finset.univ.filter (fun i => 7 ≤ p i)).image q
  have hsum_eq :
      ∑ i ∈ Finset.univ.filter (fun i => 7 ≤ p i), (1 : ℚ) / (q i : ℚ) =
      ∑ n ∈ Q3, (1 : ℚ) / (n : ℚ) :=
    (Finset.sum_image (f := fun n : ℕ => (1 : ℚ) / (n : ℚ)) (fun a _ b _ h => hinj_q h)).symm
  have hdisj : Disjoint Q3 W := by
    rw [Finset.disjoint_left]
    intro n hnQ hnW
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hnQ
    have h7 : 7 ≤ p i := (Finset.mem_filter.mp hi).2
    have h2qi := h2q i
    rcases hW_excl (q i) hnW with hle2 | hnotp
    · omega
    · have hpeq : 2 * q i + 1 = p i := by omega
      rw [hpeq] at hnotp
      exact hnotp (hp i).1
  have hF_smooth : ∀ n ∈ Q3 ∪ W, 0 < n ∧ n.primeFactors ⊆ S := by
    intro n hn
    rcases Finset.mem_union.mp hn with hnQ | hnW
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hnQ
      have h7 : 7 ≤ p i := (Finset.mem_filter.mp hi).2
      have h2qi := h2q i
      have hq_pos : 0 < q i := by omega
      refine ⟨hq_pos, ?_⟩
      intro r hr
      rw [Nat.mem_primeFactors] at hr
      have hdvd : r ∣ p i - 1 := dvd_trans hr.2.1 ⟨2, by omega⟩
      exact hsmooth i (Nat.mem_primeFactors.mpr ⟨hr.1, hdvd, by omega⟩)
    · exact hW_smooth n hnW
  have hub := sum_inv_smooth_le_eulerProd S hS (Q3 ∪ W) hF_smooth
  rw [Finset.sum_union hdisj] at hub
  linarith

/-- The 16 excluded `5`-smooth integers (`1, 2` plus 14 composite `2*q + 1` witnesses). -/
def fiveSmoothWitnessesList : List ℕ :=
  [1, 2, 4, 10, 12, 16, 24, 25, 27, 32, 40, 45, 60, 64, 72, 80]

def fiveSmoothWitnesses : Finset ℕ := fiveSmoothWitnessesList.toFinset

private theorem not_prime_of_mul_eq {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a * b = n) :
    ¬ n.Prime := by
  intro hp
  have hdvd : a ∣ n := ⟨b, h.symm⟩
  rcases hp.eq_one_or_self_of_dvd a hdvd with h1 | hself
  · omega
  · have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
    omega

private theorem sum_inv_toFinset (l : List ℕ) (hnd : l.Nodup) :
    ∑ x ∈ l.toFinset, (1 : ℚ) / (x : ℚ) = (l.map (fun x : ℕ => (1 : ℚ) / (x : ℚ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1),
        List.map_cons, List.sum_cons, ih hnd.2]

private theorem fiveSmooth_primeFactors_sub {n a b c : ℕ} (h : 2 ^ a * 3 ^ b * 5 ^ c = n) :
    0 < n ∧ n.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
  subst h
  refine ⟨by positivity, ?_⟩
  intro r hr
  rw [Nat.mem_primeFactors] at hr
  rcases hr.1.dvd_mul.mp hr.2.1 with h23 | h5
  · rcases hr.1.dvd_mul.mp h23 with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hr.1 Nat.prime_two).mp (hr.1.dvd_of_dvd_pow h2)
      simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hr.1 Nat.prime_three).mp (hr.1.dvd_of_dvd_pow h3)
      simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq hr.1 (by decide)).mp (hr.1.dvd_of_dvd_pow h5)
    simp [this]

/-- **5-Smooth Impossibility (`no_erdos273_five_smooth`)**: No solution to Erdős Problem #273 can
have all `p_i - 1` be `5`-smooth (all prime factors in `{2, 3, 5}`). -/
theorem no_erdos273_five_smooth (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)})
    (h5smooth : ∀ i, (p i - 1).primeFactors ⊆ ({2, 3, 5} : Finset ℕ)) : False := by
  refine no_erdos273_of_smooth_excluded {2, 3, 5} fiveSmoothWitnesses
    (by decide) ?_ ?_ ?_ c p hp h5smooth
  · intro w hw
    simp only [fiveSmoothWitnesses, List.mem_toFinset, fiveSmoothWitnessesList,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact fiveSmooth_primeFactors_sub (a := 0) (b := 0) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 1) (b := 0) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 2) (b := 0) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 1) (b := 0) (c := 1) rfl
    · exact fiveSmooth_primeFactors_sub (a := 2) (b := 1) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 4) (b := 0) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 3) (b := 1) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 0) (b := 0) (c := 2) rfl
    · exact fiveSmooth_primeFactors_sub (a := 0) (b := 3) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 5) (b := 0) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 3) (b := 0) (c := 1) rfl
    · exact fiveSmooth_primeFactors_sub (a := 0) (b := 2) (c := 1) rfl
    · exact fiveSmooth_primeFactors_sub (a := 2) (b := 1) (c := 1) rfl
    · exact fiveSmooth_primeFactors_sub (a := 6) (b := 0) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 3) (b := 2) (c := 0) rfl
    · exact fiveSmooth_primeFactors_sub (a := 4) (b := 0) (c := 1) rfl
  · intro w hw
    simp only [fiveSmoothWitnesses, List.mem_toFinset, fiveSmoothWitnessesList,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 3) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 7) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 5) (b := 5) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 11) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 7) (b := 7) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 17) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 5) (b := 11) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 5) (b := 13) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 27) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 7) (b := 13) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 11) (b := 11) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 43) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 5) (b := 29) (by omega) (by omega) rfl)
    · exact Or.inr (not_prime_of_mul_eq (a := 7) (b := 23) (by omega) (by omega) rfl)
  · rw [fiveSmoothWitnesses, sum_inv_toFinset fiveSmoothWitnessesList (by decide)]
    have hprod : ∏ r ∈ ({2, 3, 5} : Finset ℕ), ((r : ℚ) / ((r : ℚ) - 1)) = 15 / 4 := by norm_num
    rw [hprod]
    norm_num [fiveSmoothWitnessesList]

private theorem smooth237_primeFactors_sub {n a b c : ℕ} (h : 2 ^ a * 3 ^ b * 7 ^ c = n) :
    0 < n ∧ n.primeFactors ⊆ ({2, 3, 7} : Finset ℕ) := by
  subst h
  refine ⟨by positivity, ?_⟩
  intro r hr
  rw [Nat.mem_primeFactors] at hr
  rcases hr.1.dvd_mul.mp hr.2.1 with h23 | h7
  · rcases hr.1.dvd_mul.mp h23 with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hr.1 Nat.prime_two).mp (hr.1.dvd_of_dvd_pow h2)
      simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hr.1 Nat.prime_three).mp (hr.1.dvd_of_dvd_pow h3)
      simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq hr.1 (by decide)).mp (hr.1.dvd_of_dvd_pow h7)
    simp [this]

private theorem pow2_primeFactors_sub {n a : ℕ} (h : 2 ^ a = n) :
    0 < n ∧ n.primeFactors ⊆ ({2} : Finset ℕ) := by
  subst h
  refine ⟨by positivity, ?_⟩
  intro r hr
  rw [Nat.mem_primeFactors] at hr
  have := (Nat.prime_dvd_prime_iff_eq hr.1 Nat.prime_two).mp (hr.1.dvd_of_dvd_pow hr.2.1)
  simp [this]

/-- **Minimum Prime-Factor Support (`ω(lcm_i (p_i - 1)) ≥ 4`)**: For every solution to
Erdős Problem #273, the least common multiple `L = lcm_i (p_i - 1)` is divisible by at least
4 distinct prime factors. -/
theorem omega_lcm_ge_four (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)}) :
    let _ := c.fintypeIndex
    4 ≤ (Finset.univ.lcm (fun i => p i - 1)).primeFactors.card := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  set L : ℕ := Finset.univ.lcm (fun i => p i - 1)
  have hL_ne : L ≠ 0 := by
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    have := (hp i).2.1
    omega
  have h2_mem : 2 ∈ L.primeFactors := by
    have hcov0 : (0 : ℤ) ∈ ⋃ i, c.coset i := by rw [c.iUnion_cosets]; exact Set.mem_univ 0
    rw [Set.mem_iUnion] at hcov0
    obtain ⟨i₀, _⟩ := hcov0
    obtain ⟨hpr, h5, _⟩ := hp i₀
    have hodd : p i₀ % 2 = 1 := by rcases hpr.eq_two_or_odd with h2 | hodd <;> [omega; exact hodd]
    have h2dvd : 2 ∣ p i₀ - 1 := by omega
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans h2dvd (Finset.dvd_lcm (Finset.mem_univ i₀)), hL_ne⟩
  have hpf_sub : ∀ i, (p i - 1).primeFactors ⊆ L.primeFactors := by
    intro i r hr
    rw [Nat.mem_primeFactors] at hr ⊢
    exact ⟨hr.1, dvd_trans hr.2.1 (Finset.dvd_lcm (Finset.mem_univ i)), hL_ne⟩
  have hS_prime : ∀ r ∈ L.primeFactors, r.Prime := fun r hr => (Nat.mem_primeFactors.mp hr).1
  dsimp only
  by_contra hlt
  push Not at hlt
  have hL_card : L.primeFactors.card < 4 := hlt
  let Sodd := L.primeFactors.erase 2
  have hSodd_card : Sodd.card ≤ 2 := by
    dsimp only [Sodd]
    rw [Finset.card_erase_of_mem h2_mem]
    omega
  have hL_eq : L.primeFactors = insert 2 Sodd := (Finset.insert_erase h2_mem).symm
  have hSodd_ge3 : ∀ r ∈ Sodd, r.Prime ∧ 3 ≤ r := by
    intro r hr
    have hne2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
    have hpr : r.Prime := hS_prime r (Finset.mem_erase.mp hr).2
    exact ⟨hpr, by have := hpr.two_le; omega⟩
  by_cases h3 : 3 ∈ Sodd
  · let Srem := Sodd.erase 3
    have hSrem_card : Srem.card ≤ 1 := by
      dsimp only [Srem]
      rw [Finset.card_erase_of_mem h3]
      omega
    have hSodd_eq : Sodd = insert 3 Srem := (Finset.insert_erase h3).symm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSrem_card with h0 | h1
    · -- `L.primeFactors = {2, 3} ⊆ {2, 3, 5}`
      have hsub5 : L.primeFactors ⊆ ({2, 3, 5} : Finset ℕ) := by
        rw [hL_eq, hSodd_eq, Finset.card_eq_zero.mp h0]
        decide
      exact no_erdos273_five_smooth c p hp (fun i => (hpf_sub i).trans hsub5)
    · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp h1
      have hr_mem : r ∈ Srem := by rw [hr_eq]; exact Finset.mem_singleton_self r
      have hr_ne3 : r ≠ 3 := (Finset.mem_erase.mp hr_mem).1
      have hr_sodd := hSodd_ge3 r (Finset.mem_erase.mp hr_mem).2
      have hL_3 : L.primeFactors = {2, 3, r} := by rw [hL_eq, hSodd_eq, hr_eq]
      by_cases hr5 : r = 5
      · subst hr5
        exact no_erdos273_five_smooth c p hp (fun i => hL_3 ▸ hpf_sub i)
      · by_cases hr7 : r = 7
        · subst hr7
          refine no_erdos273_of_smooth_excluded {2, 3, 7} {1, 2, 4, 7, 12, 16}
            (by decide) ?_ ?_ (by norm_num) c p hp (fun i => hL_3 ▸ hpf_sub i)
          · intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
            · exact smooth237_primeFactors_sub (a := 0) (b := 0) (c := 0) rfl
            · exact smooth237_primeFactors_sub (a := 1) (b := 0) (c := 0) rfl
            · exact smooth237_primeFactors_sub (a := 2) (b := 0) (c := 0) rfl
            · exact smooth237_primeFactors_sub (a := 0) (b := 0) (c := 1) rfl
            · exact smooth237_primeFactors_sub (a := 2) (b := 1) (c := 0) rfl
            · exact smooth237_primeFactors_sub (a := 4) (b := 0) (c := 0) rfl
          · intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 3) (by omega) (by omega) rfl)
            · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 5) (by omega) (by omega) rfl)
            · exact Or.inr (not_prime_of_mul_eq (a := 5) (b := 5) (by omega) (by omega) rfl)
            · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 11) (by omega) (by omega) rfl)
        · have hr11 : 11 ≤ r := by
            have hpr := hr_sodd.1
            have h3le := hr_sodd.2
            by_contra hlt11
            have hdec : ∀ n < 11, n.Prime → 3 ≤ n → n = 3 ∨ n = 5 ∨ n = 7 := by decide
            rcases hdec r (by omega) hpr h3le with h | h | h
            · exact hr_ne3 h
            · exact hr5 h
            · exact hr7 h
          refine no_erdos273_of_smooth_excluded {2, 3, r} {1, 2, 4, 16} ?_ ?_ ?_ ?_
            c p hp (fun i => hL_3 ▸ hpf_sub i)
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Nat.prime_two
            · exact Nat.prime_three
            · exact hr_sodd.1
          · intro w hw
            have hsub2 : 0 < w ∧ w.primeFactors ⊆ ({2} : Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl
              · exact pow2_primeFactors_sub (a := 0) rfl
              · exact pow2_primeFactors_sub (a := 1) rfl
              · exact pow2_primeFactors_sub (a := 2) rfl
              · exact pow2_primeFactors_sub (a := 4) rfl
            refine ⟨hsub2.1, hsub2.2.trans ?_⟩
            intro x hx
            rw [Finset.mem_singleton.mp hx]
            simp
          · intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 3) (by omega) (by omega) rfl)
            · exact Or.inr (not_prime_of_mul_eq (a := 3) (b := 11) (by omega) (by omega) rfl)
          · have h2ne : (2 : ℕ) ∉ ({3, r} : Finset ℕ) := by simp; omega
            have h3ne : (3 : ℕ) ∉ ({r} : Finset ℕ) := by simp; omega
            rw [Finset.prod_insert h2ne, Finset.prod_insert h3ne, Finset.prod_singleton]
            have hfrac_le : (r : ℚ) / ((r : ℚ) - 1) ≤ 11 / 10 := by
              have hrQ : (11 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr11
              have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
              rw [div_le_div_iff₀ hr1 (by norm_num : (0 : ℚ) < 10)]
              linarith
            have hWsum : ∑ w ∈ ({1, 2, 4, 16} : Finset ℕ), (1 : ℚ) / (w : ℚ) = 29 / 16 := by
              norm_num
            rw [hWsum]
            norm_num at hfrac_le ⊢
            linarith
  · -- `3 ∉ Sodd`, so every `r ∈ Sodd` is a prime `≥ 5`
    have hSodd_ge5 : ∀ r ∈ Sodd, r.Prime ∧ 5 ≤ r := by
      intro r hr
      obtain ⟨hpr, h3le⟩ := hSodd_ge3 r hr
      have hne3 : r ≠ 3 := fun h => h3 (h ▸ hr)
      have hne4 : r ≠ 4 := fun h => by rw [h] at hpr; exact (by decide : ¬ Nat.Prime 4) hpr
      exact ⟨hpr, by omega⟩
    have hprod_le : ∏ r ∈ L.primeFactors, ((r : ℚ) / ((r : ℚ) - 1)) ≤ 35 / 12 := by
      rw [hL_eq, Finset.prod_insert (Finset.notMem_erase 2 _)]
      have h2f : ((2 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) - 1) = 2 := by norm_num
      rw [h2f]
      have hSodd_prod : ∏ r ∈ Sodd, ((r : ℚ) / ((r : ℚ) - 1)) ≤ 35 / 24 := by
        interval_cases hcard : Sodd.card
        · rw [Finset.card_eq_zero.mp hcard]; norm_num
        · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard
          have hr5 := (hSodd_ge5 r (by rw [hr_eq]; simp)).2
          rw [hr_eq, Finset.prod_singleton]
          have hrQ : (5 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr5
          have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
          have hle : (r : ℚ) / ((r : ℚ) - 1) ≤ 5 / 4 := by
            rw [div_le_div_iff₀ hr1 (by norm_num : (0 : ℚ) < 4)]; linarith
          linarith
        · obtain ⟨r₁, r₂, hne, hr_eq⟩ := Finset.card_eq_two.mp hcard
          have hr1 := hSodd_ge5 r₁ (by rw [hr_eq]; simp)
          have hr2 := hSodd_ge5 r₂ (by rw [hr_eq]; simp)
          rw [hr_eq, Finset.prod_pair hne]
          have hpair : (5 ≤ r₁ ∧ 7 ≤ r₂) ∨ (7 ≤ r₁ ∧ 5 ≤ r₂) := by
            have hne6₁ : r₁ ≠ 6 := fun h => by rw [h] at hr1; exact (by decide : ¬ Nat.Prime 6) hr1.1
            have hne6₂ : r₂ ≠ 6 := fun h => by rw [h] at hr2; exact (by decide : ¬ Nat.Prime 6) hr2.1
            omega
          have hstep : ∀ a b : ℕ, 5 ≤ a → 7 ≤ b →
              ((a : ℚ) / ((a : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) ≤ 35 / 24 := by
            intro a b ha hb
            have haQ : (5 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
            have hbQ : (7 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
            have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by linarith
            have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by linarith
            have h1 : (a : ℚ) / ((a : ℚ) - 1) ≤ 5 / 4 := by
              rw [div_le_div_iff₀ ha1 (by norm_num : (0 : ℚ) < 4)]; linarith
            have h2 : (b : ℚ) / ((b : ℚ) - 1) ≤ 7 / 6 := by
              rw [div_le_div_iff₀ hb1 (by norm_num : (0 : ℚ) < 6)]; linarith
            have h1_nn : (0 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := by positivity
            have h2_nn : (0 : ℚ) ≤ (b : ℚ) / ((b : ℚ) - 1) := by positivity
            nlinarith
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hstep r₁ r₂ ha hb
          · rw [mul_comm]; exact hstep r₂ r₁ hb ha
      linarith
    refine no_erdos273_of_smooth_excluded L.primeFactors {1, 2} hS_prime ?_ (by decide) ?_
      c p hp hpf_sub
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨by omega, by simp⟩
      · refine ⟨by omega, ?_⟩
        intro x hx
        rw [Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hx
        rwa [hx]
    · have hWsum : ∑ w ∈ ({1, 2} : Finset ℕ), (1 : ℚ) / (w : ℚ) = 3 / 2 := by norm_num
      rw [hWsum]
      linarith

/-! ## Section 7: Dirichlet `χ₃`-Character 3-Free Obstruction (`three_free_omega_ge_eleven`) -/

/-- The non-principal Dirichlet character modulo 3 taking values in `ℚ`. -/
def chi3 (n : ℕ) : ℚ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

theorem chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  unfold chi3
  rw [Nat.mul_mod]
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [ha, hb]

theorem chi3_pow (a k : ℕ) : chi3 (a ^ k) = (chi3 a) ^ k := by
  induction k with
  | zero => simp [chi3]
  | succ k ih => rw [pow_succ, pow_succ, chi3_mul, ih]

/-- Existence and exact Euler-product identities for the finite `S`-smooth exponent box
`∏_{r ∈ S} {1, r, ..., r^{K-1}}`. -/
private theorem exists_smoothBox (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) (K : ℕ) :
    ∃ B : Finset ℕ,
      (∀ n ∈ B, 0 < n ∧ n.primeFactors ⊆ S) ∧
      (∀ n, 0 < n → n.primeFactors ⊆ S → (∀ r ∈ S, n.factorization r < K) → n ∈ B) ∧
      (∑ n ∈ B, (1 : ℚ) / (n : ℚ) =
        ∏ r ∈ S, ∑ k ∈ Finset.range K, (1 / (r : ℚ)) ^ k) ∧
      (∑ n ∈ B, chi3 n / (n : ℚ) =
        ∏ r ∈ S, ∑ k ∈ Finset.range K, (chi3 r / (r : ℚ)) ^ k) := by
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨{1}, ?_, ?_, ?_, ?_⟩
      · intro n hn
        rw [Finset.mem_singleton.mp hn]
        exact ⟨by omega, by simp⟩
      · intro n hpos hpf _
        rw [Finset.mem_singleton]
        by_contra hne1
        obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
        exact Finset.notMem_empty q (hpf (Nat.mem_primeFactors.mpr ⟨hq, hqdvd, Nat.ne_of_gt hpos⟩))
      · simp
      · simp [chi3]
  | insert p S hp_not ih =>
      have hp_pr : p.Prime := hS p (Finset.mem_insert_self p S)
      have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
      obtain ⟨B, ih_mem, ih_cov, ih_sum1, ih_sum3⟩ := ih hS'
      let B' : Finset ℕ := (Finset.range K).biUnion (fun k => B.image (fun m => p ^ k * m))
      have hno_p : ∀ m ∈ B, ¬ (p ∣ m) := by
        intro m hm hdvd
        obtain ⟨hm_pos, hm_pf⟩ := ih_mem m hm
        exact hp_not (hm_pf (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, Nat.ne_of_gt hm_pos⟩))
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
          (fun k => B.image (fun m => p ^ k * m)) := by
        intro k₁ _ k₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨m₂, hm₂, heq⟩ := Finset.mem_image.mp hx₂
        have h1 : (p ^ k₁ * m₁).factorization p = k₁ := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp_pr.ne_zero) (Nat.ne_of_gt (ih_mem m₁ hm₁).1),
            Finsupp.add_apply, hp_pr.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (hno_p m₁ hm₁), add_zero]
        have h2 : (p ^ k₂ * m₂).factorization p = k₂ := by
          rw [Nat.factorization_mul (pow_ne_zero _ hp_pr.ne_zero) (Nat.ne_of_gt (ih_mem m₂ hm₂).1),
            Finsupp.add_apply, hp_pr.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (hno_p m₂ hm₂), add_zero]
        exact hne (by rw [← h1, ← heq, h2])
      have hinj_m : ∀ k, Function.Injective (fun m => p ^ k * m) :=
        fun k a b h => Nat.eq_of_mul_eq_mul_left (pow_pos hp_pr.pos k) h
      refine ⟨B', ?_, ?_, ?_, ?_⟩
      · intro n hn
        obtain ⟨k, _, hm⟩ := Finset.mem_biUnion.mp hn
        obtain ⟨m, hmS, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hm_pos, hm_pf⟩ := ih_mem m hmS
        refine ⟨Nat.mul_pos (pow_pos hp_pr.pos k) hm_pos, ?_⟩
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        rcases hq.1.dvd_mul.mp hq.2.1 with hqp | hqm
        · have hqp' := hq.1.dvd_of_dvd_pow hqp
          rw [(Nat.prime_dvd_prime_iff_eq hq.1 hp_pr).mp hqp']
          exact Finset.mem_insert_self p S
        · exact Finset.mem_insert_of_mem
            (hm_pf (Nat.mem_primeFactors.mpr ⟨hq.1, hqm, Nat.ne_of_gt hm_pos⟩))
      · intro n hn_pos hn_pf hfac
        set k := n.factorization p
        set m := n / p ^ k
        have hkK : k < K := hfac p (Finset.mem_insert_self p S)
        have hdvd : p ^ k ∣ n := Nat.ordProj_dvd n p
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (pow_pos hp_pr.pos k)
        have hm_pf : m.primeFactors ⊆ S := by
          intro q hq
          rw [Nat.mem_primeFactors] at hq
          have hqn : q ∣ n := dvd_trans hq.2.1 (Nat.div_dvd_of_dvd hdvd)
          have hqm := hn_pf (Nat.mem_primeFactors.mpr ⟨hq.1, hqn, Nat.ne_of_gt hn_pos⟩)
          rcases Finset.mem_insert.mp hqm with hqp | hqS
          · subst hqp
            have hpow1 : q ^ (k + 1) ∣ n := by
              rw [pow_succ]
              have h := mul_dvd_mul_left (q ^ k) hq.2.1
              rwa [Nat.mul_div_cancel' hdvd] at h
            have hle : k + 1 ≤ k :=
              (hq.1.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn_pos)).mp hpow1
            omega
          · exact hqS
        have hm_fac : ∀ r ∈ S, m.factorization r < K := by
          intro r hr
          have hle : m.factorization r ≤ n.factorization r :=
            (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hm_pos) (Nat.ne_of_gt hn_pos)).mpr
              (Nat.div_dvd_of_dvd hdvd) r
          exact lt_of_le_of_lt hle (hfac r (Finset.mem_insert_of_mem hr))
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkK, ?_⟩
        exact Finset.mem_image.mpr ⟨m, ih_cov m hm_pos hm_pf hm_fac, Nat.mul_div_cancel' hdvd⟩
      · rw [Finset.sum_biUnion hdisj, Finset.prod_insert hp_not, ← ih_sum1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => hinj_m k h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast
        ring
      · rw [Finset.sum_biUnion hdisj, Finset.prod_insert hp_not, ← ih_sum3, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => hinj_m k h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [chi3_mul, chi3_pow]
        push_cast
        ring

private theorem geom_sum_neg_inv_ge_of_odd (r M : ℕ) (hr : 2 ≤ r) :
    (r : ℚ) / ((r : ℚ) + 1) ≤ ∑ k ∈ Finset.range (2 * M + 1), (-(1 : ℚ) / (r : ℚ)) ^ k := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hmul := geom_sum_mul_sub_one (-(1 : ℚ) / (r : ℚ)) (2 * M + 1)
  have hodd_pow : (-(1 : ℚ) / (r : ℚ)) ^ (2 * M + 1) = -((1 / (r : ℚ)) ^ (2 * M + 1)) := by
    rw [show -(1 : ℚ) / (r : ℚ) = -(1 / (r : ℚ)) by ring, Odd.neg_pow ⟨M, rfl⟩]
  rw [hodd_pow] at hmul
  have hpow_nn : (0 : ℚ) ≤ (1 / (r : ℚ)) ^ (2 * M + 1) := by positivity
  have hden_pos : (0 : ℚ) < 1 + 1 / (r : ℚ) := by positivity
  have hmul_pos : (∑ k ∈ Finset.range (2 * M + 1), (-(1 : ℚ) / (r : ℚ)) ^ k) * (1 + 1 / (r : ℚ)) =
      1 + (1 / (r : ℚ)) ^ (2 * M + 1) := by
    calc (∑ k ∈ Finset.range (2 * M + 1), (-(1 : ℚ) / (r : ℚ)) ^ k) * (1 + 1 / (r : ℚ))
        = -((∑ k ∈ Finset.range (2 * M + 1), (-(1 : ℚ) / (r : ℚ)) ^ k) * (-(1 : ℚ) / (r : ℚ) - 1)) := by ring
      _ = -(-((1 / (r : ℚ)) ^ (2 * M + 1)) - 1) := by rw [hmul]
      _ = 1 + (1 / (r : ℚ)) ^ (2 * M + 1) := by ring
  have hge1 : (1 : ℚ) ≤ (∑ k ∈ Finset.range (2 * M + 1), (-(1 : ℚ) / (r : ℚ)) ^ k) * (1 + 1 / (r : ℚ)) := by
    linarith
  have hdiv_eq : 1 / (1 + 1 / (r : ℚ)) = (r : ℚ) / ((r : ℚ) + 1) := by
    have hr1_ne : (r : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  rw [← hdiv_eq]
  exact (div_le_iff₀ hden_pos).mpr hge1

private theorem geom_sum_pos_inv_ge_one (r M : ℕ) (hr : 2 ≤ r) :
    (1 : ℚ) ≤ ∑ k ∈ Finset.range (2 * M + 1), ((1 : ℚ) / (r : ℚ)) ^ k := by
  have h0 : 0 ∈ Finset.range (2 * M + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun k => ((1 : ℚ) / (r : ℚ)) ^ k)
    (fun k _ => by positivity) h0
  simpa using hle

/-- First 9 primes `≥ 5`. -/
def first9PrimesGe5List : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31]
def first9PrimesGe5 : Finset ℕ := first9PrimesGe5List.toFinset

/-- First 9 primes `≥ 5` with `p ≡ 2 (mod 3)`. -/
def first9Primes2Mod3List : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59]
def first9Primes2Mod3 : Finset ℕ := first9Primes2Mod3List.toFinset

private theorem mem_first9PrimesGe5 {x : ℕ} (hx : x.Prime) (h5 : 5 ≤ x) (h31 : x ≤ 31) :
    x ∈ first9PrimesGe5 := by
  by_cases h5' : x = 5
  · subst h5'; decide
  · have hne6 : x ≠ 6 := fun h => by rw [h] at hx; exact (by decide : ¬ Nat.Prime 6) hx
    have h7 : 7 ≤ x := by omega
    have hs := passesSmallSieve_of_prime hx h7
    have hchk : checkInterval (fun n => !passesSmallSieve n || decide (n ∈ first9PrimesGe5List)) 7 25 = true := by
      decide
    have hmem := checkInterval_sound _ 7 25 hchk x h7 (by omega)
    simp only [hs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
    exact List.mem_toFinset.mpr hmem

private theorem mem_first9Primes2Mod3 {x : ℕ} (hx : x.Prime) (h5 : 5 ≤ x) (hmod : x % 3 = 2)
    (h59 : x ≤ 59) : x ∈ first9Primes2Mod3 := by
  by_cases h5' : x = 5
  · subst h5'; decide
  · have hne6 : x ≠ 6 := fun h => by rw [h] at hx; exact (by decide : ¬ Nat.Prime 6) hx
    have h7 : 7 ≤ x := by omega
    have hs := passesSmallSieve_of_prime hx h7
    have hchk : checkInterval (fun n => !(n % 3 == 2) || !passesSmallSieve n ||
        decide (n ∈ first9Primes2Mod3List)) 7 53 = true := by decide
    have hmem := checkInterval_sound _ 7 53 hchk x h7 (by omega)
    have hmodb : (x % 3 == 2) = true := beq_iff_eq.mpr hmod
    simp only [hmodb, hs, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
    exact List.mem_toFinset.mpr hmem

private theorem prod_toFinset_eq (l : List ℕ) (hnd : l.Nodup) (f : ℕ → ℚ) :
    ∏ x ∈ l.toFinset, f x = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.toFinset_cons, Finset.prod_insert (by simpa [List.mem_toFinset] using hnd.1),
        List.map_cons, List.prod_cons, ih hnd.2]

private theorem prod_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hf_t : ∀ x ∈ t, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
      have hfg_t : ∀ x ∈ t, f x ≤ g x := fun x hx => hfg x (Finset.mem_insert_of_mem hx)
      have hga : 0 ≤ g a := le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t))
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t)) (ih hf_t hfg_t)
        (Finset.prod_nonneg hf_t) hga

private theorem prod_euler_le_of_card_le (A B : Finset ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hB_bounds : ∀ y ∈ B, 2 ≤ y ∧ y ≤ M)
    (hA_hi : ∀ x ∈ A \ B, M ≤ x)
    (hcard : A.card ≤ B.card) :
    ∏ x ∈ A, ((x : ℚ) / ((x : ℚ) - 1)) ≤ ∏ y ∈ B, ((y : ℚ) / ((y : ℚ) - 1)) := by
  have hsplitA : A = (A ∩ B) ∪ (A \ B) := by ext x; by_cases hx : x ∈ B <;> simp [hx]
  have hsplitB : B = (A ∩ B) ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hdisjA : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisjB : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hcard_hi : (A \ B).card ≤ (B \ A).card := by
    have hA : A.card = (A ∩ B).card + (A \ B).card := by
      conv_lhs => rw [hsplitA]; exact Finset.card_union_of_disjoint hdisjA
    have hB : B.card = (A ∩ B).card + (B \ A).card := by
      conv_lhs => rw [hsplitB]; exact Finset.card_union_of_disjoint hdisjB
    omega
  have hMQ : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have hM1_pos : (0 : ℚ) < (M : ℚ) - 1 := by linarith
  have hMfrac_ge1 : (1 : ℚ) ≤ (M : ℚ) / ((M : ℚ) - 1) := by
    rw [le_div_iff₀ hM1_pos]; linarith
  have hA_le : ∏ x ∈ A \ B, ((x : ℚ) / ((x : ℚ) - 1)) ≤
      ((M : ℚ) / ((M : ℚ) - 1)) ^ (A \ B).card := by
    calc ∏ x ∈ A \ B, ((x : ℚ) / ((x : ℚ) - 1))
        ≤ ∏ _x ∈ A \ B, ((M : ℚ) / ((M : ℚ) - 1)) := by
            refine prod_le_prod_rat (A \ B) _ _ (fun x hx => ?_) (fun x hx => ?_)
            · have hxQ : (M : ℚ) ≤ (x : ℚ) := by exact_mod_cast hA_hi x hx
              have : (0 : ℚ) < (x : ℚ) - 1 := by linarith
              positivity
            · have hxQ : (M : ℚ) ≤ (x : ℚ) := by exact_mod_cast hA_hi x hx
              have hx1 : (0 : ℚ) < (x : ℚ) - 1 := by linarith
              rw [div_le_div_iff₀ hx1 hM1_pos]; nlinarith
      _ = ((M : ℚ) / ((M : ℚ) - 1)) ^ (A \ B).card := by simp [div_pow]
  have hB_ge : ((M : ℚ) / ((M : ℚ) - 1)) ^ (B \ A).card ≤
      ∏ y ∈ B \ A, ((y : ℚ) / ((y : ℚ) - 1)) := by
    calc ((M : ℚ) / ((M : ℚ) - 1)) ^ (B \ A).card
        = ∏ _y ∈ B \ A, ((M : ℚ) / ((M : ℚ) - 1)) := by simp [div_pow]
      _ ≤ ∏ y ∈ B \ A, ((y : ℚ) / ((y : ℚ) - 1)) := by
            refine prod_le_prod_rat (B \ A) _ _ (fun _ _ => by positivity) (fun y hy => ?_)
            have hyB := hB_bounds y (Finset.mem_sdiff.mp hy).1
            have hy2Q : (2 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hyB.1
            have hy1 : (0 : ℚ) < (y : ℚ) - 1 := by linarith
            have hyQ : (y : ℚ) ≤ (M : ℚ) := by exact_mod_cast hyB.2
            rw [div_le_div_iff₀ hM1_pos hy1]; nlinarith
  have hpow_le : ((M : ℚ) / ((M : ℚ) - 1)) ^ (A \ B).card ≤
      ((M : ℚ) / ((M : ℚ) - 1)) ^ (B \ A).card :=
    pow_le_pow_right₀ hMfrac_ge1 hcard_hi
  have hlo_nn : (0 : ℚ) ≤ ∏ x ∈ A ∩ B, ((x : ℚ) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => by
      have hxB := hB_bounds x (Finset.mem_inter.mp hx).2
      have hx2Q : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hxB.1
      have : (0 : ℚ) < (x : ℚ) - 1 := by linarith
      positivity
  conv_lhs => rw [hsplitA]
  conv_rhs => rw [hsplitB]
  rw [Finset.prod_union hdisjA, Finset.prod_union hdisjB]
  exact mul_le_mul_of_nonneg_left (hA_le.trans (hpow_le.trans hB_ge)) hlo_nn

private theorem prod_chi3_ge_of_card_le (A B : Finset ℕ) (M : ℕ) (hM : 2 ≤ M)
    (hB_bounds : ∀ y ∈ B, 2 ≤ y ∧ y ≤ M)
    (hA_hi : ∀ x ∈ A \ B, M ≤ x)
    (hcard : A.card ≤ B.card) :
    ∏ y ∈ B, ((y : ℚ) / ((y : ℚ) + 1)) ≤ ∏ x ∈ A, ((x : ℚ) / ((x : ℚ) + 1)) := by
  have hsplitA : A = (A ∩ B) ∪ (A \ B) := by ext x; by_cases hx : x ∈ B <;> simp [hx]
  have hsplitB : B = (A ∩ B) ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hdisjA : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisjB : Disjoint (A ∩ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hcard_hi : (A \ B).card ≤ (B \ A).card := by
    have hA : A.card = (A ∩ B).card + (A \ B).card := by
      conv_lhs => rw [hsplitA]; exact Finset.card_union_of_disjoint hdisjA
    have hB : B.card = (A ∩ B).card + (B \ A).card := by
      conv_lhs => rw [hsplitB]; exact Finset.card_union_of_disjoint hdisjB
    omega
  have hM1_pos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
  have hMfrac_le1 : (M : ℚ) / ((M : ℚ) + 1) ≤ 1 := by
    rw [div_le_one hM1_pos]; linarith
  have hMfrac_nn : (0 : ℚ) ≤ (M : ℚ) / ((M : ℚ) + 1) := by positivity
  have hB_le : ∏ y ∈ B \ A, ((y : ℚ) / ((y : ℚ) + 1)) ≤
      ((M : ℚ) / ((M : ℚ) + 1)) ^ (B \ A).card := by
    calc ∏ y ∈ B \ A, ((y : ℚ) / ((y : ℚ) + 1))
        ≤ ∏ _y ∈ B \ A, ((M : ℚ) / ((M : ℚ) + 1)) := by
            refine prod_le_prod_rat (B \ A) _ _ (fun _ _ => by positivity) (fun y hy => ?_)
            have hyB := hB_bounds y (Finset.mem_sdiff.mp hy).1
            have hy1 : (0 : ℚ) < (y : ℚ) + 1 := by positivity
            have hyQ : (y : ℚ) ≤ (M : ℚ) := by exact_mod_cast hyB.2
            rw [div_le_div_iff₀ hy1 hM1_pos]; nlinarith
      _ = ((M : ℚ) / ((M : ℚ) + 1)) ^ (B \ A).card := by simp [div_pow]
  have hA_ge : ((M : ℚ) / ((M : ℚ) + 1)) ^ (A \ B).card ≤
      ∏ x ∈ A \ B, ((x : ℚ) / ((x : ℚ) + 1)) := by
    calc ((M : ℚ) / ((M : ℚ) + 1)) ^ (A \ B).card
        = ∏ _x ∈ A \ B, ((M : ℚ) / ((M : ℚ) + 1)) := by simp [div_pow]
      _ ≤ ∏ x ∈ A \ B, ((x : ℚ) / ((x : ℚ) + 1)) := by
            refine prod_le_prod_rat (A \ B) _ _ (fun _ _ => by positivity) (fun x hx => ?_)
            have hxM := hA_hi x hx
            have hx1 : (0 : ℚ) < (x : ℚ) + 1 := by positivity
            have hxQ : (M : ℚ) ≤ (x : ℚ) := by exact_mod_cast hxM
            rw [div_le_div_iff₀ hM1_pos hx1]; nlinarith
  have hpow_le : ((M : ℚ) / ((M : ℚ) + 1)) ^ (B \ A).card ≤
      ((M : ℚ) / ((M : ℚ) + 1)) ^ (A \ B).card :=
    pow_le_pow_of_le_one hMfrac_nn hMfrac_le1 hcard_hi
  have hlo_nn : (0 : ℚ) ≤ ∏ x ∈ A ∩ B, ((x : ℚ) / ((x : ℚ) + 1)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  conv_lhs => rw [hsplitB]
  conv_rhs => rw [hsplitA]
  rw [Finset.prod_union hdisjB, Finset.prod_union hdisjA]
  exact mul_le_mul_of_nonneg_left (hB_le.trans (hpow_le.trans hA_ge)) hlo_nn

/-- **Dirichlet `χ₃`-Character 3-Free Obstruction (`three_free_omega_ge_eleven`)**:
If no modulus `p_i - 1` of an Erdős #273 solution is divisible by `3`, then `lcm_i (p_i - 1)`
must have at least `11` distinct prime factors. -/
theorem three_free_omega_ge_eleven (c : StrictCoveringSystem ℤ)
    (p : c.ι → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 5 ≤ p i ∧ c.moduli i = Ideal.span {((p i - 1 : ℕ) : ℤ)})
    (h3free : ∀ i, ¬ (3 ∣ (p i - 1))) :
    let _ := c.fintypeIndex
    11 ≤ (Finset.univ.lcm (fun i => p i - 1)).primeFactors.card := by
  let _ := c.fintypeIndex
  let _ := Classical.decEq c.ι
  set L : ℕ := Finset.univ.lcm (fun i => p i - 1)
  have hL_ne : L ≠ 0 := by
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨i, _, hi⟩ := h0
    have := (hp i).2.1
    omega
  have hS_prime : ∀ r ∈ L.primeFactors, r.Prime := fun r hr => (Nat.mem_primeFactors.mp hr).1
  have h2_mem : 2 ∈ L.primeFactors := by
    have hcov0 : (0 : ℤ) ∈ ⋃ i, c.coset i := by rw [c.iUnion_cosets]; exact Set.mem_univ 0
    rw [Set.mem_iUnion] at hcov0
    obtain ⟨i₀, _⟩ := hcov0
    obtain ⟨hpr, h5, _⟩ := hp i₀
    have hodd : p i₀ % 2 = 1 := by rcases hpr.eq_two_or_odd with h2 | hodd <;> [omega; exact hodd]
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_trans (by omega : 2 ∣ p i₀ - 1) (Finset.dvd_lcm (Finset.mem_univ i₀)), hL_ne⟩
  have h3_not : 3 ∉ L.primeFactors := by
    intro h3
    have h3dvd : 3 ∣ L := (Nat.mem_primeFactors.mp h3).2.1
    have hex : ∃ i ∈ (Finset.univ : Finset c.ι), 3 ∣ (p i - 1) := by
      have : ∀ (T : Finset c.ι), 3 ∣ T.lcm (fun i => p i - 1) → ∃ i ∈ T, 3 ∣ (p i - 1) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
            intro h; simp at h
        | insert a s ha ih =>
            intro h
            rw [Finset.lcm_insert] at h
            have hmul : 3 ∣ (p a - 1) * s.lcm (fun i => p i - 1) :=
              dvd_trans h (Nat.lcm_dvd_mul _ _)
            rcases Nat.prime_three.dvd_mul.mp hmul with h1 | h2
            · exact ⟨a, Finset.mem_insert_self a s, h1⟩
            · obtain ⟨i, hi, h3i⟩ := ih h2
              exact ⟨i, Finset.mem_insert_of_mem hi, h3i⟩
      exact this Finset.univ h3dvd
    obtain ⟨i, _, h3i⟩ := hex
    exact h3free i h3i
  dsimp only
  by_contra hlt
  push Not at hlt
  have hL_card : L.primeFactors.card < 11 := hlt
  have hlb := parity_conservation_half_ge_three_halves c p hp
  dsimp only at hlb
  have hinj_p := injective_prime_of_moduli c p hp
  let q : c.ι → ℕ := fun i => (p i - 1) / 2
  have h2q : ∀ i, 2 * q i = p i - 1 := by
    intro i
    obtain ⟨hpr, h5, _⟩ := hp i
    rcases hpr.eq_two_or_odd with h2 | hodd <;> [omega; (dsimp only [q]; omega)]
  have hinj_q : Function.Injective q := by
    intro i j hij
    apply hinj_p
    have h1 := h2q i; have h2 := h2q j; have h5i := (hp i).2.1; have h5j := (hp j).2.1
    omega
  let Q3 := (Finset.univ.filter (fun i => 7 ≤ p i)).image q
  have hsum_eq :
      ∑ i ∈ Finset.univ.filter (fun i => 7 ≤ p i), (1 : ℚ) / (q i : ℚ) =
      ∑ n ∈ Q3, (1 : ℚ) / (n : ℚ) :=
    (Finset.sum_image (f := fun n : ℕ => (1 : ℚ) / (n : ℚ)) (fun a _ b _ h => hinj_q h)).symm
  have h2_not_Q3 : 2 ∉ Q3 := by
    intro h2
    obtain ⟨i, hi, hqi⟩ := Finset.mem_image.mp h2
    have h7 : 7 ≤ p i := (Finset.mem_filter.mp hi).2
    have := h2q i
    omega
  let F := insert 2 Q3
  -- Pick odd exponent bound `K = 2 * M + 1` covering all elements of `F`
  let M : ℕ := L.primeFactors.sup (fun r => F.sup (fun n => n.factorization r)) + 1
  let K : ℕ := 2 * M + 1
  obtain ⟨B, hbox_mem, hbox_cov, hbox_sum1, hbox_sum3⟩ := exists_smoothBox L.primeFactors hS_prime K
  have hF_sub : F ⊆ B := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hnQ
    · refine hbox_cov 2 (by omega) ?_ ?_
      · intro r hr
        rw [Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hr
        rwa [hr]
      · intro r hr
        have hle : (2 : ℕ).factorization r ≤ F.sup (fun x => x.factorization r) :=
          Finset.le_sup (f := fun x => x.factorization r) (Finset.mem_insert_self 2 Q3)
        have hle2 : F.sup (fun x => x.factorization r) ≤
            L.primeFactors.sup (fun s => F.sup (fun x => x.factorization s)) :=
          Finset.le_sup (f := fun s => F.sup (fun x => x.factorization s)) hr
        omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hnQ
      have h7 : 7 ≤ p i := (Finset.mem_filter.mp hi).2
      have h2qi := h2q i
      refine hbox_cov (q i) (by omega) ?_ ?_
      · intro r hr
        rw [Nat.mem_primeFactors] at hr ⊢
        exact ⟨hr.1, dvd_trans (dvd_trans hr.2.1 ⟨2, by omega⟩) (Finset.dvd_lcm (Finset.mem_univ i)), hL_ne⟩
      · intro r hr
        have hle : (q i).factorization r ≤ F.sup (fun x => x.factorization r) :=
          Finset.le_sup (f := fun x => x.factorization r) (Finset.mem_insert_of_mem hnQ)
        have hle2 : F.sup (fun x => x.factorization r) ≤
            L.primeFactors.sup (fun s => F.sup (fun x => x.factorization s)) :=
          Finset.le_sup (f := fun s => F.sup (fun x => x.factorization s)) hr
        omega
  -- Every `n ∈ F` satisfies `n % 3 = 2`, so `(1 - chi3 n) / (2 * n) = 1 / n`
  have hF_mod3 : ∀ n ∈ F, n % 3 = 2 := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hnQ
    · rfl
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hnQ
      have h7 : 7 ≤ p i := (Finset.mem_filter.mp hi).2
      have h2qi := h2q i
      have hne0 : q i % 3 ≠ 0 := by
        intro h0
        exact h3free i (by omega)
      have hne1 : q i % 3 ≠ 1 := by
        have hpeq : 2 * q i + 1 = p i := by omega
        exact not_mod_three_eq_one (by omega) (hpeq.symm ▸ (hp i).1)
      omega
  have hbox_nn : ∀ n ∈ B, (0 : ℚ) ≤ (1 - chi3 n) / (2 * (n : ℚ)) := by
    intro n _
    have hchi_le : chi3 n ≤ 1 := by unfold chi3; split <;> [norm_num; (split <;> norm_num)]
    have hnn : (0 : ℚ) ≤ 1 - chi3 n := by linarith
    positivity
  have hsumF_le :
      ∑ n ∈ F, (1 : ℚ) / (n : ℚ) ≤
      (∑ n ∈ B, (1 : ℚ) / (n : ℚ) -
        ∑ n ∈ B, chi3 n / (n : ℚ)) / 2 := by
    have hlhs : ∑ n ∈ F, (1 : ℚ) / (n : ℚ) = ∑ n ∈ F, (1 - chi3 n) / (2 * (n : ℚ)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hmod : n % 3 = 2 := hF_mod3 n hn
      have hchi : chi3 n = -1 := by unfold chi3; simp [hmod]
      rw [hchi]; ring
    have hrhs :
        ∑ n ∈ B, (1 - chi3 n) / (2 * (n : ℚ)) =
        (∑ n ∈ B, (1 : ℚ) / (n : ℚ) -
          ∑ n ∈ B, chi3 n / (n : ℚ)) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hlhs, ← hrhs]
    exact Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun n hn _ => hbox_nn n hn)
  -- Bound `P_+^box ≤ 2 * ∏_{first9PrimesGe5} r/(r-1)` and `P_-^box ≥ (2/3) * ∏_{first9Primes2Mod3} r/(r+1)`
  let Sodd := L.primeFactors.erase 2
  have hSodd_card : Sodd.card ≤ 9 := by
    dsimp only [Sodd]
    rw [Finset.card_erase_of_mem h2_mem]
    omega
  have hL_eq : L.primeFactors = insert 2 Sodd := (Finset.insert_erase h2_mem).symm
  have hSodd_ge5 : ∀ r ∈ Sodd, r.Prime ∧ 5 ≤ r := by
    intro r hr
    have hne2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
    have hmemL : r ∈ L.primeFactors := (Finset.mem_erase.mp hr).2
    have hpr : r.Prime := hS_prime r hmemL
    have hne3 : r ≠ 3 := fun h => h3_not (h ▸ hmemL)
    have hne4 : r ≠ 4 := fun h => by rw [h] at hpr; exact (by decide : ¬ Nat.Prime 4) hpr
    exact ⟨hpr, by have := hpr.two_le; omega⟩
  have hPp_le :
      ∑ n ∈ B, (1 : ℚ) / (n : ℚ) ≤
      2 * ∏ r ∈ first9PrimesGe5, ((r : ℚ) / ((r : ℚ) - 1)) := by
    rw [hbox_sum1]
    have hstep1 : ∏ r ∈ L.primeFactors, ∑ k ∈ Finset.range K, (1 / (r : ℚ)) ^ k ≤
        ∏ r ∈ L.primeFactors, ((r : ℚ) / ((r : ℚ) - 1)) :=
      prod_le_prod_rat L.primeFactors _ _
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (fun r hr => geom_sum_inv_le r K (hS_prime r hr).two_le)
    have hprod_eq : ∏ r ∈ L.primeFactors, ((r : ℚ) / ((r : ℚ) - 1)) =
        2 * ∏ r ∈ Sodd, ((r : ℚ) / ((r : ℚ) - 1)) := by
      rw [hL_eq, Finset.prod_insert (Finset.notMem_erase 2 _)]
      have h2f : ((2 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) - 1) = 2 := by norm_num
      rw [h2f]
    have hSodd_le : ∏ r ∈ Sodd, ((r : ℚ) / ((r : ℚ) - 1)) ≤
        ∏ r ∈ first9PrimesGe5, ((r : ℚ) / ((r : ℚ) - 1)) := by
      refine prod_euler_le_of_card_le Sodd first9PrimesGe5 31 (by omega) (by decide) ?_ ?_
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        obtain ⟨hpr, h5⟩ := hSodd_ge5 x hx.1
        by_contra hle
        exact hx.2 (mem_first9PrimesGe5 hpr h5 (by omega))
      · have h9 : first9PrimesGe5.card = 9 := by decide
        omega
    linarith [mul_le_mul_of_nonneg_left hSodd_le (by norm_num : (0 : ℚ) ≤ 2)]
  have hPm_ge :
      (2 / 3 : ℚ) * ∏ r ∈ first9Primes2Mod3, ((r : ℚ) / ((r : ℚ) + 1)) ≤
      ∑ n ∈ B, chi3 n / (n : ℚ) := by
    rw [hbox_sum3]
    have hfactor_ge : ∀ r ∈ L.primeFactors,
        (if r % 3 = 2 then (r : ℚ) / ((r : ℚ) + 1) else 1) ≤
        ∑ k ∈ Finset.range K, (chi3 r / (r : ℚ)) ^ k := by
      intro r hr
      have hr2 : 2 ≤ r := (hS_prime r hr).two_le
      have hne3 : r ≠ 3 := fun h => h3_not (h ▸ hr)
      have hmod : r % 3 = 1 ∨ r % 3 = 2 := by
        have hnot0 : r % 3 ≠ 0 := by
          intro h0
          have hdvd : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
          exact hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS_prime r hr)).mp hdvd).symm
        omega
      rcases hmod with h1 | h2
      · have hchi : chi3 r = 1 := by unfold chi3; simp [h1]
        have hnot2 : r % 3 ≠ 2 := by omega
        simp only [hnot2, ↓reduceIte, hchi]
        exact geom_sum_pos_inv_ge_one r M hr2
      · have hchi : chi3 r = -1 := by unfold chi3; simp [h2]
        simp only [h2, ↓reduceIte, hchi]
        exact geom_sum_neg_inv_ge_of_odd r M hr2
    have hstep1 :
        ∏ r ∈ L.primeFactors, (if r % 3 = 2 then (r : ℚ) / ((r : ℚ) + 1) else 1) ≤
        ∏ r ∈ L.primeFactors, ∑ k ∈ Finset.range K, (chi3 r / (r : ℚ)) ^ k :=
      prod_le_prod_rat L.primeFactors _ _
        (fun _ _ => by split <;> positivity)
        hfactor_ge
    let S2 := Sodd.filter (fun r => r % 3 = 2)
    have hprod_eq :
        ∏ r ∈ L.primeFactors, (if r % 3 = 2 then (r : ℚ) / ((r : ℚ) + 1) else 1) =
        (2 / 3 : ℚ) * ∏ r ∈ S2, ((r : ℚ) / ((r : ℚ) + 1)) := by
      rw [hL_eq, Finset.prod_insert (Finset.notMem_erase 2 _)]
      have h2f : (if (2 : ℕ) % 3 = 2 then ((2 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) + 1) else 1) = 2 / 3 := by
        norm_num
      rw [h2f, ← Finset.prod_filter]
    have hS2_ge : ∏ r ∈ first9Primes2Mod3, ((r : ℚ) / ((r : ℚ) + 1)) ≤
        ∏ r ∈ S2, ((r : ℚ) / ((r : ℚ) + 1)) := by
      refine prod_chi3_ge_of_card_le S2 first9Primes2Mod3 59 (by omega) (by decide) ?_ ?_
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        have hxs := Finset.mem_filter.mp hx.1
        obtain ⟨hpr, h5⟩ := hSodd_ge5 x hxs.1
        by_contra hle
        exact hx.2 (mem_first9Primes2Mod3 hpr h5 hxs.2 (by omega))
      · have h9 : first9Primes2Mod3.card = 9 := by decide
        have hle : S2.card ≤ Sodd.card := Finset.card_filter_le Sodd (fun r => r % 3 = 2)
        omega
    have hmul := mul_le_mul_of_nonneg_left hS2_ge (by norm_num : (0 : ℚ) ≤ 2 / 3)
    linarith
  have hnum :
      (2 * ∏ r ∈ first9PrimesGe5, ((r : ℚ) / ((r : ℚ) - 1)) -
        (2 / 3 : ℚ) * ∏ r ∈ first9Primes2Mod3, ((r : ℚ) / ((r : ℚ) + 1))) / 2 - 1 / 2 < 3 / 2 := by
    rw [first9PrimesGe5, first9Primes2Mod3,
      prod_toFinset_eq first9PrimesGe5List (by decide),
      prod_toFinset_eq first9Primes2Mod3List (by decide)]
    norm_num [first9PrimesGe5List, first9Primes2Mod3List]
  have hF_sum : ∑ n ∈ F, (1 : ℚ) / (n : ℚ) = 1 / 2 + ∑ n ∈ Q3, (1 : ℚ) / (n : ℚ) := by
    rw [Finset.sum_insert h2_not_Q3]
    norm_num
  linarith

/-! ## Section 8: Generalized Composite Leaf-Killing Disjointness & Coverage -/

/-- The `K`-primary part of `M`: `M_K = ∏_{p ∈ K.primeFactors} p ^ (M.factorization p)`. -/
def kPart (M K : ℕ) : ℕ :=
  ∏ p ∈ K.primeFactors, p ^ (M.factorization p)

/-- The `K`-coprime part of `M`: `M'_K = M / M_K`. -/
def kCoprimePart (M K : ℕ) : ℕ :=
  M / kPart M K

/-- The composite leaf-killing pool `P(M; K) = {K * M_K * d : d ∣ M'_K}`. -/
def compositeKillPool (M K : ℕ) : Set ℕ :=
  {q : ℕ | ∃ d : ℕ, d ∣ kCoprimePart M K ∧ q = K * kPart M K * d}

theorem kPart_dvd (M K : ℕ) (hM : M ≠ 0) : kPart M K ∣ M := by
  have hprod : ∏ p ∈ M.primeFactors, p ^ (M.factorization p) = M :=
    (Nat.prod_primeFactors_pow_factorization hM).symm
  have hsub : kPart M K ∣ ∏ p ∈ M.primeFactors, p ^ (M.factorization p) := by
    have hsplit : kPart M K = ∏ p ∈ K.primeFactors ∩ M.primeFactors, p ^ (M.factorization p) := by
      dsimp only [kPart]
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot => ?_
      have hnotM : p ∉ M.primeFactors := fun hM' => hnot (Finset.mem_inter.mpr ⟨hp, hM'⟩)
      have h0 : M.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_contra h
        push Not at h
        exact hnotM (Nat.mem_primeFactors.mpr ⟨h.1, h.2.1, h.2.2⟩)
      simp [h0]
    rw [hsplit]
    exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
  rwa [hprod] at hsub

theorem coprime_kCoprimePart (M K : ℕ) (hM : 0 < M) (hK : 0 < K) :
    Nat.Coprime K (kCoprimePart M K) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
  have hrK : r ∣ K := dvd_trans hr_dvd (Nat.gcd_dvd_left K _)
  have hrM' : r ∣ kCoprimePart M K := dvd_trans hr_dvd (Nat.gcd_dvd_right K _)
  have hr_memK : r ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_pr, hrK, Nat.ne_of_gt hK⟩
  have hr_pow_dvd : r ^ (M.factorization r) ∣ kPart M K :=
    Finset.dvd_prod_of_mem (fun p => p ^ (M.factorization p)) hr_memK
  have hmul_dvd : r ^ (M.factorization r + 1) ∣ M := by
    have h := mul_dvd_mul hr_pow_dvd hrM'
    dsimp only [kCoprimePart] at h
    rw [← pow_succ, Nat.mul_div_cancel' (kPart_dvd M K (Nat.ne_of_gt hM))] at h
    exact h
  have hle : M.factorization r + 1 ≤ M.factorization r :=
    (hr_pr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hM)).mp hmul_dvd
  omega

/-- **Exact Recovery Identity (`K = q / gcd(q, M)`)**: For any `M ≥ 1`, `K ≥ 1`, and
`d ∣ kCoprimePart M K`, setting `q = K * kPart M K * d` satisfies `q / Nat.gcd q M = K`. -/
theorem composite_kill_recover_K {M K d : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hd : d ∣ kCoprimePart M K) :
    (K * kPart M K * d) / Nat.gcd (K * kPart M K * d) M = K := by
  have hpart_dvd : kPart M K ∣ M := kPart_dvd M K (Nat.ne_of_gt hM)
  have hM_eq : M = kPart M K * kCoprimePart M K := (Nat.mul_div_cancel' hpart_dvd).symm
  have hcop_K_M' : Nat.Coprime K (kCoprimePart M K) := coprime_kCoprimePart M K hM hK
  have hpart_pos : 0 < kPart M K :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hM_eq; omega)
  have hd_pos : 0 < d := by
    have hM'_pos : 0 < kCoprimePart M K :=
      Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hM_eq; omega)
    exact Nat.pos_of_dvd_of_pos hd hM'_pos
  have hgcd : Nat.gcd (K * kPart M K * d) M = kPart M K * d := by
    calc Nat.gcd (K * kPart M K * d) M
        = Nat.gcd (kPart M K * (K * d)) (kPart M K * kCoprimePart M K) := by
            rw [show K * kPart M K * d = kPart M K * (K * d) by ring]
            exact congrArg (Nat.gcd (kPart M K * (K * d))) hM_eq
      _ = kPart M K * Nat.gcd (K * d) (kCoprimePart M K) := Nat.gcd_mul_left _ _ _
      _ = kPart M K * Nat.gcd d (kCoprimePart M K) := by
            rw [hcop_K_M'.gcd_mul_left_cancel]
      _ = kPart M K * d := by rw [Nat.gcd_eq_left hd]
  rw [hgcd, show K * kPart M K * d = (kPart M K * d) * K by ring]
  exact Nat.mul_div_right K (Nat.mul_pos hpart_pos hd_pos)

/-- **Generalized Composite Leaf-Killing Pairwise Disjointness**:
For any `M ≥ 1`, the composite leaf-killing pools `compositeKillPool M K` are pairwise disjoint
across all `K ≥ 1`. -/
theorem composite_leaf_killing_disjoint {M K₁ K₂ q : ℕ} (hM : 0 < M) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (h1 : q ∈ compositeKillPool M K₁) (h2 : q ∈ compositeKillPool M K₂) : K₁ = K₂ := by
  obtain ⟨d₁, hd₁, hq₁⟩ := h1
  obtain ⟨d₂, hd₂, hq₂⟩ := h2
  have hk1 := composite_kill_recover_K hM hK₁ hd₁
  have hk2 := composite_kill_recover_K hM hK₂ hd₂
  rw [← hq₁] at hk1
  rw [← hq₂] at hk2
  exact hk1.symm.trans hk2

/-- **Generalized Composite Leaf-Killing Coverage**:
Given any residue class `x ≡ u (mod M)` and any `K ≥ 1` divisors `d : Fin K → ℕ` of
`kCoprimePart M K`, the `K` congruences `x ≡ u + j * M (mod K * kPart M K * d j)` cover every
integer `x ≡ u (mod M)` (mapping 1-to-1 to `CoverTree.split` of arity `K`). -/
theorem composite_leaf_kill_covers {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (d : Fin K → ℕ) (hd : ∀ j, d j ∣ kCoprimePart M K)
    (u : ℕ) (x : ℤ) (hx : (M : ℤ) ∣ (x - (u : ℤ))) :
    ∃ j : Fin K, ((K * kPart M K * d j : ℕ) : ℤ) ∣ (x - ((u + j.1 * M : ℕ) : ℤ)) := by
  obtain ⟨k, hk⟩ := hx
  have hKZ : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK
  have hrem_nn : 0 ≤ k % (K : ℤ) := Int.emod_nonneg k (ne_of_gt hKZ)
  have hrem_lt : k % (K : ℤ) < (K : ℤ) := Int.emod_lt_of_pos k hKZ
  let j : Fin K := ⟨(k % (K : ℤ)).toNat, by omega⟩
  refine ⟨j, ?_⟩
  have hKM_dvd : ((K * M : ℕ) : ℤ) ∣ (x - ((u + j.1 * M : ℕ) : ℤ)) := by
    refine ⟨k / (K : ℤ), ?_⟩
    have htoNat : (j.1 : ℤ) = k % (K : ℤ) := Int.toNat_of_nonneg hrem_nn
    have hdiv := Int.mul_ediv_add_emod k (K : ℤ)
    push_cast
    rw [htoNat]
    nlinarith
  have hdvd_nat : K * kPart M K * d j ∣ K * M := by
    have hM_eq : M = kPart M K * kCoprimePart M K :=
      (Nat.mul_div_cancel' (kPart_dvd M K (Nat.ne_of_gt hM))).symm
    conv_rhs => rw [hM_eq, ← mul_assoc]
    exact mul_dvd_mul_left (K * kPart M K) (hd j)
  exact dvd_trans (Int.natCast_dvd_natCast.mpr hdvd_nat) hKM_dvd

end Erdos273
