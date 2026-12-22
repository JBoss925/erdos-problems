module

public import Erdos558.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Bertrand

/-!
# Erdős Problem #558 — Algebraic Lower Bounds for $C_4 = K_{2,2}$

This module formalizes the Lazebnik–Woldar / Ling algebraic construction giving
`HasAvoidingColoring q 2 2 (q ^ 2 + 1)` (hence `q ^ 2 + 2 ≤ R_q(C_4)`) for **every**
prime power `q` (both odd and even), together with the Bertrand-postulate quadratic lower
bound for all `k ≥ 2`.

## Construction

Over any finite field `F` of cardinality `q`, take vertex set `Option (F × F)` (size `q^2 + 1`)
and color set `F` (size `q`), with symmetric edge coloring:
- `c (some (x₁, y₁)) (some (x₂, y₂)) = x₁ * x₂ + y₁ + y₂`
- `c none (some (x, y)) = x`
- `c (some (x, y)) none = x`

For every color `i : F` and any two distinct vertices `u ≠ v`, the common neighbors of `u` and `v`
in color `i` satisfy a linear system with at most one solution, so no color class contains `C_4`.

## Main declarations

- `c4Coloring`, `c4Coloring_symm`
- `hasAvoidingColoringOn_c4_field`
- `hasAvoidingColoring_c4_of_card_field`
- `hasAvoidingColoring_c4_prime_power`
- `hasAvoidingColoring_c4_prime_power_le`
- `ramsey_c4_lower_prime_power`
- `hasAvoidingColoring_c4_bertrand`, `hasAvoidingColoring_c4_quadratic`
- `ramsey_c4_lower_bertrand`, `ramsey_c4_lower_quadratic`
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-! ### Lazebnik–Woldar / Ling coloring over an arbitrary finite field -/

/-- The Lazebnik–Woldar / Ling edge coloring of `K_{q^2 + 1}` with `q` colors over a field `F`. -/
def c4Coloring {F : Type*} [Field F] : Option (F × F) → Option (F × F) → F
  | some (x₁, y₁), some (x₂, y₂) => x₁ * x₂ + y₁ + y₂
  | none, some (x, _) => x
  | some (x, _), none => x
  | none, none => 0

theorem c4Coloring_symm {F : Type*} [Field F] (u v : Option (F × F)) :
    c4Coloring u v = c4Coloring v u := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some p => rfl
  | some p =>
    cases v with
    | none => rfl
    | some q =>
      rcases p with ⟨x₁, y₁⟩
      rcases q with ⟨x₂, y₂⟩
      dsimp only [c4Coloring]
      ring

/-- Any two distinct vertices in `Option (F × F)` have at most one common neighbor of color `i`
under `c4Coloring`. -/
theorem c4Coloring_common_neighbor_unique {F : Type*} [Field F]
    (i : F) {u v w₁ w₂ : Option (F × F)} (huv : u ≠ v)
    (hu1 : u ≠ w₁) (hcu1 : c4Coloring u w₁ = i)
    (hv1 : v ≠ w₁) (hcv1 : c4Coloring v w₁ = i)
    (hu2 : u ≠ w₂) (hcu2 : c4Coloring u w₂ = i)
    (hv2 : v ≠ w₂) (hcv2 : c4Coloring v w₂ = i) :
    w₁ = w₂ := by
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some pv =>
      rcases pv with ⟨xv, yv⟩
      cases w₁ with
      | none => exact absurd rfl hu1
      | some pw1 =>
        rcases pw1 with ⟨a₁, b₁⟩
        cases w₂ with
        | none => exact absurd rfl hu2
        | some pw2 =>
          rcases pw2 with ⟨a₂, b₂⟩
          dsimp only [c4Coloring] at hcu1 hcv1 hcu2 hcv2
          have ha : a₁ = a₂ := hcu1.trans hcu2.symm
          have hb : b₁ = b₂ := by
            subst ha
            have hdiff : (xv * a₁ + yv + b₁) - (xv * a₁ + yv + b₂) = 0 := by
              rw [hcv1, hcv2, sub_self]
            have hb0 : b₁ - b₂ = 0 := by linear_combination hdiff
            exact sub_eq_zero.mp hb0
          simp [ha, hb]
  | some pu =>
    rcases pu with ⟨xu, yu⟩
    cases v with
    | none =>
      cases w₁ with
      | none => exact absurd rfl hv1
      | some pw1 =>
        rcases pw1 with ⟨a₁, b₁⟩
        cases w₂ with
        | none => exact absurd rfl hv2
        | some pw2 =>
          rcases pw2 with ⟨a₂, b₂⟩
          dsimp only [c4Coloring] at hcu1 hcv1 hcu2 hcv2
          have ha : a₁ = a₂ := hcv1.trans hcv2.symm
          have hb : b₁ = b₂ := by
            subst ha
            have hdiff : (xu * a₁ + yu + b₁) - (xu * a₁ + yu + b₂) = 0 := by
              rw [hcu1, hcu2, sub_self]
            have hb0 : b₁ - b₂ = 0 := by linear_combination hdiff
            exact sub_eq_zero.mp hb0
          simp [ha, hb]
    | some pv =>
      rcases pv with ⟨xv, yv⟩
      cases w₁ with
      | none =>
        cases w₂ with
        | none => rfl
        | some pw2 =>
          rcases pw2 with ⟨a₂, b₂⟩
          dsimp only [c4Coloring] at hcu1 hcv1 hcu2 hcv2
          have hx : xu = xv := hcu1.trans hcv1.symm
          have hy : yu = yv := by
            subst hx
            have hdiff : (xu * a₂ + yu + b₂) - (xu * a₂ + yv + b₂) = 0 := by
              rw [hcu2, hcv2, sub_self]
            have hy0 : yu - yv = 0 := by linear_combination hdiff
            exact sub_eq_zero.mp hy0
          exact absurd (by simp [hx, hy]) huv
      | some pw1 =>
        rcases pw1 with ⟨a₁, b₁⟩
        cases w₂ with
        | none =>
          dsimp only [c4Coloring] at hcu1 hcv1 hcu2 hcv2
          have hx : xu = xv := hcu2.trans hcv2.symm
          have hy : yu = yv := by
            subst hx
            have hdiff : (xu * a₁ + yu + b₁) - (xu * a₁ + yv + b₁) = 0 := by
              rw [hcu1, hcv1, sub_self]
            have hy0 : yu - yv = 0 := by linear_combination hdiff
            exact sub_eq_zero.mp hy0
          exact absurd (by simp [hx, hy]) huv
        | some pw2 =>
          rcases pw2 with ⟨a₂, b₂⟩
          dsimp only [c4Coloring] at hcu1 hcv1 hcu2 hcv2
          have hsub1 : (xu - xv) * a₁ = yv - yu := by
            linear_combination hcu1 - hcv1
          have hsub2 : (xu - xv) * a₂ = yv - yu := by
            linear_combination hcu2 - hcv2
          have hxu_ne : xu - xv ≠ 0 := by
            intro hx0
            have hx : xu = xv := sub_eq_zero.mp hx0
            rw [hx0, zero_mul] at hsub1
            have hy : yu = yv := (sub_eq_zero.mp hsub1.symm).symm
            exact huv (by simp [hx, hy])
          have ha : a₁ = a₂ := by
            have hmul : (xu - xv) * (a₁ - a₂) = 0 := by
              linear_combination hsub1 - hsub2
            rcases mul_eq_zero.mp hmul with h0 | ha0
            · exact absurd h0 hxu_ne
            · exact sub_eq_zero.mp ha0
          have hb : b₁ = b₂ := by
            subst ha
            have hb0 : b₁ - b₂ = 0 := by linear_combination hcu1 - hcu2
            exact sub_eq_zero.mp hb0
          simp [ha, hb]

/-- Over any finite field `F`, `c4Coloring` yields a `C_4`-free `F`-coloring of
`K_{Option (F × F)}`. -/
theorem hasAvoidingColoringOn_c4_field {F : Type*} [Field F] [Fintype F] :
    HasAvoidingColoringOn (Option (F × F)) F 2 2 := by
  classical
  refine ⟨mkTopEdgeLabeling c4Coloring (fun u v _ => c4Coloring_symm u v), fun i => ?_⟩
  rw [not_completeBipartiteGraph_two_isContained_iff]
  intro u v huv
  have hle :
      (((mkTopEdgeLabeling c4Coloring (fun u v _ => c4Coloring_symm u v)).labelGraph i).neighborFinset u ∩
        ((mkTopEdgeLabeling c4Coloring (fun u v _ => c4Coloring_symm u v)).labelGraph i).neighborFinset v).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w₁ hw₁ w₂ hw₂
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
      mkTopEdgeLabeling_labelGraph_adj] at hw₁ hw₂
    exact c4Coloring_common_neighbor_unique i huv
      hw₁.1.1 hw₁.1.2 hw₁.2.1 hw₁.2.2 hw₂.1.1 hw₂.1.2 hw₂.2.1 hw₂.2.2
  omega

/-- Transport `hasAvoidingColoringOn_c4_field` to `HasAvoidingColoring q 2 2 (q ^ 2 + 1)`
for any finite field `F` of cardinality `q`. -/
theorem hasAvoidingColoring_c4_of_card_field {F : Type*} [Field F] [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) :
    HasAvoidingColoring q 2 2 (q ^ 2 + 1) := by
  refine hasAvoidingColoring_of_card_eq ?_ hq (hasAvoidingColoringOn_c4_field (F := F))
  simp [Fintype.card_option, Fintype.card_prod, hq, sq]

/-! ### Prime-power theorem and corollaries -/

/-- **Lazebnik–Woldar / Ling theorem:** for every prime power `q` (even or odd), there is a
`q`-coloring of `K_{q^2 + 1}` with no monochromatic `C_4 = K_{2,2}`. -/
theorem hasAvoidingColoring_c4_prime_power {q : ℕ} (hq : IsPrimePow q) :
    HasAvoidingColoring q 2 2 (q ^ 2 + 1) := by
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, n, hp, hn, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p n hn.ne'
  exact hasAvoidingColoring_c4_of_card_field (F := GaloisField p n) hcard

/-- For any prime power `q` and any `m ≤ q ^ 2 + 1`, there is a `C_4`-free `q`-coloring of `K_m`. -/
theorem hasAvoidingColoring_c4_prime_power_le {q m : ℕ} (hq : IsPrimePow q)
    (hm : m ≤ q ^ 2 + 1) :
    HasAvoidingColoring q 2 2 m :=
  hasAvoidingColoring_anti_m hm (hasAvoidingColoring_c4_prime_power hq)

/-- Lower bound `q ^ 2 + 2 ≤ R_q(C_4)` for every prime power `q`. -/
theorem ramsey_c4_lower_prime_power {q R : ℕ} (hq : IsPrimePow q)
    (hR : IsBipartiteRamsey q 2 2 R) :
    q ^ 2 + 2 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR (hasAvoidingColoring_c4_prime_power hq)

/-! ### Bertrand-postulate quadratic lower bound for all `k ≥ 2` -/

/-- **Quadratic lower bound via Bertrand's postulate:** for every `k ≥ 2`, there is a
`C_4`-free `k`-coloring of `K_{(k / 2 + 1) ^ 2 + 1}`. -/
theorem hasAvoidingColoring_c4_bertrand {k : ℕ} (hk : 2 ≤ k) :
    HasAvoidingColoring k 2 2 ((k / 2 + 1) ^ 2 + 1) := by
  have hne : k / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) hne
  have hpk : p ≤ k := by omega
  have hsq : (k / 2 + 1) ^ 2 + 1 ≤ p ^ 2 + 1 := by
    have h1 : k / 2 + 1 ≤ p := hlt
    nlinarith
  have hAvoidP : HasAvoidingColoring p 2 2 (p ^ 2 + 1) :=
    hasAvoidingColoring_c4_prime_power hp.isPrimePow
  exact hasAvoidingColoring_anti_m hsq
    (hasAvoidingColoring_mono_k (by omega) (by omega) hpk hAvoidP)

/-- Explicit `k ^ 2 / 4 + 1` avoiding coloring for every `k ≥ 2`. -/
theorem hasAvoidingColoring_c4_quadratic {k : ℕ} (hk : 2 ≤ k) :
    HasAvoidingColoring k 2 2 (k ^ 2 / 4 + 1) := by
  have hle : k ^ 2 / 4 + 1 ≤ (k / 2 + 1) ^ 2 + 1 := by
    have hk2 : k ≤ 2 * (k / 2) + 1 := by omega
    have hsq : k ^ 2 ≤ 4 * (k / 2 + 1) ^ 2 := by nlinarith
    have hdiv : k ^ 2 / 4 ≤ (k / 2 + 1) ^ 2 := Nat.div_le_of_le_mul hsq
    omega
  exact hasAvoidingColoring_anti_m hle (hasAvoidingColoring_c4_bertrand hk)

/-- For every `k ≥ 2`, `(k / 2 + 1) ^ 2 + 2 ≤ R_k(C_4)`. -/
theorem ramsey_c4_lower_bertrand {k R : ℕ} (hk : 2 ≤ k) (hR : IsBipartiteRamsey k 2 2 R) :
    (k / 2 + 1) ^ 2 + 2 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR (hasAvoidingColoring_c4_bertrand hk)

/-- For every `k ≥ 2`, `k ^ 2 / 4 + 2 ≤ R_k(C_4)`. -/
theorem ramsey_c4_lower_quadratic {k R : ℕ} (hk : 2 ≤ k) (hR : IsBipartiteRamsey k 2 2 R) :
    k ^ 2 / 4 + 2 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR (hasAvoidingColoring_c4_quadratic hk)

/-! ### Small prime-power corollaries -/

theorem hasAvoidingColoring_c4_2 : HasAvoidingColoring 2 2 2 5 :=
  hasAvoidingColoring_c4_prime_power Nat.prime_two.isPrimePow

theorem hasAvoidingColoring_c4_3 : HasAvoidingColoring 3 2 2 10 :=
  hasAvoidingColoring_c4_prime_power Nat.prime_three.isPrimePow

theorem hasAvoidingColoring_c4_4 : HasAvoidingColoring 4 2 2 17 :=
  hasAvoidingColoring_c4_prime_power (by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.prime_two.isPrimePow.pow (by norm_num))

theorem hasAvoidingColoring_c4_5 : HasAvoidingColoring 5 2 2 26 :=
  hasAvoidingColoring_c4_prime_power Nat.prime_five.isPrimePow

theorem hasAvoidingColoring_c4_7 : HasAvoidingColoring 7 2 2 50 :=
  hasAvoidingColoring_c4_prime_power (by decide : Nat.Prime 7).isPrimePow

theorem hasAvoidingColoring_c4_8 : HasAvoidingColoring 8 2 2 65 :=
  hasAvoidingColoring_c4_prime_power (by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact Nat.prime_two.isPrimePow.pow (by norm_num))

end Erdos558
