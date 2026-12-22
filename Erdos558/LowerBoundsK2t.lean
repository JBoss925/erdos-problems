module

public import Erdos558.Basic
public import Erdos558.LowerBoundsC4
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Bertrand

/-!
# Erdős Problem #558 — Infinite-Family Algebraic Lower Bounds for $K_{2,t}$

This module formalizes two complementary algebraic lower-bound constructions for $R_k(K_{2,t})$:

1. **Lazebnik–Mubayi (2002):** For any prime `p` and integers `a, b ≥ 1`,
   `HasAvoidingColoring (p ^ a) 2 (p ^ b + 1) (p ^ (2 * a + b))`,
   yielding `R_{p^a}(K_{2, p^b + 1}) ≥ p^(2a + b) + 1`, with instant frontier corollaries:
   - `R_3(K_{2,4}) ≥ 28` (`hasAvoidingColoring_3_2_4_27`),
   - `R_4(K_{2,3}) ≥ 33` (`hasAvoidingColoring_4_2_3_32`),
   - `R_4(K_{2,5}) ≥ 65` (`hasAvoidingColoring_4_2_5_64`).

2. **Füredi-type quotient construction for ALL `t ≥ 2`:** For every `t ≥ 2`, every prime power `q`
   with `(t - 1) ∣ (q - 1)`, and every prime power `q'` with `2 * ((q - 1) / (t - 1)) ≤ q'^2 + 1`,
   `HasAvoidingColoring (k₀ + q') 2 t ((t - 1) * k₀ ^ 2 + 2 * k₀)` where `k₀ = (q - 1) / (t - 1)`.
   Combined with Euler's totient theorem (`Nat.ModEq.pow_totient`) and Bertrand's postulate,
   this establishes:
   - the exact leading constant `(t - 1)` along an infinite sequence of color counts `k` for
     every `t ≥ 2` (`exists_hasAvoidingColoring_k2t_exact_const`,
     `exists_hasAvoidingColoring_k2t_leading_const`), and
   - a universal quadratic lower bound `Ω_t(k^2)` for every `t ≥ 2` and all sufficiently large `k`
     (`exists_hasAvoidingColoring_k2t_quadratic`).
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-! ### Part 1: Lazebnik–Mubayi (2002) construction for same-prime powers -/

/-- Helper for Lazebnik–Mubayi over an opaque finite field extension `E` of `ZMod p` of
cardinality `p ^ (a + b)`. -/
private theorem hasAvoidingColoring_lazebnik_mubayi_of_field
    {E : Type*} [Field E] [Fintype E] {p a b : ℕ} [Algebra (ZMod p) E]
    (hp : Nat.Prime p) (hcardE : Fintype.card E = p ^ (a + b)) :
    HasAvoidingColoring (p ^ a) 2 (p ^ b + 1) (p ^ (2 * a + b)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hfinrank : Module.finrank (ZMod p) E = a + b := by
    have hpow : Fintype.card E = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) E :=
      Module.card_eq_pow_finrank (K := ZMod p) (V := E)
    rw [hcardE, ZMod.card] at hpow
    exact (Nat.pow_right_injective hp.two_le hpow).symm
  let B := Module.finBasisOfFinrankEq (ZMod p) E hfinrank
  let e : E ≃ₗ[ZMod p] (Fin (a + b) → ZMod p) := B.equivFun
  let π : E →ₗ[ZMod p] (Fin a → ZMod p) :=
    { toFun := fun x i => e x (Fin.castAdd b i)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun r x => by ext i; simp }
  let c : (E × (Fin a → ZMod p)) → (E × (Fin a → ZMod p)) → (Fin a → ZMod p) :=
    fun u v => π (u.1 * v.1) + u.2 + v.2
  have hc : ∀ u v : E × (Fin a → ZMod p), u ≠ v → c u v = c v u := by
    intro u v _
    dsimp only [c]
    rw [mul_comm u.1 v.1]
    abel
  have hcardV : Fintype.card (E × (Fin a → ZMod p)) = p ^ (2 * a + b) := by
    simp only [Fintype.card_prod, hcardE, Fintype.card_pi, Fintype.card_fin, ZMod.card,
      Finset.prod_const, Finset.card_univ]
    rw [← pow_add]
    congr 1
    omega
  have hcardK : Fintype.card (Fin a → ZMod p) = p ^ a := by
    simp [ZMod.card]
  refine hasAvoidingColoring_of_symm_fn hcardV hcardK c hc fun i => ?_
  rw [not_completeBipartiteGraph_two_isContained_iff]
  intro u v huv
  rw [neighborFinset_inter_eq_filter]
  rcases u with ⟨x₁, y₁⟩
  rcases v with ⟨x₂, y₂⟩
  set S := Finset.univ.filter fun w : E × (Fin a → ZMod p) =>
    ((mkTopEdgeLabeling c hc).labelGraph i).Adj (x₁, y₁) w ∧
      ((mkTopEdgeLabeling c hc).labelGraph i).Adj (x₂, y₂) w
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ y₂ := fun h => huv (by simp [h])
    have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        mkTopEdgeLabeling_labelGraph_adj, c] at hw
      have h1 : π (x₁ * w.1) + y₁ + w.2 = i := hw.1.2
      have h2 : π (x₁ * w.1) + y₂ + w.2 = i := hw.2.2
      have hy_eq : y₁ = y₂ := by
        have hsub : (π (x₁ * w.1) + y₁ + w.2) - (π (x₁ * w.1) + y₂ + w.2) = 0 := by
          rw [h1, h2, sub_self]
        have hy0 : y₁ - y₂ = 0 := by
          calc
            y₁ - y₂ = (π (x₁ * w.1) + y₁ + w.2) - (π (x₁ * w.1) + y₂ + w.2) := by abel
            _ = 0 := hsub
        exact sub_eq_zero.mp hy0
      exact hy hy_eq
    rw [hS, Finset.card_empty]
    omega
  · let g : (E × (Fin a → ZMod p)) → (Fin b → ZMod p) :=
      fun w j => e ((x₁ - x₂) * w.1) (Fin.natAdd a j)
    have hInjOn : Set.InjOn g (S : Set (E × (Fin a → ZMod p))) := by
      intro w₁ hw₁ w₂ hw₂ hgw
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and,
        mkTopEdgeLabeling_labelGraph_adj, c] at hw₁ hw₂
      have hpi1 : π ((x₁ - x₂) * w₁.1) = y₂ - y₁ := by
        rw [sub_mul, map_sub]
        have h1 : π (x₁ * w₁.1) + y₁ + w₁.2 = i := hw₁.1.2
        have h2 : π (x₂ * w₁.1) + y₂ + w₁.2 = i := hw₁.2.2
        have hsub : (π (x₁ * w₁.1) + y₁ + w₁.2) - (π (x₂ * w₁.1) + y₂ + w₁.2) = 0 := by
          rw [h1, h2, sub_self]
        have hdiff : (π (x₁ * w₁.1) - π (x₂ * w₁.1)) - (y₂ - y₁) = 0 := by
          calc
            (π (x₁ * w₁.1) - π (x₂ * w₁.1)) - (y₂ - y₁)
                = (π (x₁ * w₁.1) + y₁ + w₁.2) - (π (x₂ * w₁.1) + y₂ + w₁.2) := by abel
            _ = 0 := hsub
        exact sub_eq_zero.mp hdiff
      have hpi2 : π ((x₁ - x₂) * w₂.1) = y₂ - y₁ := by
        rw [sub_mul, map_sub]
        have h1 : π (x₁ * w₂.1) + y₁ + w₂.2 = i := hw₂.1.2
        have h2 : π (x₂ * w₂.1) + y₂ + w₂.2 = i := hw₂.2.2
        have hsub : (π (x₁ * w₂.1) + y₁ + w₂.2) - (π (x₂ * w₂.1) + y₂ + w₂.2) = 0 := by
          rw [h1, h2, sub_self]
        have hdiff : (π (x₁ * w₂.1) - π (x₂ * w₂.1)) - (y₂ - y₁) = 0 := by
          calc
            (π (x₁ * w₂.1) - π (x₂ * w₂.1)) - (y₂ - y₁)
                = (π (x₁ * w₂.1) + y₁ + w₂.2) - (π (x₂ * w₂.1) + y₂ + w₂.2) := by abel
            _ = 0 := hsub
        exact sub_eq_zero.mp hdiff
      have hpi_eq : π ((x₁ - x₂) * w₁.1) = π ((x₁ - x₂) * w₂.1) := hpi1.trans hpi2.symm
      have he_eq : e ((x₁ - x₂) * w₁.1) = e ((x₁ - x₂) * w₂.1) := by
        ext k
        refine Fin.addCases ?_ ?_ k
        · intro i'
          exact congrFun hpi_eq i'
        · intro j'
          exact congrFun hgw j'
      have hmul_eq : (x₁ - x₂) * w₁.1 = (x₁ - x₂) * w₂.1 := e.injective he_eq
      have hfst : w₁.1 = w₂.1 := mul_left_cancel₀ (sub_ne_zero.mpr hx) hmul_eq
      have hsnd : w₁.2 = w₂.2 := by
        have h1 : π (x₁ * w₁.1) + y₁ + w₁.2 = i := hw₁.1.2
        have h2 : π (x₁ * w₂.1) + y₁ + w₂.2 = i := hw₂.1.2
        rw [← hfst] at h2
        have hsub : (π (x₁ * w₁.1) + y₁ + w₁.2) - (π (x₁ * w₁.1) + y₁ + w₂.2) = 0 := by
          rw [h1, h2, sub_self]
        have hdiff : w₁.2 - w₂.2 = 0 := by
          calc
            w₁.2 - w₂.2 = (π (x₁ * w₁.1) + y₁ + w₁.2) - (π (x₁ * w₁.1) + y₁ + w₂.2) := by abel
            _ = 0 := hsub
        exact sub_eq_zero.mp hdiff
      exact Prod.ext hfst hsnd
    have hcard_le : S.card ≤ (Finset.univ : Finset (Fin b → ZMod p)).card :=
      Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hInjOn
    have huniv : (Finset.univ : Finset (Fin b → ZMod p)).card = p ^ b := by
      simp [ZMod.card]
    omega

/-- **Lazebnik–Mubayi (2002):** For every prime `p` and `a, b ≥ 1`, there is a `p^a`-coloring of
`K_{p^(2a + b)}` with no monochromatic `K_{2, p^b + 1}`. -/
theorem hasAvoidingColoring_lazebnik_mubayi {p a b : ℕ}
    (hp : Nat.Prime p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    HasAvoidingColoring (p ^ a) 2 (p ^ b + 1) (p ^ (2 * a + b)) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p (a + b)) := Fintype.ofFinite (GaloisField p (a + b))
  have hab : a + b ≠ 0 := by omega
  have hcardE : Fintype.card (GaloisField p (a + b)) = p ^ (a + b) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p (a + b) hab
  exact hasAvoidingColoring_lazebnik_mubayi_of_field (E := GaloisField p (a + b)) hp hcardE

/-- Lower bound `p ^ (2 * a + b) + 1 ≤ R_{p^a}(K_{2, p^b + 1})` from Lazebnik–Mubayi. -/
theorem ramsey_lazebnik_mubayi_lower {p a b R : ℕ}
    (hp : Nat.Prime p) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hR : IsBipartiteRamsey (p ^ a) 2 (p ^ b + 1) R) :
    p ^ (2 * a + b) + 1 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR (hasAvoidingColoring_lazebnik_mubayi hp ha hb)

/-! ### Instant frontier corollaries of Lazebnik–Mubayi -/

/-- `R_3(K_{2,4}) ≥ 28` (`p = 3, a = 1, b = 1`). -/
theorem hasAvoidingColoring_3_2_4_27 : HasAvoidingColoring 3 2 4 27 :=
  hasAvoidingColoring_lazebnik_mubayi (p := 3) (a := 1) (b := 1) Nat.prime_three le_rfl le_rfl

/-- `R_4(K_{2,3}) ≥ 33` (`p = 2, a = 2, b = 1`). -/
theorem hasAvoidingColoring_4_2_3_32 : HasAvoidingColoring 4 2 3 32 :=
  hasAvoidingColoring_lazebnik_mubayi (p := 2) (a := 2) (b := 1)
    Nat.prime_two (by decide) le_rfl

/-- `R_4(K_{2,5}) ≥ 65` (`p = 2, a = 2, b = 2`). -/
theorem hasAvoidingColoring_4_2_5_64 : HasAvoidingColoring 4 2 5 64 :=
  hasAvoidingColoring_lazebnik_mubayi (p := 2) (a := 2) (b := 2)
    Nat.prime_two (by decide) (by decide)

/-! ### Part 2: Füredi-type quotient construction for all `t ≥ 2` -/

section FurediQuotient

/-- The subgroup of `d`-th roots of unity in the unit group `Fˣ` of a field `F`. -/
def rootSubgroup (F : Type*) [Field F] (d : ℕ) : Subgroup Fˣ :=
  MonoidHom.ker (powMonoidHom d : Fˣ →* Fˣ)

@[simp]
theorem mem_rootSubgroup_iff {F : Type*} [Field F] {d : ℕ} {h : Fˣ} :
    h ∈ rootSubgroup F d ↔ h ^ d = 1 :=
  Iff.rfl

/-- In a finite field `F`, if `0 < d` and `d ∣ Nat.card Fˣ`, then the subgroup of
`d`-th roots of unity has exact cardinality `d`. -/
theorem card_rootSubgroup {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Nat.card Fˣ) :
    Nat.card (rootSubgroup F d) = d := by
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  let _ : Fintype (rootSubgroup F d) := Fintype.ofFinite (rootSubgroup F d)
  obtain ⟨k₀, hk₀⟩ := hd
  have hm_pos : 0 < Nat.card Fˣ := Nat.card_pos
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, mul_zero] at hk₀
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Nat.card Fˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  let φ : Fin d → rootSubgroup F d := fun j =>
    ⟨(g ^ k₀) ^ j.val, by
      rw [mem_rootSubgroup_iff, ← pow_mul, ← pow_mul]
      have hmul : k₀ * (j.val * d) = Nat.card Fˣ * j.val := by
        rw [hk₀]; ring
      rw [hmul, pow_mul, ← hord, pow_orderOf_eq_one, one_pow]⟩
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ hj
    have hpow : g ^ (k₀ * j₁.val) = g ^ (k₀ * j₂.val) := by
      have hval := congrArg Subtype.val hj
      simpa only [φ, ← pow_mul] using hval
    have hmod : k₀ * j₁.val ≡ k₀ * j₂.val [MOD orderOf g] :=
      pow_eq_pow_iff_modEq.mp hpow
    have hlt1 : k₀ * j₁.val < orderOf g := by
      rw [hord, hk₀, mul_comm d k₀]
      exact Nat.mul_lt_mul_of_pos_left j₁.isLt hk₀_pos
    have hlt2 : k₀ * j₂.val < orderOf g := by
      rw [hord, hk₀, mul_comm d k₀]
      exact Nat.mul_lt_mul_of_pos_left j₂.isLt hk₀_pos
    have heq : k₀ * j₁.val = k₀ * j₂.val := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    exact Fin.ext (Nat.mul_left_cancel hk₀_pos heq)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨h, hh⟩
    obtain ⟨z, hz⟩ := hg h
    dsimp only at hz
    have hord_pos : (0 : ℤ) < (orderOf g : ℤ) := by
      exact_mod_cast (hord ▸ hm_pos)
    let r : ℕ := (z % (orderOf g : ℤ)).toNat
    have hr_nonneg : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z hord_pos.ne'
    have hr_lt : r < orderOf g := by
      have hlt : z % (orderOf g : ℤ) < (orderOf g : ℤ) := Int.emod_lt_of_pos z hord_pos
      omega
    have hgr : g ^ r = h := by
      rw [← hz, ← zpow_mod_orderOf g z]
      have hcoe : (r : ℤ) = z % (orderOf g : ℤ) := Int.toNat_of_nonneg hr_nonneg
      rw [← hcoe, zpow_natCast]
    have hpow_one : g ^ (r * d) = 1 := by
      rw [pow_mul, hgr]
      exact hh
    have hdvd : orderOf g ∣ r * d := orderOf_dvd_of_pow_eq_one hpow_one
    rw [hord, hk₀, mul_comm d k₀] at hdvd
    have hk₀_dvd : k₀ ∣ r := Nat.dvd_of_mul_dvd_mul_right hd_pos hdvd
    obtain ⟨j, hj⟩ := hk₀_dvd
    have hj_lt : j < d := by
      rw [hj, hord, hk₀, mul_comm d k₀] at hr_lt
      exact Nat.lt_of_mul_lt_mul_left hr_lt
    refine ⟨⟨j, hj_lt⟩, Subtype.ext ?_⟩
    dsimp only [φ]
    rw [← pow_mul, ← hj]
    exact hgr
  have hbij := Fintype.card_of_bijective ⟨hφ_inj, hφ_surj⟩
  rw [Fintype.card_fin] at hbij
  rw [Nat.card_eq_fintype_card]
  exact hbij.symm

/-- Nonzero points of `F × F`. -/
abbrev NonzeroVec (F : Type*) [Field F] := { p : F × F // p ≠ (0, 0) }

/-- Scaling a nonzero vector in `F × F` by a unit `h ∈ rootSubgroup F d`. -/
def scaleVec {F : Type*} [Field F] {d : ℕ} (h : rootSubgroup F d) (p : NonzeroVec F) :
    NonzeroVec F :=
  ⟨((h.1 : F) * p.1.1, (h.1 : F) * p.1.2), by
    intro h0
    apply p.2
    have hne : (h.1 : F) ≠ 0 := h.1.ne_zero
    have h1 : p.1.1 = 0 := (mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hne
    have h2 : p.1.2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hne
    exact Prod.ext h1 h2⟩

/-- The `rootSubgroup F d`-orbit equivalence relation on `NonzeroVec F`. -/
def furediSetoid (F : Type*) [Field F] (d : ℕ) : Setoid (NonzeroVec F) where
  r p q := ∃ h : rootSubgroup F d, scaleVec h p = q
  iseqv :=
    { refl := fun p => ⟨1, Subtype.ext (by simp [scaleVec])⟩
      symm := by
        rintro p q ⟨h, rfl⟩
        refine ⟨h⁻¹, Subtype.ext (Prod.ext ?_ ?_)⟩
        · dsimp only [scaleVec]
          simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
          rw [← mul_assoc, inv_mul_cancel₀ h.1.ne_zero, one_mul]
        · dsimp only [scaleVec]
          simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
          rw [← mul_assoc, inv_mul_cancel₀ h.1.ne_zero, one_mul]
      trans := by
        rintro p q r ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
        refine ⟨h₂ * h₁, Subtype.ext (Prod.ext ?_ ?_)⟩
        · dsimp only [scaleVec]
          simp only [Subgroup.coe_mul, Units.val_mul, mul_assoc]
        · dsimp only [scaleVec]
          simp only [Subgroup.coe_mul, Units.val_mul, mul_assoc] }

/-- Quotient vertex set `(F × F \ {0}) / H` for the Füredi-type construction. -/
abbrev FurediVert (F : Type*) [Field F] (d : ℕ) := Quotient (furediSetoid F d)

/-- The non-degenerate symmetric bilinear form `B((u₁, u₂), (v₁, v₂)) = u₁ * v₂ + u₂ * v₁`. -/
def symBilin {F : Type*} [Field F] (u v : F × F) : F :=
  u.1 * v.2 + u.2 * v.1

theorem symBilin_comm {F : Type*} [Field F] (u v : F × F) :
    symBilin u v = symBilin v u := by
  dsimp only [symBilin]
  ring

theorem symBilin_scale_left {F : Type*} [Field F] {d : ℕ}
    (h : rootSubgroup F d) (u v : NonzeroVec F) :
    symBilin (scaleVec h u).1 v.1 = (h.1 : F) * symBilin u.1 v.1 := by
  dsimp only [symBilin, scaleVec]
  ring

theorem symBilin_scale_right {F : Type*} [Field F] {d : ℕ}
    (h : rootSubgroup F d) (u v : NonzeroVec F) :
    symBilin u.1 (scaleVec h v).1 = (h.1 : F) * symBilin u.1 v.1 := by
  dsimp only [symBilin, scaleVec]
  ring

/-- Whether `symBilin u v = 0`, well-defined on `FurediVert F d`. -/
def isZeroForm {F : Type*} [Field F] {d : ℕ} :
    FurediVert F d → FurediVert F d → Prop :=
  Quotient.lift₂ (fun u v => symBilin u.1 v.1 = 0) (by
    rintro u₁ v₁ u₂ v₂ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
    apply propext
    rw [symBilin_scale_left, symBilin_scale_right, ← mul_assoc]
    exact (mul_eq_zero_iff_left (mul_ne_zero h₁.1.ne_zero h₂.1.ne_zero)).symm)

@[simp]
theorem isZeroForm_mk {F : Type*} [Field F] {d : ℕ} (p q : NonzeroVec F) :
    isZeroForm (Quotient.mk (furediSetoid F d) p) (Quotient.mk (furediSetoid F d) q) ↔
      symBilin p.1 q.1 = 0 :=
  Iff.rfl

theorem isZeroForm_comm {F : Type*} [Field F] {d : ℕ}
    (u v : FurediVert F d) :
    isZeroForm u v ↔ isZeroForm v u := by
  refine Quotient.inductionOn₂ u v fun p q => ?_
  simp only [isZeroForm_mk, symBilin_comm p.1 q.1]

/-- Helper for quotient-group coset equality under multiplication by an element of `H`. -/
theorem quotientGroup_mk_mul_mem {F : Type*} [Field F] {d : ℕ}
    (a : Fˣ) {h : Fˣ} (hh : h ∈ rootSubgroup F d) :
    (QuotientGroup.mk (h * a) : Fˣ ⧸ rootSubgroup F d) = QuotientGroup.mk a := by
  rw [QuotientGroup.eq]
  have hEq : (h * a)⁻¹ * a = h⁻¹ := by
    rw [mul_comm h a, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [hEq]
  exact (rootSubgroup F d).inv_mem hh

/-- The nonzero coset of `symBilin u v` in `Fˣ ⧸ rootSubgroup F d` (defined as `1` when zero). -/
def bilinCoset {F : Type*} [Field F] [DecidableEq F] {d : ℕ} :
    FurediVert F d → FurediVert F d → Fˣ ⧸ rootSubgroup F d :=
  Quotient.lift₂
    (fun u v =>
      if h0 : symBilin u.1 v.1 = 0 then 1
      else QuotientGroup.mk (Units.mk0 (symBilin u.1 v.1) h0))
    (by
      rintro u₁ v₁ u₂ v₂ ⟨h₁, rfl⟩ ⟨h₂, rfl⟩
      have hscale :
          symBilin (scaleVec h₁ u₁).1 (scaleVec h₂ v₁).1 =
            ((h₁.1 * h₂.1 : Fˣ) : F) * symBilin u₁.1 v₁.1 := by
        rw [symBilin_scale_left, symBilin_scale_right, ← mul_assoc]
        rfl
      have hne_prod : ((h₁.1 * h₂.1 : Fˣ) : F) ≠ 0 := (h₁.1 * h₂.1).ne_zero
      by_cases h0 : symBilin u₁.1 v₁.1 = 0
      · have h0' : symBilin (scaleVec h₁ u₁).1 (scaleVec h₂ v₁).1 = 0 := by
          rw [hscale, h0, mul_zero]
        simp [h0, h0']
      · have h0' : symBilin (scaleVec h₁ u₁).1 (scaleVec h₂ v₁).1 ≠ 0 := by
          rw [hscale]
          exact mul_ne_zero hne_prod h0
        simp only [h0, h0', ↓reduceDIte]
        have huEq :
            Units.mk0 (symBilin (scaleVec h₁ u₁).1 (scaleVec h₂ v₁).1) h0' =
              (h₁.1 * h₂.1) * Units.mk0 (symBilin u₁.1 v₁.1) h0 := by
          ext
          exact hscale
        rw [huEq]
        exact (quotientGroup_mk_mul_mem _ ((rootSubgroup F d).mul_mem h₁.2 h₂.2)).symm)

@[simp]
theorem bilinCoset_mk {F : Type*} [Field F] [DecidableEq F] {d : ℕ} (p q : NonzeroVec F) :
    bilinCoset (Quotient.mk (furediSetoid F d) p) (Quotient.mk (furediSetoid F d) q) =
      if h0 : symBilin p.1 q.1 = 0 then 1
      else QuotientGroup.mk (Units.mk0 (symBilin p.1 q.1) h0) :=
  rfl

theorem bilinCoset_comm {F : Type*} [Field F] [DecidableEq F] {d : ℕ}
    (u v : FurediVert F d) :
    bilinCoset u v = bilinCoset v u := by
  refine Quotient.inductionOn₂ u v fun p q => ?_
  simp only [bilinCoset_mk, symBilin_comm p.1 q.1]

/-- Orbit-tagging map `V → Bool × (Fˣ ⧸ H)` separating every zero-form edge and every pair
of vertices with a common zero-form neighbor. -/
def orbitTag {F : Type*} [Field F] [DecidableEq F] {d : ℕ} (idx : F ↪ ℕ) :
    FurediVert F d → Bool × (Fˣ ⧸ rootSubgroup F d) :=
  Quotient.lift
    (fun p =>
      if hx : p.1.1 = 0 then
        (false, QuotientGroup.mk (Units.mk0 p.1.2 (fun hy => p.2 (Prod.ext hx hy))))
      else if p.1.2 = 0 then
        (false, QuotientGroup.mk (Units.mk0 p.1.1 hx))
      else
        let s := p.1.2 / p.1.1
        (decide (idx s < idx (-s)), QuotientGroup.mk (Units.mk0 p.1.1 hx)))
    (by
      rintro p q ⟨h, rfl⟩
      have hne : (h.1 : F) ≠ 0 := h.1.ne_zero
      by_cases hx : p.1.1 = 0
      · have hx' : (scaleVec h p).1.1 = 0 := by simp [scaleVec, hx]
        simp only [hx, hx', ↓reduceDIte]
        congr 1
        have hu :
            Units.mk0 (scaleVec h p).1.2 (fun hy => (scaleVec h p).2 (Prod.ext hx' hy)) =
              h.1 * Units.mk0 p.1.2 (fun hy => p.2 (Prod.ext hx hy)) := by
          ext; rfl
        rw [hu]
        exact (quotientGroup_mk_mul_mem _ h.2).symm
      · have hx' : (scaleVec h p).1.1 ≠ 0 := mul_ne_zero hne hx
        by_cases hy : p.1.2 = 0
        · have hy' : (scaleVec h p).1.2 = 0 := by simp [scaleVec, hy]
          simp only [hx, hx', hy, hy', ↓reduceDIte, ↓reduceIte]
          congr 1
          have hu : Units.mk0 (scaleVec h p).1.1 hx' = h.1 * Units.mk0 p.1.1 hx := by
            ext; rfl
          rw [hu]
          exact (quotientGroup_mk_mul_mem _ h.2).symm
        · have hy' : (scaleVec h p).1.2 ≠ 0 := mul_ne_zero hne hy
          simp only [hx, hx', hy, hy', ↓reduceDIte, ↓reduceIte]
          have hs : (scaleVec h p).1.2 / (scaleVec h p).1.1 = p.1.2 / p.1.1 := by
            dsimp only [scaleVec]
            exact mul_div_mul_left p.1.2 p.1.1 hne
          rw [hs]
          congr 1
          have hu : Units.mk0 (scaleVec h p).1.1 hx' = h.1 * Units.mk0 p.1.1 hx := by
            ext; rfl
          rw [hu]
          exact (quotientGroup_mk_mul_mem _ h.2).symm)

@[simp]
theorem orbitTag_mk {F : Type*} [Field F] [DecidableEq F] {d : ℕ}
    (idx : F ↪ ℕ) (p : NonzeroVec F) :
    orbitTag idx (Quotient.mk (furediSetoid F d) p) =
      if hx : p.1.1 = 0 then
        (false, QuotientGroup.mk (Units.mk0 p.1.2 (fun hy => p.2 (Prod.ext hx hy))))
      else if p.1.2 = 0 then
        (false, QuotientGroup.mk (Units.mk0 p.1.1 hx))
      else
        let s := p.1.2 / p.1.1
        (decide (idx s < idx (-s)), QuotientGroup.mk (Units.mk0 p.1.1 hx)) :=
  rfl

/-- Helper: two nonzero vectors with equal first-coordinate coset mod `H` and
equal slope represent the same vertex in `FurediVert F d`. -/
private theorem mk_eq_of_x_coset_and_slope {F : Type*} [Field F] {d : ℕ}
    {p q : NonzeroVec F} (hp1 : p.1.1 ≠ 0) (hq1 : q.1.1 ≠ 0)
    (hcos : (QuotientGroup.mk (Units.mk0 p.1.1 hp1) : Fˣ ⧸ rootSubgroup F d) =
      QuotientGroup.mk (Units.mk0 q.1.1 hq1))
    (hslope : p.1.2 / p.1.1 = q.1.2 / q.1.1) :
    (Quotient.mk (furediSetoid F d) p : FurediVert F d) = Quotient.mk (furediSetoid F d) q := by
  rw [QuotientGroup.eq] at hcos
  let h : rootSubgroup F d := ⟨(Units.mk0 p.1.1 hp1)⁻¹ * Units.mk0 q.1.1 hq1, hcos⟩
  apply Quotient.sound
  refine ⟨h, Subtype.ext (Prod.ext ?_ ?_)⟩
  · dsimp only [scaleVec, h]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [mul_comm (p.1.1⁻¹ * q.1.1) p.1.1, ← mul_assoc, mul_inv_cancel₀ hp1, one_mul]
  · dsimp only [scaleVec, h]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have h1 : p.1.2 / p.1.1 * q.1.1 = q.1.2 := by
      rw [hslope, div_mul_cancel₀ _ hq1]
    calc
      p.1.1⁻¹ * q.1.1 * p.1.2 = p.1.2 / p.1.1 * q.1.1 := by rw [div_eq_mul_inv]; ring
      _ = q.1.2 := h1

/-- If `u ≠ v` and `isZeroForm u v`, then `orbitTag idx u ≠ orbitTag idx v`. -/
theorem orbitTag_ne_of_isZeroForm {F : Type*} [Field F] [DecidableEq F] {d : ℕ}
    (idx : F ↪ ℕ) {u v : FurediVert F d} (huv : u ≠ v) (hz : isZeroForm u v) :
    orbitTag idx u ≠ orbitTag idx v := by
  revert huv hz
  refine Quotient.inductionOn₂ u v fun p q huv hz htag => ?_
  rw [isZeroForm_mk] at hz
  rw [orbitTag_mk, orbitTag_mk] at htag
  dsimp only [symBilin] at hz
  by_cases hp1 : p.1.1 = 0
  · have hp2 : p.1.2 ≠ 0 := fun h => p.2 (Prod.ext hp1 h)
    have hq1 : q.1.1 = 0 := by
      rw [hp1, zero_mul, zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left hp2
    have hq2 : q.1.2 ≠ 0 := fun h => q.2 (Prod.ext hq1 h)
    simp only [hp1, hq1, ↓reduceDIte] at htag
    have hcos := congrArg Prod.snd htag
    rw [QuotientGroup.eq] at hcos
    apply huv
    apply Quotient.sound
    refine ⟨⟨(Units.mk0 p.1.2 hp2)⁻¹ * Units.mk0 q.1.2 hq2, hcos⟩,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · simp [scaleVec, hp1, hq1]
    · dsimp only [scaleVec]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [mul_comm (p.1.2⁻¹ * q.1.2) p.1.2, ← mul_assoc, mul_inv_cancel₀ hp2, one_mul]
  · by_cases hp2 : p.1.2 = 0
    · have hq2 : q.1.2 = 0 := by
        rw [hp2, zero_mul, add_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_left hp1
      have hq1 : q.1.1 ≠ 0 := fun h => q.2 (Prod.ext h hq2)
      simp only [hp1, hp2, hq1, hq2, ↓reduceDIte, ↓reduceIte] at htag
      exact huv (mk_eq_of_x_coset_and_slope hp1 hq1 (congrArg Prod.snd htag) (by simp [hp2, hq2]))
    · have hq1 : q.1.1 ≠ 0 := by
        intro hq1
        rw [hq1, mul_zero, add_zero] at hz
        have hq2 : q.1.2 = 0 := (mul_eq_zero.mp hz).resolve_left hp1
        exact q.2 (Prod.ext hq1 hq2)
      have hq2 : q.1.2 ≠ 0 := by
        intro hq2
        rw [hq2, mul_zero, zero_add] at hz
        exact hq1 ((mul_eq_zero.mp hz).resolve_left hp2)
      simp only [hp1, hp2, hq1, hq2, ↓reduceDIte, ↓reduceIte] at htag
      have hslope_neg : q.1.2 / q.1.1 = -(p.1.2 / p.1.1) := by
        rw [div_eq_iff hq1, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hp1]
        linear_combination hz
      set s := p.1.2 / p.1.1
      have hbool := congrArg Prod.fst htag
      rw [hslope_neg, neg_neg] at hbool
      have hs_eq : s = -s := by
        by_contra hne
        have hidx_ne : idx s ≠ idx (-s) := fun h => hne (idx.injective h)
        rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
        · have h1 : decide (idx s < idx (-s)) = true := decide_eq_true hlt
          have h2 : decide (idx (-s) < idx s) = false := decide_eq_false (not_lt.mpr hlt.le)
          rw [h1, h2] at hbool
          exact Bool.noConfusion hbool
        · have h1 : decide (idx s < idx (-s)) = false := decide_eq_false (not_lt.mpr hgt.le)
          have h2 : decide (idx (-s) < idx s) = true := decide_eq_true hgt
          rw [h1, h2] at hbool
          exact Bool.noConfusion hbool
      have hslope : p.1.2 / p.1.1 = q.1.2 / q.1.1 := by
        rw [hslope_neg]
        exact hs_eq
      exact huv (mk_eq_of_x_coset_and_slope hp1 hq1 (congrArg Prod.snd htag) hslope)

/-- If `u ≠ v` share a common zero-form neighbor `w`, then `orbitTag idx u ≠ orbitTag idx v`. -/
theorem orbitTag_ne_of_common_zeroForm {F : Type*} [Field F] [DecidableEq F] {d : ℕ}
    (idx : F ↪ ℕ) {u v w : FurediVert F d} (huv : u ≠ v)
    (huw : isZeroForm u w) (hvw : isZeroForm v w) :
    orbitTag idx u ≠ orbitTag idx v := by
  revert huv huw hvw
  refine Quotient.inductionOn₃ u v w fun p q r huv hpr hqr htag => ?_
  rw [isZeroForm_mk] at hpr hqr
  rw [orbitTag_mk, orbitTag_mk] at htag
  dsimp only [symBilin] at hpr hqr
  by_cases hr1 : r.1.1 = 0
  · have hr2 : r.1.2 ≠ 0 := fun h => r.2 (Prod.ext hr1 h)
    have hp1 : p.1.1 = 0 := by
      rw [hr1, mul_zero, add_zero] at hpr
      exact (mul_eq_zero.mp hpr).resolve_right hr2
    have hq1 : q.1.1 = 0 := by
      rw [hr1, mul_zero, add_zero] at hqr
      exact (mul_eq_zero.mp hqr).resolve_right hr2
    have hp2 : p.1.2 ≠ 0 := fun h => p.2 (Prod.ext hp1 h)
    have hq2 : q.1.2 ≠ 0 := fun h => q.2 (Prod.ext hq1 h)
    simp only [hp1, hq1, ↓reduceDIte] at htag
    have hcos := congrArg Prod.snd htag
    rw [QuotientGroup.eq] at hcos
    apply huv
    apply Quotient.sound
    refine ⟨⟨(Units.mk0 p.1.2 hp2)⁻¹ * Units.mk0 q.1.2 hq2, hcos⟩,
      Subtype.ext (Prod.ext ?_ ?_)⟩
    · simp [scaleVec, hp1, hq1]
    · dsimp only [scaleVec]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [mul_comm (p.1.2⁻¹ * q.1.2) p.1.2, ← mul_assoc, mul_inv_cancel₀ hp2, one_mul]
  · by_cases hr2 : r.1.2 = 0
    · have hp2 : p.1.2 = 0 := by
        rw [hr2, mul_zero, zero_add] at hpr
        exact (mul_eq_zero.mp hpr).resolve_right hr1
      have hq2 : q.1.2 = 0 := by
        rw [hr2, mul_zero, zero_add] at hqr
        exact (mul_eq_zero.mp hqr).resolve_right hr1
      have hp1 : p.1.1 ≠ 0 := fun h => p.2 (Prod.ext h hp2)
      have hq1 : q.1.1 ≠ 0 := fun h => q.2 (Prod.ext h hq2)
      simp only [hp1, hp2, hq1, hq2, ↓reduceDIte, ↓reduceIte] at htag
      exact huv (mk_eq_of_x_coset_and_slope hp1 hq1 (congrArg Prod.snd htag) (by simp [hp2, hq2]))
    · have hp1 : p.1.1 ≠ 0 := by
        intro hp1
        rw [hp1, zero_mul, zero_add] at hpr
        exact p.2 (Prod.ext hp1 ((mul_eq_zero.mp hpr).resolve_right hr1))
      have hp2 : p.1.2 ≠ 0 := by
        intro hp2
        rw [hp2, zero_mul, add_zero] at hpr
        exact hp1 ((mul_eq_zero.mp hpr).resolve_right hr2)
      have hq1 : q.1.1 ≠ 0 := by
        intro hq1
        rw [hq1, zero_mul, zero_add] at hqr
        exact q.2 (Prod.ext hq1 ((mul_eq_zero.mp hqr).resolve_right hr1))
      have hq2 : q.1.2 ≠ 0 := by
        intro hq2
        rw [hq2, zero_mul, add_zero] at hqr
        exact hq1 ((mul_eq_zero.mp hqr).resolve_right hr2)
      simp only [hp1, hp2, hq1, hq2, ↓reduceDIte, ↓reduceIte] at htag
      have hslope_p : p.1.2 / p.1.1 = -(r.1.2 / r.1.1) := by
        rw [div_eq_iff hp1, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hr1]
        linear_combination hpr
      have hslope_q : q.1.2 / q.1.1 = -(r.1.2 / r.1.1) := by
        rw [div_eq_iff hq1, neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hr1]
        linear_combination hqr
      exact huv (mk_eq_of_x_coset_and_slope hp1 hq1 (congrArg Prod.snd htag)
        (hslope_p.trans hslope_q.symm))

/-- Cardinality of `FurediVert F d`: `Nat.card (FurediVert F d) * d = Nat.card F ^ 2 - 1`. -/
theorem card_furediVert_mul {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Nat.card Fˣ) :
    Nat.card (FurediVert F d) * d = Nat.card F ^ 2 - 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype (FurediVert F d) := Fintype.ofFinite (FurediVert F d)
  let _ : Fintype (rootSubgroup F d) := Fintype.ofFinite (rootSubgroup F d)
  let _ : Fintype (NonzeroVec F) := Fintype.ofFinite (NonzeroVec F)
  classical
  let f : FurediVert F d × rootSubgroup F d → NonzeroVec F :=
    fun x => scaleVec x.2 (Quotient.out x.1)
  have hf_inj : Function.Injective f := by
    rintro ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ heq
    dsimp only [f] at heq
    have hrel : (furediSetoid F d).r (Quotient.out v₁) (Quotient.out v₂) := by
      refine ⟨h₂⁻¹ * h₁, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · dsimp only [scaleVec]
        have h1 := congrArg (fun p : NonzeroVec F => p.1.1) heq
        dsimp only [scaleVec] at h1
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [mul_assoc, h1, ← mul_assoc, inv_mul_cancel₀ h₂.1.ne_zero, one_mul]
      · dsimp only [scaleVec]
        have h2 := congrArg (fun p : NonzeroVec F => p.1.2) heq
        dsimp only [scaleVec] at h2
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [mul_assoc, h2, ← mul_assoc, inv_mul_cancel₀ h₂.1.ne_zero, one_mul]
    have hv : v₁ = v₂ := by
      rw [← Quotient.out_eq v₁, ← Quotient.out_eq v₂]
      exact Quotient.sound hrel
    subst hv
    have hh : h₁ = h₂ := by
      apply Subtype.ext
      apply Units.ext
      have hne := (Quotient.out v₁).2
      by_cases hx : (Quotient.out v₁).1.1 = 0
      · have hy : (Quotient.out v₁).1.2 ≠ 0 := fun h => hne (Prod.ext hx h)
        have h2 := congrArg (fun p : NonzeroVec F => p.1.2) heq
        exact mul_right_cancel₀ hy h2
      · have h1 := congrArg (fun p : NonzeroVec F => p.1.1) heq
        exact mul_right_cancel₀ hx h1
    exact Prod.ext rfl hh
  have hf_surj : Function.Surjective f := by
    intro p
    let v : FurediVert F d := Quotient.mk (furediSetoid F d) p
    have hrel : (furediSetoid F d).r (Quotient.out v) p :=
      Quotient.exact (Quotient.out_eq v)
    obtain ⟨h, hh⟩ := hrel
    exact ⟨(v, h), hh⟩
  have hcard_prod :
      Nat.card (FurediVert F d) * Nat.card (rootSubgroup F d) = Nat.card (NonzeroVec F) := by
    simp only [Nat.card_eq_fintype_card]
    rw [← Fintype.card_prod]
    exact Fintype.card_of_bijective ⟨hf_inj, hf_surj⟩
  have hcard_nz : Nat.card (NonzeroVec F) = Nat.card F ^ 2 - 1 := by
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, sq]
  rw [card_rootSubgroup hd_pos hd, hcard_nz] at hcard_prod
  exact hcard_prod

/-- Nonzero-coset common-neighbor bound: for any nonzero color `α : Fˣ ⧸ rootSubgroup F d`
and any two distinct vertices `u ≠ v` in `FurediVert F d`, any finite set `S` of vertices `w`
satisfying `¬ isZeroForm u w ∧ bilinCoset u w = α ∧ ¬ isZeroForm v w ∧ bilinCoset v w = α`
has cardinality at most `d`. -/
theorem card_furedi_nonzero_common_le {F : Type*} [Field F] [Finite F] [DecidableEq F] {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Nat.card Fˣ)
    (α : Fˣ ⧸ rootSubgroup F d) {u v : FurediVert F d} (huv : u ≠ v)
    (S : Finset (FurediVert F d))
    (hS_prop : ∀ w ∈ S,
      (¬ isZeroForm u w ∧ bilinCoset u w = α) ∧ (¬ isZeroForm v w ∧ bilinCoset v w = α)) :
    S.card ≤ d := by
  let _ : Fintype (rootSubgroup F d) := Fintype.ofFinite (rootSubgroup F d)
  classical
  obtain ⟨c₀, rfl⟩ := QuotientGroup.mk_surjective α
  obtain ⟨pu, rfl⟩ := Quotient.exists_rep u
  obtain ⟨pv, rfl⟩ := Quotient.exists_rep v
  -- First check whether `pu` and `pv` are linearly dependent (det = 0): if so, `S = ∅`.
  by_cases hdet : pu.1.1 * pv.1.2 - pu.1.2 * pv.1.1 = 0
  · have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hw' := hS_prop w hw
      obtain ⟨pw, rfl⟩ := Quotient.exists_rep w
      simp only [isZeroForm_mk, bilinCoset_mk] at hw'
      rcases hw' with ⟨⟨hu0, hucos⟩, ⟨hv0, hvcos⟩⟩
      simp only [hu0, hv0, ↓reduceDIte] at hucos hvcos
      -- Find `lam : Fˣ` such that `pv = lam • pu`
      have hlin : ∃ lam : Fˣ, pv.1.1 = (lam : F) * pu.1.1 ∧ pv.1.2 = (lam : F) * pu.1.2 := by
        by_cases hpu1 : pu.1.1 = 0
        · have hpu2 : pu.1.2 ≠ 0 := fun h => pu.2 (Prod.ext hpu1 h)
          have hpv1 : pv.1.1 = 0 := by
            rw [hpu1, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact (mul_eq_zero.mp hdet).resolve_left hpu2
          have hpv2 : pv.1.2 ≠ 0 := fun h => pv.2 (Prod.ext hpv1 h)
          refine ⟨Units.mk0 (pv.1.2 / pu.1.2) (div_ne_zero hpv2 hpu2), ?_, ?_⟩
          · simp [hpu1, hpv1]
          · change pv.1.2 = pv.1.2 / pu.1.2 * pu.1.2
            rw [div_mul_cancel₀ _ hpu2]
        · have hpv1 : pv.1.1 ≠ 0 := by
            intro hpv1
            rw [hpv1, mul_zero, sub_zero] at hdet
            have hpv2 : pv.1.2 = 0 := (mul_eq_zero.mp hdet).resolve_left hpu1
            exact pv.2 (Prod.ext hpv1 hpv2)
          refine ⟨Units.mk0 (pv.1.1 / pu.1.1) (div_ne_zero hpv1 hpu1), ?_, ?_⟩
          · change pv.1.1 = pv.1.1 / pu.1.1 * pu.1.1
            rw [div_mul_cancel₀ _ hpu1]
          · change pv.1.2 = pv.1.1 / pu.1.1 * pu.1.2
            rw [div_mul_eq_mul_div, eq_div_iff hpu1]
            linear_combination hdet
      obtain ⟨lam, hlam1, hlam2⟩ := hlin
      have hbilin : symBilin pv.1 pw.1 = (lam : F) * symBilin pu.1 pw.1 := by
        dsimp only [symBilin]
        rw [hlam1, hlam2]
        ring
      have huEq : Units.mk0 (symBilin pv.1 pw.1) hv0 = lam * Units.mk0 (symBilin pu.1 pw.1) hu0 := by
        ext; exact hbilin
      have hcos_eq :
          (QuotientGroup.mk (Units.mk0 (symBilin pu.1 pw.1) hu0) : Fˣ ⧸ rootSubgroup F d) =
            QuotientGroup.mk (lam * Units.mk0 (symBilin pu.1 pw.1) hu0) := by
        rw [← huEq, hucos, hvcos]
      rw [QuotientGroup.eq] at hcos_eq
      have hlam_mem : lam ∈ rootSubgroup F d := by
        have hsimpl :
            (Units.mk0 (symBilin pu.1 pw.1) hu0)⁻¹ *
                (lam * Units.mk0 (symBilin pu.1 pw.1) hu0) = lam := by
          rw [mul_comm lam, ← mul_assoc, inv_mul_cancel, one_mul]
        rwa [hsimpl] at hcos_eq
      apply huv
      apply Quotient.sound
      exact ⟨⟨lam, hlam_mem⟩, Subtype.ext (Prod.ext hlam1.symm hlam2.symm)⟩
    rw [hS, Finset.card_empty]
    omega
  · -- Linearly independent case: map each `w ∈ S` injectively into `rootSubgroup F d`
    have hex : ∀ w : FurediVert F d, w ∈ S →
        ∃ pw : NonzeroVec F, Quotient.mk (furediSetoid F d) pw = w ∧
          symBilin pu.1 pw.1 = (c₀ : F) ∧
          ∃ h : rootSubgroup F d, symBilin pv.1 pw.1 = (h.1 : F) * (c₀ : F) := by
      intro w hw
      have hw' := hS_prop w hw
      obtain ⟨pw₀, rfl⟩ := Quotient.exists_rep w
      simp only [isZeroForm_mk, bilinCoset_mk] at hw'
      rcases hw' with ⟨⟨hu0, hucos⟩, ⟨hv0, hvcos⟩⟩
      simp only [hu0, hv0, ↓reduceDIte] at hucos hvcos
      rw [QuotientGroup.eq] at hucos hvcos
      let h₁ : rootSubgroup F d := ⟨(Units.mk0 (symBilin pu.1 pw₀.1) hu0)⁻¹ * c₀, hucos⟩
      let h₂ : rootSubgroup F d := ⟨(Units.mk0 (symBilin pv.1 pw₀.1) hv0)⁻¹ * c₀, hvcos⟩
      refine ⟨scaleVec h₁ pw₀, ?_, ?_, h₂⁻¹ * h₁, ?_⟩
      · symm
        apply Quotient.sound
        exact ⟨h₁, rfl⟩
      · rw [symBilin_scale_right]
        dsimp only [h₁]
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [mul_comm ((symBilin pu.1 pw₀.1)⁻¹ * (c₀ : F)), ← mul_assoc,
          mul_inv_cancel₀ hu0, one_mul]
      · rw [symBilin_scale_right]
        dsimp only [h₁, h₂]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_mk0, mul_inv_rev, inv_inv]
        calc
          (symBilin pu.1 pw₀.1)⁻¹ * (c₀ : F) * symBilin pv.1 pw₀.1
              = ((c₀ : F)⁻¹ * (c₀ : F)) *
                  ((symBilin pu.1 pw₀.1)⁻¹ * (c₀ : F) * symBilin pv.1 pw₀.1) := by
                rw [inv_mul_cancel₀ c₀.ne_zero, one_mul]
          _ = (c₀ : F)⁻¹ * symBilin pv.1 pw₀.1 *
                ((symBilin pu.1 pw₀.1)⁻¹ * (c₀ : F)) * (c₀ : F) := by
                ring
    let g : FurediVert F d → rootSubgroup F d := fun w =>
      if hw : w ∈ S then (hex w hw).choose_spec.2.2.choose else 1
    have hInjOn : Set.InjOn g (S : Set (FurediVert F d)) := by
      intro w₁ hw₁ w₂ hw₂ hgw
      have hw₁' : w₁ ∈ S := hw₁
      have hw₂' : w₂ ∈ S := hw₂
      dsimp only [g] at hgw
      simp only [hw₁', hw₂', ↓reduceDIte] at hgw
      have hrep1 := (hex w₁ hw₁').choose_spec.1
      have hu1 := (hex w₁ hw₁').choose_spec.2.1
      have hv1 := (hex w₁ hw₁').choose_spec.2.2.choose_spec
      have hrep2 := (hex w₂ hw₂').choose_spec.1
      have hu2 := (hex w₂ hw₂').choose_spec.2.1
      have hv2 := (hex w₂ hw₂').choose_spec.2.2.choose_spec
      rw [hgw] at hv1
      set pw₁ := (hex w₁ hw₁').choose
      set pw₂ := (hex w₂ hw₂').choose
      have heq_u : symBilin pu.1 pw₁.1 = symBilin pu.1 pw₂.1 := hu1.trans hu2.symm
      have heq_v : symBilin pv.1 pw₁.1 = symBilin pv.1 pw₂.1 := hv1.trans hv2.symm
      dsimp only [symBilin] at heq_u heq_v
      have hdx : (pu.1.1 * pv.1.2 - pu.1.2 * pv.1.1) * (pw₁.1.1 - pw₂.1.1) = 0 := by
        linear_combination pu.1.1 * heq_v - pv.1.1 * heq_u
      have hdy : (pu.1.1 * pv.1.2 - pu.1.2 * pv.1.1) * (pw₁.1.2 - pw₂.1.2) = 0 := by
        linear_combination pv.1.2 * heq_u - pu.1.2 * heq_v
      have hx_eq : pw₁.1.1 = pw₂.1.1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdx).resolve_left hdet)
      have hy_eq : pw₁.1.2 = pw₂.1.2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdy).resolve_left hdet)
      have hpw_eq : pw₁ = pw₂ := Subtype.ext (Prod.ext hx_eq hy_eq)
      rw [← hrep1, ← hrep2]
      exact congrArg (Quotient.mk (furediSetoid F d)) hpw_eq
    have hcard_le : S.card ≤ (Finset.univ : Finset (rootSubgroup F d)).card :=
      Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hInjOn
    have hcardH : (Finset.univ : Finset (rootSubgroup F d)).card = d := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact card_rootSubgroup hd_pos hd
    omega

/-- Helper: Füredi-type quotient construction over an opaque finite field `F` of cardinality `q`. -/
private theorem hasAvoidingColoring_k2t_quotient_of_field
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {t q q' : ℕ}
    (ht : 2 ≤ t) (hcardF : Fintype.card F = q) (hd : (t - 1) ∣ (q - 1))
    (hq' : IsPrimePow q') (hrecolor : 2 * ((q - 1) / (t - 1)) ≤ q' ^ 2 + 1) :
    HasAvoidingColoring ((q - 1) / (t - 1) + q') 2 t
      ((t - 1) * ((q - 1) / (t - 1)) ^ 2 + 2 * ((q - 1) / (t - 1))) := by
  classical
  set d := t - 1
  have hd_pos : 0 < d := by omega
  set k₀ := (q - 1) / d
  have hk₀_mul : d * k₀ = q - 1 := Nat.mul_div_cancel' hd
  have hcardF_nat : Nat.card F = q := by
    rw [Nat.card_eq_fintype_card, hcardF]
  have hcardUnits : Nat.card Fˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardF]
  have hd_units : d ∣ Nat.card Fˣ := by
    rw [hcardUnits]
    exact hd
  let _ : Fintype (rootSubgroup F d) := Fintype.ofFinite (rootSubgroup F d)
  let _ : Fintype (Fˣ ⧸ rootSubgroup F d) := Fintype.ofFinite (Fˣ ⧸ rootSubgroup F d)
  let _ : Fintype (FurediVert F d) := Fintype.ofFinite (FurediVert F d)
  -- Cardinality of `Fˣ ⧸ rootSubgroup F d` is `k₀`
  have hcardCoset : Fintype.card (Fˣ ⧸ rootSubgroup F d) = k₀ := by
    have hmul :
        Nat.card Fˣ =
          Nat.card (Fˣ ⧸ rootSubgroup F d) * Nat.card (rootSubgroup F d) :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup (rootSubgroup F d)
    rw [hcardUnits, card_rootSubgroup hd_pos hd_units, Nat.card_eq_fintype_card] at hmul
    have hmul' : d * Fintype.card (Fˣ ⧸ rootSubgroup F d) = d * k₀ := by
      linarith [hmul, hk₀_mul]
    exact Nat.mul_left_cancel hd_pos hmul'
  -- Cardinality of `FurediVert F d` is `d * k₀ ^ 2 + 2 * k₀`
  have hcardV : Fintype.card (FurediVert F d) = d * k₀ ^ 2 + 2 * k₀ := by
    have hmul := card_furediVert_mul (F := F) hd_pos hd_units
    rw [hcardF_nat, Nat.card_eq_fintype_card] at hmul
    have hq_ge : 1 ≤ q := by
      rw [← hcardF]
      exact Fintype.card_pos
    have hq_eq : q = d * k₀ + 1 := by omega
    have hsq : q ^ 2 - 1 = (d * k₀ ^ 2 + 2 * k₀) * d := by
      rw [hq_eq]
      have h1 : (d * k₀ + 1) ^ 2 = (d * k₀ ^ 2 + 2 * k₀) * d + 1 := by ring
      rw [h1, Nat.add_sub_cancel]
    rw [hsq] at hmul
    exact Nat.mul_right_cancel hd_pos hmul
  -- Obtain a `C_4`-free `q'`-coloring on `T := Bool × (Fˣ ⧸ rootSubgroup F d)` from `LowerBoundsC4`
  have hcardT : Fintype.card (Bool × (Fˣ ⧸ rootSubgroup F d)) = 2 * k₀ := by
    simp [hcardCoset]
  have hAvoidT : HasAvoidingColoring q' 2 2 (2 * k₀) :=
    hasAvoidingColoring_c4_prime_power_le hq' hrecolor
  obtain ⟨C_small, hC_small⟩ := hAvoidT
  let eT : (Bool × (Fˣ ⧸ rootSubgroup F d)) ≃ Fin (2 * k₀) := Fintype.equivFinOfCardEq hcardT
  have hq'_pos : 0 < q' := hq'.pos
  let defaultCol : Fin q' := ⟨0, hq'_pos⟩
  let cSmall : (Bool × (Fˣ ⧸ rootSubgroup F d)) → (Bool × (Fˣ ⧸ rootSubgroup F d)) → Fin q' :=
    fun a b =>
      if hab : a = b then defaultCol
      else C_small ⟨s(eT a, eT b), eT.injective.ne hab⟩
  have hcSmall_symm : ∀ a b, cSmall a b = cSmall b a := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hba : b ≠ a := Ne.symm hab
      simp only [cSmall, hab, hba, ↓reduceDIte]
      congr 1
      exact Subtype.ext Sym2.eq_swap
  -- Build the total coloring on `FurediVert F d` with colors `(Fˣ ⧸ rootSubgroup F d) ⊕ Fin q'`
  let idx : F ↪ ℕ :=
    (Fintype.equivFin F).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let φ : FurediVert F d → Bool × (Fˣ ⧸ rootSubgroup F d) := orbitTag idx
  let c : FurediVert F d → FurediVert F d → (Fˣ ⧸ rootSubgroup F d) ⊕ Fin q' := fun u v =>
    if isZeroForm u v then Sum.inr (cSmall (φ u) (φ v))
    else Sum.inl (bilinCoset u v)
  have hc : ∀ u v : FurediVert F d, u ≠ v → c u v = c v u := by
    intro u v _
    dsimp only [c]
    by_cases hz : isZeroForm u v
    · have hz' : isZeroForm v u := (isZeroForm_comm u v).mp hz
      simp only [hz, hz', ↓reduceIte]
      exact congrArg Sum.inr (hcSmall_symm (φ u) (φ v))
    · have hz' : ¬ isZeroForm v u := fun h => hz ((isZeroForm_comm u v).mpr h)
      simp only [hz, hz', ↓reduceIte]
      exact congrArg Sum.inl (bilinCoset_comm u v)
  have hcardK : Fintype.card ((Fˣ ⧸ rootSubgroup F d) ⊕ Fin q') = k₀ + q' := by
    simp [hcardCoset]
  refine hasAvoidingColoring_of_symm_fn hcardV hcardK c hc fun col => ?_
  rw [not_completeBipartiteGraph_two_isContained_iff]
  intro u v huv
  rw [neighborFinset_inter_eq_filter]
  cases col with
  | inl α =>
    have hle :
        (Finset.univ.filter fun w : FurediVert F d =>
          ((mkTopEdgeLabeling c hc).labelGraph (Sum.inl α)).Adj u w ∧
            ((mkTopEdgeLabeling c hc).labelGraph (Sum.inl α)).Adj v w).card ≤ d := by
      refine card_furedi_nonzero_common_le hd_pos hd_units α huv _ fun w hw => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mkTopEdgeLabeling_labelGraph_adj, c] at hw
      have h1 : ¬ isZeroForm u w ∧ bilinCoset u w = α := by
        by_cases hz : isZeroForm u w
        · simp [hz] at hw
        · simp only [hz, ↓reduceIte, Sum.inl.injEq] at hw
          exact ⟨hz, hw.1.2⟩
      have h2 : ¬ isZeroForm v w ∧ bilinCoset v w = α := by
        by_cases hz : isZeroForm v w
        · simp [hz] at hw
        · simp only [hz, ↓reduceIte, Sum.inl.injEq] at hw
          exact ⟨hz, hw.2.2⟩
      exact ⟨h1, h2⟩
    omega
  | inr j =>
    have hle1 :
        (Finset.univ.filter fun w : FurediVert F d =>
          ((mkTopEdgeLabeling c hc).labelGraph (Sum.inr j)).Adj u w ∧
            ((mkTopEdgeLabeling c hc).labelGraph (Sum.inr j)).Adj v w).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w₁ hw₁ w₂ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mkTopEdgeLabeling_labelGraph_adj, c] at hw₁ hw₂
      have extract : ∀ {x y : FurediVert F d},
          x ≠ y → (if isZeroForm x y then Sum.inr (cSmall (φ x) (φ y))
            else Sum.inl (bilinCoset x y)) = Sum.inr j →
          isZeroForm x y ∧ cSmall (φ x) (φ y) = j := by
        intro x y _ hEq
        by_cases hz : isZeroForm x y
        · simp only [hz, ↓reduceIte, Sum.inr.injEq] at hEq
          exact ⟨hz, hEq⟩
        · simp [hz] at hEq
      obtain ⟨hzu1, hcsu1⟩ := extract hw₁.1.1 hw₁.1.2
      obtain ⟨hzv1, hcsv1⟩ := extract hw₁.2.1 hw₁.2.2
      obtain ⟨hzu2, hcsu2⟩ := extract hw₂.1.1 hw₂.1.2
      obtain ⟨hzv2, hcsv2⟩ := extract hw₂.2.1 hw₂.2.2
      have hφuv : φ u ≠ φ v := orbitTag_ne_of_common_zeroForm idx huv hzu1 hzv1
      have hφu1 : φ u ≠ φ w₁ := orbitTag_ne_of_isZeroForm idx hw₁.1.1 hzu1
      have hφv1 : φ v ≠ φ w₁ := orbitTag_ne_of_isZeroForm idx hw₁.2.1 hzv1
      have hφu2 : φ u ≠ φ w₂ := orbitTag_ne_of_isZeroForm idx hw₂.1.1 hzu2
      have hφv2 : φ v ≠ φ w₂ := orbitTag_ne_of_isZeroForm idx hw₂.2.1 hzv2
      have hC_j := (not_completeBipartiteGraph_two_isContained_iff (C_small.labelGraph j) 2).mp
        (hC_small j) (eT (φ u)) (eT (φ v)) (eT.injective.ne hφuv)
      have hle_small :
          ((C_small.labelGraph j).neighborFinset (eT (φ u)) ∩
            (C_small.labelGraph j).neighborFinset (eT (φ v))).card ≤ 1 := by omega
      rw [Finset.card_le_one] at hle_small
      have hmem : ∀ {x y : FurediVert F d},
          φ x ≠ φ y → cSmall (φ x) (φ y) = j →
          eT (φ y) ∈ (C_small.labelGraph j).neighborFinset (eT (φ x)) := by
        intro x y hne hcs
        rw [SimpleGraph.mem_neighborFinset, EdgeLabeling.labelGraph_adj]
        refine ⟨eT.injective.ne hne, ?_⟩
        dsimp only [cSmall] at hcs
        simpa [hne] using hcs
      have hmem1 : eT (φ w₁) ∈ (C_small.labelGraph j).neighborFinset (eT (φ u)) ∩
          (C_small.labelGraph j).neighborFinset (eT (φ v)) :=
        Finset.mem_inter.mpr ⟨hmem hφu1 hcsu1, hmem hφv1 hcsv1⟩
      have hmem2 : eT (φ w₂) ∈ (C_small.labelGraph j).neighborFinset (eT (φ u)) ∩
          (C_small.labelGraph j).neighborFinset (eT (φ v)) :=
        Finset.mem_inter.mpr ⟨hmem hφu2 hcsu2, hmem hφv2 hcsv2⟩
      have hφ_eq : φ w₁ = φ w₂ := eT.injective (hle_small (eT (φ w₁)) hmem1 (eT (φ w₂)) hmem2)
      by_contra hw_ne
      exact orbitTag_ne_of_common_zeroForm idx hw_ne
        ((isZeroForm_comm u w₁).mp hzu1) ((isZeroForm_comm u w₂).mp hzu2) hφ_eq
    omega

/-- **Füredi-type quotient construction (general parameterized form):**
For every `t ≥ 2`, every prime power `q` with `(t - 1) ∣ (q - 1)`, and every prime power `q'`
with `2 * ((q - 1) / (t - 1)) ≤ q' ^ 2 + 1`, letting `k₀ = (q - 1) / (t - 1)`, there is a
`(k₀ + q')`-coloring of `K_{(t - 1) * k₀ ^ 2 + 2 * k₀}` with no monochromatic `K_{2,t}`. -/
theorem hasAvoidingColoring_k2t_quotient {t q q' : ℕ}
    (ht : 2 ≤ t) (hq : IsPrimePow q) (hd : (t - 1) ∣ (q - 1))
    (hq' : IsPrimePow q') (hrecolor : 2 * ((q - 1) / (t - 1)) ≤ q' ^ 2 + 1) :
    HasAvoidingColoring ((q - 1) / (t - 1) + q') 2 t
      ((t - 1) * ((q - 1) / (t - 1)) ^ 2 + 2 * ((q - 1) / (t - 1))) := by
  classical
  rw [isPrimePow_nat_iff] at hq
  rcases hq with ⟨p, r, hp, hr, rfl⟩
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hcardF : Fintype.card (GaloisField p r) = p ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r hr.ne'
  exact hasAvoidingColoring_k2t_quotient_of_field (F := GaloisField p r) ht hcardF hd hq' hrecolor

end FurediQuotient

/-! ### Infinite sequences and universal quadratic lower bounds for all `t ≥ 2` -/

/-- Helper: given any `t ≥ 2`, Euler's totient theorem provides a prime `p` and base
`Q = p ^ φ(t - 1) ≥ 2` such that every power `Q ^ n` (`n ≥ 1`) is a prime power with
`(t - 1) ∣ (Q ^ n - 1)`. -/
private theorem exists_prime_pow_base {t : ℕ} (ht : 2 ≤ t) :
    ∃ p φ : ℕ, Nat.Prime p ∧ 1 ≤ φ ∧
      ∀ n ≥ 1, IsPrimePow ((p ^ φ) ^ n) ∧ (t - 1) ∣ ((p ^ φ) ^ n - 1) := by
  obtain ⟨p, hpt, hp⟩ := Nat.exists_infinite_primes t
  have hd_pos : 0 < t - 1 := by omega
  have hcop : Nat.Coprime p (t - 1) := by
    refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hle := Nat.le_of_dvd hd_pos hdvd
    omega
  refine ⟨p, Nat.totient (t - 1), hp, Nat.totient_pos.mpr hd_pos, fun n hn => ?_⟩
  constructor
  · rw [← pow_mul]
    have hpos : 0 < Nat.totient (t - 1) * n := Nat.mul_pos (Nat.totient_pos.mpr hd_pos) hn
    exact hp.isPrimePow.pow hpos.ne'
  · have hmod : (p ^ Nat.totient (t - 1)) ^ n ≡ 1 [MOD t - 1] := by
      simpa using (Nat.ModEq.pow_totient hcop).pow n
    have h1 : 1 ≤ (p ^ Nat.totient (t - 1)) ^ n :=
      Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hp.pos)
    exact (Nat.modEq_iff_dvd' h1).mp hmod.symm

/-- For every `t ≥ 2` and every `M : ℕ`, there exist `k₀ ≥ M` and `q' ≤ 2 * (√(2 k₀) + 1)`
giving a `(k₀ + q')`-coloring of `K_{(t - 1) * k₀ ^ 2 + 2 * k₀}` avoiding `K_{2,t}`. -/
theorem exists_hasAvoidingColoring_k2t_exact_const {t : ℕ} (ht : 2 ≤ t) (M : ℕ) :
    ∃ k₀ q' : ℕ, M ≤ k₀ ∧ q' ≤ 2 * (Nat.sqrt (2 * k₀) + 1) ∧
      HasAvoidingColoring (k₀ + q') 2 t ((t - 1) * k₀ ^ 2 + 2 * k₀) := by
  obtain ⟨p, φ, hp, hφ, hbase⟩ := exists_prime_pow_base ht
  set Q := p ^ φ
  have hQ_ge : 2 ≤ Q := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ φ := Nat.pow_le_pow_right hp.pos hφ
  let n := (M + 1) * t + 1
  have hn : 1 ≤ n := by omega
  obtain ⟨hq_pp, hdvd⟩ := hbase n hn
  set q := Q ^ n
  set k₀ := (q - 1) / (t - 1)
  have hq_gt : n < q := by
    calc
      n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ Q ^ n := Nat.pow_le_pow_left hQ_ge n
  have hk₀_ge : M ≤ k₀ := by
    have hmul : M * (t - 1) ≤ q - 1 := by
      have h1 : M * (t - 1) ≤ M * t := Nat.mul_le_mul_left M (by omega)
      have h2 : M * t ≤ (M + 1) * t := Nat.mul_le_mul_right t (by omega)
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  -- Choose a prime `q'` via Bertrand's postulate with `√(2 k₀) + 1 < q' ≤ 2 * (√(2 k₀) + 1)`
  set s := Nat.sqrt (2 * k₀) + 1
  obtain ⟨q', hq'_prime, hq'_gt, hq'_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul s (by omega)
  have hrecolor : 2 * k₀ ≤ q' ^ 2 + 1 := by
    have hs_sq : 2 * k₀ < s ^ 2 := by
      simpa only [s, sq] using Nat.lt_succ_sqrt (2 * k₀)
    have hq'_sq : s ^ 2 ≤ q' ^ 2 := Nat.pow_le_pow_left hq'_gt.le 2
    omega
  refine ⟨k₀, q', hk₀_ge, hq'_le, ?_⟩
  exact hasAvoidingColoring_k2t_quotient ht hq_pp hdvd hq'_prime.isPrimePow hrecolor

/-- **Exact leading constant `(t - 1)` for every `t ≥ 2`:**
For any `t ≥ 2`, any precision denominator `D ≥ 1`, and any `N : ℕ`, there exist `k ≥ N` and `m`
with `HasAvoidingColoring k 2 t m` and `((t - 1) * D - 1) * k ^ 2 ≤ D * m`
(i.e. `m / k^2 ≥ (t - 1) - 1 / D`). -/
theorem exists_hasAvoidingColoring_k2t_leading_const {t D : ℕ} (ht : 2 ≤ t) (hD : 1 ≤ D)
    (N : ℕ) :
    ∃ k m : ℕ, N ≤ k ∧ HasAvoidingColoring k 2 t m ∧
      ((t - 1) * D - 1) * k ^ 2 ≤ D * m := by
  have ht1 : 1 ≤ t - 1 := by omega
  let M := max (max N 1) (216 * (t - 1) ^ 2 * D ^ 2)
  obtain ⟨k₀, q', hk₀M, hq'_le, hAvoid⟩ := exists_hasAvoidingColoring_k2t_exact_const ht M
  have hk₀_pos : 1 ≤ k₀ := le_trans (le_trans (le_max_right N 1) (le_max_left _ _)) hk₀M
  have hk₀_N : N ≤ k₀ := le_trans (le_trans (le_max_left N 1) (le_max_left _ _)) hk₀M
  have hk₀_big : 216 * (t - 1) ^ 2 * D ^ 2 ≤ k₀ := le_trans (le_max_right _ _) hk₀M
  refine ⟨k₀ + q', (t - 1) * k₀ ^ 2 + 2 * k₀, by omega, hAvoid, ?_⟩
  have hsqrt_sq : Nat.sqrt (2 * k₀) ^ 2 ≤ 2 * k₀ := by
    simpa only [sq] using Nat.sqrt_le (2 * k₀)
  have hq'_sq : q' ^ 2 ≤ 24 * k₀ := by
    set r := Nat.sqrt (2 * k₀)
    have h1 : q' ≤ 2 * r + 2 := by omega
    have h2 : q' ^ 2 ≤ (2 * r + 2) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (2 * r + 2) ^ 2 ≤ 8 * r ^ 2 + 8 := by
      zify
      nlinarith [sq_nonneg ((r : ℤ) - 1)]
    nlinarith
  have hlin : 3 * (t - 1) * D * q' ≤ k₀ := by
    have hsq : (3 * (t - 1) * D * q') ^ 2 ≤ k₀ ^ 2 := by
      have h1 : (3 * (t - 1) * D * q') ^ 2 = 9 * (t - 1) ^ 2 * D ^ 2 * q' ^ 2 := by ring
      rw [h1]
      nlinarith
    nlinarith
  have hq'_le_k₀ : q' ≤ k₀ := by
    have h1 : 1 ≤ 3 * (t - 1) * D := by nlinarith
    nlinarith
  have herr : (t - 1) * D * (2 * k₀ * q' + q' ^ 2) ≤ k₀ ^ 2 := by
    have h1 : q' ^ 2 ≤ k₀ * q' := by
      rw [sq]
      exact Nat.mul_le_mul_right q' hq'_le_k₀
    nlinarith
  have htd : 1 ≤ (t - 1) * D := by nlinarith
  zify [htd]
  nlinarith

/-- **Universal quadratic lower bound `Ω_t(k^2)` for ALL `t ≥ 2`:**
For every `t ≥ 2`, there exist constants `C ≥ 1` and `K₀` such that for every `k ≥ K₀`,
`HasAvoidingColoring k 2 t (k ^ 2 / C)` holds. -/
theorem exists_hasAvoidingColoring_k2t_quadratic {t : ℕ} (ht : 2 ≤ t) :
    ∃ C K₀ : ℕ, 1 ≤ C ∧ ∀ k ≥ K₀, HasAvoidingColoring k 2 t (k ^ 2 / C) := by
  classical
  obtain ⟨p, φ, hp, hφ, hbase⟩ := exists_prime_pow_base ht
  set Q := p ^ φ
  have hQ_ge : 2 ≤ Q := by
    calc
      2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ φ := Nat.pow_le_pow_right hp.pos hφ
  let q : ℕ → ℕ := fun n => Q ^ n
  let k₀ : ℕ → ℕ := fun n => (q n - 1) / (t - 1)
  have hk₀_mul : ∀ n ≥ 1, (t - 1) * k₀ n = q n - 1 := fun n hn =>
    Nat.mul_div_cancel' (hbase n hn).2
  have hk₀_pos : ∀ n ≥ 1, 1 ≤ k₀ n := by
    intro n hn
    have hq_ge : 2 ≤ q n := by
      calc
        2 ≤ Q := hQ_ge
        _ = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ n := Nat.pow_le_pow_right (by omega) hn
    have hmul := hk₀_mul n hn
    by_contra h0
    have hk0 : k₀ n = 0 := by omega
    rw [hk0, mul_zero] at hmul
    omega
  have hq'_ex : ∀ n : ℕ, ∃ q' : ℕ,
      Nat.Prime q' ∧ Nat.sqrt (2 * k₀ n) + 1 < q' ∧ q' ≤ 2 * (Nat.sqrt (2 * k₀ n) + 1) :=
    fun n => Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt (2 * k₀ n) + 1) (by omega)
  let q' : ℕ → ℕ := fun n => (hq'_ex n).choose
  let K : ℕ → ℕ := fun n => k₀ n + q' n
  have hAvoid_seq : ∀ n ≥ 1, HasAvoidingColoring (K n) 2 t ((t - 1) * (k₀ n) ^ 2 + 2 * k₀ n) := by
    intro n hn
    obtain ⟨hq_pp, hdvd⟩ := hbase n hn
    obtain ⟨hp', hgt', _⟩ := (hq'_ex n).choose_spec
    have hrecolor : 2 * k₀ n ≤ (q' n) ^ 2 + 1 := by
      have hs : 2 * k₀ n < (Nat.sqrt (2 * k₀ n) + 1) ^ 2 := by
        simpa only [sq] using Nat.lt_succ_sqrt (2 * k₀ n)
      have hsq : (Nat.sqrt (2 * k₀ n) + 1) ^ 2 ≤ (q' n) ^ 2 := Nat.pow_le_pow_left hgt'.le 2
      omega
    exact hasAvoidingColoring_k2t_quotient ht hq_pp hdvd hp'.isPrimePow hrecolor
  have hK_le : ∀ n ≥ 1, K n ≤ 7 * k₀ n := by
    intro n hn
    have hpos := hk₀_pos n hn
    have hle' := (hq'_ex n).choose_spec.2.2
    have hsqrt_le : Nat.sqrt (2 * k₀ n) ≤ k₀ n + 1 := by
      by_contra hgt
      have h1 : k₀ n + 2 ≤ Nat.sqrt (2 * k₀ n) := by omega
      have h2 := Nat.sqrt_le (2 * k₀ n)
      nlinarith
    dsimp only [K, q']
    omega
  have hk₀_step : ∀ n ≥ 1, k₀ (n + 1) ≤ 2 * Q * k₀ n := by
    intro n hn
    have hq_ge : Q ≤ q n := by
      calc
        Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ n := Nat.pow_le_pow_right (by omega) hn
    have hq_step : q (n + 1) - 1 ≤ 2 * Q * (q n - 1) := by
      have h1 : q (n + 1) = q n * Q := pow_succ Q n
      have hq_pos : 1 ≤ q n := by omega
      have hq1_pos : 1 ≤ q (n + 1) := by rw [h1]; nlinarith
      zify [hq_pos, hq1_pos]
      rw [h1]
      push_cast
      nlinarith
    have hmul1 := hk₀_mul (n + 1) (by omega)
    have hmul0 := hk₀_mul n hn
    have hd_pos : 0 < t - 1 := by omega
    have hmul_le : (t - 1) * k₀ (n + 1) ≤ (t - 1) * (2 * Q * k₀ n) := by
      calc
        (t - 1) * k₀ (n + 1) = q (n + 1) - 1 := hmul1
        _ ≤ 2 * Q * (q n - 1) := hq_step
        _ = 2 * Q * ((t - 1) * k₀ n) := by rw [hmul0]
        _ = (t - 1) * (2 * Q * k₀ n) := by ring
    exact Nat.le_of_mul_le_mul_left hmul_le hd_pos
  have hK_step : ∀ n ≥ 1, K (n + 1) ≤ 14 * Q * k₀ n := by
    intro n hn
    have h1 := hK_le (n + 1) (by omega)
    have h2 := hk₀_step n hn
    nlinarith
  refine ⟨(14 * Q) ^ 2, K 1, by nlinarith, fun k hk => ?_⟩
  let B := (k + 1) * t + 1
  have hKB : k < K B := by
    have hqB : B < q B := by
      calc
        B < 2 ^ B := Nat.lt_two_pow_self
        _ ≤ Q ^ B := Nat.pow_le_pow_left hQ_ge B
    have hk₀B : k + 1 ≤ k₀ B := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have : (k + 1) * (t - 1) ≤ (k + 1) * t := Nat.mul_le_mul_left _ (by omega)
      omega
    dsimp only [K]
    omega
  let S := (Finset.range (B + 1)).filter fun n => 1 ≤ n ∧ K n ≤ k
  have h1S : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by dsimp only [B]; nlinarith, le_rfl, hk⟩
  let n := S.max' ⟨1, h1S⟩
  have hnS : n ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at hnS
  rcases hnS with ⟨hn_lt, hn_ge1, hKn_le⟩
  have hn_lt_B : n < B := by
    by_contra hge
    have hEq : n = B := by omega
    rw [hEq] at hKn_le
    omega
  have hKn1_gt : k < K (n + 1) := by
    by_contra hle
    have hmem : n + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, Nat.le_of_not_lt hle⟩
    have hmax := Finset.le_max' S (n + 1) hmem
    change n + 1 ≤ n at hmax
    omega
  have hk_le : k ≤ 14 * Q * k₀ n := le_trans hKn1_gt.le (hK_step n hn_ge1)
  have hdiv_le : k ^ 2 / (14 * Q) ^ 2 ≤ (t - 1) * (k₀ n) ^ 2 + 2 * k₀ n := by
    have hsq : k ^ 2 ≤ (14 * Q) ^ 2 * (k₀ n) ^ 2 := by
      have : (14 * Q * k₀ n) ^ 2 = (14 * Q) ^ 2 * (k₀ n) ^ 2 := by ring
      nlinarith
    have hdiv : k ^ 2 / (14 * Q) ^ 2 ≤ (k₀ n) ^ 2 :=
      Nat.div_le_of_le_mul hsq
    have htd : 1 ≤ t - 1 := by omega
    nlinarith
  exact hasAvoidingColoring_anti_m hdiv_le
    (hasAvoidingColoring_mono_k (by omega) (by omega) hKn_le (hAvoid_seq n hn_ge1))

end Erdos558
