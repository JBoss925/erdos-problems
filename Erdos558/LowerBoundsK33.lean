module

public import Erdos558.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Erdős Problem #558 — Alon–Rónyai–Szabó Norm Graph Lower Bounds for `K_{3,3}`

This module formalizes the Alon–Rónyai–Szabó (1999) projective norm graph construction and
derives multicolor `K_{3,3}`-avoiding edge-colorings yielding cubic lower bounds for
`R_k(K_{3,3})`.

## Main declarations

- **Non-squares in `ZMod p`:** `exists_not_isSquare_zmod`
- **Quadratic field extension:** `QuadExt`, `QuadExt.conj`, `QuadExt.norm`, `QuadExt.embed`,
  `QuadExt.norm_mul`, `QuadExt.norm_eq_zero_iff`, `Field (QuadExt F d)`, `card_quadExt`,
  `card_quadExt_zmod`
- **Projective norm graphs:** `NormVert`, `normGraph`, `normGraph_not_contains_K33`
- **Multicolor `K_{3,3}`-avoiding colorings:**
  - `hasAvoidingColoring_k33_field`
  - `hasAvoidingColoring_k33_prime_odd`
  - `hasAvoidingColoring_k33_near_optimal`
  - `hasAvoidingColoring_3_3_3_18` (`R_3(K_{3,3}) ≥ 19`)
  - `ramsey_3_K33_ge_19`
  - `hasAvoidingColoring_k33_cubic`
  - `k33_cubic_lower_bound`
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-! ### 1. Existence of a non-square in `ZMod p` for odd prime `p` -/

/-- Every prime field `ZMod p` of odd prime order `p` contains a non-square element. -/
theorem exists_not_isSquare_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ d : ZMod p, ¬ IsSquare d := by
  have h1ne : (1 : ZMod p) ≠ (-1 : ZMod p) := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      calc
        ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
        _ = -1 + 1 := by rw [← h]
        _ = 0 := neg_add_cancel 1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hnot_inj : ¬ Function.Injective (fun x : ZMod p => x * x) := by
    intro hinj
    exact h1ne (hinj (by ring))
  have hnot_surj : ¬ Function.Surjective (fun x : ZMod p => x * x) := by
    rwa [← Finite.injective_iff_surjective]
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  obtain ⟨d, hd⟩ := hnot_surj
  exact ⟨d, fun ⟨r, hr⟩ => hd r hr.symm⟩

/-! ### 2. Self-contained quadratic field extension `QuadExt F d` -/

/-- Explicit quadratic extension `F[√d]` represented as pairs `(re, im) : F × F` with
multiplication `(a, b) * (c, e) = (a * c + d * b * e, a * e + b * c)`. -/
@[ext]
structure QuadExt (F : Type*) (d : F) where
  re : F
  im : F
  deriving DecidableEq

namespace QuadExt

variable {F : Type*} {d : F}

/-- Equivalence `QuadExt F d ≃ F × F`. -/
def equivProd (F : Type*) (d : F) : QuadExt F d ≃ F × F where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype F] : Fintype (QuadExt F d) :=
  Fintype.ofEquiv (F × F) (equivProd F d).symm

theorem card_quadExt [Fintype F] :
    Fintype.card (QuadExt F d) = (Fintype.card F) ^ 2 := by
  rw [Fintype.card_congr (equivProd F d), Fintype.card_prod, sq]

theorem card_quadExt_zmod (p : ℕ) [NeZero p] (d : ZMod p) :
    Fintype.card (QuadExt (ZMod p) d) = p ^ 2 := by
  rw [card_quadExt, ZMod.card]

section CommRing

variable [CommRing F]

instance : Zero (QuadExt F d) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt F d) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt F d) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadExt F d) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadExt F d) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (QuadExt F d) :=
  ⟨fun x y => ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : NatCast (QuadExt F d) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (QuadExt F d) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_re : (0 : QuadExt F d).re = 0 := rfl
@[simp] theorem zero_im : (0 : QuadExt F d).im = 0 := rfl
@[simp] theorem one_re : (1 : QuadExt F d).re = 1 := rfl
@[simp] theorem one_im : (1 : QuadExt F d).im = 0 := rfl
@[simp] theorem add_re (x y : QuadExt F d) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : QuadExt F d) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re (x : QuadExt F d) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : QuadExt F d) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : QuadExt F d) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : QuadExt F d) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : QuadExt F d) :
    (x * y).re = x.re * y.re + d * x.im * y.im := rfl
@[simp] theorem mul_im (x y : QuadExt F d) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem natCast_re (n : ℕ) : (n : QuadExt F d).re = n := rfl
@[simp] theorem natCast_im (n : ℕ) : (n : QuadExt F d).im = 0 := rfl
@[simp] theorem intCast_re (n : ℤ) : (n : QuadExt F d).re = n := rfl
@[simp] theorem intCast_im (n : ℤ) : (n : QuadExt F d).im = 0 := rfl

instance : CommRing (QuadExt F d) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

/-- Canonical embedding `F → QuadExt F d`. -/
def embed (a : F) : QuadExt F d := ⟨a, 0⟩

@[simp] theorem embed_re (a : F) : (embed (d := d) a).re = a := rfl
@[simp] theorem embed_im (a : F) : (embed (d := d) a).im = 0 := rfl
@[simp] theorem embed_zero : embed (d := d) (0 : F) = 0 := rfl
@[simp] theorem embed_one : embed (d := d) (1 : F) = 1 := rfl
@[simp] theorem embed_add (a b : F) :
    embed (d := d) (a + b) = embed a + embed b := by ext <;> simp
@[simp] theorem embed_sub (a b : F) :
    embed (d := d) (a - b) = embed a - embed b := by ext <;> simp
@[simp] theorem embed_neg (a : F) :
    embed (d := d) (-a) = -embed a := by ext <;> simp
@[simp] theorem embed_mul (a b : F) :
    embed (d := d) (a * b) = embed a * embed b := by ext <;> simp

theorem embed_injective : Function.Injective (embed (F := F) (d := d)) := by
  intro a b h
  exact congrArg re h

/-- Conjugation automorphism `(a, b) ↦ (a, -b)` of `QuadExt F d`. -/
def conj (x : QuadExt F d) : QuadExt F d := ⟨x.re, -x.im⟩

@[simp] theorem conj_re (x : QuadExt F d) : (conj x).re = x.re := rfl
@[simp] theorem conj_im (x : QuadExt F d) : (conj x).im = -x.im := rfl
@[simp] theorem conj_zero : conj (0 : QuadExt F d) = 0 := by ext <;> simp
@[simp] theorem conj_one : conj (1 : QuadExt F d) = 1 := by ext <;> simp
@[simp] theorem conj_add (x y : QuadExt F d) :
    conj (x + y) = conj x + conj y := by
  ext
  · simp
  · simp; ring
@[simp] theorem conj_sub (x y : QuadExt F d) :
    conj (x - y) = conj x - conj y := by
  ext
  · simp
  · simp; ring
@[simp] theorem conj_neg (x : QuadExt F d) :
    conj (-x) = -conj x := by ext <;> simp
@[simp] theorem conj_mul (x y : QuadExt F d) :
    conj (x * y) = conj x * conj y := by
  ext
  · simp
  · simp; ring
@[simp] theorem conj_conj (x : QuadExt F d) :
    conj (conj x) = x := by ext <;> simp
@[simp] theorem conj_embed (a : F) :
    conj (embed (d := d) a) = embed a := by ext <;> simp

theorem conj_injective : Function.Injective (conj (F := F) (d := d)) := by
  intro x y h
  calc
    x = conj (conj x) := (conj_conj x).symm
    _ = conj (conj y) := by rw [h]
    _ = y := conj_conj y

/-- Quadratic norm `N(a, b) = a² - d b²`. -/
def norm (x : QuadExt F d) : F := x.re * x.re - d * (x.im * x.im)

@[simp] theorem norm_zero : norm (0 : QuadExt F d) = 0 := by simp [norm]
@[simp] theorem norm_one : norm (1 : QuadExt F d) = 1 := by simp [norm]

theorem mul_conj (x : QuadExt F d) : x * conj x = embed (norm x) := by
  ext <;> simp [norm] <;> ring

theorem conj_mul_self (x : QuadExt F d) : conj x * x = embed (norm x) := by
  rw [mul_comm, mul_conj]

theorem norm_mul (x y : QuadExt F d) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_re, mul_im]
  ring

theorem norm_conj (x : QuadExt F d) : norm (conj x) = norm x := by
  simp only [norm, conj_re, conj_im]
  ring

end CommRing

section Field

variable [Field F]

theorem norm_eq_zero_iff (hd : ¬ IsSquare d) (x : QuadExt F d) :
    norm x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_cases him : x.im = 0
    · have hre : x.re * x.re = 0 := by
        simpa [norm, him] using hx
      have hre0 : x.re = 0 := mul_self_eq_zero.mp hre
      ext
      · exact hre0
      · exact him
    · exfalso
      apply hd
      refine ⟨x.re / x.im, ?_⟩
      have hsub : x.re * x.re = d * (x.im * x.im) := sub_eq_zero.mp hx
      field_simp [him]
      simpa [sq] using hsub.symm
  · rintro rfl
    exact norm_zero

theorem norm_ne_zero (hd : ¬ IsSquare d) {x : QuadExt F d} (hx : x ≠ 0) :
    norm x ≠ 0 :=
  fun h => hx ((norm_eq_zero_iff hd x).mp h)

/-- Explicit multiplicative inverse in `QuadExt F d` via `(a, b)⁻¹ = (a / N, -b / N)`. -/
def inv (x : QuadExt F d) : QuadExt F d :=
  ⟨x.re / norm x, -x.im / norm x⟩

instance : Inv (QuadExt F d) := ⟨inv⟩

@[simp] theorem inv_zero' : (0 : QuadExt F d)⁻¹ = 0 := by
  change inv 0 = 0
  ext <;> simp [inv]

theorem mul_inv_cancel' (hd : ¬ IsSquare d) {x : QuadExt F d} (hx : x ≠ 0) :
    x * x⁻¹ = 1 := by
  have hnx : norm x ≠ 0 := norm_ne_zero hd hx
  change x * inv x = 1
  ext
  · simp only [mul_re, inv, one_re]
    field_simp [hnx]
    simp only [norm]
    ring
  · simp only [mul_im, inv, one_im]
    field_simp [hnx]
    ring

instance [Fact (¬ IsSquare d)] : Field (QuadExt F d) where
  inv := inv
  inv_zero := inv_zero'
  mul_inv_cancel x hx := mul_inv_cancel' (Fact.out : ¬ IsSquare d) hx
  exists_pair_ne := ⟨0, 1, by intro h; exact zero_ne_one (congrArg re h)⟩
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

end Field

end QuadExt

/-! ### 3. Alon–Rónyai–Szabó projective norm graph and `K_{3,3}`-freeness -/

/-- Vertex set `QuadExt F d × Fˣ` of the Alon–Rónyai–Szabó projective norm graph. -/
abbrev NormVert (F : Type*) [Monoid F] (d : F) := QuadExt F d × Fˣ

theorem card_normVert_zmod (p : ℕ) [Fact p.Prime] (d : ZMod p) :
    Fintype.card (NormVert (ZMod p) d) = p ^ 3 - p ^ 2 := by
  rw [Fintype.card_prod, QuadExt.card_quadExt_zmod, ZMod.card_units]
  rw [Nat.mul_sub_left_distrib, mul_one]
  ring_nf

/-- For each `c ∈ Fˣ`, the projective norm graph `normGraph c` on `QuadExt F d × Fˣ` connects
distinct vertices `(x₁, a₁)` and `(x₂, a₂)` iff `N(x₁ + x₂) = c * a₁ * a₂`. -/
def normGraph {F : Type*} [CommRing F] {d : F} (c : Fˣ) : SimpleGraph (NormVert F d) where
  Adj u v := u ≠ v ∧ QuadExt.norm (u.1 + v.1) = (c : F) * (u.2 : F) * (v.2 : F)
  symm := ⟨fun u v ⟨hne, heq⟩ => by
    refine ⟨hne.symm, ?_⟩
    rw [add_comm, heq]
    ring⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A quadratic equation `α z² + β z + γ = 0` with `α ≠ 0` over any field has at most 2 roots. -/
theorem eq_or_eq_or_eq_of_quad_eq_zero {K : Type*} [Field K] {α β γ z₁ z₂ z₃ : K}
    (hα : α ≠ 0)
    (h1 : α * z₁ ^ 2 + β * z₁ + γ = 0)
    (h2 : α * z₂ ^ 2 + β * z₂ + γ = 0)
    (h3 : α * z₃ ^ 2 + β * z₃ + γ = 0) :
    z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃ := by
  by_contra h
  push Not at h
  obtain ⟨h12, h13, h23⟩ := h
  have h12' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
  have h13' : z₁ - z₃ ≠ 0 := sub_ne_zero.mpr h13
  have h23' : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
  have hs12 : (z₁ - z₂) * (α * (z₁ + z₂) + β) = 0 := by
    linear_combination h1 - h2
  have hs13 : (z₁ - z₃) * (α * (z₁ + z₃) + β) = 0 := by
    linear_combination h1 - h3
  have hl12 : α * (z₁ + z₂) + β = 0 := (mul_eq_zero.mp hs12).resolve_left h12'
  have hl13 : α * (z₁ + z₃) + β = 0 := (mul_eq_zero.mp hs13).resolve_left h13'
  have hdiff : α * (z₂ - z₃) = 0 := by
    linear_combination hl12 - hl13
  exact hα ((mul_eq_zero.mp hdiff).resolve_right h23')

/-- Core algebraic lemma of Alon–Rónyai–Szabó (1999): any three pairwise distinct vertices in
`normGraph c` have at most 2 common neighbors (equivalently, among any three common neighbors,
at least two coincide). -/
theorem normGraph_no_three_common_neighbors {F : Type*} [Field F] {d : F} [Fact (¬ IsSquare d)]
    (c : Fˣ) {u₁ u₂ u₃ v₁ v₂ v₃ : NormVert F d}
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (h11 : (normGraph (d := d) c).Adj u₁ v₁) (h21 : (normGraph (d := d) c).Adj u₂ v₁)
    (h31 : (normGraph (d := d) c).Adj u₃ v₁)
    (h12 : (normGraph (d := d) c).Adj u₁ v₂) (h22 : (normGraph (d := d) c).Adj u₂ v₂)
    (h32 : (normGraph (d := d) c).Adj u₃ v₂)
    (h13 : (normGraph (d := d) c).Adj u₁ v₃) (h23 : (normGraph (d := d) c).Adj u₂ v₃)
    (h33 : (normGraph (d := d) c).Adj u₃ v₃) :
    v₁ = v₂ ∨ v₁ = v₃ ∨ v₂ = v₃ := by
  have hd : ¬ IsSquare d := Fact.out
  -- Step 1: The first coordinates `u₁.1, u₂.1, u₃.1` must be pairwise distinct
  have hx_ne : ∀ {p q : NormVert F d}, p ≠ q →
      (normGraph (d := d) c).Adj p v₁ → (normGraph (d := d) c).Adj q v₁ → p.1 ≠ q.1 := by
    intro p q hpq hpv hqv hx
    have heq : (c : F) * (p.2 : F) * (v₁.2 : F) = (c : F) * (q.2 : F) * (v₁.2 : F) := by
      rw [← hpv.2, ← hqv.2, hx]
    have hcv : (c : F) * (v₁.2 : F) ≠ 0 := mul_ne_zero c.ne_zero v₁.2.ne_zero
    have ha : (p.2 : F) = (q.2 : F) := by
      have : ((p.2 : F) - (q.2 : F)) * ((c : F) * (v₁.2 : F)) = 0 := by
        linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hcv)
    exact hpq (Prod.ext hx (Units.ext ha))
  have hx12 : u₁.1 ≠ u₂.1 := hx_ne hu12 h11 h21
  have hx13 : u₁.1 ≠ u₃.1 := hx_ne hu13 h11 h31
  have hx23 : u₂.1 ≠ u₃.1 := hx_ne hu23 h21 h31
  -- Step 2: Set up the fixed parameters depending only on `u₁, u₂, u₃`
  let δ₂ : QuadExt F d := u₂.1 - u₁.1
  let δ₃ : QuadExt F d := u₃.1 - u₁.1
  have hδ₂ : δ₂ ≠ 0 := sub_ne_zero.mpr hx12.symm
  have hδ₃ : δ₃ ≠ 0 := sub_ne_zero.mpr hx13.symm
  have hδ23 : δ₂ ≠ δ₃ := by
    intro h
    exact hx23 (by linear_combination h)
  let N₂ : QuadExt F d := QuadExt.embed (QuadExt.norm δ₂)
  let N₃ : QuadExt F d := QuadExt.embed (QuadExt.norm δ₃)
  let r₂ : F := (u₂.2 : F) * (u₁.2 : F)⁻¹
  let r₃ : F := (u₃.2 : F) * (u₁.2 : F)⁻¹
  let R₂ : QuadExt F d := QuadExt.embed r₂ - 1
  let R₃ : QuadExt F d := QuadExt.embed r₃ - 1
  let w : QuadExt F d := N₃ * δ₂ - N₂ * δ₃
  let C : QuadExt F d := N₃ * R₂ - N₂ * R₃
  have hN₂ : N₂ ≠ 0 := by
    intro h
    exact QuadExt.norm_ne_zero hd hδ₂ (QuadExt.embed_injective (by simpa [N₂] using h))
  have hw_eq : w = δ₂ * δ₃ * (QuadExt.conj δ₃ - QuadExt.conj δ₂) := by
    have hN2eq : N₂ = δ₂ * QuadExt.conj δ₂ := (QuadExt.mul_conj δ₂).symm
    have hN3eq : N₃ = δ₃ * QuadExt.conj δ₃ := (QuadExt.mul_conj δ₃).symm
    dsimp only [w]
    rw [hN2eq, hN3eq]
    ring
  have hw_ne : w ≠ 0 := by
    rw [hw_eq]
    refine mul_ne_zero (mul_ne_zero hδ₂ hδ₃) (sub_ne_zero.mpr ?_)
    intro hconj
    exact hδ23 (QuadExt.conj_injective hconj.symm)
  let α : QuadExt F d := -(N₂ * w)
  let β : QuadExt F d := N₂ * C + QuadExt.conj w * δ₂ - QuadExt.conj δ₂ * w
  let γ : QuadExt F d := QuadExt.conj δ₂ * C - QuadExt.conj w * R₂
  have hα : α ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hN₂ hw_ne)
  -- Step 3: Any common neighbor `v` gives `z = (u₁.1 + v.1)⁻¹` satisfying `α z² + β z + γ = 0`
  have hquad : ∀ v : NormVert F d,
      (normGraph (d := d) c).Adj u₁ v →
      (normGraph (d := d) c).Adj u₂ v →
      (normGraph (d := d) c).Adj u₃ v →
      u₁.1 + v.1 ≠ 0 ∧
      α * ((u₁.1 + v.1)⁻¹) ^ 2 + β * (u₁.1 + v.1)⁻¹ + γ = 0 := by
    intro v hv1 hv2 hv3
    have hn1_ne : QuadExt.norm (u₁.1 + v.1) ≠ 0 := by
      rw [hv1.2]
      exact mul_ne_zero (mul_ne_zero c.ne_zero u₁.2.ne_zero) v.2.ne_zero
    have hs1_ne : u₁.1 + v.1 ≠ 0 := fun h => hn1_ne (by rw [h, QuadExt.norm_zero])
    refine ⟨hs1_ne, ?_⟩
    let z : QuadExt F d := (u₁.1 + v.1)⁻¹
    have hz_mul : z * (u₁.1 + v.1) = 1 := inv_mul_cancel₀ hs1_ne
    -- Norm equation for `δ_i * z + 1`
    have hnorm_eq : ∀ (ui : NormVert F d),
        (normGraph (d := d) c).Adj ui v →
        QuadExt.norm ((ui.1 - u₁.1) * z + 1) = (ui.2 : F) * (u₁.2 : F)⁻¹ := by
      intro ui hvi
      have hmul : ((ui.1 - u₁.1) * z + 1) * (u₁.1 + v.1) = ui.1 + v.1 := by
        calc
          ((ui.1 - u₁.1) * z + 1) * (u₁.1 + v.1)
              = (ui.1 - u₁.1) * (z * (u₁.1 + v.1)) + (u₁.1 + v.1) := by ring
          _ = (ui.1 - u₁.1) * 1 + (u₁.1 + v.1) := by rw [hz_mul]
          _ = ui.1 + v.1 := by ring
      have hnm := congrArg QuadExt.norm hmul
      rw [QuadExt.norm_mul, hv1.2, hvi.2] at hnm
      have hcv : (c : F) * (v.2 : F) ≠ 0 := mul_ne_zero c.ne_zero v.2.ne_zero
      have ha1 : (u₁.2 : F) ≠ 0 := u₁.2.ne_zero
      have hstep : QuadExt.norm ((ui.1 - u₁.1) * z + 1) * (u₁.2 : F) = (ui.2 : F) := by
        have hzero : (QuadExt.norm ((ui.1 - u₁.1) * z + 1) * (u₁.2 : F) - (ui.2 : F)) *
            ((c : F) * (v.2 : F)) = 0 := by
          linear_combination hnm
        exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hcv)
      calc
        QuadExt.norm ((ui.1 - u₁.1) * z + 1)
            = QuadExt.norm ((ui.1 - u₁.1) * z + 1) * (u₁.2 : F) * (u₁.2 : F)⁻¹ := by
              field_simp [ha1]
        _ = (ui.2 : F) * (u₁.2 : F)⁻¹ := by rw [hstep]
    -- Expand `embed (norm (δ_i * z + 1)) = embed r_i` using `x * conj x = embed (norm x)`
    have hexpand : ∀ (ui : NormVert F d),
        (normGraph (d := d) c).Adj ui v →
        QuadExt.embed (QuadExt.norm (ui.1 - u₁.1)) * (z * QuadExt.conj z) +
          (ui.1 - u₁.1) * z + QuadExt.conj (ui.1 - u₁.1) * QuadExt.conj z =
          QuadExt.embed ((ui.2 : F) * (u₁.2 : F)⁻¹) - 1 := by
      intro ui hvi
      have h1 := congrArg (QuadExt.embed (d := d)) (hnorm_eq ui hvi)
      rw [← QuadExt.mul_conj] at h1
      simp only [QuadExt.conj_add, QuadExt.conj_mul, QuadExt.conj_one] at h1
      have hNi : QuadExt.embed (QuadExt.norm (ui.1 - u₁.1)) =
          (ui.1 - u₁.1) * QuadExt.conj (ui.1 - u₁.1) := (QuadExt.mul_conj _).symm
      rw [hNi]
      linear_combination h1
    have heq2 : N₂ * (z * QuadExt.conj z) + δ₂ * z + QuadExt.conj δ₂ * QuadExt.conj z = R₂ :=
      hexpand u₂ hv2
    have heq3 : N₃ * (z * QuadExt.conj z) + δ₃ * z + QuadExt.conj δ₃ * QuadExt.conj z = R₃ :=
      hexpand u₃ hv3
    have hconjw : QuadExt.conj w = N₃ * QuadExt.conj δ₂ - N₂ * QuadExt.conj δ₃ := by
      simp only [w, N₂, N₃, QuadExt.conj_sub, QuadExt.conj_mul, QuadExt.conj_embed]
    have hlin : w * z + QuadExt.conj w * QuadExt.conj z = C := by
      rw [hconjw]
      dsimp only [w, C]
      linear_combination N₃ * heq2 - N₂ * heq3
    -- Eliminate `QuadExt.conj w * QuadExt.conj z = C - w * z` from `QuadExt.conj w * heq2`
    dsimp only [α, β, γ]
    linear_combination QuadExt.conj w * heq2 - (N₂ * z + QuadExt.conj δ₂) * hlin
  -- Step 4: Apply the quadratic root bound to `z₁, z₂, z₃` and recover `v_i = v_j`
  obtain ⟨hs1, hq1⟩ := hquad v₁ h11 h21 h31
  obtain ⟨hs2, hq2⟩ := hquad v₂ h12 h22 h32
  obtain ⟨hs3, hq3⟩ := hquad v₃ h13 h23 h33
  have hz_eq : ∀ {va vb : NormVert F d},
      (normGraph (d := d) c).Adj u₁ va → (normGraph (d := d) c).Adj u₁ vb →
      (u₁.1 + va.1)⁻¹ = (u₁.1 + vb.1)⁻¹ → va = vb := by
    intro va vb hva hvb hinv
    have hsum : u₁.1 + va.1 = u₁.1 + vb.1 := inv_injective hinv
    have hfst : va.1 = vb.1 := add_left_cancel hsum
    have hca : (c : F) * (u₁.2 : F) ≠ 0 := mul_ne_zero c.ne_zero u₁.2.ne_zero
    have hprod : (c : F) * (u₁.2 : F) * (va.2 : F) = (c : F) * (u₁.2 : F) * (vb.2 : F) := by
      rw [← hva.2, ← hvb.2, hfst]
    have hsnd : (va.2 : F) = (vb.2 : F) := by
      have : ((c : F) * (u₁.2 : F)) * ((va.2 : F) - (vb.2 : F)) = 0 := by
        linear_combination hprod
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hca)
    exact Prod.ext hfst (Units.ext hsnd)
  rcases eq_or_eq_or_eq_of_quad_eq_zero hα hq1 hq2 hq3 with h | h | h
  · exact Or.inl (hz_eq h11 h12 h)
  · exact Or.inr (Or.inl (hz_eq h11 h13 h))
  · exact Or.inr (Or.inr (hz_eq h12 h13 h))

/-- Every Alon–Rónyai–Szabó projective norm graph `normGraph c` is `K_{3,3}`-free. -/
theorem normGraph_not_contains_K33 {F : Type*} [Field F] {d : F} [Fact (¬ IsSquare d)] (c : Fˣ) :
    ¬ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ normGraph (d := d) c := by
  classical
  rw [completeBipartiteGraph_isContained_iff]
  rintro ⟨A, B, hA, hB, hAdj⟩
  rw [Finset.card_eq_three] at hA hB
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, rfl⟩ := hA
  obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, rfl⟩ := hB
  have h := normGraph_no_three_common_neighbors c hu12 hu13 hu23
    (hAdj u₁ (by simp) v₁ (by simp)) (hAdj u₂ (by simp) v₁ (by simp))
    (hAdj u₃ (by simp) v₁ (by simp))
    (hAdj u₁ (by simp) v₂ (by simp)) (hAdj u₂ (by simp) v₂ (by simp))
    (hAdj u₃ (by simp) v₂ (by simp))
    (hAdj u₁ (by simp) v₃ (by simp)) (hAdj u₂ (by simp) v₃ (by simp))
    (hAdj u₃ (by simp) v₃ (by simp))
  rcases h with rfl | rfl | rfl
  · exact hv12 rfl
  · exact hv13 rfl
  · exact hv23 rfl

/-! ### 4. Multicolor `K_{3,3}`-avoiding colorings -/

/-- Auxiliary `C₄`-free coloring of zero-norm edges using an auxiliary field `K` with an
embedding `ι : Fˣ ↪ K × K`. On pairs with `u.1 + v.1 ≠ 0`, uses the projective norm graph color
`N(u.1 + v.1) * (u.2 * v.2)⁻¹ ∈ Fˣ`; on pairs with `u.1 + v.1 = 0`, uses the Lazebnik–Woldar
bilinear color `(ι u.2).1 * (ι v.2).1 + (ι u.2).2 + (ι v.2).2 ∈ K`. -/
noncomputable def arsColorFn {F K : Type*} [Field F] [Field K] {d : F} [Fact (¬ IsSquare d)]
    (ι : Fˣ ↪ K × K) (u v : NormVert F d) : Fˣ ⊕ K :=
  by
    classical
    exact if h : u.1 + v.1 ≠ 0 then
      Sum.inl (Units.mk0 (QuadExt.norm (u.1 + v.1)) (QuadExt.norm_ne_zero Fact.out h) *
        (u.2 * v.2)⁻¹)
    else
      Sum.inr ((ι u.2).1 * (ι v.2).1 + (ι u.2).2 + (ι v.2).2)

theorem arsColorFn_symm {F K : Type*} [Field F] [Field K] {d : F} [Fact (¬ IsSquare d)]
    (ι : Fˣ ↪ K × K) (u v : NormVert F d) (_ : u ≠ v) :
    arsColorFn ι u v = arsColorFn ι v u := by
  classical
  simp only [arsColorFn]
  have hadd : u.1 + v.1 = v.1 + u.1 := add_comm u.1 v.1
  split_ifs with h h' h'
  · congr 1
    ext
    simp only [Units.val_mul, Units.val_mk0, mul_comm u.2 v.2, hadd]
  · exact absurd (by rwa [← hadd]) h'
  · exact absurd (by rwa [hadd]) h
  · congr 1
    ring

/-- General finite-field Alon–Rónyai–Szabó multicolor lower bound: for any finite field `F`
admitting a non-square `d : F` and any auxiliary finite field `K` with
`Fintype.card F - 1 ≤ (Fintype.card K)^2`, there is a `(q - 1 + q')`-coloring of
`K_{q^3 - q^2}` avoiding `K_{3,3}`. -/
theorem hasAvoidingColoring_k33_field {F K : Type*} [Field F] [Fintype F]
    [Field K] [Fintype K] {d : F} (hd : ¬ IsSquare d)
    (hFK : Fintype.card F - 1 ≤ (Fintype.card K) ^ 2) :
    HasAvoidingColoring (Fintype.card F - 1 + Fintype.card K) 3 3
      ((Fintype.card F) ^ 2 * (Fintype.card F - 1)) := by
  classical
  have : Fact (¬ IsSquare d) := ⟨hd⟩
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hcard_le : Fintype.card Fˣ ≤ Fintype.card (K × K) := by
    rw [hcard_units, Fintype.card_prod, ← sq]
    exact hFK
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  have hV : Fintype.card (NormVert F d) = (Fintype.card F) ^ 2 * (Fintype.card F - 1) := by
    rw [Fintype.card_prod, QuadExt.card_quadExt, hcard_units]
  have hK : Fintype.card (Fˣ ⊕ K) = Fintype.card F - 1 + Fintype.card K := by
    rw [Fintype.card_sum, hcard_units]
  refine hasAvoidingColoring_of_symm_fn hV hK (arsColorFn ι) (arsColorFn_symm ι) ?_
  rintro (c | c)
  · -- Nonzero-norm color class `Sum.inl c` is a subgraph of `normGraph c`
    intro hCopy
    apply normGraph_not_contains_K33 (d := d) c
    refine hCopy.mono_right ?_
    intro u v huv
    rw [mkTopEdgeLabeling_labelGraph_adj] at huv
    obtain ⟨hne, hcol⟩ := huv
    simp only [arsColorFn] at hcol
    split_ifs at hcol with hsum
    have hc : Units.mk0 (QuadExt.norm (u.1 + v.1)) (QuadExt.norm_ne_zero Fact.out hsum) *
        (u.2 * v.2)⁻¹ = c := Sum.inl.inj hcol
    refine ⟨hne, ?_⟩
    have hval := congrArg (fun x : Fˣ => (x : F) * ((u.2 : F) * (v.2 : F))) hc
    simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val] at hval
    have huv0 : (u.2 : F) * (v.2 : F) ≠ 0 := mul_ne_zero u.2.ne_zero v.2.ne_zero
    calc
      QuadExt.norm (u.1 + v.1)
          = QuadExt.norm (u.1 + v.1) * ((u.2 : F) * (v.2 : F))⁻¹ * ((u.2 : F) * (v.2 : F)) := by
            field_simp [huv0]
      _ = (c : F) * ((u.2 : F) * (v.2 : F)) := hval
      _ = (c : F) * (u.2 : F) * (v.2 : F) := by ring
  · -- Zero-norm color class `Sum.inr c` is even `K_{2,2}`-free, hence `K_{3,3}`-free
    intro hCopy
    have hK23 : completeBipartiteGraph (Fin 2) (Fin 3) ⊑
        (mkTopEdgeLabeling (arsColorFn (d := d) ι) (arsColorFn_symm (d := d) ι)).labelGraph
          (Sum.inr c) :=
      (completeBipartiteGraph_isContained_of_le_left (by decide : 2 ≤ 3)).trans hCopy
    have hK32 : completeBipartiteGraph (Fin 3) (Fin 2) ⊑
        (mkTopEdgeLabeling (arsColorFn (d := d) ι) (arsColorFn_symm (d := d) ι)).labelGraph
          (Sum.inr c) :=
      (completeBipartiteGraph_isContained_symm 2 3).mp hK23
    have hK22 : completeBipartiteGraph (Fin 2) (Fin 2) ⊑
        (mkTopEdgeLabeling (arsColorFn (d := d) ι) (arsColorFn_symm (d := d) ι)).labelGraph
          (Sum.inr c) :=
      (completeBipartiteGraph_isContained_of_le_left (by decide : 2 ≤ 3)).trans hK32
    rw [completeBipartiteGraph_isContained_iff] at hK22
    obtain ⟨A, B, hA, hB, hAdj⟩ := hK22
    rw [Finset.card_eq_two] at hA hB
    obtain ⟨u₁, u₂, hu12, rfl⟩ := hA
    obtain ⟨v₁, v₂, hv12, rfl⟩ := hB
    have hparse : ∀ {u v : NormVert F d},
        ((mkTopEdgeLabeling (arsColorFn (d := d) ι) (arsColorFn_symm (d := d) ι)).labelGraph
          (Sum.inr c)).Adj u v →
        u.1 + v.1 = 0 ∧ (ι u.2).1 * (ι v.2).1 + (ι u.2).2 + (ι v.2).2 = c := by
      intro u v huv
      rw [mkTopEdgeLabeling_labelGraph_adj] at huv
      obtain ⟨_, hcol⟩ := huv
      simp only [arsColorFn] at hcol
      split_ifs at hcol with hsum
      push Not at hsum
      exact ⟨hsum, Sum.inr.inj hcol⟩
    obtain ⟨hs11, he11⟩ := hparse (hAdj u₁ (by simp) v₁ (by simp))
    obtain ⟨hs12, he12⟩ := hparse (hAdj u₁ (by simp) v₂ (by simp))
    obtain ⟨hs21, he21⟩ := hparse (hAdj u₂ (by simp) v₁ (by simp))
    obtain ⟨hs22, he22⟩ := hparse (hAdj u₂ (by simp) v₂ (by simp))
    have hu1_eq : u₁.1 = u₂.1 := by linear_combination hs11 - hs21
    have hv1_eq : v₁.1 = v₂.1 := by linear_combination hs11 - hs12
    have hua_ne : u₁.2 ≠ u₂.2 := fun h => hu12 (Prod.ext hu1_eq h)
    have hva_ne : v₁.2 ≠ v₂.2 := fun h => hv12 (Prod.ext hv1_eq h)
    have hιu_ne : ι u₁.2 ≠ ι u₂.2 := fun h => hua_ne (ι.injective h)
    have hιv_ne : ι v₁.2 ≠ ι v₂.2 := fun h => hva_ne (ι.injective h)
    have hdiff1 : ((ι u₁.2).1 - (ι u₂.2).1) * (ι v₁.2).1 + ((ι u₁.2).2 - (ι u₂.2).2) = 0 := by
      linear_combination he11 - he21
    have hdiff2 : ((ι u₁.2).1 - (ι u₂.2).1) * (ι v₂.2).1 + ((ι u₁.2).2 - (ι u₂.2).2) = 0 := by
      linear_combination he12 - he22
    have hsub1 : (ι u₁.2).1 - (ι u₂.2).1 ≠ 0 := by
      intro h0
      have h1 : (ι u₁.2).1 = (ι u₂.2).1 := sub_eq_zero.mp h0
      have h2 : (ι u₁.2).2 = (ι u₂.2).2 := by
        rw [h0, zero_mul, zero_add] at hdiff1
        exact sub_eq_zero.mp hdiff1
      exact hιu_ne (Prod.ext h1 h2)
    have hv_fst : (ι v₁.2).1 = (ι v₂.2).1 := by
      have : ((ι u₁.2).1 - (ι u₂.2).1) * ((ι v₁.2).1 - (ι v₂.2).1) = 0 := by
        linear_combination hdiff1 - hdiff2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hsub1)
    have hv_snd : (ι v₁.2).2 = (ι v₂.2).2 := by
      linear_combination he11 - he12 - (ι u₁.2).1 * hv_fst
    exact hιv_ne (Prod.ext hv_fst hv_snd)

/-- **Alon–Rónyai–Szabó (1999) multicolor lower bound for odd primes:**
for every odd prime `p` and every prime `q` with `p - 1 ≤ q²`,
`HasAvoidingColoring (p - 1 + q) 3 3 (p³ - p²)`, hence `R_{p - 1 + q}(K_{3,3}) ≥ p³ - p² + 1`. -/
theorem hasAvoidingColoring_k33_prime_odd {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p - 1 ≤ q ^ 2) :
    HasAvoidingColoring (p - 1 + q) 3 3 (p ^ 3 - p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨d, hd⟩ := exists_not_isSquare_zmod (p := p) hp2
  have h := hasAvoidingColoring_k33_field (F := ZMod p) (K := ZMod q) hd (by
    simpa [ZMod.card] using hpq)
  have hcard : p ^ 2 * (p - 1) = p ^ 3 - p ^ 2 := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    ring_nf
  simpa [ZMod.card, hcard] using h

theorem k33_prime_odd_lower_bound {p q R : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p - 1 ≤ q ^ 2)
    (hR : IsBipartiteRamsey (p - 1 + q) 3 3 R) :
    p ^ 3 - p ^ 2 + 1 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR (hasAvoidingColoring_k33_prime_odd hp hp2 hq hpq)

/-- Near-optimal `(1 - o(1)) k³` bound along odd primes `p`: using Bertrand's postulate to pick
an auxiliary prime `q ≤ 2 √(p - 1)` with `p - 1 < q²`. -/
theorem hasAvoidingColoring_k33_near_optimal {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    HasAvoidingColoring (p - 1 + 2 * Nat.sqrt (p - 1)) 3 3 (p ^ 3 - p ^ 2) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hsqrt_pos : Nat.sqrt (p - 1) ≠ 0 := by
    have : 1 ≤ Nat.sqrt (p - 1) := Nat.le_sqrt.mpr (by omega)
    omega
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt (p - 1)) hsqrt_pos
  have hpq : p - 1 ≤ q ^ 2 := by
    have h1 : p - 1 < (Nat.sqrt (p - 1) + 1) * (Nat.sqrt (p - 1) + 1) := Nat.lt_succ_sqrt (p - 1)
    have h2 : Nat.sqrt (p - 1) + 1 ≤ q := hq_gt
    have h3 : (Nat.sqrt (p - 1) + 1) * (Nat.sqrt (p - 1) + 1) ≤ q * q := Nat.mul_le_mul h2 h2
    rw [sq]
    omega
  exact hasAvoidingColoring_mono_k (by decide) (by decide) (by omega)
    (hasAvoidingColoring_k33_prime_odd hp hp2 hq_prime hpq)

/-! ### 5. Sharp `p = 3` coloring: `HasAvoidingColoring 3 3 3 18` (`R_3(K_{3,3}) ≥ 19`) -/

/-- For `p = 3`, `(ZMod 3)ˣ` has cardinality `2 < 3`, so all zero-norm edges fit into a single
extra color (each zero-norm component has parts of size at most `2`), yielding a `3`-coloring of
`K_{18}` avoiding `K_{3,3}`. -/
theorem hasAvoidingColoring_3_3_3_18 : HasAvoidingColoring 3 3 3 18 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨d, hd⟩ := exists_not_isSquare_zmod (p := 3) (by decide)
  have : Fact (¬ IsSquare d) := ⟨hd⟩
  let cfn : NormVert (ZMod 3) d → NormVert (ZMod 3) d → (ZMod 3)ˣ ⊕ Unit := fun u v =>
    if h : u.1 + v.1 ≠ 0 then
      Sum.inl (Units.mk0 (QuadExt.norm (u.1 + v.1)) (QuadExt.norm_ne_zero Fact.out h) *
        (u.2 * v.2)⁻¹)
    else
      Sum.inr ()
  have hsymm : ∀ u v, u ≠ v → cfn u v = cfn v u := by
    intro u v _
    dsimp only [cfn]
    have hadd : u.1 + v.1 = v.1 + u.1 := add_comm u.1 v.1
    split_ifs with h h' h'
    · congr 1
      ext
      simp only [Units.val_mul, Units.val_mk0, mul_comm u.2 v.2, hadd]
    · exact absurd (by rwa [← hadd]) h'
    · exact absurd (by rwa [hadd]) h
    · rfl
  have hV : Fintype.card (NormVert (ZMod 3) d) = 18 := by
    rw [card_normVert_zmod]
    decide
  have hK : Fintype.card ((ZMod 3)ˣ ⊕ Unit) = 3 := by
    rw [Fintype.card_sum, ZMod.card_units, Fintype.card_unit]
  refine hasAvoidingColoring_of_symm_fn hV hK cfn hsymm ?_
  rintro (c | ⟨⟩)
  · intro hCopy
    apply normGraph_not_contains_K33 (d := d) c
    refine hCopy.mono_right ?_
    intro u v huv
    rw [mkTopEdgeLabeling_labelGraph_adj] at huv
    obtain ⟨hne, hcol⟩ := huv
    dsimp only [cfn] at hcol
    split_ifs at hcol with hsum
    have hc : Units.mk0 (QuadExt.norm (u.1 + v.1)) (QuadExt.norm_ne_zero Fact.out hsum) *
        (u.2 * v.2)⁻¹ = c := Sum.inl.inj hcol
    refine ⟨hne, ?_⟩
    have hval := congrArg (fun x : (ZMod 3)ˣ => (x : ZMod 3) * ((u.2 : ZMod 3) * (v.2 : ZMod 3))) hc
    simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val] at hval
    have huv0 : (u.2 : ZMod 3) * (v.2 : ZMod 3) ≠ 0 := mul_ne_zero u.2.ne_zero v.2.ne_zero
    calc
      QuadExt.norm (u.1 + v.1)
          = QuadExt.norm (u.1 + v.1) * ((u.2 : ZMod 3) * (v.2 : ZMod 3))⁻¹ *
              ((u.2 : ZMod 3) * (v.2 : ZMod 3)) := by field_simp [huv0]
      _ = (c : ZMod 3) * ((u.2 : ZMod 3) * (v.2 : ZMod 3)) := hval
      _ = (c : ZMod 3) * (u.2 : ZMod 3) * (v.2 : ZMod 3) := by ring
  · -- Zero-norm color `Sum.inr ()`: every vertex in `A` shares first coordinate `-v₀.1`,
    -- injecting `A` (card `3`) into `(ZMod 3)ˣ` (card `2`)
    intro hCopy
    rw [completeBipartiteGraph_isContained_iff] at hCopy
    obtain ⟨A, B, hA, hB, hAdj⟩ := hCopy
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hBne
    have hfst : ∀ u ∈ A, u.1 = -v₀.1 := by
      intro u hu
      have huv := hAdj u hu v₀ hv₀
      rw [mkTopEdgeLabeling_labelGraph_adj] at huv
      obtain ⟨_, hcol⟩ := huv
      dsimp only [cfn] at hcol
      split_ifs at hcol with hsum
      push Not at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    have hinj : Set.InjOn (Prod.snd : NormVert (ZMod 3) d → (ZMod 3)ˣ) (A : Set _) := by
      intro u₁ hu₁ u₂ hu₂ hsnd
      exact Prod.ext ((hfst u₁ hu₁).trans (hfst u₂ hu₂).symm) hsnd
    have hcard_le : A.card ≤ Fintype.card (ZMod 3)ˣ := by
      calc
        A.card = (A.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (ZMod 3)ˣ := Finset.card_univ
    rw [hA, ZMod.card_units] at hcard_le
    omega

/-- `R_3(K_{3,3}) ≥ 19`. -/
theorem ramsey_3_K33_ge_19 {R : ℕ} (hR : IsBipartiteRamsey 3 3 3 R) : 19 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR hasAvoidingColoring_3_3_3_18

/-! ### 6. Unconditional cubic lower bound `R_k(K_{3,3}) = Ω(k³)` via Bertrand's postulate -/

/-- For every `k ≥ 1`, there is a `k`-coloring of `K_{(k / 4)³}` with no monochromatic `K_{3,3}`. -/
theorem hasAvoidingColoring_k33_cubic (k : ℕ) (hk : 1 ≤ k) :
    HasAvoidingColoring k 3 3 ((k / 4) ^ 3) := by
  by_cases hk16 : k < 16
  · by_cases hk3 : k < 3
    · have hzero : (k / 4) ^ 3 = 0 := by
        have : k / 4 = 0 := by omega
        rw [this]
        rfl
      rw [hzero]
      refine ⟨mkTopEdgeLabeling (fun _ _ => ⟨0, hk⟩) (fun _ _ _ => rfl), fun i hCopy => ?_⟩
      rw [completeBipartiteGraph_isContained_iff] at hCopy
      obtain ⟨A, _, hA, _, _⟩ := hCopy
      have : A.card ≤ 0 := by
        simpa using Finset.card_le_univ A
      omega
    · by_cases hk12 : k < 12
      · have hle : (k / 4) ^ 3 ≤ 18 := by
          have : k / 4 ≤ 2 := by omega
          calc
            (k / 4) ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left this 3
            _ ≤ 18 := by decide
        exact hasAvoidingColoring_anti_m hle
          (hasAvoidingColoring_mono_k (by decide) (by decide) (by omega)
            hasAvoidingColoring_3_3_3_18)
      · have h6 : HasAvoidingColoring 6 3 3 100 := by
          simpa using hasAvoidingColoring_k33_prime_odd (p := 5) (q := 2)
            (by decide) (by decide) (by decide) (by decide)
        have hle : (k / 4) ^ 3 ≤ 100 := by
          have : k / 4 ≤ 3 := by omega
          calc
            (k / 4) ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left this 3
            _ ≤ 100 := by decide
        exact hasAvoidingColoring_anti_m hle
          (hasAvoidingColoring_mono_k (by decide) (by decide) (by omega) h6)
  · push Not at hk16
    have hsqrt_pos : Nat.sqrt k ≠ 0 := by
      have : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
      omega
    have h4sqrt : 4 * Nat.sqrt k ≤ k := by
      by_contra hlt
      push Not at hlt
      have hgt : k * k < (4 * Nat.sqrt k) * (4 * Nat.sqrt k) := Nat.mul_lt_mul'' hlt hlt
      have hle : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
      have hsq : (4 * Nat.sqrt k) * (4 * Nat.sqrt k) ≤ k * k := by
        calc
          (4 * Nat.sqrt k) * (4 * Nat.sqrt k)
              = 16 * (Nat.sqrt k * Nat.sqrt k) := by ring
          _ ≤ 16 * k := Nat.mul_le_mul_left 16 hle
          _ ≤ k * k := Nat.mul_le_mul_right k hk16
      omega
    obtain ⟨q, hq_prime, hq_gt, hq_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (Nat.sqrt k) hsqrt_pos
    have hq_le_half : q ≤ k / 2 := by omega
    let M : ℕ := (k + 1 - q) / 2
    have hM_ge : k / 4 ≤ M := by omega
    have hM_ge2 : 2 ≤ M := by omega
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul M (by omega)
    have hp2 : p ≠ 2 := by omega
    have hcolors : p - 1 + q ≤ k := by omega
    have hpq : p - 1 ≤ q ^ 2 := by
      have h1 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
      have h2 : Nat.sqrt k + 1 ≤ q := hq_gt
      have h3 : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) ≤ q * q := Nat.mul_le_mul h2 h2
      rw [sq]
      omega
    have hverts : (k / 4) ^ 3 ≤ p ^ 3 - p ^ 2 := by
      have hp_ge : k / 4 + 1 ≤ p := by omega
      have hp1 : k / 4 ≤ p - 1 := by omega
      have hp0 : k / 4 ≤ p := by omega
      have hfactor : p ^ 2 * (p - 1) = p ^ 3 - p ^ 2 := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        ring_nf
      rw [← hfactor]
      calc
        (k / 4) ^ 3 = (k / 4) ^ 2 * (k / 4) := by ring
        _ ≤ p ^ 2 * (p - 1) := Nat.mul_le_mul (Nat.pow_le_pow_left hp0 2) hp1
    exact hasAvoidingColoring_anti_m hverts
      (hasAvoidingColoring_mono_k (by decide) (by decide) hcolors
        (hasAvoidingColoring_k33_prime_odd hp_prime hp2 hq_prime hpq))

/-- **Cubic growth theorem for `K_{3,3}`:** for every `k ≥ 1`, `R_k(K_{3,3}) ≥ (k / 4)³ + 1`. -/
theorem k33_cubic_lower_bound {k R : ℕ} (hk : 1 ≤ k) (hR : IsBipartiteRamsey k 3 3 R) :
    (k / 4) ^ 3 + 1 ≤ R :=
  succ_le_ramsey_of_hasAvoidingColoring hR (hasAvoidingColoring_k33_cubic k hk)

end Erdos558
