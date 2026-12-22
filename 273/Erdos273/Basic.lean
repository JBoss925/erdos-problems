module

public import Erdos273.Statement
public import Mathlib.Data.Int.Associated
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Erdős Problem #273 — Core Theory and Kernel-Verifiable Certificate Infrastructure

This module provides:
1. **Concrete Congruence Bridge**: Converts a finite list of congruences `cs : List (ℕ × ℤ)` with
   distinct moduli `≥ 2` into a `StrictCoveringSystem ℤ` (and into `Erdos273Statement` when every
   modulus is `p - 1` for a prime `p ≥ 5`).
2. **Even/Odd Split Theorem** (`exists_erdos273_of_even_odd_split`): Reduces Erdős Problem #273 to
   two disjoint covering systems of `ℤ` whose moduli `q ≥ 2` satisfy `Nat.Prime (2 * q + 1)`.
3. **Sorted BST Map** (`CongMap`): Verifies distinctness of `N` moduli in `O(N)` kernel steps and
   membership lookup in `O(log N)` kernel steps.
4. **Inductive `CoverTree` Certificate Verifier** (`CoverTree` and `CoverTree.covers_all`,
   `CoverTree.covers_all_withMap`): Verifies that a finite set of congruences covers all of `ℤ` in
   `O(tree size)` (or `O(tree size * log N)`) kernel steps — completely independent of `lcm`, with
   zero `native_decide`.
5. **Fast Kernel Primality Verifiers** (`PrattCert` and `PrattStep` / `PrimeBST`): Recursive and
   DAG-based Lucas/Pratt primality certificates backed by structurally recursive GMP modular
   exponentiation (`powMod`), proving `Nat.Prime p` in milliseconds in Lean's kernel.
6. **End-to-End Certificate Theorems** (`erdos273_of_evenOddCert`, `erdos273_of_directCert`) and
   self-contained toy tests (`{2, 3, 4, 6, 12}` covering system and primes `5, 7, 13, 65537`).
-/

@[expose] public section

open Pointwise

namespace Erdos273

/-! ## Section 1: Bridge between Congruence Lists and `StrictCoveringSystem ℤ` -/

theorem mem_coset_ideal_span_iff (m : ℕ) (r x : ℤ) :
    x ∈ ({r} : Set ℤ) + (Ideal.span {(m : ℤ)} : Set ℤ) ↔ (m : ℤ) ∣ (x - r) := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_singleton_iff] at ha
    subst ha
    have hbm : (m : ℤ) ∣ b := Ideal.mem_span_singleton.mp hb
    simpa [add_sub_cancel_left] using hbm
  · intro h
    refine ⟨r, Set.mem_singleton r, x - r, Ideal.mem_span_singleton.mpr h, ?_⟩
    ring

theorem ideal_span_natCast_ne_bot {m : ℕ} (hm : m ≠ 0) :
    Ideal.span {(m : ℤ)} ≠ ⊥ := by
  intro h
  have hmem : (m : ℤ) ∈ (⊥ : Ideal ℤ) := by
    rw [← h]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.mem_bot] at hmem
  exact hm (Int.natCast_eq_zero.mp hmem)

theorem ideal_span_natCast_ne_top {m : ℕ} (hm : 2 ≤ m) :
    Ideal.span {(m : ℤ)} ≠ ⊤ := by
  intro h
  have hmem : (1 : ℤ) ∈ Ideal.span {(m : ℤ)} := by
    rw [h]
    exact Submodule.mem_top
  have hdvd : (m : ℤ) ∣ (1 : ℤ) := Ideal.mem_span_singleton.mp hmem
  have hdvdNat : m ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
  have hle : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvdNat
  omega

theorem ideal_span_natCast_injective {a b : ℕ}
    (h : Ideal.span {(a : ℤ)} = Ideal.span {(b : ℤ)}) : a = b := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  rcases Int.isUnit_iff.mp u.isUnit with hu1 | hu1
  · have : (a : ℤ) = (b : ℤ) := by simpa [hu1] using hu
    exact Int.ofNat.inj this
  · have : (a : ℤ) * (-1) = (b : ℤ) := by simpa [hu1] using hu
    omega

/-- Construct a `StrictCoveringSystem ℤ` from a list of `(modulus, residue)` pairs. -/
def strictCoveringSystemOfList (cs : List (ℕ × ℤ))
    (h_mod_ge2 : ∀ p ∈ cs, 2 ≤ p.1)
    (h_nodup : (cs.map Prod.fst).Nodup)
    (h_cover : ∀ x : ℤ, ∃ p ∈ cs, (p.1 : ℤ) ∣ (x - p.2)) :
    StrictCoveringSystem ℤ where
  ι := Fin cs.length
  fintypeIndex := inferInstance
  residue i := (cs.get i).2
  moduli i := Ideal.span {((cs.get i).1 : ℤ)}
  unionCovers := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨p, hp, hdvd⟩ := h_cover x
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨i, (mem_coset_ideal_span_iff _ _ _).mpr hdvd⟩
  ne_bot i := ideal_span_natCast_ne_bot (by have := h_mod_ge2 _ (cs.get_mem i); omega)
  ne_top i := ideal_span_natCast_ne_top (h_mod_ge2 _ (cs.get_mem i))
  injective_moduli := by
    intro i j hij
    have hfst : (cs.get i).1 = (cs.get j).1 := ideal_span_natCast_injective hij
    have hinj := List.nodup_iff_injective_get.mp h_nodup
    have hmap :
        (cs.map Prod.fst).get ⟨i.1, by simp⟩ = (cs.map Prod.fst).get ⟨j.1, by simp⟩ := by
      simpa using hfst
    have hfin := hinj hmap
    exact Fin.ext (by simpa using congrArg Fin.val hfin)

/-- Any finite congruence list with distinct moduli `p - 1` (`p ≥ 5` prime) covering `ℤ`
proves `Erdos273Statement`. -/
theorem erdos273_of_list (cs : List (ℕ × ℤ))
    (h_nodup : (cs.map Prod.fst).Nodup)
    (h_prime : ∀ p ∈ cs, Nat.Prime (p.1 + 1) ∧ 5 ≤ p.1 + 1)
    (h_cover : ∀ x : ℤ, ∃ p ∈ cs, (p.1 : ℤ) ∣ (x - p.2)) :
    Erdos273Statement := by
  have h_ge2 : ∀ p ∈ cs, 2 ≤ p.1 := by
    intro p hp
    have := (h_prime p hp).2
    omega
  refine ⟨strictCoveringSystemOfList cs h_ge2 h_nodup h_cover, ?_⟩
  intro i
  obtain ⟨hp_prime, hp_ge5⟩ := h_prime (cs.get i) (cs.get_mem i)
  refine ⟨(cs.get i).1 + 1, hp_prime, hp_ge5, ?_⟩
  simp only [strictCoveringSystemOfList, Nat.add_sub_cancel]

/-! ## Section 2: Even/Odd Split Theorem -/

/-- **Even/Odd Split Theorem** for Erdős Problem #273:
If `evenSys` and `oddSys` are two covering systems of `ℤ` whose moduli are pairwise distinct
integers `q ≥ 2` with `2 * q + 1` prime (and disjoint between the two systems), then combining
`{(2q, 2r) : (q, r) ∈ evenSys}` and `{(2q, 2r + 1) : (q, r) ∈ oddSys}` yields a complete solution
to Erdős Problem #273. -/
theorem exists_erdos273_of_even_odd_split
    (evenSys oddSys : List (ℕ × ℤ))
    (h_even_nodup : (evenSys.map Prod.fst).Nodup)
    (h_odd_nodup : (oddSys.map Prod.fst).Nodup)
    (h_disj : List.Disjoint (evenSys.map Prod.fst) (oddSys.map Prod.fst))
    (h_even_prime : ∀ p ∈ evenSys, 2 ≤ p.1 ∧ Nat.Prime (2 * p.1 + 1))
    (h_odd_prime : ∀ p ∈ oddSys, 2 ≤ p.1 ∧ Nat.Prime (2 * p.1 + 1))
    (h_even_cover : ∀ x : ℤ, ∃ p ∈ evenSys, (p.1 : ℤ) ∣ (x - p.2))
    (h_odd_cover : ∀ x : ℤ, ∃ p ∈ oddSys, (p.1 : ℤ) ∣ (x - p.2)) :
    Erdos273Statement := by
  let cs : List (ℕ × ℤ) :=
    evenSys.map (fun p => (2 * p.1, 2 * p.2)) ++
    oddSys.map (fun p => (2 * p.1, 2 * p.2 + 1))
  have h_union_nodup : (evenSys.map Prod.fst ++ oddSys.map Prod.fst).Nodup :=
    List.nodup_append.mpr ⟨h_even_nodup, h_odd_nodup, fun a ha b hb hab => h_disj ha (hab ▸ hb)⟩
  have h_mul2_inj : Function.Injective (fun q : ℕ => 2 * q) := by
    intro a b hab
    dsimp at hab
    omega
  have h_cs_fst :
      cs.map Prod.fst = (evenSys.map Prod.fst ++ oddSys.map Prod.fst).map (fun q => 2 * q) := by
    simp [cs, List.map_append, List.map_map, Function.comp_def]
  have h_cs_nodup : (cs.map Prod.fst).Nodup := by
    rw [h_cs_fst]
    exact h_union_nodup.map h_mul2_inj
  refine erdos273_of_list cs h_cs_nodup ?_ ?_
  · intro p hp
    simp only [cs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨⟨q, r⟩, hmem, rfl⟩ | ⟨⟨q, r⟩, hmem, rfl⟩
    · obtain ⟨hq2, hqp⟩ := h_even_prime (q, r) hmem
      exact ⟨hqp, by omega⟩
    · obtain ⟨hq2, hqp⟩ := h_odd_prime (q, r) hmem
      exact ⟨hqp, by omega⟩
  · intro x
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨⟨q, r⟩, hmem, ⟨t, ht⟩⟩ := h_even_cover k
      refine ⟨(2 * q, 2 * r), ?_, ⟨t, ?_⟩⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨(q, r), hmem, rfl⟩)
      · push_cast
        linarith
    · obtain ⟨⟨q, r⟩, hmem, ⟨t, ht⟩⟩ := h_odd_cover k
      refine ⟨(2 * q, 2 * r + 1), ?_, ⟨t, ?_⟩⟩
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨(q, r), hmem, rfl⟩)
      · push_cast
        linarith

/-! ## Section 3: Sorted BST Congruence Map (`CongMap`) -/

/-- A binary search tree mapping moduli `m : ℕ` to residues `r : ℕ`.
Provides `O(N)` strict-sortedness (= distinct moduli) verification and `O(log N)` lookup in
Lean's kernel. -/
inductive CongMap where
  | empty : CongMap
  | node (m r : ℕ) (left right : CongMap) : CongMap
  deriving Repr

namespace CongMap

/-- In-order traversal of a `CongMap`. -/
def toList : CongMap → List (ℕ × ℕ)
  | .empty => []
  | .node m r l rt => l.toList ++ [(m, r)] ++ rt.toList

/-- Lift a `CongMap` to `List (ℕ × ℤ)`. -/
def toIntList (t : CongMap) : List (ℕ × ℤ) :=
  t.toList.map (fun p => (p.1, (p.2 : ℤ)))

/-- Check that every key strictly lies inside `(lo, hi)` in BST order. -/
def checkBST (lo hi : Option ℕ) : CongMap → Bool
  | .empty => true
  | .node m _ l rt =>
      (match lo with | none => true | some a => Nat.blt a m) &&
      (match hi with | none => true | some b => Nat.blt m b) &&
      l.checkBST lo (some m) &&
      rt.checkBST (some m) hi

/-- Lookup a modulus `k` in a `CongMap` in `O(height)` steps. -/
def lookup (k : ℕ) : CongMap → Option ℕ
  | .empty => none
  | .node m r l rt =>
      if k == m then some r
      else if Nat.blt k m then l.lookup k
      else rt.lookup k

/-- Check a boolean predicate on every entry of a `CongMap`. -/
def allP (p : ℕ → ℕ → Bool) : CongMap → Bool
  | .empty => true
  | .node m r l rt => p m r && l.allP p && rt.allP p

/-- Structurally recursive balanced BST construction from a sorted list of length `n`. -/
def buildFromFuel : ℕ → ℕ → List (ℕ × ℕ) → CongMap × List (ℕ × ℕ)
  | 0, _, xs => (.empty, xs)
  | _, 0, xs => (.empty, xs)
  | fuel + 1, n, xs =>
      let half := (n - 1) / 2
      let (l, rest) := buildFromFuel fuel half xs
      match rest with
      | [] => (l, [])
      | (m, r) :: rest1 =>
          let (rt, rest2) := buildFromFuel fuel (n - 1 - half) rest1
          (.node m r l rt, rest2)

/-- Build a balanced `CongMap` from a list (handles up to `2^30` entries in `O(N)` steps). -/
def ofList (xs : List (ℕ × ℕ)) : CongMap :=
  (buildFromFuel 30 xs.length xs).1

theorem checkBST_bounds : ∀ (t : CongMap) (lo hi : Option ℕ),
    t.checkBST lo hi = true →
    ∀ p ∈ t.toList,
      (∀ a, lo = some a → a < p.1) ∧ (∀ b, hi = some b → p.1 < b)
  | .empty, _, _, _, _, hp => by simp [toList] at hp
  | .node m r l rt, lo, hi, h, p, hp => by
      simp only [checkBST, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨hlo, hhi⟩, hl⟩, hrt⟩
      have hm_lo : ∀ a, lo = some a → a < m := by
        intro a ha
        subst ha
        exact Nat.blt_eq.mp hlo
      have hm_hi : ∀ b, hi = some b → m < b := by
        intro b hb
        subst hb
        exact Nat.blt_eq.mp hhi
      simp only [toList, List.mem_append, List.mem_singleton] at hp
      rcases hp with (hpl | rfl) | hprt
      · obtain ⟨h1, h2⟩ := checkBST_bounds l lo (some m) hl p hpl
        exact ⟨h1, fun b hb => lt_trans (h2 m rfl) (hm_hi b hb)⟩
      · exact ⟨hm_lo, hm_hi⟩
      · obtain ⟨h1, h2⟩ := checkBST_bounds rt (some m) hi hrt p hprt
        exact ⟨fun a ha => lt_trans (hm_lo a ha) (h1 m rfl), h2⟩

theorem checkBST_pairwise : ∀ (t : CongMap) (lo hi : Option ℕ),
    t.checkBST lo hi = true → (t.toList.map Prod.fst).Pairwise (· < ·)
  | .empty, _, _, _ => by simp [toList]
  | .node m r l rt, lo, hi, h => by
      simp only [checkBST, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨_, _⟩, hl⟩, hrt⟩
      have hpl := checkBST_pairwise l lo (some m) hl
      have hprt := checkBST_pairwise rt (some m) hi hrt
      have hbl := checkBST_bounds l lo (some m) hl
      have hbrt := checkBST_bounds rt (some m) hi hrt
      simp only [toList, List.map_append, List.map_cons, List.map_nil]
      rw [List.pairwise_append]
      refine ⟨?_, hprt, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hpl, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        rw [hb]
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact (hbl p hp).2 m rfl
      · intro a ha b hb
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
        have hmq : m < q.1 := (hbrt q hq).1 m rfl
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          exact lt_trans ((hbl p hp).2 m rfl) hmq
        · exact hmq

theorem nodup_of_checkBST (t : CongMap) (h : t.checkBST none none = true) :
    (t.toList.map Prod.fst).Nodup :=
  (checkBST_pairwise t none none h).imp Nat.ne_of_lt

theorem nodup_intList_of_checkBST (t : CongMap) (h : t.checkBST none none = true) :
    (t.toIntList.map Prod.fst).Nodup := by
  simpa [toIntList, List.map_map, Function.comp_def] using nodup_of_checkBST t h

theorem mem_toList_of_lookup : ∀ (t : CongMap) (k r : ℕ),
    t.lookup k = some r → (k, r) ∈ t.toList
  | .empty, _, _, h => by simp [lookup] at h
  | .node m r' l rt, k, r, h => by
      simp only [lookup] at h
      by_cases hkm : k = m
      · subst hkm
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [toList]
      · have hbeq : (k == m) = false := beq_false_of_ne hkm
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : k < m
        · have hblt : Nat.blt k m = true := Nat.blt_eq.mpr hlt
          simp only [hblt, ↓reduceIte] at h
          have hl := mem_toList_of_lookup l k r h
          simp [toList, hl]
        · have hblt : Nat.blt k m = false := by
            cases hb : Nat.blt k m
            · rfl
            · exact absurd (Nat.blt_eq.mp hb) hlt
          simp only [hblt, Bool.false_eq_true, ↓reduceIte] at h
          have hrt := mem_toList_of_lookup rt k r h
          simp [toList, hrt]

theorem lookup_ne_none_of_mem : ∀ (t : CongMap) (lo hi : Option ℕ),
    t.checkBST lo hi = true →
    ∀ p ∈ t.toList, t.lookup p.1 ≠ none
  | .empty, _, _, _, _, hp => by simp [toList] at hp
  | .node m r l rt, lo, hi, h, p, hp => by
      simp only [checkBST, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨_, _⟩, hl⟩, hrt⟩
      have hbl := checkBST_bounds l lo (some m) hl
      have hbrt := checkBST_bounds rt (some m) hi hrt
      simp only [toList, List.mem_append, List.mem_singleton] at hp
      rcases hp with (hpl | rfl) | hprt
      · have hlt : p.1 < m := (hbl p hpl).2 m rfl
        have hne : (p.1 == m) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
        have hblt : Nat.blt p.1 m = true := Nat.blt_eq.mpr hlt
        simp only [lookup, hne, hblt, Bool.false_eq_true, ↓reduceIte]
        exact lookup_ne_none_of_mem l lo (some m) hl p hpl
      · simp [lookup]
      · have hgt : m < p.1 := (hbrt p hprt).1 m rfl
        have hne : (p.1 == m) = false := beq_false_of_ne (Nat.ne_of_gt hgt)
        have hblt : Nat.blt p.1 m = false := by
          cases hb : Nat.blt p.1 m
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) (Nat.not_lt.mpr (Nat.le_of_lt hgt))
        simp only [lookup, hne, hblt, Bool.false_eq_true, ↓reduceIte]
        exact lookup_ne_none_of_mem rt (some m) hi hrt p hprt

theorem allP_sound : ∀ (t : CongMap) (P : ℕ → ℕ → Bool),
    t.allP P = true → ∀ p ∈ t.toList, P p.1 p.2 = true
  | .empty, _, _, _, hp => by simp [toList] at hp
  | .node m r l rt, P, h, p, hp => by
      simp only [allP, Bool.and_eq_true] at h
      rcases h with ⟨⟨hm, hl⟩, hrt⟩
      simp only [toList, List.mem_append, List.mem_singleton] at hp
      rcases hp with (hpl | rfl) | hprt
      · exact allP_sound l P hl p hpl
      · exact hm
      · exact allP_sound rt P hrt p hprt

theorem disjoint_of_allP_lookup_none (t₁ t₂ : CongMap)
    (hbst₂ : t₂.checkBST none none = true)
    (hdisj : t₁.allP (fun m _ => t₂.lookup m == none) = true) :
    List.Disjoint (t₁.toIntList.map Prod.fst) (t₂.toIntList.map Prod.fst) := by
  intro k hk₁ hk₂
  simp only [toIntList, List.map_map, Function.comp_def, List.mem_map] at hk₁ hk₂
  obtain ⟨p₁, hp₁, rfl⟩ := hk₁
  obtain ⟨p₂, hp₂, hp₂eq⟩ := hk₂
  have hnone : t₂.lookup p₁.1 = none :=
    beq_iff_eq.mp (allP_sound t₁ _ hdisj p₁ hp₁)
  rw [← hp₂eq] at hnone
  exact lookup_ne_none_of_mem t₂ none none hbst₂ p₂ hp₂ hnone

end CongMap

/-! ## Section 4: Inductive `CoverTree` Certificate Verifier -/

/-- An inductive branching tree certificate proving that a finite set of congruences covers all
integers `ℤ`.

At a node representing the residue class `x ≡ rem (mod M)`:
- `.leaf m r` certifies that the congruence `x ≡ r (mod m)` covers the entire class
  (requiring `0 < m`, `m ∣ M`, and `rem % m = r % m`).
- `.split children` (with `p = children.length ≥ 1`) splits the class into `p` sub-classes
  `x ≡ rem + j * M (mod p * M)` for `j = 0, ..., p - 1`, where child `j` covers sub-class `j`. -/
inductive CoverTree where
  | leaf (m r : ℕ) : CoverTree
  | split (children : List CoverTree) : CoverTree
  deriving Repr

namespace CoverTree

private theorem int_dvd_sub_of_mod_eq {m rem r : ℕ} (h : rem % m = r % m) :
    (m : ℤ) ∣ ((rem : ℤ) - (r : ℤ)) := by
  refine ⟨(rem / m : ℤ) - (r / m : ℤ), ?_⟩
  have h1 : (rem : ℤ) = (m : ℤ) * (rem / m : ℤ) + (rem % m : ℤ) := by
    exact_mod_cast (Nat.div_add_mod rem m).symm
  have h2 : (r : ℤ) = (m : ℤ) * (r / m : ℤ) + (r % m : ℤ) := by
    exact_mod_cast (Nat.div_add_mod r m).symm
  have hmod : (rem % m : ℤ) = (r % m : ℤ) := by exact_mod_cast h
  linarith

private theorem int_split_residue (M rem p : ℕ) (hp : 0 < p) (x : ℤ)
    (hx : (M : ℤ) ∣ (x - (rem : ℤ))) :
    ∃ j : ℕ, j < p ∧ ((p * M : ℕ) : ℤ) ∣ (x - ((rem + j * M : ℕ) : ℤ)) := by
  obtain ⟨k, hk⟩ := hx
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hrem_nonneg : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (ne_of_gt hpZ)
  have hrem_lt : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k hpZ
  refine ⟨(k % (p : ℤ)).toNat, ?_, ⟨k / (p : ℤ), ?_⟩⟩
  · omega
  · have htoNat : ((k % (p : ℤ)).toNat : ℤ) = k % (p : ℤ) := Int.toNat_of_nonneg hrem_nonneg
    have hdiv : (p : ℤ) * (k / (p : ℤ)) + k % (p : ℤ) = k := Int.mul_ediv_add_emod k (p : ℤ)
    push_cast
    rw [htoNat]
    nlinarith

mutual
  /-- Collect all `(m, r)` leaves in a `CoverTree`. -/
  def leaves : CoverTree → List (ℕ × ℕ)
    | .leaf m r => [(m, r)]
    | .split children => leavesList children

  def leavesList : List CoverTree → List (ℕ × ℕ)
    | [] => []
    | c :: cs => leaves c ++ leavesList cs
end

mutual
  /-- Standalone structural coverage checker (verifies coverage by leaves of the tree). -/
  def check (M rem : ℕ) : CoverTree → Bool
    | .leaf m r => Nat.blt 0 m && (M % m == 0) && (rem % m == r % m)
    | .split children =>
        match children with
        | [] => false
        | _ => checkList M (children.length * M) rem children

  def checkList (M pM curRem : ℕ) : List CoverTree → Bool
    | [] => true
    | c :: cs => check pM curRem c && checkList M pM (curRem + M) cs
end

mutual
  /-- Map-backed structural coverage checker: verifies both coverage and `cmap.lookup m = some r`
  in `O(tree size * log N)` kernel steps. -/
  def checkWithMap (cmap : CongMap) (M rem : ℕ) : CoverTree → Bool
    | .leaf m r =>
        Nat.blt 0 m && (M % m == 0) && (rem % m == r % m) && (cmap.lookup m == some r)
    | .split children =>
        match children with
        | [] => false
        | _ => checkListWithMap cmap M (children.length * M) rem children

  def checkListWithMap (cmap : CongMap) (M pM curRem : ℕ) : List CoverTree → Bool
    | [] => true
    | c :: cs =>
        checkWithMap cmap pM curRem c && checkListWithMap cmap M pM (curRem + M) cs
end

mutual
  private theorem covers_aux_tree :
      ∀ (t : CoverTree) (M rem : ℕ), t.check M rem = true →
        ∀ x : ℤ, (M : ℤ) ∣ (x - (rem : ℤ)) →
          ∃ p ∈ t.leaves, (p.1 : ℤ) ∣ (x - (p.2 : ℤ))
    | .leaf m r, M, rem, h, x, hx => by
        simp only [check, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨_, hdiv⟩, hmod⟩
        have hmM : (m : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hdiv)
        have h1 : (m : ℤ) ∣ (x - (rem : ℤ)) := dvd_trans hmM hx
        have h2 : (m : ℤ) ∣ ((rem : ℤ) - (r : ℤ)) := int_dvd_sub_of_mod_eq hmod
        refine ⟨(m, r), by simp [leaves], ?_⟩
        have hsum := dvd_add h1 h2
        simpa [sub_add_sub_cancel] using hsum
    | .split children, M, rem, h, x, hx => by
        cases children with
        | nil => simp [check] at h
        | cons c cs =>
            simp only [check] at h
            obtain ⟨j, hj, hxj⟩ := int_split_residue M rem (c :: cs).length (by simp) x hx
            exact covers_aux_list (c :: cs) M ((c :: cs).length * M) rem h j hj x hxj

  private theorem covers_aux_list :
      ∀ (cs : List CoverTree) (M pM curRem : ℕ), checkList M pM curRem cs = true →
        ∀ j : ℕ, j < cs.length →
          ∀ x : ℤ, (pM : ℤ) ∣ (x - ((curRem + j * M : ℕ) : ℤ)) →
            ∃ p ∈ leavesList cs, (p.1 : ℤ) ∣ (x - (p.2 : ℤ))
    | [], _, _, _, _, _, hj, _, _ => by simp at hj
    | c :: cs, M, pM, curRem, h, j, hj, x, hx => by
        simp only [checkList, Bool.and_eq_true] at h
        cases j with
        | zero =>
            simp only [Nat.zero_mul, Nat.add_zero] at hx
            obtain ⟨p, hp, hdvd⟩ := covers_aux_tree c pM curRem h.1 x hx
            exact ⟨p, List.mem_append_left _ hp, hdvd⟩
        | succ j' =>
            have hj' : j' < cs.length := by simpa using hj
            have hx' : (pM : ℤ) ∣ (x - (((curRem + M) + j' * M : ℕ) : ℤ)) := by
              have heq : curRem + (j' + 1) * M = (curRem + M) + j' * M := by ring
              rwa [← heq]
            obtain ⟨p, hp, hdvd⟩ := covers_aux_list cs M pM (curRem + M) h.2 j' hj' x hx'
            exact ⟨p, List.mem_append_right _ hp, hdvd⟩
end

/-- **Standalone `CoverTree` Soundness**: If `t.check 1 0 = true`, then every integer `x : ℤ`
satisfies at least one leaf congruence `(m, r)` of `t`. -/
theorem covers_all (t : CoverTree) (h : t.check 1 0 = true) :
    ∀ x : ℤ, ∃ p ∈ t.leaves, (p.1 : ℤ) ∣ (x - (p.2 : ℤ)) := by
  intro x
  exact covers_aux_tree t 1 0 h x (by simp)

mutual
  private theorem covers_withMap_tree (cmap : CongMap) :
      ∀ (t : CoverTree) (M rem : ℕ), t.checkWithMap cmap M rem = true →
        ∀ x : ℤ, (M : ℤ) ∣ (x - (rem : ℤ)) →
          ∃ p ∈ cmap.toList, (p.1 : ℤ) ∣ (x - (p.2 : ℤ))
    | .leaf m r, M, rem, h, x, hx => by
        simp only [checkWithMap, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨_, hdiv⟩, hmod⟩, hlook⟩
        have hmM : (m : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hdiv)
        have h1 : (m : ℤ) ∣ (x - (rem : ℤ)) := dvd_trans hmM hx
        have h2 : (m : ℤ) ∣ ((rem : ℤ) - (r : ℤ)) := int_dvd_sub_of_mod_eq hmod
        refine ⟨(m, r), CongMap.mem_toList_of_lookup cmap m r hlook, ?_⟩
        have hsum := dvd_add h1 h2
        simpa [sub_add_sub_cancel] using hsum
    | .split children, M, rem, h, x, hx => by
        cases children with
        | nil => simp [checkWithMap] at h
        | cons c cs =>
            simp only [checkWithMap] at h
            obtain ⟨j, hj, hxj⟩ := int_split_residue M rem (c :: cs).length (by simp) x hx
            exact covers_withMap_list cmap (c :: cs) M ((c :: cs).length * M) rem h j hj x hxj

  private theorem covers_withMap_list (cmap : CongMap) :
      ∀ (cs : List CoverTree) (M pM curRem : ℕ), checkListWithMap cmap M pM curRem cs = true →
        ∀ j : ℕ, j < cs.length →
          ∀ x : ℤ, (pM : ℤ) ∣ (x - ((curRem + j * M : ℕ) : ℤ)) →
            ∃ p ∈ cmap.toList, (p.1 : ℤ) ∣ (x - (p.2 : ℤ))
    | [], _, _, _, _, _, hj, _, _ => by simp at hj
    | c :: cs, M, pM, curRem, h, j, hj, x, hx => by
        simp only [checkListWithMap, Bool.and_eq_true] at h
        cases j with
        | zero =>
            simp only [Nat.zero_mul, Nat.add_zero] at hx
            exact covers_withMap_tree cmap c pM curRem h.1 x hx
        | succ j' =>
            have hj' : j' < cs.length := by simpa using hj
            have hx' : (pM : ℤ) ∣ (x - (((curRem + M) + j' * M : ℕ) : ℤ)) := by
              have heq : curRem + (j' + 1) * M = (curRem + M) + j' * M := by ring
              rwa [← heq]
            exact covers_withMap_list cmap cs M pM (curRem + M) h.2 j' hj' x hx'
end

/-- **Map-Backed `CoverTree` Soundness**: If `t.checkWithMap cmap 1 0 = true`, then every integer
`x : ℤ` is covered by a congruence in `cmap.toIntList`. -/
theorem covers_all_withMap (cmap : CongMap) (t : CoverTree)
    (h : t.checkWithMap cmap 1 0 = true) :
    ∀ x : ℤ, ∃ p ∈ cmap.toIntList, (p.1 : ℤ) ∣ (x - p.2) := by
  intro x
  obtain ⟨⟨m, r⟩, hmem, hdvd⟩ := covers_withMap_tree cmap t 1 0 h x (by simp)
  exact ⟨(m, (r : ℤ)), List.mem_map.mpr ⟨(m, r), hmem, rfl⟩, hdvd⟩

end CoverTree

/-! ## Section 5: Fast Kernel Modular Exponentiation & Pratt Primality Verifiers -/

/-- Structurally recursive binary modular exponentiation (no well-founded recursion overhead in
Lean's kernel). Computes `acc * base ^ exp (mod m)` using `fuel` steps. -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, exp, acc => if exp == 0 then some acc else none
  | fuel + 1, base, exp, acc =>
      if exp == 0 then some acc
      else
        let acc' := if exp % 2 == 1 then (acc * base) % m else acc
        powModAux m fuel ((base * base) % m) (exp / 2) acc'

/-- Compute `a ^ e mod m` in at most 128 squarings (handles moduli up to `2^128`). -/
def powMod (a e m : ℕ) : Option ℕ :=
  if m == 0 then none
  else powModAux m 128 (a % m) e (1 % m)

theorem powModAux_sound (m : ℕ) (hm : 0 < m) :
    ∀ (fuel base exp acc res : ℕ),
      acc < m →
      powModAux m fuel base exp acc = some res →
      res < m ∧ res ≡ acc * base ^ exp [MOD m]
  | 0, base, exp, acc, res, hacc, h => by
      simp only [powModAux] at h
      split at h
      · rename_i hexp
        have he0 : exp = 0 := beq_iff_eq.mp hexp
        injection h with hres
        subst hres
        subst he0
        exact ⟨hacc, by simp [Nat.ModEq]⟩
      · cases h
  | fuel + 1, base, exp, acc, res, hacc, h => by
      simp only [powModAux] at h
      split at h
      · rename_i hexp
        have he0 : exp = 0 := beq_iff_eq.mp hexp
        injection h with hres
        subst hres
        subst he0
        exact ⟨hacc, by simp [Nat.ModEq]⟩
      · set acc' := if exp % 2 == 1 then (acc * base) % m else acc
        have hacc' : acc' < m := by
          dsimp [acc']
          split
          · exact Nat.mod_lt _ hm
          · exact hacc
        obtain ⟨hres_lt, hres_mod⟩ :=
          powModAux_sound m hm fuel ((base * base) % m) (exp / 2) acc' res hacc' h
        refine ⟨hres_lt, ?_⟩
        have hbase_sq : ((base * base) % m) ^ (exp / 2) ≡ (base * base) ^ (exp / 2) [MOD m] :=
          (Nat.mod_modEq (base * base) m).pow (exp / 2)
        have hsq_eq : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
          rw [← pow_two, ← pow_mul]
        have hcomb : acc' * ((base * base) % m) ^ (exp / 2) ≡
            acc' * base ^ (2 * (exp / 2)) [MOD m] := by
          rw [← hsq_eq]
          exact Nat.ModEq.mul_left acc' hbase_sq
        have hstep : acc' * base ^ (2 * (exp / 2)) ≡ acc * base ^ exp [MOD m] := by
          dsimp [acc']
          have hdiv : 2 * (exp / 2) + exp % 2 = exp := Nat.div_add_mod exp 2
          split
          · rename_i hodd
            have hmod1 : exp % 2 = 1 := beq_iff_eq.mp hodd
            have hmul : (acc * base) % m * base ^ (2 * (exp / 2)) ≡
                (acc * base) * base ^ (2 * (exp / 2)) [MOD m] :=
              Nat.ModEq.mul_right _ (Nat.mod_modEq _ m)
            have hexp_eq : acc * base * base ^ (2 * (exp / 2)) = acc * base ^ exp := by
              have hsum : 2 * (exp / 2) + 1 = exp := by omega
              rw [mul_assoc, ← pow_succ', hsum]
            simpa [hexp_eq] using hmul
          · rename_i heven
            have hmod0 : exp % 2 = 0 := by
              have hne : exp % 2 ≠ 1 := fun h1 => heven (beq_iff_eq.mpr h1)
              omega
            have hexp_eq : 2 * (exp / 2) = exp := by omega
            rw [hexp_eq]
        exact hres_mod.trans (hcomb.trans hstep)

theorem powMod_sound {a e m res : ℕ} (h : powMod a e m = some res) :
    0 < m ∧ res < m ∧ res ≡ a ^ e [MOD m] := by
  simp only [powMod] at h
  split at h
  · cases h
  · rename_i hm0
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => hm0 (beq_iff_eq.mpr h0))
    obtain ⟨hres_lt, hres_mod⟩ :=
      powModAux_sound m hm 128 (a % m) e (1 % m) res (Nat.mod_lt 1 hm) h
    refine ⟨hm, hres_lt, ?_⟩
    have h1 : (1 % m) * (a % m) ^ e ≡ 1 * a ^ e [MOD m] :=
      (Nat.mod_modEq 1 m).mul ((Nat.mod_modEq a m).pow e)
    simpa using hres_mod.trans h1

theorem powMod_eq_one_zmod {a e p : ℕ} (h : powMod a e p = some 1) :
    (a : ZMod p) ^ e = 1 := by
  obtain ⟨_, _, hmod⟩ := powMod_sound h
  have hcast : ((1 : ℕ) : ZMod p) = ((a ^ e : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff 1 (a ^ e) p).mpr hmod
  simpa [Nat.cast_pow] using hcast.symm

theorem powMod_ne_one_zmod {a e p r : ℕ} (hp : 1 < p)
    (h : powMod a e p = some r) (hr : r ≠ 1) :
    (a : ZMod p) ^ e ≠ 1 := by
  obtain ⟨_, hlt, hmod⟩ := powMod_sound h
  intro heq
  have hcast : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    have h1 : ((r : ℕ) : ZMod p) = ((a ^ e : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff r (a ^ e) p).mpr hmod
    simpa [Nat.cast_pow, heq] using h1
  have hmod1 : r ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff r 1 p).mp hcast
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp] at hmod1
  exact hr hmod1

/-! ### Recursive `PrattCert` -/

/-- Self-contained recursive Pratt primality certificate.
- `.two` certifies `Nat.Prime 2`.
- `.lucas p a factors` certifies `Nat.Prime p` (`p > 2`) via witness `a` and the prime
  factorization `factors` of `p - 1`, where each factor carries its own `PrattCert`. -/
inductive PrattCert where
  | two : PrattCert
  | lucas (p a : ℕ) (factors : List (PrattCert × ℕ)) : PrattCert
  deriving Repr

namespace PrattCert

/-- The natural number certified by a `PrattCert`. -/
def val : PrattCert → ℕ
  | .two => 2
  | .lucas p _ _ => p

/-- Product `∏ (c, e) ∈ factors, c.val ^ e`. -/
def prodFactors : List (PrattCert × ℕ) → ℕ
  | [] => 1
  | (c, e) :: rest => c.val ^ e * prodFactors rest

mutual
  /-- Check a recursive `PrattCert` completely inside Lean's kernel. -/
  def check : PrattCert → Bool
    | .two => true
    | .lucas p a factors =>
        Nat.blt 2 p &&
        (prodFactors factors == p - 1) &&
        (powMod a (p - 1) p == some 1) &&
        checkFactors p a factors

  def checkFactors (p a : ℕ) : List (PrattCert × ℕ) → Bool
    | [] => true
    | (c, e) :: rest =>
        check c &&
        Nat.blt 0 e &&
        (match powMod a ((p - 1) / c.val) p with
         | some r => r != 1
         | none => false) &&
        checkFactors p a rest
end

private theorem prime_dvd_prodFactors {q : ℕ} (hq : q.Prime) :
    ∀ (fs : List (PrattCert × ℕ)), q ∣ prodFactors fs →
      ∃ c e, (c, e) ∈ fs ∧ q ∣ c.val
  | [], hdvd => by
      simp only [prodFactors] at hdvd
      exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by have := hq.two_le; omega)
  | (c, e) :: rest, hdvd => by
      simp only [prodFactors] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · exact ⟨c, e, List.mem_cons_self, hq.dvd_of_dvd_pow h1⟩
      · obtain ⟨c', e', hmem, hdiv⟩ := prime_dvd_prodFactors hq rest h2
        exact ⟨c', e', List.mem_cons_of_mem _ hmem, hdiv⟩

mutual
  private theorem isPrime_cert : ∀ (c : PrattCert), c.check = true → c.val.Prime
    | .two, _ => Nat.prime_two
    | .lucas p a factors, h => by
        simp only [check, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨hp2, hprod⟩, hpow1⟩, hfacs⟩
        have hp_gt2 : 2 < p := Nat.blt_eq.mp hp2
        have hp_gt1 : 1 < p := by omega
        apply lucas_primality p (a : ZMod p) (powMod_eq_one_zmod hpow1)
        intro q hq hqdvd
        rw [← hprod] at hqdvd
        obtain ⟨c, e, hmem, hqc⟩ := prime_dvd_prodFactors hq factors hqdvd
        obtain ⟨hc_prime, hc_ne⟩ := isPrime_factors factors p a hp_gt1 hfacs c e hmem
        have hqeq : q = c.val := (Nat.prime_dvd_prime_iff_eq hq hc_prime).mp hqc
        rwa [hqeq]

  private theorem isPrime_factors :
      ∀ (fs : List (PrattCert × ℕ)) (p a : ℕ), 1 < p → checkFactors p a fs = true →
        ∀ c e, (c, e) ∈ fs → c.val.Prime ∧ (a : ZMod p) ^ ((p - 1) / c.val) ≠ 1
    | [], _, _, _, _, _, _, hmem => by simp at hmem
    | (c', e') :: rest, p, a, hp1, h, c, e, hmem => by
        simp only [checkFactors, Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨hc, _⟩, hpm⟩, hrest⟩
        rcases List.mem_cons.mp hmem with hhead | htail
        · injection hhead with hc_eq _
          subst hc_eq
          refine ⟨isPrime_cert c hc, ?_⟩
          cases hres : powMod a ((p - 1) / c.val) p with
          | none => simp [hres] at hpm
          | some r =>
              simp only [hres, bne_iff_ne, ne_eq] at hpm
              exact powMod_ne_one_zmod hp1 hres hpm
        · exact isPrime_factors rest p a hp1 hrest c e htail
end

/-- **Recursive `PrattCert` Soundness**: If `c.check = true`, then `c.val` is prime. -/
theorem isPrime (c : PrattCert) (h : c.check = true) : c.val.Prime :=
  isPrime_cert c h

end PrattCert

/-! ### DAG / Table-Based Pratt Verifier (`PrimeBST` + `PrattStep`) -/

/-- A binary search tree of already-verified prime numbers, used to verify thousands of smooth
primes without repeating sub-certificates for shared small prime factors. -/
inductive PrimeBST where
  | empty : PrimeBST
  | node (p : ℕ) (left right : PrimeBST) : PrimeBST
  deriving Repr

namespace PrimeBST

def mem (k : ℕ) : PrimeBST → Bool
  | .empty => false
  | .node p l rt =>
      if k == p then true
      else if Nat.blt k p then l.mem k
      else rt.mem k

def insert (k : ℕ) : PrimeBST → PrimeBST
  | .empty => .node k .empty .empty
  | .node p l rt =>
      if k == p then .node p l rt
      else if Nat.blt k p then .node p (l.insert k) rt
      else .node p l (rt.insert k)

def singleton (p : ℕ) : PrimeBST := .node p .empty .empty

theorem mem_singleton {p k : ℕ} (h : (singleton p).mem k = true) : k = p := by
  simp only [singleton, mem] at h
  split at h
  · exact beq_iff_eq.mp ‹_›
  · split at h <;> cases h

theorem mem_insert {k x : ℕ} : ∀ (t : PrimeBST),
    (t.insert k).mem x = true → x = k ∨ t.mem x = true
  | .empty, h => by
      left
      exact mem_singleton h
  | .node p l rt, h => by
      simp only [insert] at h
      split at h
      · exact Or.inr h
      · split at h
        · simp only [mem] at h ⊢
          split at h
          · rename_i hxp
            simp only [hxp, ↓reduceIte]
            exact Or.inr trivial
          · rename_i hxp
            simp only [hxp]
            split at h
            · rename_i hlt
              simp only [hlt, ↓reduceIte]
              exact mem_insert l h
            · rename_i hlt
              simp only [hlt]
              exact Or.inr h
        · simp only [mem] at h ⊢
          split at h
          · rename_i hxp
            simp only [hxp, ↓reduceIte]
            exact Or.inr trivial
          · rename_i hxp
            simp only [hxp]
            split at h
            · rename_i hlt
              simp only [hlt, ↓reduceIte]
              exact Or.inr h
            · rename_i hlt
              simp only [hlt]
              exact mem_insert rt h

end PrimeBST

/-- A single non-recursive Lucas primality witness `(p, a, factors)` whose prime factors are
looked up in a `PrimeBST` of already-verified primes. -/
structure PrattStep where
  p : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)
  deriving Repr

namespace PrattStep

def prodFactors : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodFactors rest

def checkFactors (ps : PrimeBST) (p a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, e) :: rest =>
      ps.mem q &&
      Nat.blt 0 e &&
      (match powMod a ((p - 1) / q) p with
       | some r => r != 1
       | none => false) &&
      checkFactors ps p a rest

/-- Check a single Lucas witness against a verified `PrimeBST`. -/
def check (ps : PrimeBST) (s : PrattStep) : Bool :=
  Nat.blt 2 s.p &&
  (prodFactors s.factors == s.p - 1) &&
  (powMod s.a (s.p - 1) s.p == some 1) &&
  checkFactors ps s.p s.a s.factors

private theorem prime_dvd_prodFactors {q : ℕ} (hq : q.Prime) :
    ∀ (fs : List (ℕ × ℕ)), q ∣ prodFactors fs →
      ∃ q' e, (q', e) ∈ fs ∧ q ∣ q'
  | [], hdvd => by
      simp only [prodFactors] at hdvd
      exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by have := hq.two_le; omega)
  | (q', e) :: rest, hdvd => by
      simp only [prodFactors] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h2
      · exact ⟨q', e, List.mem_cons_self, hq.dvd_of_dvd_pow h1⟩
      · obtain ⟨q'', e'', hmem, hdiv⟩ := prime_dvd_prodFactors hq rest h2
        exact ⟨q'', e'', List.mem_cons_of_mem _ hmem, hdiv⟩

private theorem checkFactors_sound (ps : PrimeBST) (hps : ∀ x, ps.mem x = true → x.Prime)
    (p a : ℕ) (hp1 : 1 < p) :
    ∀ (fs : List (ℕ × ℕ)), checkFactors ps p a fs = true →
      ∀ q e, (q, e) ∈ fs → q.Prime ∧ (a : ZMod p) ^ ((p - 1) / q) ≠ 1
  | [], _, _, _, hmem => by simp at hmem
  | (q', e') :: rest, h, q, e, hmem => by
      simp only [checkFactors, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨hqmem, _⟩, hpm⟩, hrest⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · injection hhead with hq he
        subst hq
        refine ⟨hps q hqmem, ?_⟩
        cases hres : powMod a ((p - 1) / q) p with
        | none => simp [hres] at hpm
        | some r =>
            simp only [hres, bne_iff_ne, ne_eq] at hpm
            exact powMod_ne_one_zmod hp1 hres hpm
      · exact checkFactors_sound ps hps p a hp1 rest hrest q e htail

/-- If every entry of `ps` is prime and `s.check ps = true`, then `s.p` is prime. -/
theorem isPrime (ps : PrimeBST) (hps : ∀ x, ps.mem x = true → x.Prime)
    (s : PrattStep) (h : s.check ps = true) : s.p.Prime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hp2, hprod⟩, hpow1⟩, hfacs⟩
  have hp_gt2 : 2 < s.p := Nat.blt_eq.mp hp2
  have hp_gt1 : 1 < s.p := by omega
  apply lucas_primality s.p (s.a : ZMod s.p) (powMod_eq_one_zmod hpow1)
  intro q hq hqdvd
  rw [← hprod] at hqdvd
  obtain ⟨q', e', hmem, hqq'⟩ := prime_dvd_prodFactors hq s.factors hqdvd
  obtain ⟨hq'_prime, hq'_ne⟩ := checkFactors_sound ps hps s.p s.a hp_gt1 s.factors hfacs q' e' hmem
  have hqeq : q = q' := (Nat.prime_dvd_prime_iff_eq hq hq'_prime).mp hqq'
  rwa [hqeq]

end PrattStep

/-- Build a verified `PrimeBST` by verifying a topological chain of `PrattStep`s starting from
`{2}`. -/
def buildPrimeBSTAux : PrimeBST → List PrattStep → Option PrimeBST
  | ps, [] => some ps
  | ps, s :: rest =>
      if s.check ps then buildPrimeBSTAux (ps.insert s.p) rest
      else none

def buildPrimeBST (steps : List PrattStep) : Option PrimeBST :=
  buildPrimeBSTAux (PrimeBST.singleton 2) steps

theorem buildPrimeBSTAux_sound : ∀ (steps : List PrattStep) (ps res : PrimeBST),
    (∀ x, ps.mem x = true → x.Prime) →
    buildPrimeBSTAux ps steps = some res →
    ∀ x, res.mem x = true → x.Prime
  | [], ps, res, hps, h => by
      injection h with heq
      subst heq
      exact hps
  | s :: rest, ps, res, hps, h => by
      simp only [buildPrimeBSTAux] at h
      split at h
      · rename_i hchk
        have hs_prime : s.p.Prime := PrattStep.isPrime ps hps s hchk
        have hps' : ∀ x, (ps.insert s.p).mem x = true → x.Prime := by
          intro x hx
          rcases PrimeBST.mem_insert ps hx with rfl | hmem
          · exact hs_prime
          · exact hps x hmem
        exact buildPrimeBSTAux_sound rest (ps.insert s.p) res hps' h
      · cases h

theorem buildPrimeBST_sound (steps : List PrattStep) (res : PrimeBST)
    (h : buildPrimeBST steps = some res) :
    ∀ x, res.mem x = true → x.Prime := by
  apply buildPrimeBSTAux_sound steps (PrimeBST.singleton 2) res _ h
  intro x hx
  have hx2 : x = 2 := PrimeBST.mem_singleton hx
  subst hx2
  exact Nat.prime_two

/-! ## Section 6: End-to-End Erdős #273 Certificate Bundles -/

/-- A single half-modulus witness `(q, r, a, factors)` for the Even/Odd Split:
`q ≥ 2`, `p = 2 * q + 1` is prime with Lucas witness `a` and factorization `factors` of `2 * q`. -/
structure HalfCongWitness where
  q : ℕ
  r : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)
  deriving Repr

/-- Complete certificate for Erdős Problem #273 via the Even/Odd Split.
- `basePrimes`: topological chain of small primes (starting from `{2}`) covering every prime
  factor occurring in `evenCongs` and `oddCongs`.
- `evenCongs` / `oddCongs`: lists of `HalfCongWitness`, each sorted by strictly increasing `q`,
  with disjoint `q` sets.
- `evenTree` / `oddTree`: `CoverTree`s covering `ℤ` using leaves `(q, r)` from `evenCongs` /
  `oddCongs`. -/
structure EvenOddCert where
  basePrimes : List PrattStep
  evenCongs : List HalfCongWitness
  oddCongs : List HalfCongWitness
  evenTree : CoverTree
  oddTree : CoverTree
  deriving Repr

namespace EvenOddCert

def checkWitness (ps : PrimeBST) (w : HalfCongWitness) : Bool :=
  Nat.blt 1 w.q &&
  PrattStep.check ps { p := 2 * w.q + 1, a := w.a, factors := w.factors }

def checkWitnesses (ps : PrimeBST) : List HalfCongWitness → Bool
  | [] => true
  | w :: ws => checkWitness ps w && checkWitnesses ps ws

def toCongMap (ws : List HalfCongWitness) : CongMap :=
  CongMap.ofList (ws.map (fun w => (w.q, w.r)))

/-- Full kernel check of an `EvenOddCert`.
Wait: `CongMap.buildFromFuel` produces a balanced BST whose `toList` is a subset of `ws` (in fact
equal when `ws.length < 2^30`), so checking `checkWitnesses` on `ws` and `checkBST` on the BST
requires connecting `cmap.toList` back to `ws`!
We make that connection direct by embedding `checkWitness` on a `CongMap` or checking a
`WitnessMap` directly — below we prove `buildFromFuel_mem_subset` so `p ∈ (ofList xs).toList → p ∈ xs`! -/
private theorem buildFromFuel_subset :
    ∀ (fuel n : ℕ) (xs : List (ℕ × ℕ)),
      let res := CongMap.buildFromFuel fuel n xs
      (∀ p ∈ res.1.toList, p ∈ xs) ∧ (∀ p ∈ res.2, p ∈ xs)
  | 0, _, xs => by simp [CongMap.buildFromFuel, CongMap.toList]
  | _ + 1, 0, xs => by simp [CongMap.buildFromFuel, CongMap.toList]
  | fuel + 1, n + 1, xs => by
      simp only [CongMap.buildFromFuel, Nat.add_sub_cancel]
      set half := n / 2
      have ihl := buildFromFuel_subset fuel half xs
      cases hleft : CongMap.buildFromFuel fuel half xs with
      | mk l rest =>
          rw [hleft] at ihl
          cases rest with
          | nil =>
              simpa [CongMap.toList] using ihl
          | cons hd tl =>
              have hhd_mem : hd ∈ xs := ihl.2 hd List.mem_cons_self
              have htl_sub : ∀ p ∈ tl, p ∈ xs := fun p hp => ihl.2 p (List.mem_cons_of_mem _ hp)
              have ihr := buildFromFuel_subset fuel (n - half) tl
              cases hright : CongMap.buildFromFuel fuel (n - half) tl with
              | mk rt rest2 =>
                  rw [hright] at ihr
                  simp only [hright]
                  constructor
                  · intro p hp
                    simp only [CongMap.toList, List.mem_append, List.mem_singleton] at hp
                    rcases hp with (hpl | rfl) | hprt
                    · exact ihl.1 p hpl
                    · exact hhd_mem
                    · exact htl_sub p (ihr.1 p hprt)
                  · intro p hp
                    exact htl_sub p (ihr.2 p hp)

theorem mem_of_mem_ofList {xs : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (h : p ∈ (CongMap.ofList xs).toList) : p ∈ xs :=
  (buildFromFuel_subset 30 xs.length xs).1 p h

theorem checkWitnesses_sound (ps : PrimeBST) (hps : ∀ x, ps.mem x = true → x.Prime) :
    ∀ (ws : List HalfCongWitness), checkWitnesses ps ws = true →
      ∀ w ∈ ws, 2 ≤ w.q ∧ Nat.Prime (2 * w.q + 1)
  | [], _, _, hw => by simp at hw
  | w :: ws, h, w', hw' => by
      simp only [checkWitnesses, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hw' with rfl | htail
      · simp only [checkWitness, Bool.and_eq_true] at h
        exact ⟨Nat.blt_eq.mp h.1.1, PrattStep.isPrime ps hps _ h.1.2⟩
      · exact checkWitnesses_sound ps hps ws h.2 w' htail

theorem checkWitnesses_append (ps : PrimeBST) (ws₁ ws₂ : List HalfCongWitness) :
    checkWitnesses ps (ws₁ ++ ws₂) = (checkWitnesses ps ws₁ && checkWitnesses ps ws₂) := by
  induction ws₁ with
  | nil => simp [checkWitnesses]
  | cons w ws ih => simp [checkWitnesses, ih, Bool.and_assoc]

/-- Compositional version of `erdos273_of_check` allowing each component (base primes,
even/odd BSTs, disjointness, even/odd primality batches, and even/odd trees) to be verified in
separate Lean declarations or modules for large witnesses. -/
theorem erdos273_of_parts
    (basePrimes : List PrattStep) (ps : PrimeBST)
    (evenCongs oddCongs : List HalfCongWitness)
    (evenTree oddTree : CoverTree)
    (hps : buildPrimeBST basePrimes = some ps)
    (hevenBST : (toCongMap evenCongs).checkBST none none = true)
    (hoddBST : (toCongMap oddCongs).checkBST none none = true)
    (hdisj : (toCongMap evenCongs).allP (fun q _ => (toCongMap oddCongs).lookup q == none) = true)
    (hevenW : checkWitnesses ps evenCongs = true)
    (hoddW : checkWitnesses ps oddCongs = true)
    (hevenT : evenTree.checkWithMap (toCongMap evenCongs) 1 0 = true)
    (hoddT : oddTree.checkWithMap (toCongMap oddCongs) 1 0 = true) :
    Erdos273Statement := by
  have hps_sound := buildPrimeBST_sound basePrimes ps hps
  have hevenW_sound := checkWitnesses_sound ps hps_sound evenCongs hevenW
  have hoddW_sound := checkWitnesses_sound ps hps_sound oddCongs hoddW
  let evenMap := toCongMap evenCongs
  let oddMap := toCongMap oddCongs
  refine exists_erdos273_of_even_odd_split evenMap.toIntList oddMap.toIntList
    (CongMap.nodup_intList_of_checkBST evenMap hevenBST)
    (CongMap.nodup_intList_of_checkBST oddMap hoddBST)
    (CongMap.disjoint_of_allP_lookup_none evenMap oddMap hoddBST hdisj)
    ?_ ?_
    (CoverTree.covers_all_withMap evenMap evenTree hevenT)
    (CoverTree.covers_all_withMap oddMap oddTree hoddT)
  · intro p hp
    simp only [CongMap.toIntList, List.mem_map] at hp
    obtain ⟨⟨q, r⟩, hmem, rfl⟩ := hp
    have hmem' := mem_of_mem_ofList hmem
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hmem'
    have hq : w.q = q := congrArg Prod.fst hweq
    subst hq
    exact hevenW_sound w hw
  · intro p hp
    simp only [CongMap.toIntList, List.mem_map] at hp
    obtain ⟨⟨q, r⟩, hmem, rfl⟩ := hp
    have hmem' := mem_of_mem_ofList hmem
    obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hmem'
    have hq : w.q = q := congrArg Prod.fst hweq
    subst hq
    exact hoddW_sound w hw

/-- Verify all components of an `EvenOddCert` in `O((N + T) log N)` kernel steps. -/
def check (cert : EvenOddCert) : Bool :=
  match buildPrimeBST cert.basePrimes with
  | none => false
  | some ps =>
      let evenMap := toCongMap cert.evenCongs
      let oddMap := toCongMap cert.oddCongs
      evenMap.checkBST none none &&
      oddMap.checkBST none none &&
      evenMap.allP (fun q _ => oddMap.lookup q == none) &&
      checkWitnesses ps cert.evenCongs &&
      checkWitnesses ps cert.oddCongs &&
      cert.evenTree.checkWithMap evenMap 1 0 &&
      cert.oddTree.checkWithMap oddMap 1 0

/-- **Master Even/Odd Certificate Theorem**: If `cert.check = true`, then Erdős Problem #273
has an affirmative solution! -/
theorem erdos273_of_check (cert : EvenOddCert) (h : cert.check = true) :
    Erdos273Statement := by
  simp only [check] at h
  cases hps : buildPrimeBST cert.basePrimes with
  | none => simp [hps] at h
  | some ps =>
      simp only [hps, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨hevenBST, hoddBST⟩, hdisj⟩, hevenW⟩, hoddW⟩, hevenT⟩, hoddT⟩
      exact erdos273_of_parts cert.basePrimes ps cert.evenCongs cert.oddCongs
        cert.evenTree cert.oddTree hps hevenBST hoddBST hdisj hevenW hoddW hevenT hoddT

end EvenOddCert

/-- A single direct modulus witness `(m, r, a, factors)` where `m ≥ 4` and `p = m + 1` is prime. -/
structure DirectCongWitness where
  m : ℕ
  r : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)
  deriving Repr

/-- Complete certificate for Erdős Problem #273 without an even/odd split. -/
structure DirectCert where
  basePrimes : List PrattStep
  congs : List DirectCongWitness
  tree : CoverTree
  deriving Repr

namespace DirectCert

def checkWitness (ps : PrimeBST) (w : DirectCongWitness) : Bool :=
  Nat.blt 3 w.m &&
  PrattStep.check ps { p := w.m + 1, a := w.a, factors := w.factors }

def checkWitnesses (ps : PrimeBST) : List DirectCongWitness → Bool
  | [] => true
  | w :: ws => checkWitness ps w && checkWitnesses ps ws

def toCongMap (ws : List DirectCongWitness) : CongMap :=
  CongMap.ofList (ws.map (fun w => (w.m, w.r)))

theorem checkWitnesses_sound (ps : PrimeBST) (hps : ∀ x, ps.mem x = true → x.Prime) :
    ∀ (ws : List DirectCongWitness), checkWitnesses ps ws = true →
      ∀ w ∈ ws, Nat.Prime (w.m + 1) ∧ 5 ≤ w.m + 1
  | [], _, _, hw => by simp at hw
  | w :: ws, h, w', hw' => by
      simp only [checkWitnesses, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hw' with rfl | htail
      · simp only [checkWitness, Bool.and_eq_true] at h
        have hm3 : 3 < w'.m := Nat.blt_eq.mp h.1.1
        exact ⟨PrattStep.isPrime ps hps _ h.1.2, by omega⟩
      · exact checkWitnesses_sound ps hps ws h.2 w' htail

theorem checkWitnesses_append (ps : PrimeBST) (ws₁ ws₂ : List DirectCongWitness) :
    checkWitnesses ps (ws₁ ++ ws₂) = (checkWitnesses ps ws₁ && checkWitnesses ps ws₂) := by
  induction ws₁ with
  | nil => simp [checkWitnesses]
  | cons w ws ih => simp [checkWitnesses, ih, Bool.and_assoc]

/-- Compositional version of `DirectCert.erdos273_of_check`. -/
theorem erdos273_of_parts
    (basePrimes : List PrattStep) (ps : PrimeBST)
    (congs : List DirectCongWitness) (tree : CoverTree)
    (hps : buildPrimeBST basePrimes = some ps)
    (hBST : (toCongMap congs).checkBST none none = true)
    (hW : checkWitnesses ps congs = true)
    (hT : tree.checkWithMap (toCongMap congs) 1 0 = true) :
    Erdos273Statement := by
  have hps_sound := buildPrimeBST_sound basePrimes ps hps
  have hW_sound := checkWitnesses_sound ps hps_sound congs hW
  let cmap := toCongMap congs
  refine erdos273_of_list cmap.toIntList
    (CongMap.nodup_intList_of_checkBST cmap hBST)
    ?_
    (CoverTree.covers_all_withMap cmap tree hT)
  intro p hp
  simp only [CongMap.toIntList, List.mem_map] at hp
  obtain ⟨⟨m, r⟩, hmem, rfl⟩ := hp
  have hmem' := EvenOddCert.mem_of_mem_ofList hmem
  obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hmem'
  have hm : w.m = m := congrArg Prod.fst hweq
  subst hm
  exact hW_sound w hw

def check (cert : DirectCert) : Bool :=
  match buildPrimeBST cert.basePrimes with
  | none => false
  | some ps =>
      let cmap := toCongMap cert.congs
      cmap.checkBST none none &&
      checkWitnesses ps cert.congs &&
      cert.tree.checkWithMap cmap 1 0

/-- **Master Direct Certificate Theorem**: If `cert.check = true`, then Erdős Problem #273
has an affirmative solution! -/
theorem erdos273_of_check (cert : DirectCert) (h : cert.check = true) :
    Erdos273Statement := by
  simp only [check] at h
  cases hps : buildPrimeBST cert.basePrimes with
  | none => simp [hps] at h
  | some ps =>
      simp only [hps, Bool.and_eq_true] at h
      rcases h with ⟨⟨hBST, hW⟩, hT⟩
      exact erdos273_of_parts cert.basePrimes ps cert.congs cert.tree hps hBST hW hT

end DirectCert

/-! ## Section 7: Battle-Testing on Toy Examples -/

section Examples

/-- The classic Erdős covering system `{2, 3, 4, 6, 12}` as a `CongMap`. -/
def toyCongMap : CongMap :=
  CongMap.ofList [(2, 0), (3, 0), (4, 1), (6, 5), (12, 7)]

/-- A 5-leaf `CoverTree` proving `{2, 3, 4, 6, 12}` covers all of `ℤ`. -/
def toyCoverTree : CoverTree :=
  .split [
    .leaf 2 0,
    .split [
      .leaf 4 1,
      .split [
        .leaf 3 0,
        .leaf 12 7,
        .leaf 6 5
      ]
    ]
  ]

theorem toyCoverTree_check : toyCoverTree.checkWithMap toyCongMap 1 0 = true := by
  decide

theorem toyCongMap_bst : toyCongMap.checkBST none none = true := by
  decide

theorem toyCongMap_ge2 : toyCongMap.allP (fun m _ => Nat.blt 1 m) = true := by
  decide

/-- Concrete `StrictCoveringSystem ℤ` built from `{2, 3, 4, 6, 12}` via `CoverTree` + `CongMap`. -/
def exampleCoveringSystem_2_3_4_6_12 : StrictCoveringSystem ℤ :=
  strictCoveringSystemOfList
    toyCongMap.toIntList
    (by
      intro p hp
      simp only [CongMap.toIntList, List.mem_map] at hp
      obtain ⟨⟨m, r⟩, hmem, rfl⟩ := hp
      exact Nat.blt_eq.mp (CongMap.allP_sound toyCongMap _ toyCongMap_ge2 (m, r) hmem))
    (CongMap.nodup_intList_of_checkBST toyCongMap toyCongMap_bst)
    (CoverTree.covers_all_withMap toyCongMap toyCoverTree toyCoverTree_check)

/-- Recursive Pratt certificate for `p = 3` (`3 - 1 = 2`, witness `2`). -/
def prattCert3 : PrattCert := .lucas 3 2 [(.two, 1)]

/-- Recursive Pratt certificate for `p = 5` (`5 - 1 = 2^2`, witness `2`). -/
def prattCert5 : PrattCert := .lucas 5 2 [(.two, 2)]

/-- Recursive Pratt certificate for `p = 7` (`7 - 1 = 2 * 3`, witness `3`). -/
def prattCert7 : PrattCert := .lucas 7 3 [(.two, 1), (prattCert3, 1)]

/-- Recursive Pratt certificate for `p = 13` (`13 - 1 = 2^2 * 3`, witness `2`). -/
def prattCert13 : PrattCert := .lucas 13 2 [(.two, 2), (prattCert3, 1)]

/-- Recursive Pratt certificate for Fermat prime `p = 65537` (`65537 - 1 = 2^16`, witness `3`). -/
def prattCert65537 : PrattCert := .lucas 65537 3 [(.two, 16)]

theorem example_prime_5 : Nat.Prime 5 :=
  PrattCert.isPrime prattCert5 (by decide)

theorem example_prime_7 : Nat.Prime 7 :=
  PrattCert.isPrime prattCert7 (by decide)

theorem example_prime_13 : Nat.Prime 13 :=
  PrattCert.isPrime prattCert13 (by decide)

theorem example_prime_65537 : Nat.Prime 65537 :=
  PrattCert.isPrime prattCert65537 (by decide)

/-- DAG / `PrimeBST` chain verifying `3, 5, 7, 13, 65537` in one pass. -/
def toyPrimeChain : List PrattStep :=
  [ { p := 3, a := 2, factors := [(2, 1)] }
  , { p := 5, a := 2, factors := [(2, 2)] }
  , { p := 7, a := 3, factors := [(2, 1), (3, 1)] }
  , { p := 13, a := 2, factors := [(2, 2), (3, 1)] }
  , { p := 65537, a := 3, factors := [(2, 16)] } ]

theorem example_primeChain_65537 : Nat.Prime 65537 := by
  have hcheck : (match buildPrimeBST toyPrimeChain with
      | some ps => ps.mem 65537
      | none => false) = true := by decide
  cases h : buildPrimeBST toyPrimeChain with
  | none => simp [h] at hcheck
  | some ps =>
      simp only [h] at hcheck
      exact buildPrimeBST_sound toyPrimeChain ps h 65537 hcheck

end Examples

end Erdos273
