module

public import Erdos558.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Erdős Problem #558 — Burr–Roberts Multicolor Star Ramsey Theorem (1973)

Exact determination of `R_k(K_{1,t})` (and symmetrically `R_k(K_{s,1})`) for all `k ≥ 1, t ≥ 1`:

  `R_k(K_{1,t}) = k * (t - 1) + 1`  if `Even k ∧ Even t`,
  `R_k(K_{1,t}) = k * (t - 1) + 2`  otherwise.

## Main results

- `Erdos558.burrRoberts`
- `Erdos558.ramseyProp_burrRoberts`
- `Erdos558.hasAvoidingColoring_burrRoberts_pred`
- `Erdos558.isBipartiteRamsey_star`
- `Erdos558.isBipartiteRamsey_star_right`
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-- The Burr–Roberts (1973) multicolor star Ramsey number `R_k(K_{1,t})`. -/
def burrRoberts (k t : ℕ) : ℕ :=
  if Even k ∧ Even t then k * (t - 1) + 1 else k * (t - 1) + 2

theorem one_le_burrRoberts (k t : ℕ) : 1 ≤ burrRoberts k t := by
  unfold burrRoberts
  split_ifs <;> omega

/-! ### Upper bound: pigeonhole + handshaking parity -/

/-- Upper bound for Burr–Roberts: every `k`-coloring of `K_{burrRoberts k t}` contains a
monochromatic star `K_{1,t}`. -/
theorem ramseyProp_burrRoberts {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    RamseyProp k 1 t (burrRoberts k t) := by
  by_contra hNot
  rw [not_ramseyProp_iff] at hNot
  obtain ⟨C, hfree⟩ := hNot
  have hdeg : ∀ i : Fin k, ∀ v : Fin (burrRoberts k t), (C.labelGraph i).degree v ≤ t - 1 := by
    intro i v
    have hi := hfree i
    rw [completeBipartiteGraph_one_isContained_iff] at hi
    have hlt : (C.labelGraph i).degree v < t := Nat.lt_of_not_ge (fun h => hi ⟨v, h⟩)
    omega
  by_cases hpar : Even k ∧ Even t
  · have hm : burrRoberts k t = k * (t - 1) + 1 := by simp [burrRoberts, hpar]
    have hreg : ∀ v : Fin (burrRoberts k t), ∀ i : Fin k, (C.labelGraph i).degree v = t - 1 := by
      intro v
      have hSumEq : ∑ i : Fin k, (C.labelGraph i).degree v = ∑ _i : Fin k, (t - 1) := by
        have h1 := sum_degree_labelGraph C v
        rw [Fintype.card_fin] at h1
        rw [h1, hm]
        simp
      have hAll := (Finset.sum_eq_sum_iff_of_le (fun i _ => hdeg i v)).mp hSumEq
      exact fun i => hAll i (Finset.mem_univ i)
    let i₀ : Fin k := ⟨0, hk⟩
    have hHand := SimpleGraph.sum_degrees_eq_twice_card_edges (C.labelGraph i₀)
    have hLhs : ∑ v : Fin (burrRoberts k t), (C.labelGraph i₀).degree v =
        burrRoberts k t * (t - 1) := by
      calc
        ∑ v : Fin (burrRoberts k t), (C.labelGraph i₀).degree v
            = ∑ _v : Fin (burrRoberts k t), (t - 1) :=
              Finset.sum_congr rfl fun v _ => hreg v i₀
        _ = burrRoberts k t * (t - 1) := by simp
    have hEvenProd : (k * (t - 1) + 1) * (t - 1) = 2 * (C.labelGraph i₀).edgeFinset.card := by
      rw [← hm]
      exact hLhs.symm.trans hHand
    obtain ⟨a, ha⟩ := hpar.1
    obtain ⟨b, hb⟩ := hpar.2
    have hk_mod : k % 2 = 0 := by omega
    have ht1_mod : (t - 1) % 2 = 1 := by omega
    have hOdd : (k * (t - 1) + 1) * (t - 1) % 2 = 1 := by
      have hmul_mod : (k * (t - 1)) % 2 = 0 := by rw [Nat.mul_mod, hk_mod]; simp
      rw [Nat.mul_mod, Nat.add_mod, hmul_mod, ht1_mod]
    omega
  · have hm : burrRoberts k t = k * (t - 1) + 2 := by simp [burrRoberts, hpar]
    let v₀ : Fin (burrRoberts k t) := ⟨0, one_le_burrRoberts k t⟩
    have hSumEq := sum_degree_labelGraph C v₀
    rw [Fintype.card_fin] at hSumEq
    have hSumLe : ∑ i : Fin k, (C.labelGraph i).degree v₀ ≤ k * (t - 1) := by
      calc
        ∑ i : Fin k, (C.labelGraph i).degree v₀
            ≤ ∑ _i : Fin k, (t - 1) := Finset.sum_le_sum fun i _ => hdeg i v₀
        _ = k * (t - 1) := by simp
    omega

/-! ### Lower bound Case 1: odd `t` (cyclic distance coloring) -/

private def cyclicDist (m : ℕ) (u v : Fin m) : ℕ :=
  min ((u.val + m - v.val) % m) (m - (u.val + m - v.val) % m)

private theorem cyclicDist_symm {m : ℕ} (u v : Fin m) (huv : u ≠ v) :
    cyclicDist m u v = cyclicDist m v u := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  unfold cyclicDist
  have hsum : (u.val + m - v.val) % m + (v.val + m - u.val) % m = m := by
    by_cases h : v.val < u.val
    · have h1 : (u.val + m - v.val) % m = u.val - v.val := by
        have : u.val + m - v.val = (u.val - v.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (v.val + m - u.val) % m = v.val + m - u.val :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (u.val + m - v.val) % m = u.val + m - v.val :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (v.val + m - u.val) % m = v.val - u.val := by
        have : v.val + m - u.val = (v.val - u.val) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have h1 : m - (u.val + m - v.val) % m = (v.val + m - u.val) % m := by omega
  have h2 : m - (v.val + m - u.val) % m = (u.val + m - v.val) % m := by omega
  rw [h1, h2, Nat.min_comm]

private theorem cyclicDist_pos {m : ℕ} (u v : Fin m) (huv : u ≠ v) :
    1 ≤ cyclicDist m u v := by
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  unfold cyclicDist
  have hd_pos : 1 ≤ (u.val + m - v.val) % m := by
    by_cases h : v.val < u.val
    · have : u.val + m - v.val = (u.val - v.val) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hd_lt : (u.val + m - v.val) % m < m := Nat.mod_lt _ (by omega)
  exact le_min hd_pos (by omega)

private theorem cyclicDist_le_half {m K : ℕ} (hm : m = 2 * K + 1) (u v : Fin m) :
    cyclicDist m u v ≤ K := by
  unfold cyclicDist
  by_cases h : (u.val + m - v.val) % m ≤ K
  · exact Nat.min_le_left _ _ |>.trans h
  · exact Nat.min_le_right _ _ |>.trans (by omega)

private theorem hasAvoidingColoring_star_odd {k r : ℕ} (hk : 1 ≤ k) :
    HasAvoidingColoring k 1 (2 * r + 1) (2 * k * r + 1) := by
  by_cases hr : r = 0
  · subst hr
    simp only [mul_zero, zero_add]
    let i₀ : Fin k := ⟨0, hk⟩
    refine ⟨mkTopEdgeLabeling (fun _ _ => i₀) (fun _ _ _ => rfl), fun i hCopy => ?_⟩
    rw [completeBipartiteGraph_one_isContained_iff] at hCopy
    obtain ⟨u, hu⟩ := hCopy
    have hdeg0 :
        ((mkTopEdgeLabeling (fun (_ _ : Fin 1) => i₀) (fun _ _ _ => rfl)).labelGraph i).degree u = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, mkTopEdgeLabeling_labelGraph_adj] at hw
      exact hw.1 (Subsingleton.elim u w)
    omega
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr
    set m := 2 * k * r + 1 with hm_def
    have hm_pos : 0 < m := by omega
    have hm_half : m = 2 * (k * r) + 1 := by
      rw [hm_def, Nat.mul_assoc]
    let c : Fin m → Fin m → Fin k := fun u v =>
      if huv : u = v then ⟨0, hk⟩
      else
        ⟨(cyclicDist m u v - 1) / r, by
          have h1 : 1 ≤ cyclicDist m u v := cyclicDist_pos u v huv
          have h2 : cyclicDist m u v ≤ k * r := cyclicDist_le_half hm_half u v
          have hcomm : r * k = k * r := Nat.mul_comm r k
          exact Nat.div_lt_of_lt_mul (by omega)⟩
    have hc : ∀ u v : Fin m, u ≠ v → c u v = c v u := by
      intro u v huv
      have hvu : v ≠ u := huv.symm
      simp only [c, huv, hvu, ↓reduceDIte]
      congr 1
      rw [cyclicDist_symm u v huv]
    refine ⟨mkTopEdgeLabeling c hc, fun i hCopy => ?_⟩
    rw [completeBipartiteGraph_one_isContained_iff] at hCopy
    obtain ⟨u, hu⟩ := hCopy
    let S₁ : Finset (Fin m) :=
      (Finset.range r).image fun j => ⟨(u.val + (i.val * r + j + 1)) % m, Nat.mod_lt _ hm_pos⟩
    let S₂ : Finset (Fin m) :=
      (Finset.range r).image fun j => ⟨(u.val + m - (i.val * r + j + 1)) % m, Nat.mod_lt _ hm_pos⟩
    have hSub : ((mkTopEdgeLabeling c hc).labelGraph i).neighborFinset u ⊆ S₁ ∪ S₂ := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset, mkTopEdgeLabeling_labelGraph_adj] at hv
      obtain ⟨huv, hcol⟩ := hv
      simp only [c, huv, ↓reduceDIte] at hcol
      have hdiv : (cyclicDist m u v - 1) / r = i.val := congrArg Fin.val hcol
      have hpos : 1 ≤ cyclicDist m u v := cyclicDist_pos u v huv
      have hle : cyclicDist m u v ≤ k * r := cyclicDist_le_half hm_half u v
      set δ := cyclicDist m u v
      let j := (δ - 1) % r
      have hj_lt : j < r := Nat.mod_lt _ hr_pos
      have hδ_eq : δ = i.val * r + j + 1 := by
        have hdm := Nat.div_add_mod (δ - 1) r
        rw [hdiv] at hdm
        have : r * i.val = i.val * r := Nat.mul_comm r i.val
        omega
      have hδ_lt_m : δ < m := by omega
      set d := (u.val + m - v.val) % m
      have hd_lt : d < m := Nat.mod_lt _ hm_pos
      have hd_cases : d = δ ∨ m - d = δ := by
        have hmin : min d (m - d) = δ := rfl
        rcases le_total d (m - d) with h | h
        · left; simpa [Nat.min_eq_left h] using hmin
        · right; simpa [Nat.min_eq_right h] using hmin
      have hv_lt : v.val < m := v.isLt
      have hu_lt : u.val < m := u.isLt
      rw [Finset.mem_union]
      rcases hd_cases with hd_eq | hmd_eq
      · right
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, Fin.ext ?_⟩
        dsimp only
        rw [← hδ_eq]
        by_cases hvu : v.val < u.val
        · have hd' : d = u.val - v.val := by
            have : u.val + m - v.val = (u.val - v.val) + m := by omega
            dsimp only [d]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have : u.val + m - δ = v.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
        · have hd' : d = u.val + m - v.val := Nat.mod_eq_of_lt (by omega)
          have : u.val + m - δ = v.val := by omega
          rw [this, Nat.mod_eq_of_lt hv_lt]
      · left
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, Fin.ext ?_⟩
        dsimp only
        rw [← hδ_eq]
        by_cases hvu : v.val < u.val
        · have hd' : d = u.val - v.val := by
            have : u.val + m - v.val = (u.val - v.val) + m := by omega
            dsimp only [d]; rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have : u.val + δ = v.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
        · have hd' : d = u.val + m - v.val := Nat.mod_eq_of_lt (by omega)
          have : u.val + δ = v.val := by omega
          rw [this, Nat.mod_eq_of_lt hv_lt]
    have hCard : ((mkTopEdgeLabeling c hc).labelGraph i).degree u ≤ 2 * r := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc
        (((mkTopEdgeLabeling c hc).labelGraph i).neighborFinset u).card
            ≤ (S₁ ∪ S₂).card := Finset.card_le_card hSub
        _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
        _ ≤ (Finset.range r).card + (Finset.range r).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * r := by simp [two_mul]
    omega

/-! ### Lower bound Case 2: even `t` (canonical 1-factorization of `K_{2N}`) -/

private theorem add_mod_eq_imp {p x y₁ y₂ : ℕ} (hx : x < p) (hy₁ : y₁ < p) (hy₂ : y₂ < p)
    (h : (x + y₁) % p = (x + y₂) % p) : y₁ = y₂ := by
  have h1 : (x + y₁) % p = if x + y₁ < p then x + y₁ else x + y₁ - p := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (x + y₂) % p = if x + y₂ < p then x + y₂ else x + y₂ - p := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

private theorem two_mul_mod_eq_imp {p x₁ x₂ : ℕ} (hodd : p % 2 = 1)
    (hx₁ : x₁ < p) (hx₂ : x₂ < p) (h : (2 * x₁) % p = (2 * x₂) % p) : x₁ = x₂ := by
  have h1 : (2 * x₁) % p = if 2 * x₁ < p then 2 * x₁ else 2 * x₁ - p := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (2 * x₂) % p = if 2 * x₂ < p then 2 * x₂ else 2 * x₂ - p := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

private def matchColor {p : ℕ} (hp : 0 < p) : Option (Fin p) → Option (Fin p) → Fin p
  | some x, some y => ⟨(x.val + y.val) % p, Nat.mod_lt _ hp⟩
  | none, some x => ⟨(2 * x.val) % p, Nat.mod_lt _ hp⟩
  | some x, none => ⟨(2 * x.val) % p, Nat.mod_lt _ hp⟩
  | none, none => ⟨0, hp⟩

private theorem matchColor_symm {p : ℕ} (hp : 0 < p) (u v : Option (Fin p)) :
    matchColor hp u v = matchColor hp v u := by
  cases u <;> cases v <;> simp [matchColor, Nat.add_comm]

/-- For odd `p`, each color class of `matchColor` is a matching (every vertex has at most one
incident edge of any given color). -/
private theorem matchColor_inj_right {p : ℕ} (hp : 0 < p) (hodd : p % 2 = 1)
    {u v₁ v₂ : Option (Fin p)} (h1 : u ≠ v₁) (h2 : u ≠ v₂)
    (heq : matchColor hp u v₁ = matchColor hp u v₂) : v₁ = v₂ := by
  have hval := congrArg Fin.val heq
  cases u with
  | none =>
    cases v₁ with
    | none => exact absurd rfl h1
    | some x₁ =>
      cases v₂ with
      | none => exact absurd rfl h2
      | some x₂ =>
        simp only [matchColor] at hval
        exact congrArg some (Fin.ext (two_mul_mod_eq_imp hodd x₁.isLt x₂.isLt hval))
  | some x =>
    cases v₁ with
    | none =>
      cases v₂ with
      | none => rfl
      | some y =>
        simp only [matchColor] at hval
        have h2x : 2 * x.val = x.val + x.val := by omega
        rw [h2x] at hval
        have hxy : x.val = y.val := add_mod_eq_imp x.isLt x.isLt y.isLt hval
        exact absurd (congrArg some (Fin.ext hxy)) h2
    | some y₁ =>
      cases v₂ with
      | none =>
        simp only [matchColor] at hval
        have h2x : 2 * x.val = x.val + x.val := by omega
        rw [h2x] at hval
        have hxy : y₁.val = x.val := add_mod_eq_imp x.isLt y₁.isLt x.isLt hval
        exact absurd (congrArg some (Fin.ext hxy.symm)) h1
      | some y₂ =>
        simp only [matchColor] at hval
        exact congrArg some (Fin.ext (add_mod_eq_imp x.isLt y₁.isLt y₂.isLt hval))

private theorem hasAvoidingColoring_star_of_oneFactor {k t p : ℕ}
    (ht : 2 ≤ t) (hp : 0 < p) (hodd : p % 2 = 1) (hle : p ≤ k * (t - 1)) :
    HasAvoidingColoring k 1 t (p + 1) := by
  have ht1 : 0 < t - 1 := by omega
  let c : Option (Fin p) → Option (Fin p) → Fin k := fun u v =>
    ⟨(matchColor hp u v).val / (t - 1),
      Nat.div_lt_of_lt_mul (by
        have hlt : (matchColor hp u v).val < p := (matchColor hp u v).isLt
        have hcomm : (t - 1) * k = k * (t - 1) := Nat.mul_comm _ _
        omega)⟩
  have hc : ∀ u v : Option (Fin p), u ≠ v → c u v = c v u := by
    intro u v _
    simp only [c, matchColor_symm]
  have hcardV : Fintype.card (Option (Fin p)) = p + 1 := by simp
  have hcardK : Fintype.card (Fin k) = k := Fintype.card_fin k
  refine hasAvoidingColoring_of_symm_fn hcardV hcardK c hc fun i hCopy => ?_
  rw [completeBipartiteGraph_one_isContained_iff] at hCopy
  obtain ⟨u, hu⟩ := hCopy
  let N := ((mkTopEdgeLabeling c hc).labelGraph i).neighborFinset u
  have hInj : Set.InjOn (fun v => (matchColor hp u v).val % (t - 1)) (N : Set (Option (Fin p))) := by
    intro v₁ hv₁ v₂ hv₂ hmod
    dsimp only at hmod
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, mkTopEdgeLabeling_labelGraph_adj] at hv₁ hv₂
    have hdiv₁ : (matchColor hp u v₁).val / (t - 1) = i.val := congrArg Fin.val hv₁.2
    have hdiv₂ : (matchColor hp u v₂).val / (t - 1) = i.val := congrArg Fin.val hv₂.2
    have hm1 := Nat.div_add_mod (matchColor hp u v₁).val (t - 1)
    have hm2 := Nat.div_add_mod (matchColor hp u v₂).val (t - 1)
    rw [hdiv₁] at hm1
    rw [hdiv₂] at hm2
    have hmc : matchColor hp u v₁ = matchColor hp u v₂ := Fin.ext (by omega)
    exact matchColor_inj_right hp hodd hv₁.1 hv₂.1 hmc
  have hMaps : Set.MapsTo (fun v => (matchColor hp u v).val % (t - 1))
      (N : Set (Option (Fin p))) (Finset.range (t - 1) : Set ℕ) := by
    intro v _
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ ht1))
  have hCard : N.card ≤ t - 1 := by
    have h := Finset.card_le_card_of_injOn (fun v => (matchColor hp u v).val % (t - 1)) hMaps hInj
    simpa [Finset.card_range] using h
  have hDeg : N.card = ((mkTopEdgeLabeling c hc).labelGraph i).degree u :=
    SimpleGraph.card_neighborFinset_eq_degree _ _
  omega

/-! ### Full Burr–Roberts Theorem -/

/-- Lower bound for Burr–Roberts: there exists a `K_{1,t}`-free `k`-coloring of
`K_{burrRoberts k t - 1}` for all `k ≥ 1, t ≥ 1`. -/
theorem hasAvoidingColoring_burrRoberts_pred {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    HasAvoidingColoring k 1 t (burrRoberts k t - 1) := by
  by_cases hte : Even t
  · obtain ⟨b, hb⟩ := hte
    have ht2 : 2 ≤ t := by omega
    by_cases hke : Even k
    · have hte' : Even t := ⟨b, hb⟩
      have hm : burrRoberts k t - 1 = k * (t - 1) := by
        simp [burrRoberts, hke, hte']
      rw [hm]
      obtain ⟨a, ha⟩ := hke
      have hk2 : 2 ≤ k := by omega
      have hge2 : 2 ≤ k * (t - 1) := by
        calc
          2 = 2 * 1 := (Nat.mul_one 2).symm
          _ ≤ k * (t - 1) := Nat.mul_le_mul hk2 (by omega)
      have hp : 0 < k * (t - 1) - 1 := by omega
      have hodd : (k * (t - 1) - 1) % 2 = 1 := by
        have hk_mod : k % 2 = 0 := by omega
        have hmul_mod : (k * (t - 1)) % 2 = 0 := by rw [Nat.mul_mod, hk_mod]; simp
        omega
      have hEq : (k * (t - 1) - 1) + 1 = k * (t - 1) := by omega
      rw [← hEq]
      exact hasAvoidingColoring_star_of_oneFactor ht2 hp hodd (by omega)
    · have hm : burrRoberts k t - 1 = k * (t - 1) + 1 := by
        simp [burrRoberts, hke]
      rw [hm]
      have hk_odd : k % 2 = 1 := by
        by_contra h
        apply hke
        exact ⟨k / 2, by omega⟩
      have hp : 0 < k * (t - 1) := Nat.mul_pos hk (by omega)
      have hodd : (k * (t - 1)) % 2 = 1 := by
        have ht1_odd : (t - 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, hk_odd, ht1_odd]
      exact hasAvoidingColoring_star_of_oneFactor ht2 hp hodd le_rfl
  · have hodd_t : t % 2 = 1 := by
      by_contra h
      apply hte
      exact ⟨t / 2, by omega⟩
    let r := t / 2
    have ht_eq : t = 2 * r + 1 := by omega
    have hm : burrRoberts k t - 1 = 2 * k * r + 1 := by
      have h1 : burrRoberts k t = k * (t - 1) + 2 := by simp [burrRoberts, hte]
      have hsub : t - 1 = 2 * r := by omega
      have h2 : k * (2 * r) = 2 * k * r := by
        rw [← Nat.mul_assoc, Nat.mul_comm k 2]
      rw [h1, hsub, h2]
      omega
    rw [hm, ht_eq]
    exact hasAvoidingColoring_star_odd hk

/-- **Burr–Roberts Theorem (1973):** For all `k ≥ 1` and `t ≥ 1`,
`R_k(K_{1,t}) = k(t - 1) + 1` if `k` and `t` are both even, and `k(t - 1) + 2` otherwise. -/
theorem isBipartiteRamsey_star {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) :
    IsBipartiteRamsey k 1 t (burrRoberts k t) :=
  (isBipartiteRamsey_iff_ramseyProp_and_avoiding_pred (one_le_burrRoberts k t)).mpr
    ⟨ramseyProp_burrRoberts hk ht, hasAvoidingColoring_burrRoberts_pred hk ht⟩

/-- Symmetric form of Burr–Roberts for `K_{s,1}`. -/
theorem isBipartiteRamsey_star_right {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    IsBipartiteRamsey k s 1 (burrRoberts k s) :=
  (isBipartiteRamsey_symm k s 1 (burrRoberts k s)).mpr (isBipartiteRamsey_star hk hs)

end Erdos558
