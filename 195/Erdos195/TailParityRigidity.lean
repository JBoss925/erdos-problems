module

public import Erdos195.Obstructions
public import Erdos195.StrongSolidDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

private theorem threeAPFree_ray_either_parity {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn U R) {K : ℤ} (hray : ∀ z : ℤ, K ≤ z → z ∈ U) :
    (∀ e o : ℤ, K ≤ e → K ≤ o → K ≤ 2 * o - e → e % 2 = 0 → o % 2 ≠ 0 → R e o) ∨
    (∀ e o : ℤ, K ≤ e → K ≤ o → K ≤ 2 * e - o → e % 2 = 0 → o % 2 ≠ 0 → R o e) := by
  have hlock : ∀ x : ℤ, K ≤ x → (R x (x + 1) ↔ R (x + 2) (x + 3)) := fun x hx => by
    constructor
    · exact (threeAPFree_adjacent_parity_lock hR (by omega : (1 : ℤ) ≠ 0)
        (hray _ hx) (hray _ (by omega)) (hray _ (by omega)) (hray _ (by omega))).1
    · intro h23
      rcases hR.trichot x (hray _ hx) (x + 1) (hray _ (by omega)) with heq | hlt | hgt
      · omega
      · exact hlt
      · exfalso
        have h32 := (threeAPFree_adjacent_parity_lock hR (by omega : (1 : ℤ) ≠ 0)
          (hray _ hx) (hray _ (by omega)) (hray _ (by omega)) (hray _ (by omega))).2 hgt
        exact hR.irrefl _ (hray _ (by omega))
          (hR.trans _ (hray _ (by omega)) _ (hray _ (by omega)) _ (hray _ (by omega)) h23 h32)
  let K₀ : ℤ := if K % 2 = 0 then K else K + 1
  have hK₀_ge : K ≤ K₀ := by unfold K₀; split_ifs <;> omega
  have hK₀_le : K₀ ≤ K + 1 := by unfold K₀; split_ifs <;> omega
  have hK₀_ev : K₀ % 2 = 0 := by unfold K₀; split_ifs <;> omega
  have hstep_nat : ∀ t : ℕ, R K₀ (K₀ + 1) ↔ R (K₀ + 2 * (t : ℤ)) (K₀ + 2 * (t : ℤ) + 1) := by
    intro t
    induction t with
    | zero => simp
    | succ m ih =>
      have e1 : K₀ + 2 * ((m + 1 : ℕ) : ℤ) = (K₀ + 2 * (m : ℤ)) + 2 := by push_cast; ring
      have e2 : K₀ + 2 * ((m + 1 : ℕ) : ℤ) + 1 = (K₀ + 2 * (m : ℤ)) + 3 := by push_cast; ring
      rw [e2, e1, ← hlock (K₀ + 2 * (m : ℤ)) (by omega)]
      exact ih
  rcases hR.trichot K₀ (hray _ hK₀_ge) (K₀ + 1) (hray _ (by omega)) with heq | hlt | hgt
  · omega
  · left
    have heo : ∀ x : ℤ, K ≤ x → x % 2 = 0 → R x (x + 1) := by
      intro x hx hx_ev
      have hx_ge : K₀ ≤ x := by dsimp only [K₀]; split_ifs <;> omega
      have hx_eq : x = K₀ + 2 * (((x - K₀) / 2).toNat : ℤ) := by omega
      rw [hx_eq]
      exact (hstep_nat ((x - K₀) / 2).toNat).mp hlt
    exact threeAPFree_ray_parity_separation hR hray heo
  · right
    have hoe : ∀ x : ℤ, K ≤ x → x % 2 = 0 → R (x + 1) x := by
      intro x hx hx_ev
      have hx_ge : K₀ ≤ x := by dsimp only [K₀]; split_ifs <;> omega
      have hx_eq : x = K₀ + 2 * (((x - K₀) / 2).toNat : ℤ) := by omega
      rcases hR.trichot x (hray _ hx) (x + 1) (hray _ (by omega)) with heq | h1 | h2
      · omega
      · exfalso
        rw [hx_eq] at h1
        have hlt' := (hstep_nat ((x - K₀) / 2).toNat).mpr h1
        exact hR.irrefl _ (hray _ hK₀_ge)
          (hR.trans _ (hray _ hK₀_ge) _ (hray _ (by omega)) _ (hray _ hK₀_ge) hlt' hgt)
      · exact h2
    have hR' : ThreeAPFreeOrderOn {z : ℤ | z - 1 ∈ U} (fun x y => R (x - 1) (y - 1)) :=
      { irrefl := fun x hx => hR.irrefl (x - 1) hx
        trans := fun x hx y hy z hz h1 h2 => hR.trans (x - 1) hx (y - 1) hy (z - 1) hz h1 h2
        trichot := fun x hx y hy => by
          rcases hR.trichot (x - 1) hx (y - 1) hy with h | h | h
          · left; omega
          · right; left; exact h
          · right; right; exact h
        no_3AP := fun a d hd h0 h1 h2 ⟨h12, h23⟩ => by
          have e1 : (a - 1) + d = a + d - 1 := by ring
          have e2 : (a - 1) + 2 * d = a + 2 * d - 1 := by ring
          exact hR.no_3AP (a - 1) d hd h0 (e1.symm ▸ h1) (e2.symm ▸ h2)
            ⟨e1.symm ▸ h12, by rw [e1, e2]; exact h23⟩ }
    have heo' : ∀ x : ℤ, K + 1 ≤ x → x % 2 = 0 → R (x - 1) ((x + 1) - 1) := by
      intro x hx hx_ev
      by_cases hx2 : K + 2 ≤ x
      · have h1 := hoe (x - 2) (by omega) (by omega)
        have h1' : R (x - 1) (x - 2) := by simpa [show x - 2 + 1 = x - 1 by ring] using h1
        rcases hR.trichot (x - 1) (hray _ (by omega)) x (hray _ (by omega)) with h | h | h
        · omega
        · simpa [add_sub_cancel_right] using h
        · exfalso
          have e1 : x + (-1) = x - 1 := by ring
          have e2 : x + 2 * (-1) = x - 2 := by ring
          exact hR.no_3AP x (-1) (by omega) (hray _ (by omega))
            (e1.symm ▸ hray _ (by omega)) (e2.symm ▸ hray _ (by omega))
            ⟨e1.symm ▸ h, by rw [e1, e2]; exact h1'⟩
      · have h1 := hoe x (by omega) hx_ev
        have h2 : R (x + 1) (x + 2) := by
          rcases hR.trichot (x + 1) (hray _ (by omega)) (x + 2) (hray _ (by omega)) with h | h | h
          · omega
          · exact h
          · exfalso
            have e1 : (x + 2) + (-1) = x + 1 := by ring
            have e2 : (x + 2) + 2 * (-1) = x := by ring
            exact hR.no_3AP (x + 2) (-1) (by omega) (hray _ (by omega))
              (e1.symm ▸ hray _ (by omega)) (e2.symm ▸ hray _ (by omega))
              ⟨e1.symm ▸ h, by rw [e1, e2]; exact h1⟩
        have h3 : R (x - 1) x := by
          have hl := hlock (x - 1) (by omega)
          have e1 : x - 1 + 1 = x := by ring
          have e2 : x - 1 + 2 = x + 1 := by ring
          have e3 : x - 1 + 3 = x + 2 := by ring
          rw [e1, e2, e3] at hl
          exact hl.mpr h2
        simpa [add_sub_cancel_right] using h3
    intro e o he ho h2eo he_ev ho_odd
    have hsep := threeAPFree_ray_parity_separation hR'
      (fun z hz => hray (z - 1) (by omega)) heo'
      (o + 1) (e + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa using hsep

/-- Any 3-AP-free strict linear order on `(-∞, -K] ∪ [K, ∞)` (`K ≥ 0`) must
agree in parity orientation on both rays simultaneously. -/
theorem threeAPFree_two_ray_parity_lock {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn U R) {K : ℤ} (hK : 0 ≤ K)
    (hpos : ∀ z : ℤ, K ≤ z → z ∈ U) (hneg : ∀ z : ℤ, z ≤ -K → z ∈ U) :
    ((∀ e o : ℤ, K ≤ e → K ≤ o → K ≤ 2 * o - e → e % 2 = 0 → o % 2 ≠ 0 → R e o) ∧
     (∀ e o : ℤ, e ≤ -K → o ≤ -K → 2 * o - e ≤ -K → e % 2 = 0 → o % 2 ≠ 0 → R e o)) ∨
    ((∀ e o : ℤ, K ≤ e → K ≤ o → K ≤ 2 * e - o → e % 2 = 0 → o % 2 ≠ 0 → R o e) ∧
     (∀ e o : ℤ, e ≤ -K → o ≤ -K → 2 * e - o ≤ -K → e % 2 = 0 → o % 2 ≠ 0 → R o e)) := by
  have hpos_dir := threeAPFree_ray_either_parity hR hpos
  have hR_neg : ThreeAPFreeOrderOn {z : ℤ | -z ∈ U} (fun x y => R (-x) (-y)) :=
    { irrefl := fun x hx => hR.irrefl (-x) hx
      trans := fun x hx y hy z hz h1 h2 => hR.trans (-x) hx (-y) hy (-z) hz h1 h2
      trichot := fun x hx y hy => by
        rcases hR.trichot (-x) hx (-y) hy with h | h | h
        · left; omega
        · right; left; exact h
        · right; right; exact h
      no_3AP := fun a d hd h0 h1 h2 ⟨h12, h23⟩ => by
        have e1 : (-a) + (-d) = -(a + d) := by ring
        have e2 : (-a) + 2 * (-d) = -(a + 2 * d) := by ring
        exact hR.no_3AP (-a) (-d) (by omega) h0 (e1.symm ▸ h1) (e2.symm ▸ h2)
          ⟨e1.symm ▸ h12, by rw [e1, e2]; exact h23⟩ }
  have hneg_dir :
      (∀ e o : ℤ, e ≤ -K → o ≤ -K → 2 * o - e ≤ -K → e % 2 = 0 → o % 2 ≠ 0 → R e o) ∨
      (∀ e o : ℤ, e ≤ -K → o ≤ -K → 2 * e - o ≤ -K → e % 2 = 0 → o % 2 ≠ 0 → R o e) := by
    rcases threeAPFree_ray_either_parity hR_neg (K := K) (fun z hz => hneg (-z) (by omega)) with h | h
    · left
      intro e o he ho h2oe he_ev ho_odd
      simpa using h (-e) (-o) (by omega) (by omega) (by omega) (by omega) (by omega)
    · right
      intro e o he ho h2eo he_ev ho_odd
      simpa using h (-e) (-o) (by omega) (by omega) (by omega) (by omega) (by omega)
  let K₀ : ℤ := if K % 2 = 0 then K else K + 1
  have hK₀ : K ≤ K₀ ∧ K₀ % 2 = 0 := by unfold K₀; split_ifs <;> omega
  rcases hpos_dir with hp | hp <;> rcases hneg_dir with hn | hn
  · exact Or.inl ⟨hp, hn⟩
  · exfalso
    have h1 : R K₀ (3 * K₀ + 1) := hp K₀ (3 * K₀ + 1) (by omega) (by omega) (by omega)
      hK₀.2 (by omega)
    have h2 : R K₀ (-K₀ - 1) := by
      rcases hR.trichot (-K₀ - 1) (hneg _ (by omega)) K₀ (hpos _ (by omega)) with h | h | h
      · omega
      · exfalso
        have e1 : (-K₀ - 1) + (2 * K₀ + 1) = K₀ := by ring
        have e2 : (-K₀ - 1) + 2 * (2 * K₀ + 1) = 3 * K₀ + 1 := by ring
        exact hR.no_3AP (-K₀ - 1) (2 * K₀ + 1) (by omega)
          (hneg _ (by omega)) (e1.symm ▸ hpos _ (by omega)) (e2.symm ▸ hpos _ (by omega))
          ⟨e1.symm ▸ h, by rw [e1, e2]; exact h1⟩
      · exact h
    have h3 : R (-K₀ - 1) (-3 * K₀ - 2) :=
      hn (-3 * K₀ - 2) (-K₀ - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e1 : K₀ + (-(2 * K₀ + 1)) = -K₀ - 1 := by ring
    have e2 : K₀ + 2 * (-(2 * K₀ + 1)) = -3 * K₀ - 2 := by ring
    exact hR.no_3AP K₀ (-(2 * K₀ + 1)) (by omega)
      (hpos _ (by omega)) (e1.symm ▸ hneg _ (by omega)) (e2.symm ▸ hneg _ (by omega))
      ⟨e1.symm ▸ h2, by rw [e1, e2]; exact h3⟩
  · exfalso
    have h1 : R (K₀ + 1) (3 * K₀ + 2) := hp (3 * K₀ + 2) (K₀ + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    have h2 : R (K₀ + 1) (-K₀) := by
      rcases hR.trichot (-K₀) (hneg _ (by omega)) (K₀ + 1) (hpos _ (by omega)) with h | h | h
      · omega
      · exfalso
        have e1 : (-K₀) + (2 * K₀ + 1) = K₀ + 1 := by ring
        have e2 : (-K₀) + 2 * (2 * K₀ + 1) = 3 * K₀ + 2 := by ring
        exact hR.no_3AP (-K₀) (2 * K₀ + 1) (by omega)
          (hneg _ (by omega)) (e1.symm ▸ hpos _ (by omega)) (e2.symm ▸ hpos _ (by omega))
          ⟨e1.symm ▸ h, by rw [e1, e2]; exact h1⟩
      · exact h
    have h3 : R (-K₀) (-3 * K₀ - 1) :=
      hn (-K₀) (-3 * K₀ - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e1 : (K₀ + 1) + (-(2 * K₀ + 1)) = -K₀ := by ring
    have e2 : (K₀ + 1) + 2 * (-(2 * K₀ + 1)) = -3 * K₀ - 1 := by ring
    exact hR.no_3AP (K₀ + 1) (-(2 * K₀ + 1)) (by omega)
      (hpos _ (by omega)) (e1.symm ▸ hneg _ (by omega)) (e2.symm ▸ hneg _ (by omega))
      ⟨e1.symm ▸ h2, by rw [e1, e2]; exact h3⟩
  · exact Or.inr ⟨hp, hn⟩

/-- If a prefix `P_n` covering `[-2, 2]` admits a compatible 3-AP-free tail
order on `U_n`, then either every large odd prefix element satisfies
`2|y| + 2 ≤ M`, or every large even prefix element satisfies `2|y| + 1 ≤ M`. -/
theorem threeAPFree_tail_forced_parity_dominance {f : ℕ ≃ ℤ} {n : ℕ}
    (_hn : rankGrowth f 2 < n)
    {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn {z : ℤ | inUnplaced f n z} R)
    (hcompat : ∀ y x : ℤ, ForcedEdge f n y x → R y x) :
    let M : ℤ := ((Finset.range n).sup (fun i => (f i).natAbs) : ℕ)
    let M₀ : ℤ := ((Finset.range (rankGrowth f 2 + 1)).sup (fun i => (f i).natAbs) : ℕ)
    (∀ y : ℤ, f.symm y < n → y % 2 ≠ 0 → 2 * |y| + 2 ≤ M ∨ |y| ≤ M₀) ∨
    (∀ y : ℤ, f.symm y < n → y % 2 = 0 → 2 * |y| + 1 ≤ M ∨ |y| ≤ M₀) := by
  dsimp only
  let M : ℤ := ((Finset.range n).sup (fun i => (f i).natAbs) : ℕ)
  let M₀ : ℤ := ((Finset.range (rankGrowth f 2 + 1)).sup (fun i => (f i).natAbs) : ℕ)
  have hunplaced (z : ℤ) (hz : M < |z|) : inUnplaced f n z := by
    by_contra hlt
    have hlt' : f.symm z < n := by unfold inUnplaced at hlt; omega
    have hmax : (f (f.symm z)).natAbs ≤ (Finset.range n).sup (fun i => (f i).natAbs) :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr hlt')
    rw [f.apply_symm_apply] at hmax
    have : |z| ≤ M := by
      change |z| ≤ ((Finset.range n).sup (fun i => (f i).natAbs) : ℕ)
      rw [← Int.natCast_natAbs]; exact_mod_cast hmax
    omega
  have hafter (y a : ℤ) (hy : M₀ < |y|) (ha : |a| ≤ 2) : f.symm a < f.symm y := by
    have hrank_a : f.symm a ≤ rankGrowth f 2 := le_rankGrowth_of_mem_Icc f (abs_le.mp ha)
    have hrank_y : rankGrowth f 2 < f.symm y := by
      by_contra! hle
      have hmax : (f (f.symm y)).natAbs ≤
          (Finset.range (rankGrowth f 2 + 1)).sup (fun i => (f i).natAbs) :=
        Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
      rw [f.apply_symm_apply] at hmax
      have : |y| ≤ M₀ := by
        change |y| ≤ ((Finset.range (rankGrowth f 2 + 1)).sup (fun i => (f i).natAbs) : ℕ)
        rw [← Int.natCast_natAbs]; exact_mod_cast hmax
      omega
    exact lt_of_le_of_lt hrank_a hrank_y
  have hlock := threeAPFree_two_ray_parity_lock hR (K := M + 1) (by omega)
    (fun z hz => hunplaced z (by rw [abs_of_pos (by omega)]; omega))
    (fun z hz => hunplaced z (by rw [abs_of_neg (by omega)]; omega))
  rcases hlock with ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
  · left
    intro y hyn hy_odd
    by_contra! hbad
    obtain ⟨hMlt, hM0lt⟩ := hbad
    by_cases hy0 : 0 ≤ y
    · rw [abs_of_nonneg hy0] at hMlt
      let c := 2 * y + 2
      let d := 3 * y + 4
      have hce : inUnplaced f n c := hunplaced c (by rw [abs_of_pos (by omega)]; omega)
      have hde : inUnplaced f n d := hunplaced d (by rw [abs_of_pos (by omega)]; omega)
      have hfor : R d c := hcompat d c ⟨hde, hce, -2, y, hafter y (-2) hM0lt (by decide), hyn,
        by unfold d; ring, by unfold c; ring⟩
      have hsep : R c d := hpos c d (by omega) (by omega) (by omega) (by omega) (by omega)
      exact hR.irrefl c hce (hR.trans c hce d hde c hce hsep hfor)
    · push Not at hy0
      rw [abs_of_neg hy0] at hMlt
      let c := 2 * y - 2
      let d := 3 * y - 4
      have hce : inUnplaced f n c := hunplaced c (by rw [abs_of_neg (by omega)]; omega)
      have hde : inUnplaced f n d := hunplaced d (by rw [abs_of_neg (by omega)]; omega)
      have hfor : R d c := hcompat d c ⟨hde, hce, 2, y, hafter y 2 hM0lt (by decide), hyn,
        by unfold d; ring, by unfold c; ring⟩
      have hsep : R c d := hneg c d (by omega) (by omega) (by omega) (by omega) (by omega)
      exact hR.irrefl c hce (hR.trans c hce d hde c hce hsep hfor)
  · right
    intro y hyn hy_ev
    by_contra! hbad
    obtain ⟨hMlt, hM0lt⟩ := hbad
    by_cases hy0 : 0 ≤ y
    · rw [abs_of_nonneg hy0] at hMlt
      let c := 2 * y + 1
      let d := 3 * y + 2
      have hce : inUnplaced f n c := hunplaced c (by rw [abs_of_pos (by omega)]; omega)
      have hde : inUnplaced f n d := hunplaced d (by rw [abs_of_pos (by omega)]; omega)
      have hfor : R d c := hcompat d c ⟨hde, hce, -1, y, hafter y (-1) hM0lt (by decide), hyn,
        by unfold d; ring, by unfold c; ring⟩
      have hsep : R c d := hpos d c (by omega) (by omega) (by omega) (by omega) (by omega)
      exact hR.irrefl c hce (hR.trans c hce d hde c hce hsep hfor)
    · push Not at hy0
      rw [abs_of_neg hy0] at hMlt
      let c := 2 * y - 1
      let d := 3 * y - 2
      have hce : inUnplaced f n c := hunplaced c (by rw [abs_of_neg (by omega)]; omega)
      have hde : inUnplaced f n d := hunplaced d (by rw [abs_of_neg (by omega)]; omega)
      have hfor : R d c := hcompat d c ⟨hde, hce, 1, y, hafter y 1 hM0lt (by decide), hyn,
        by unfold d; ring, by unfold c; ring⟩
      have hsep : R c d := hneg d c (by omega) (by omega) (by omega) (by omega) (by omega)
      exact hR.irrefl c hce (hR.trans c hce d hde c hce hsep hfor)

/-- No prefix covering `[-r, r]` with maximum magnitude `M ≤ 2 * r - 2`
(and `r` large relative to the cover of `[-2, 2]`) admits any compatible
3-AP-free linear completion on `U_n`. -/
theorem no_threeAPFree_tail_of_balanced_cover {f : ℕ ≃ ℤ} {n r : ℕ}
    (hn : rankGrowth f 2 < n)
    (hcover : rankGrowth f r < n)
    (hr : ((Finset.range (rankGrowth f 2 + 1)).sup (fun i => (f i).natAbs) : ℕ) + 2 ≤ r)
    (hM : ((Finset.range n).sup (fun i => (f i).natAbs) : ℕ) ≤ 2 * r - 2)
    {R : ℤ → ℤ → Prop}
    (hR : ThreeAPFreeOrderOn {z : ℤ | inUnplaced f n z} R)
    (hcompat : ∀ y x : ℤ, ForcedEdge f n y x → R y x) : False := by
  have hdom := threeAPFree_tail_forced_parity_dominance hn hR hcompat
  have hr_mem : f.symm (r : ℤ) < n :=
    lt_of_le_of_lt (le_rankGrowth_of_mem_Icc f ⟨by omega, by omega⟩) hcover
  have hrm1_mem : f.symm ((r : ℤ) - 1) < n :=
    lt_of_le_of_lt (le_rankGrowth_of_mem_Icc f ⟨by omega, by omega⟩) hcover
  have hr_abs : |(r : ℤ)| = (r : ℤ) := abs_of_nonneg (by omega)
  have hrm1_abs : |(r : ℤ) - 1| = (r : ℤ) - 1 := abs_of_nonneg (by omega)
  rcases hdom with hodd | heven
  · by_cases hpar : (r : ℤ) % 2 ≠ 0
    · have := hodd (r : ℤ) hr_mem hpar; omega
    · have := hodd ((r : ℤ) - 1) hrm1_mem (by omega); omega
  · by_cases hpar : (r : ℤ) % 2 = 0
    · have := heven (r : ℤ) hr_mem hpar; omega
    · have := heven ((r : ℤ) - 1) hrm1_mem (by omega); omega

private theorem eq_range_of_downward_closed (S : Finset ℕ)
    (hdown : ∀ j k : ℕ, j < k → k ∈ S → j ∈ S) :
    ∀ k : ℕ, k ∈ S ↔ k < S.card := by
  intro k
  constructor
  · intro hk
    have hsub : Finset.range (k + 1) ⊆ S := fun j hj => by
      have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · exact hk
      · exact hdown j k hlt hk
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  · intro hlt
    by_contra hnot
    have hsub : S ⊆ Finset.range k := fun j hj => by
      rw [Finset.mem_range]
      by_contra! hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hnot hj
      · exact hnot (hdown k j hgt hj)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega

/-- In the solid symmetric prefix regime (failure of `WeightedCrossGap P Q`
for any `P/Q < √2`), arbitrarily late symmetric trailing centers `b` have no
compatible 3-AP-free tail order on `U_{f.symm b}`. -/
theorem no_threeAPFree_tail_at_wide_centers {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ T : ℕ, ∃ b : ℤ, b % 2 ≠ a % 2 ∧ (T : ℤ) < |b| ∧
      PrefixSymmetric f a b ∧
      ∀ R : ℤ → ℤ → Prop,
        ThreeAPFreeOrderOn {z : ℤ | inUnplaced f (f.symm b) z} R →
        (∀ y x : ℤ, ForcedEdge f (f.symm b) y x → R y x) → False := by
  classical
  obtain ⟨a, T_p, hT_p, order⟩ := root_parity_precedence hno hQ hPQ miss
  have centers := root_centers_of_order hno hQ hPQ hT_p order
  obtain ⟨a', solid⟩ := strong_solid_prefix hno hQ hPQ miss
  have hP2Q : (P : ℤ) < 2 * Q := by
    have hp2 : (P : ℤ) ^ 2 < 2 * (Q : ℤ) ^ 2 := by exact_mod_cast hPQ
    have hq : (0 : ℤ) < Q := by omega
    have hp : (0 : ℤ) ≤ P := Nat.cast_nonneg P
    nlinarith
  have ha_eq : a' % 2 = a % 2 := by
    by_contra hne
    obtain ⟨b, hb, hTb, _, hball⟩ := solid 3 (T_p.toNat + P + K + 100)
    let z : ℤ := 2 * |b| + (a' % 2)
    have hz_par : z % 2 = a' % 2 := by unfold z; omega
    have hz_abs : |z| = 2 * |b| + (a' % 2) := abs_of_nonneg (by unfold z; omega)
    have hzb : f.symm z < f.symm b := hball z hz_par (by omega)
    have hbz : f.symm b < f.symm z := order z (by omega) (by omega) b (by omega) (by
      have ha'nn : 0 ≤ a' % 2 := Int.emod_nonneg a' (by decide)
      have hKb : (K : ℤ) < |b| := by omega
      have h1 : |b| ≤ (2 * (Q : ℤ) - P) * |b| := le_mul_of_one_le_left (abs_nonneg b) (by omega)
      have h2 : 0 ≤ (Q : ℤ) * (a' % 2) := mul_nonneg (by omega) ha'nn
      rw [hz_abs]
      linarith)
    exact lt_asymm hzb hbz
  let r_a : ℤ := a % 2
  have hra : 0 ≤ r_a ∧ r_a ≤ 1 ∧ r_a % 2 = a % 2 := by unfold r_a; omega
  obtain ⟨g, _, iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno (by decide : (2 : ℤ) ≠ 0) r_a
  let M₀g : ℕ := (Finset.range (rankGrowth g 2 + 1)).sup (fun i => (g i).natAbs)
  refine ⟨a, fun T => ?_⟩
  let T_req : ℕ := max T (max (10 * (T_p + (P : ℤ) + 10)).toNat (10 * M₀g + 100))
  obtain ⟨b, hb', hTb, hsymm', hball⟩ := solid 10 (T_req + 100)
  have hb : b % 2 ≠ a % 2 := by omega
  have hsymm : PrefixSymmetric f a b := fun x hx hxb => hsymm' x (by omega) hxb
  have hTb_T : (T : ℤ) < |b| := by omega
  have hTb_c : 10 * (T_p + (P : ℤ) + 10) < |b| := by omega
  have hTb_M : (10 * M₀g + 100 : ℤ) < |b| := by omega
  have hlead_ball : ∀ x : ℤ, x % 2 = a % 2 → |x| ≤ 10 * |b| + 100 → f.symm x < f.symm b :=
    fun x hx hxb => hball x (by omega) (by omega)
  refine ⟨b, hb, hTb_T, hsymm, fun R hR hcompat => ?_⟩
  -- Build the initial segment of `g` corresponding to leading elements before `b`.
  let S : Finset ℕ := (Finset.range (f.symm b)).filter (fun i => f i % 2 = r_a)
  let T_g : Finset ℕ := S.image (fun i => g.symm ((f i - r_a) / 2))
  let n_g : ℕ := S.card
  have hinj_S : Set.InjOn (fun i : ℕ => g.symm ((f i - r_a) / 2)) (S : Set ℕ) := by
    intro i hi j hj heq
    have hdiv := g.symm.injective heq
    have hip : f i % 2 = r_a := (Finset.mem_filter.mp hi).2
    have hjp : f j % 2 = r_a := (Finset.mem_filter.mp hj).2
    exact f.injective (by omega)
  have hcard_Tg : T_g.card = n_g := Finset.card_image_of_injOn hinj_S
  have hmem_Tg : ∀ k : ℕ, k ∈ T_g ↔ f.symm (2 * g k + r_a) < f.symm b := by
    intro k
    constructor
    · intro hk
      obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp hk
      obtain ⟨hi_lt, hi_par⟩ := Finset.mem_filter.mp hi
      have hgk : g k = (f i - r_a) / 2 := by
        have := congrArg g hik
        rw [g.apply_symm_apply] at this
        exact this.symm
      have heq : 2 * g k + r_a = f i := by omega
      rw [heq, f.symm_apply_apply]
      exact Finset.mem_range.mp hi_lt
    · intro hlt
      let i := f.symm (2 * g k + r_a)
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by
        rw [f.apply_symm_apply]; omega⟩
      refine Finset.mem_image.mpr ⟨i, hiS, ?_⟩
      rw [f.apply_symm_apply]
      have hdiv : (2 * g k + r_a - r_a) / 2 = g k := by omega
      rw [hdiv, g.symm_apply_apply]
  have hdown : ∀ j k : ℕ, j < k → k ∈ T_g → j ∈ T_g := by
    intro j k hjk hk
    rw [hmem_Tg] at hk ⊢
    have hlt_g : g.symm (g j) < g.symm (g k) := by simpa using hjk
    exact lt_trans ((iso (g j) (g k)).mp hlt_g) hk
  have hseg : ∀ z : ℤ, g.symm z < n_g ↔ f.symm (2 * z + r_a) < f.symm b := by
    intro z
    rw [← hcard_Tg, ← eq_range_of_downward_closed T_g hdown (g.symm z), hmem_Tg, g.apply_symm_apply]
  have hn_g : rankGrowth g 2 < n_g := by
    have hne : (Finset.Icc (-(2 : ℕ) : ℤ) (2 : ℕ)).Nonempty := ⟨0, by decide⟩
    obtain ⟨z₀, hz₀, hz₀_max⟩ := Finset.exists_max_image (Finset.Icc (-(2 : ℕ) : ℤ) (2 : ℕ)) g.symm hne
    have hle : rankGrowth g 2 ≤ g.symm z₀ := Finset.sup_le hz₀_max
    have hz₀_bd := Finset.mem_Icc.mp hz₀
    have hlt : g.symm z₀ < n_g := (hseg z₀).mpr (hlead_ball (2 * z₀ + r_a) (by omega) (by
      simp only [abs_eq_max_neg] at hTb_M ⊢; omega))
    omega
  -- Pull back `R` to `U_{n_g}` on `g`.
  let R_g (x y : ℤ) : Prop := R (2 * x + r_a) (2 * y + r_a)
  have hunp_iff : ∀ z : ℤ, inUnplaced g n_g z ↔ inUnplaced f (f.symm b) (2 * z + r_a) := by
    intro z
    unfold inUnplaced
    have := hseg z
    omega
  have hR_g : ThreeAPFreeOrderOn {z : ℤ | inUnplaced g n_g z} R_g :=
    { irrefl := fun x hx => hR.irrefl _ ((hunp_iff x).mp hx)
      trans := fun x hx y hy z hz h1 h2 =>
        hR.trans _ ((hunp_iff x).mp hx) _ ((hunp_iff y).mp hy) _ ((hunp_iff z).mp hz) h1 h2
      trichot := fun x hx y hy => by
        rcases hR.trichot _ ((hunp_iff x).mp hx) _ ((hunp_iff y).mp hy) with h | h | h
        · left; omega
        · right; left; exact h
        · right; right; exact h
      no_3AP := fun a₀ d hd h0 h1 h2 ⟨h12, h23⟩ => by
        have e1 : (2 * a₀ + r_a) + 2 * d = 2 * (a₀ + d) + r_a := by ring
        have e2 : (2 * a₀ + r_a) + 2 * (2 * d) = 2 * (a₀ + 2 * d) + r_a := by ring
        exact hR.no_3AP (2 * a₀ + r_a) (2 * d) (by omega)
          ((hunp_iff a₀).mp h0) (e1.symm ▸ (hunp_iff (a₀ + d)).mp h1)
          (e2.symm ▸ (hunp_iff (a₀ + 2 * d)).mp h2)
          ⟨e1.symm ▸ h12, by rw [e1, e2]; exact h23⟩ }
  have hcompat_g : ∀ y x : ℤ, ForcedEdge g n_g y x → R_g y x := by
    rintro y x ⟨hy, hx, a₀, b₀, hab₀, hb₀n, hy_eq, hx_eq⟩
    exact hcompat _ _ ⟨(hunp_iff y).mp hy, (hunp_iff x).mp hx,
      2 * a₀ + r_a, 2 * b₀ + r_a, (iso a₀ b₀).mp hab₀, (hseg b₀).mp hb₀n,
      by rw [hy_eq]; ring, by rw [hx_eq]; ring⟩
  -- Extract centered leading extrema `l, u` and map them to `g`.
  obtain ⟨l, u, hl, hu, elb, eub, hlu, _, hmax_lu⟩ := centers b hb hTb_c
  let l' : ℤ := (l - r_a) / 2
  let u' : ℤ := (u - r_a) / 2
  have hl_eq : 2 * l' + r_a = l := by unfold l'; omega
  have hu_eq : 2 * u' + r_a = u := by unfold u'; omega
  have hl'_mem : g.symm l' < n_g := (hseg l').mpr (by rwa [hl_eq])
  have hu'_mem : g.symm u' < n_g := (hseg u').mpr (by rwa [hu_eq])
  have hpar_diff : l' % 2 ≠ u' % 2 := by
    have : l' + u' = b - r_a := by omega
    omega
  -- Solid ball forces `u` to reach at least `10 * |b| + r_a`.
  have hw_le_u : 2 * (5 * |b|) + r_a ≤ u :=
    (hmax_lu _ (by omega) (hlead_ball _ (by omega) (by
      rw [abs_of_nonneg (by omega)]; omega))).2
  have hu'_lo : 5 * |b| ≤ u' := by omega
  have hsum_lu' : l' + u' = b - r_a := by omega
  have hb_le_abs : b ≤ |b| := le_abs_self b
  have hnegb_le_abs : -b ≤ |b| := neg_le_abs b
  have hl'_hi : l' ≤ -4 * |b| := by omega
  have hMg_le : (((Finset.range n_g).sup (fun i => (g i).natAbs) : ℕ) : ℤ) ≤ max |l'| |u'| := by
    have hsup : (Finset.range n_g).sup (fun i => (g i).natAbs) ≤ (max |l'| |u'|).toNat := by
      apply Finset.sup_le
      intro i hi
      have hgi_lt : f.symm (2 * g i + r_a) < f.symm b :=
        (hseg (g i)).mp (by rw [g.symm_apply_apply]; exact Finset.mem_range.mp hi)
      have hgi_bd := hmax_lu (2 * g i + r_a) (by omega) hgi_lt
      have : l' ≤ g i ∧ g i ≤ u' := by omega
      have habs : |g i| ≤ max |l'| |u'| := by
        simp only [abs_eq_max_neg, max_def]
        split_ifs <;> omega
      rw [← Int.natCast_natAbs] at habs
      omega
    have hnn : 0 ≤ max |l'| |u'| := le_trans (abs_nonneg l') (le_max_left _ _)
    have hcast : (((Finset.range n_g).sup (fun i => (g i).natAbs) : ℕ) : ℤ) ≤
        (((max |l'| |u'|).toNat : ℕ) : ℤ) := by exact_mod_cast hsup
    rwa [Int.toNat_of_nonneg hnn] at hcast
  have hdom := threeAPFree_tail_forced_parity_dominance hn_g hR_g hcompat_g
  have hM0_l : (M₀g : ℤ) < |l'| := by
    rw [abs_of_neg (by omega)]; omega
  have hM0_u : (M₀g : ℤ) < |u'| := by
    rw [abs_of_pos (by omega)]; omega
  have hgap_l : max |l'| |u'| < 2 * |l'| + 1 := by
    simp only [abs_of_neg (by omega : l' < 0), abs_of_pos (by omega : 0 < u'), max_def]
    split_ifs <;> omega
  have hgap_u : max |l'| |u'| < 2 * |u'| + 1 := by
    simp only [abs_of_neg (by omega : l' < 0), abs_of_pos (by omega : 0 < u'), max_def]
    split_ifs <;> omega
  rcases hdom with hodd | heven
  · by_cases hlp : l' % 2 ≠ 0
    · rcases hodd l' hl'_mem hlp with h1 | h2 <;> linarith
    · rcases hodd u' hu'_mem (by omega) with h1 | h2 <;> linarith
  · by_cases hlp : l' % 2 = 0
    · rcases heven l' hl'_mem hlp with h1 | h2 <;> linarith
    · rcases heven u' hu'_mem (by omega) with h1 | h2 <;> linarith

end Erdos195
