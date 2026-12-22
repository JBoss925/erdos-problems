module

public import Erdos558.UpperBounds
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem #558 — Unified Spectral Trace Obstruction for `K_{2,t}`

Applies the spectral theorem for real symmetric matrices to the shifted adjacency matrix
`B = A - (d / n) • J` of any `d`-regular graph on `n` vertices with uniform codegree `λ = t - 1`.
Combined with `k2t_avoiding_extremal_regular` from `Erdos558.UpperBounds`, this rules out
`K_{2,t}`-avoiding `k`-colorings of `K_n` at `n = (t - 1) * k^2 + k + 1` whenever the eigenvalue
integrality and multiplicity-parity condition fails.

## Main declarations

- `exists_sqrt_of_regular_uniform_codegree`: spectral integrality & parity necessity for any
  `d`-regular graph on `Fin n` with uniform codegree `lam < d`.
- `ramseyProp_k2t_spectral`: unified spectral upper bound `RamseyProp k 2 t ((t - 1) * k^2 + k + 1)`.
- `ramseyProp_c4_upper`: universal bound `R_k(C_4) ≤ k^2 + k + 1` for all `k ≥ 2`
  (Irving 1974 / Chung 1974).
- Frontier corollaries:
  `ramseyProp_3_2_3_le_22`, `ramseyProp_3_2_4_le_31`, `ramseyProp_4_2_3_le_37`,
  `ramseyProp_3_2_5_le_40`, `ramseyProp_4_2_4_le_53`, `ramseyProp_5_2_3_le_56`,
  `ramseyProp_4_2_5_le_69`.
-/

@[expose] public section

namespace Erdos558

open SimpleGraph Matrix

/-! ### Spectral integrality for regular graphs with uniform codegree -/

/-- **Spectral Integrality & Parity Obstruction for `(n, d, lam)`-graphs:**
if a simple graph `G` on `Fin n` (`n > 0`) is `d`-regular (`d > 0`) with uniform codegree `lam`
for every pair of distinct vertices, and `lam < d`, then there exists `s : ℕ` such that
`s ^ 2 = d - lam`, `s ∣ d`, and `Even (n - 1 + d / s)`. -/
theorem exists_sqrt_of_regular_uniform_codegree {n d lam : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hlam : lam < d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = d)
    (hcodeg : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card = lam) :
    ∃ s : ℕ, s ^ 2 = d - lam ∧ s ∣ d ∧ Even (n - 1 + d / s) := by
  let m : ℕ := d - lam
  have hm_pos : 0 < m := by omega
  have hd_eq : m + lam = d := by omega
  -- Step 1: Parameter identity `d * (d - 1) = lam * (n - 1)` from double counting
  have hparam : d * (d - 1) = lam * (n - 1) := by
    have hdc := sum_degree_mul_pred_eq_sum_commonNeighbors G
    simp_rw [hreg] at hdc
    have hL : ∑ _w : Fin n, d * (d - 1) = n * (d * (d - 1)) := by simp
    have hR : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card =
        n * (lam * (n - 1)) := by
      have hinner : ∀ u : Fin n,
          ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card =
            lam * (n - 1) := by
        intro u
        have hconst : ∀ v ∈ Finset.univ.erase u,
            (G.neighborFinset u ∩ G.neighborFinset v).card = lam :=
          fun v hv => hcodeg u v (Finset.ne_of_mem_erase hv).symm
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]
      simp_rw [hinner]
      simp
    rw [hL, hR] at hdc
    exact Nat.eq_of_mul_eq_mul_left hn hdc
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_neR : (n : ℝ) ≠ 0 := ne_of_gt hn_posR
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hparamR : (lam : ℝ) * (n : ℝ) - (d : ℝ) ^ 2 = -(m : ℝ) := by
    have h1 : (d : ℝ) * ((d : ℝ) - 1) = (lam : ℝ) * ((n : ℝ) - 1) := by
      have hc := congrArg (Nat.cast (R := ℝ)) hparam
      push_cast [Nat.cast_sub hd, Nat.cast_sub hn] at hc
      exact hc
    have h2 : (m : ℝ) + (lam : ℝ) = (d : ℝ) := by exact_mod_cast hd_eq
    linarith
  -- Step 2: Adjacency matrix `A`, all-ones matrix `J`, and shifted matrix `B = A - (d/n) • J`
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let B : Matrix (Fin n) (Fin n) ℝ := A - ((d : ℝ) / (n : ℝ)) • J
  have hJJ : J * J = (n : ℝ) • J := by
    ext u v
    simp [J, Matrix.mul_apply]
  have hAJ : A * J = (d : ℝ) • J := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, A, J, mul_one]
    rw [Finset.sum_boole]
    have hfilt : Finset.univ.filter (fun w => G.Adj u w) = G.neighborFinset u := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hJA : J * A = (d : ℝ) • J := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, A, J, one_mul]
    have hcomm : ∀ w : Fin n, (if G.Adj w v then (1 : ℝ) else 0) = if G.Adj v w then 1 else 0 :=
      fun w => by simp [G.adj_comm]
    simp_rw [hcomm]
    rw [Finset.sum_boole]
    have hfilt : Finset.univ.filter (fun w => G.Adj v w) = G.neighborFinset v := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, hreg v, mul_one]
  have hAA : A * A = (m : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (lam : ℝ) • J := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.one_apply, A, J, mul_one]
    have hprod : ∀ w : Fin n,
        (if G.Adj u w then (1 : ℝ) else 0) * (if G.Adj w v then 1 else 0) =
          if G.Adj u w ∧ G.Adj v w then 1 else 0 := by
      intro w
      by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [h1, h2, G.adj_comm]
    simp_rw [hprod]
    rw [Finset.sum_boole, ← neighborFinset_inter_eq_filter]
    by_cases huv : u = v
    · subst huv
      simp only [Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree, hreg u, ↓reduceIte,
        mul_one]
      exact_mod_cast hd_eq.symm
    · simp only [hcodeg u v huv, huv, ↓reduceIte, mul_zero, zero_add]
  have hA_tr : A.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, A]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp
  have hJ_tr : J.trace = (n : ℝ) := by
    simp [Matrix.trace, Matrix.diag, J]
  have hB_herm : B.IsHermitian := by
    ext u v
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, B, A, J, G.adj_comm]
  have hJB : J * B = 0 := by
    simp only [B, mul_sub, mul_smul_comm, hJA, hJJ, smul_smul]
    rw [show ((d : ℝ) / (n : ℝ)) * (n : ℝ) = (d : ℝ) by field_simp]
    exact sub_self _
  have hB2 : B ^ 2 = (m : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) - ((1 : ℝ) / (n : ℝ)) • J) := by
    rw [sq]
    simp only [B, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hAA, hAJ, hJA, hJJ, smul_smul]
    ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, J]
    have hcoeff : (lam : ℝ) - (d : ℝ) / (n : ℝ) * (d : ℝ) - (d : ℝ) / (n : ℝ) * (d : ℝ) +
        (d : ℝ) / (n : ℝ) * ((d : ℝ) / (n : ℝ) * (n : ℝ)) = -((m : ℝ) * (1 / (n : ℝ))) := by
      field_simp
      linarith
    by_cases huv : u = v <;> simp only [huv, ↓reduceIte, mul_one, mul_zero] <;> linarith
  have hB3 : B ^ 3 = (m : ℝ) • B := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, hB2, smul_mul_assoc, sub_mul, one_mul,
      smul_mul_assoc, hJB, smul_zero, sub_zero]
  have hB_tr : B.trace = -(d : ℝ) := by
    simp only [B, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hA_tr, hJ_tr]
    field_simp
    ring
  have hB2_tr : (B ^ 2).trace = (m : ℝ) * ((n : ℝ) - 1) := by
    rw [hB2, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, hJ_tr]
    simp only [Fintype.card_fin, smul_eq_mul]
    field_simp
  -- Step 3: Apply the spectral theorem to `B`
  let μ : Fin n → ℝ := hB_herm.eigenvalues
  have hμ_cube : ∀ j : Fin n, (μ j) ^ 3 = (m : ℝ) * μ j := by
    intro j
    let v : Fin n → ℝ := ⇑(hB_herm.eigenvectorBasis j)
    have hv : B *ᵥ v = μ j • v := hB_herm.mulVec_eigenvectorBasis j
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hB_herm.eigenvectorBasis.orthonormal.ne_zero j)
    have hpow3 : (B ^ 3) *ᵥ v = (μ j) ^ 3 • v := by
      have hB2v : (B * B) *ᵥ v = (μ j * μ j) • v := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq, ← Matrix.mulVec_mulVec, hv,
        Matrix.mulVec_smul, hB2v, smul_smul]
      congr 1
      ring
    have hsmul : ((m : ℝ) • B) *ᵥ v = ((m : ℝ) * μ j) • v := by
      rw [mul_smul, ← hv]
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    have heq : (μ j) ^ 3 • v = ((m : ℝ) * μ j) • v := by
      rw [← hpow3, hB3, hsmul]
    exact smul_left_injective ℝ hv_ne heq
  have hB_tr_eigs : B.trace = ∑ j : Fin n, μ j := by
    simpa [μ] using hB_herm.trace_eq_sum_eigenvalues
  have hB2_tr_eigs : (B ^ 2).trace = ∑ j : Fin n, (μ j) ^ 2 := by
    let U : Matrix.unitaryGroup (Fin n) ℝ := hB_herm.eigenvectorUnitary
    have hspec : B = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal μ) := by
      simpa [U, μ, RCLike.ofReal_real_eq_id, Function.comp_def] using hB_herm.spectral_theorem
    have hspec2 : B ^ 2 = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun j => (μ j) ^ 2) := by
      rw [hspec, ← map_pow, sq, Matrix.diagonal_mul_diagonal]
      simp only [sq]
    rw [hspec2, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  -- Step 4: Count multiplicities of `+√m` and `-√m`
  let r_sq : ℝ := Real.sqrt (m : ℝ)
  have hr_pos : 0 < r_sq := Real.sqrt_pos.mpr hm_posR
  have hr_sq : r_sq ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_posR)
  have hμ_cases : ∀ j : Fin n, μ j = 0 ∨ μ j = r_sq ∨ μ j = -r_sq := by
    intro j
    have hfac : μ j * (μ j - r_sq) * (μ j + r_sq) = 0 := by
      calc
        μ j * (μ j - r_sq) * (μ j + r_sq) = (μ j) ^ 3 - r_sq ^ 2 * μ j := by ring
        _ = (m : ℝ) * μ j - (m : ℝ) * μ j := by rw [hμ_cube j, hr_sq]
        _ = 0 := sub_self _
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (by linarith))
  let P : Finset (Fin n) := Finset.univ.filter fun j => μ j = r_sq
  let N : Finset (Fin n) := Finset.univ.filter fun j => μ j = -r_sq
  have hDisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro j hjP hjN
    have h1 : μ j = r_sq := (Finset.mem_filter.mp hjP).2
    have h2 : μ j = -r_sq := (Finset.mem_filter.mp hjN).2
    linarith
  have hSum1 : ∑ j : Fin n, μ j = ((P.card : ℝ) - (N.card : ℝ)) * r_sq := by
    have hsplit : ∑ j : Fin n, μ j = (∑ j ∈ P, μ j) + (∑ j ∈ N, μ j) := by
      rw [← Finset.sum_union hDisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_).symm
      rcases hμ_cases j with h0 | hp | hn'
      · exact h0
      · exfalso
        exact hnot (Finset.mem_union_left N (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩))
      · exfalso
        exact hnot (Finset.mem_union_right P (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hn'⟩))
    have hP : ∑ j ∈ P, μ j = (P.card : ℝ) * r_sq := by
      rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]
    have hN : ∑ j ∈ N, μ j = (N.card : ℝ) * (-r_sq) := by
      rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]
    rw [hsplit, hP, hN]
    ring
  have hSum2 : ∑ j : Fin n, (μ j) ^ 2 = ((P.card : ℝ) + (N.card : ℝ)) * (m : ℝ) := by
    have hsplit : ∑ j : Fin n, (μ j) ^ 2 = (∑ j ∈ P, (μ j) ^ 2) + (∑ j ∈ N, (μ j) ^ 2) := by
      rw [← Finset.sum_union hDisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_).symm
      rcases hμ_cases j with h0 | hp | hn'
      · simp [h0]
      · exfalso
        exact hnot (Finset.mem_union_left N (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩))
      · exfalso
        exact hnot (Finset.mem_union_right P (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hn'⟩))
    have hP : ∑ j ∈ P, (μ j) ^ 2 = (P.card : ℝ) * (m : ℝ) := by
      have hpt : ∀ j ∈ P, (μ j) ^ 2 = (m : ℝ) := fun j hj => by
        rw [(Finset.mem_filter.mp hj).2, hr_sq]
      rw [Finset.sum_congr rfl hpt]
      simp
    have hN : ∑ j ∈ N, (μ j) ^ 2 = (N.card : ℝ) * (m : ℝ) := by
      have hpt : ∀ j ∈ N, (μ j) ^ 2 = (m : ℝ) := fun j hj => by
        rw [(Finset.mem_filter.mp hj).2, neg_sq, hr_sq]
      rw [Finset.sum_congr rfl hpt]
      simp
    rw [hsplit, hP, hN]
    ring
  -- Step 5: Extract integer divisibility and parity
  have hab_sum : P.card + N.card = n - 1 := by
    have h1 : ((P.card : ℝ) + (N.card : ℝ)) * (m : ℝ) = (m : ℝ) * ((n : ℝ) - 1) := by
      linarith [hB2_tr, hB2_tr_eigs, hSum2]
    have h2 : (P.card : ℝ) + (N.card : ℝ) = (n : ℝ) - 1 := by
      nlinarith [hm_posR]
    have h3 : ((P.card + N.card : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hn]
      exact h2
    exact Nat.cast_injective h3
  have hab_diff : ((N.card : ℝ) - (P.card : ℝ)) * r_sq = (d : ℝ) := by
    linarith [hB_tr, hB_tr_eigs, hSum1]
  have hlt : P.card < N.card := by
    have hpos : (0 : ℝ) < (N.card : ℝ) - (P.card : ℝ) := by nlinarith
    exact (Nat.cast_lt (α := ℝ)).mp (by linarith)
  let r : ℕ := N.card - P.card
  have hr_nat_pos : 0 < r := by omega
  have hr_eq : (r : ℝ) * r_sq = (d : ℝ) := by
    have hcast : (r : ℝ) = (N.card : ℝ) - (P.card : ℝ) := by
      exact Nat.cast_sub (le_of_lt hlt)
    rw [hcast]
    exact hab_diff
  have hr_sq_nat : r ^ 2 * m = d ^ 2 := by
    have hR : ((r ^ 2 * m : ℕ) : ℝ) = ((d ^ 2 : ℕ) : ℝ) := by
      push_cast
      calc
        (r : ℝ) ^ 2 * (m : ℝ) = ((r : ℝ) * r_sq) ^ 2 := by rw [mul_pow, hr_sq]
        _ = (d : ℝ) ^ 2 := by rw [hr_eq]
    exact Nat.cast_injective hR
  have hdvd2 : r ^ 2 ∣ d ^ 2 := ⟨m, hr_sq_nat.symm⟩
  have hdvd_r : r ∣ d := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd2
  obtain ⟨s, hs_eq⟩ := hdvd_r
  have hs_sq : s ^ 2 = m := by
    have hr2_pos : 0 < r ^ 2 := pow_pos hr_nat_pos 2
    have hmul : r ^ 2 * s ^ 2 = r ^ 2 * m := by
      calc
        r ^ 2 * s ^ 2 = (r * s) ^ 2 := by ring
        _ = d ^ 2 := by rw [← hs_eq]
        _ = r ^ 2 * m := hr_sq_nat.symm
    exact Nat.eq_of_mul_eq_mul_left hr2_pos hmul
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs_sq
    omega
  have hs_dvd : s ∣ d := ⟨r, by rw [mul_comm]; exact hs_eq⟩
  have hdiv : d / s = r := by
    rw [hs_eq, Nat.mul_div_cancel r hs_pos]
  have heven : Even (n - 1 + d / s) := by
    rw [hdiv]
    refine ⟨N.card, ?_⟩
    omega
  exact ⟨s, hs_sq, hs_dvd, heven⟩

/-! ### Unified spectral upper bound for `K_{2,t}` and corollaries -/

/-- **Unified Spectral Trace Obstruction for `K_{2,t}`:**
for any `k ≥ 2` and `t ≥ 2`, if there is no natural number `s` with
`s ^ 2 = (t - 1) * (k - 1) + 1`, `s ∣ (t - 1) * k + 1`, and
`Even ((t - 1) * k ^ 2 + k + ((t - 1) * k + 1) / s)`,
then `RamseyProp k 2 t ((t - 1) * k ^ 2 + k + 1)` holds
(hence `R_k(K_{2,t}) ≤ (t - 1) * k ^ 2 + k + 1`). -/
theorem ramseyProp_k2t_spectral {k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hobs : ¬ ∃ s : ℕ, s ^ 2 = (t - 1) * (k - 1) + 1 ∧
      s ∣ (t - 1) * k + 1 ∧
      Even ((t - 1) * k ^ 2 + k + ((t - 1) * k + 1) / s)) :
    RamseyProp k 2 t ((t - 1) * k ^ 2 + k + 1) := by
  by_contra hNot
  rw [not_ramseyProp_iff] at hNot
  obtain ⟨C, hfree⟩ := hNot
  have hreg_codeg := k2t_avoiding_extremal_regular (by omega) ht C hfree ⟨0, by omega⟩
  have hlam_lt : t - 1 < (t - 1) * k + 1 := by nlinarith
  obtain ⟨s, hs_sq, hs_dvd, hs_even⟩ :=
    exists_sqrt_of_regular_uniform_codegree
      (n := (t - 1) * k ^ 2 + k + 1)
      (d := (t - 1) * k + 1)
      (lam := t - 1)
      (by omega) (by omega) hlam_lt
      (C.labelGraph ⟨0, by omega⟩) hreg_codeg.1 hreg_codeg.2
  have hm_eq : (t - 1) * k + 1 - (t - 1) = (t - 1) * (k - 1) + 1 := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1]
    have : (t - 1) * ((k - 1) + 1) + 1 = (t - 1) * (k - 1) + 1 + (t - 1) := by ring
    omega
  rw [hm_eq] at hs_sq
  simp only [Nat.add_sub_cancel] at hs_even
  exact hobs ⟨s, hs_sq, hs_dvd, hs_even⟩

/-- **Universal `C_4` Upper Bound (Irving 1974 / Chung 1974):**
for every `k ≥ 2`, `RamseyProp k 2 2 (k ^ 2 + k + 1)` (i.e., `R_k(C_4) ≤ k ^ 2 + k + 1`). -/
theorem ramseyProp_c4_upper {k : ℕ} (hk : 2 ≤ k) :
    RamseyProp k 2 2 (k ^ 2 + k + 1) := by
  have h := ramseyProp_k2t_spectral (k := k) (t := 2) hk (by omega) ?_
  · simpa using h
  · rintro ⟨s, hs_sq, hs_dvd, _⟩
    have hs_sq' : s ^ 2 = k := by omega
    have hs_dvd' : s ∣ k + 1 := by simpa using hs_dvd
    have hs_dvd_k : s ∣ k := ⟨s, by nlinarith⟩
    have hs_dvd_1 : s ∣ 1 := (Nat.dvd_add_right hs_dvd_k).mp hs_dvd'
    have hs1 : s = 1 := Nat.eq_one_of_dvd_one hs_dvd_1
    rw [hs1] at hs_sq'
    omega

theorem ramsey_le_c4_upper {k R : ℕ} (hk : 2 ≤ k) (hR : IsBipartiteRamsey k 2 2 R) :
    R ≤ k ^ 2 + k + 1 :=
  ramsey_le_of_ramseyProp hR (ramseyProp_c4_upper hk)

/-- `R_3(K_{2,3}) ≤ 22` (`m = 5` is not a perfect square). -/
theorem ramseyProp_3_2_3_le_22 : RamseyProp 3 2 3 22 := by
  have h := ramseyProp_k2t_spectral (k := 3) (t := 3) (by omega) (by omega) ?_
  · norm_num at h; exact h
  · rintro ⟨s, hs_sq, _, _⟩
    norm_num at hs_sq
    have : s ≤ 2 ∨ 3 ≤ s := by omega
    rcases this with hle | hge <;> nlinarith

/-- `R_3(K_{2,4}) ≤ 31` (`m = 7` is not a perfect square). -/
theorem ramseyProp_3_2_4_le_31 : RamseyProp 3 2 4 31 := by
  have h := ramseyProp_k2t_spectral (k := 3) (t := 4) (by omega) (by omega) ?_
  · norm_num at h; exact h
  · rintro ⟨s, hs_sq, _, _⟩
    norm_num at hs_sq
    have : s ≤ 2 ∨ 3 ≤ s := by omega
    rcases this with hle | hge <;> nlinarith

/-- `R_4(K_{2,3}) ≤ 37` (`m = 7` is not a perfect square). -/
theorem ramseyProp_4_2_3_le_37 : RamseyProp 4 2 3 37 := by
  have h := ramseyProp_k2t_spectral (k := 4) (t := 3) (by omega) (by omega) ?_
  · norm_num at h; exact h
  · rintro ⟨s, hs_sq, _, _⟩
    norm_num at hs_sq
    have : s ≤ 2 ∨ 3 ≤ s := by omega
    rcases this with hle | hge <;> nlinarith

/-- `R_3(K_{2,5}) ≤ 40` (`m = 9 = 3^2`, `d = 13`, `3 ∤ 13`). -/
theorem ramseyProp_3_2_5_le_40 : RamseyProp 3 2 5 40 := by
  have h := ramseyProp_k2t_spectral (k := 3) (t := 5) (by omega) (by omega) ?_
  · norm_num at h; exact h
  · rintro ⟨s, hs_sq, hs_dvd, _⟩
    norm_num at hs_sq hs_dvd
    have hs3 : s = 3 := by
      have : s ≤ 2 ∨ s = 3 ∨ 4 ≤ s := by omega
      rcases this with h1 | h2 | h3
      · nlinarith
      · exact h2
      · nlinarith
    subst hs3
    omega

/-- `R_4(K_{2,4}) ≤ 53` (`m = 10` is not a perfect square). -/
theorem ramseyProp_4_2_4_le_53 : RamseyProp 4 2 4 53 := by
  have h := ramseyProp_k2t_spectral (k := 4) (t := 4) (by omega) (by omega) ?_
  · norm_num at h; exact h
  · rintro ⟨s, hs_sq, _, _⟩
    norm_num at hs_sq
    have : s ≤ 3 ∨ 4 ≤ s := by omega
    rcases this with hle | hge <;> nlinarith

/-- `R_5(K_{2,3}) ≤ 56` (`m = 9 = 3^2`, `d = 11`, `3 ∤ 11`). -/
theorem ramseyProp_5_2_3_le_56 : RamseyProp 5 2 3 56 := by
  have h := ramseyProp_k2t_spectral (k := 5) (t := 3) (by omega) (by omega) ?_
  · norm_num at h; exact h
  · rintro ⟨s, hs_sq, hs_dvd, _⟩
    norm_num at hs_sq hs_dvd
    have hs3 : s = 3 := by
      have : s ≤ 2 ∨ s = 3 ∨ 4 ≤ s := by omega
      rcases this with h1 | h2 | h3
      · nlinarith
      · exact h2
      · nlinarith
    subst hs3
    omega

/-- `R_4(K_{2,5}) ≤ 69` (`m = 13` is not a perfect square). -/
theorem ramseyProp_4_2_5_le_69 : RamseyProp 4 2 5 69 := by
  have h := ramseyProp_k2t_spectral (k := 4) (t := 5) (by omega) (by omega) ?_
  · norm_num at h; exact h
  · rintro ⟨s, hs_sq, _, _⟩
    norm_num at hs_sq
    have : s ≤ 3 ∨ 4 ≤ s := by omega
    rcases this with hle | hge <;> nlinarith

end Erdos558
