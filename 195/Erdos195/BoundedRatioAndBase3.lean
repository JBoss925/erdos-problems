module

public import Erdos195.Basic
public import Erdos195.LanglandsBridges
public import Erdos195.Obstructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — Bounded-Ratio Obstructions & Base-3 Safe-Completion / Barrier No-Go

This module formalizes the exact Phase 2 Wave 1–2 algebraic obstructions discovered by
`track-padic-automata` (#210) and `track-fourier-coset` (#208):

1. **Bounded-Ratio Obstructions (`padic-bounded-ratio-extinction-and-automatic-pumping`)**:
   - `BoundedRatio f C K`: `∀ x y : ℤ, C * |x| + K < |y| → f.symm x < f.symm y`.
   - `boundedRatio_homogeneous_reduction`: Any rational-slope bounded-ratio law `C = p / q` with
     additive slack `K ≥ 0` reduces (via coset restriction to `Mℤ`) to homogeneous `K = 0`.
   - `boundedRatio_lt_five_thirds_int_impossible`: Zero-SAT 6-element refutation on
     `{-5, -3, -1, 1, 3, 5}` ruling out ALL `C < 5 / 3` (and arbitrary `K ≥ 0`) on `ℤ`.
   - `boundedRatio_lt_two_nat_impossible`: Zero-SAT 6-element refutation on `{0, 2, 3, 4, 6, 9}`
     ruling out ALL `C < 2` (and arbitrary `K ≥ 0`) on BOTH `ℕ` and `ℤ` (reproving Alex Lopez
     `λ < 2` in 8 lines).
   - `no_boundedRatio_two_scaleInvariant`: No 2-scale-invariant 4-AP-free bijection `ℕ ≃ ℤ`
     can obey ANY bounded-ratio law `(C, K)` (hence none is `b`-automatic for any base `|b| ≥ 2`
     and any state count `Q`).

2. **Base-3 Safe-Completion Cantor Trap (`fourier-base3-cantor-trap-and-barrier-nogo`,
   `padic-3adic-selective-kill-schreier-and-tail-obstruction`)**:
   - `lt3Perm`: Level-dependent 3-adic ball-convex lexicographic order on `ℤ` determined by an
     arbitrary sequence of trit permutations `π : ℕ → Equiv.Perm (Fin 3)`.
   - `base3_cantor_trap`: Every `lt3Perm π`-safe finite prefix `P : List ℤ` is completely
     trapped inside the zero-density Cantor set `{x : ℤ | ∀ k, π k (trit_k x) ≠ 2}`; in
     particular `P` can never contain all 3 residue classes mod 3.

3. **Universal Base-3 Coset-Barrier No-Go Theorem (`fourier-base3-cantor-trap-and-barrier-nogo`)**:
   - `base3_coset_barrier_nogo_at_record`: Pure `omega` 8-line proof at any record radius
     `x ≥ 3`.
   - `base3_coset_barrier_nogo`: Unconditional theorem for ANY barrier schedule `N : ℕ → ℕ`
     that is monotone within each mod-3 class with disjoint mod-3 step sets and finite sublevel
     sets (`ω`-order): EVERY such schedule MUST contain a strictly increasing 4-term AP!
-/

@[expose] public section

namespace Erdos195

/-! ## Section 1: Bounded-Ratio Obstructions & Non-Automaticity of 2-Scale-Invariant Orders -/

/-- Bounded-ratio growth condition: `|y| > C * |x| + K` forces `x` to precede `y` in `f`. -/
def BoundedRatio (f : ℕ ≃ ℤ) (C K : ℝ) : Prop :=
  ∀ x y : ℤ, C * (|x| : ℝ) + K < (|y| : ℝ) → f.symm x < f.symm y

/-- **Homogeneous Reduction (`K ≥ 0` Elimination)**: If a 4-AP-free bijection `f : ℕ ≃ ℤ` obeys
`BoundedRatio f C K` for any `C > 0, K ≥ 0`, then for every `ε > 0` (and for rational `C = p/q`
with ZERO loss, via `m = q * ⌈K⌉ + 1`), coset restriction to `mℤ` eliminates `K`! -/
theorem boundedRatio_homogeneous_reduction {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {p q : ℕ} (hq : 0 < q) {K : ℝ} (_hK : 0 ≤ K)
    (hbr : BoundedRatio f ((p : ℝ) / (q : ℝ)) K) :
    ∃ g : ℕ ≃ ℤ, ¬ HasMonotoneAP g 4 ∧ BoundedRatio g ((p : ℝ) / (q : ℝ)) 0 := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (q * K)
  let m : ℕ := M₀ + 1
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hm_gt : (q : ℝ) * K < (m : ℝ) := by
    have : (M₀ : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_succ_self M₀)
    linarith
  obtain ⟨g, hg_no, hiso⟩ :=
    exists_equiv_avoiding_of_coset (by omega : 2 ≤ 4) hno (by omega : (m : ℤ) ≠ 0) 0
  refine ⟨g, hg_no, fun x y hxy => ?_⟩
  rw [add_zero] at hxy
  have hlt_int : (p : ℤ) * |x| < (q : ℤ) * |y| := by
    have hmul : (p : ℝ) * (|x| : ℝ) < (q : ℝ) * (|y| : ℝ) := by
      have := mul_lt_mul_of_pos_left hxy hq_real_pos
      have hL : (q : ℝ) * ((p : ℝ) / (q : ℝ) * (|x| : ℝ)) = (p : ℝ) * (|x| : ℝ) := by
        field_simp
      linarith
    exact_mod_cast hmul
  have hstep1 : (p : ℤ) * |x| + 1 ≤ (q : ℤ) * |y| := by omega
  have hstep1R : (p : ℝ) * (|x| : ℝ) + 1 ≤ (q : ℝ) * (|y| : ℝ) := by exact_mod_cast hstep1
  have hbr_m : ((p : ℝ) / (q : ℝ)) * |(((m : ℤ) * x : ℤ) : ℝ)| + K < |(((m : ℤ) * y : ℤ) : ℝ)| := by
    have habsx : |(((m : ℤ) * x : ℤ) : ℝ)| = (m : ℝ) * |(x : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hm_real_pos]
    have habsy : |(((m : ℤ) * y : ℤ) : ℝ)| = (m : ℝ) * |(y : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hm_real_pos]
    rw [habsx, habsy]
    have hq_mul : (q : ℝ) * (((p : ℝ) / (q : ℝ)) * ((m : ℝ) * |(x : ℝ)|) + K) =
        (m : ℝ) * ((p : ℝ) * |(x : ℝ)|) + (q : ℝ) * K := by
      field_simp
    have hq_rhs : (q : ℝ) * ((m : ℝ) * |(y : ℝ)|) = (m : ℝ) * ((q : ℝ) * |(y : ℝ)|) := by ring
    have hlt_q : (q : ℝ) * (((p : ℝ) / (q : ℝ)) * ((m : ℝ) * |(x : ℝ)|) + K) <
        (q : ℝ) * ((m : ℝ) * |(y : ℝ)|) := by
      rw [hq_mul, hq_rhs]
      nlinarith
    exact lt_of_mul_lt_mul_left hlt_q (le_of_lt hq_real_pos)
  have hf_lt := hbr ((m : ℤ) * x) ((m : ℤ) * y) hbr_m
  exact (hiso x y).mpr (by simpa using hf_lt)

/-- **Zero-SAT 6-Element Refutation of `C < 5 / 3` on `ℤ` (`track-padic-automata` #210)**:
No monotone-4-AP-free bijection `f : ℕ ≃ ℤ` satisfies `BoundedRatio f C 0` for any `C < 5 / 3`
(proved on the 6 integers `{-5, -3, -1, 1, 3, 5}`). -/
theorem boundedRatio_lt_five_thirds_int_impossible {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 5 / 3) (hbr : BoundedRatio f C 0) : False := by
  have h13 : f.symm 1 < f.symm 3 := hbr 1 3 (by norm_num; linarith)
  have h35 : f.symm 3 < f.symm 5 := hbr 3 5 (by norm_num; linarith)
  have hm1m3 : f.symm (-1) < f.symm (-3) := hbr (-1) (-3) (by norm_num; linarith)
  have hm3m5 : f.symm (-3) < f.symm (-5) := hbr (-3) (-5) (by norm_num; linarith)
  have hne : f.symm (-1) ≠ f.symm 1 := fun h => by
    have := f.symm.injective h; omega
  apply hno
  rw [hasMonotoneAP_four_iff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨-1, 2, by omega, ?_, ?_, ?_⟩
    · simpa using hlt
    · simpa using h13
    · simpa using h35
  · refine ⟨1, -2, by omega, ?_, ?_, ?_⟩
    · simpa using hgt
    · simpa using hm1m3
    · simpa using hm3m5

/-- **Zero-SAT 6-Element Refutation of `C < 2` on `ℕ` and `ℤ` (`track-padic-automata` #210)**:
Using ONLY the 6 nonnegative integers `{0, 2, 3, 4, 6, 9}`, NO monotone-4-AP-free bijection
`f : ℕ ≃ ℤ` (in fact, no 4-AP-free ranking on `ℕ`!) satisfies `BoundedRatio f C 0` for any
`C < 2` (reproving Alex Lopez's `λ < 2` obstruction in 8 lines). -/
theorem boundedRatio_lt_two_nat_impossible {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 2) (hbr : BoundedRatio f C 0) : False := by
  have h02 : f.symm 0 < f.symm 2 := hbr 0 2 (by norm_num)
  have h03 : f.symm 0 < f.symm 3 := hbr 0 3 (by norm_num)
  have h24 : f.symm 2 < f.symm 4 := hbr 2 4 (by norm_num; linarith)
  have h36 : f.symm 3 < f.symm 6 := hbr 3 6 (by norm_num; linarith)
  have h49 : f.symm 4 < f.symm 9 := hbr 4 9 (by norm_num; linarith)
  -- (0, 2, 4, 6) with 0 ≺ 2 ≺ 4 forces 6 ≺ 4!
  have h64 : f.symm 6 < f.symm 4 := by
    have hne : f.symm 6 ≠ f.symm 4 := fun h => by
      have := f.symm.injective h; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exfalso
      apply hno
      rw [hasMonotoneAP_four_iff]
      exact ⟨0, 2, by omega, by simpa using h02, by simpa using h24, by simpa using hgt⟩
  -- Then 0 ≺ 3 ≺ 6 ≺ 4 ≺ 9 gives the monotone 4-AP (0, 3, 6, 9)!
  apply hno
  rw [hasMonotoneAP_four_iff]
  exact ⟨0, 3, by omega, by simpa using h03, by simpa using h36, by simpa using lt_trans h64 h49⟩

/-- **Non-Automaticity of 2-Scale-Invariant 4-AP-Free `ω`-Orders (`track-padic-automata` #210)**:
NO 2-scale-invariant monotone-4-AP-free bijection `f : ℕ ≃ ℤ` can obey ANY bounded-ratio law
`BoundedRatio f C K` (for ANY `C, K : ℝ`)! Combined with `automatic_omega_order_pumping_bound`,
this rules out ALL `b`-automatic 2-scale-invariant 4-AP-free `ω`-orders for every base `|b| ≥ 2`
and every state count `Q`. -/
theorem no_boundedRatio_two_scaleInvariant {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (hinv : ScaleInvariant f 2) (C K : ℝ) (hbr : BoundedRatio f C K) : False := by
  -- Since (3/2)^n → ∞, pick n ≥ 1 with (3/2)^n > max C 0 + max K 0 + 1, so C * 2^n + K < 3^n.
  let B : ℝ := max C 0 + max K 0 + 1
  have hB_pos : 0 < B := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B)
  let n : ℕ := N + 1
  have hn1 : 1 ≤ n := by omega
  -- Elementary Bernoulli bound: (3 / 2)^n ≥ 1 + n / 2!
  have hbern : 1 + (n : ℝ) / 2 ≤ ((3 : ℝ) / 2) ^ n := by
    induction n with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      have h1 : (1 + (m : ℝ) / 2) * (3 / 2) = 3 / 2 + 3 * (m : ℝ) / 4 := by ring
      have h2 : 1 + ((m + 1 : ℕ) : ℝ) / 2 = 3 / 2 + (m : ℝ) / 2 := by push_cast; ring
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
  have hratio : B < ((3 : ℝ) / 2) ^ n := by
    have hN' : (N : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_succ_self N)
    linarith
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h3n_gt : C * (2 : ℝ) ^ n + K < (3 : ℝ) ^ n := by
    have hmul := mul_lt_mul_of_pos_right hratio h2n_pos
    have h3 : ((3 : ℝ) / 2) ^ n * (2 : ℝ) ^ n = (3 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    rw [h3] at hmul
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have hK_le : K ≤ max K 0 := le_max_left K 0
    have hK_nn : 0 ≤ max K 0 := le_max_right K 0
    nlinarith
  have h2_lt_3 : f.symm ((2 : ℤ) ^ n) < f.symm ((3 : ℤ) ^ n) := by
    apply hbr ((2 : ℤ) ^ n) ((3 : ℤ) ^ n)
    have h2abs : |(((2 : ℤ) ^ n : ℤ) : ℝ)| = (2 : ℝ) ^ n := by
      rw [Int.cast_pow, Int.cast_ofNat, abs_of_pos h2n_pos]
    have h3abs : |(((3 : ℤ) ^ n : ℤ) : ℝ)| = (3 : ℝ) ^ n := by
      rw [Int.cast_pow, Int.cast_ofNat, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ n)]
    rwa [h2abs, h3abs]
  have h3_lt_2 : f.symm ((3 : ℤ) ^ n) < f.symm ((2 : ℤ) ^ n) := by
    simpa using scaleInvariant_two_pow_chain hno hinv (x := 1) (by omega) n hn1
  omega

/-! ## Section 2: Base-3 Safe-Completion Cantor Trap (`track-fourier-coset` #208 & `track-padic-automata` #210) -/

/-- The `k`-th base-3 Euclidean trit of `x : ℤ` in `Fin 3`. -/
def trit3 (k : ℕ) (x : ℤ) : Fin 3 :=
  ⟨((x / (3 : ℤ) ^ k) % 3).toNat, by
    have h1 : 0 ≤ (x / (3 : ℤ) ^ k) % 3 := Int.emod_nonneg _ (by omega)
    have h2 : (x / (3 : ℤ) ^ k) % 3 < 3 := Int.emod_lt_of_pos _ (by omega)
    omega⟩

/-- Level-dependent 3-adic ball-convex lexicographic strict order `lt3Perm π` on `ℤ`:
at the least differing level `k = padicValInt 3 (y - x)`, compares `π k (trit3 k x)` against
`π k (trit3 k y)`. -/
def lt3Perm (π : ℕ → Equiv.Perm (Fin 3)) (x y : ℤ) : Prop :=
  x ≠ y ∧
    (π (padicValInt 3 (y - x)) (trit3 (padicValInt 3 (y - x)) x)).1 <
    (π (padicValInt 3 (y - x)) (trit3 (padicValInt 3 (y - x)) y)).1

/-- **Base-3 Safe-Completion Cantor Trap (`track-fourier-coset` #208 & `track-padic-automata` #210)**:
For ANY level-dependent 3-adic ball-convex order `lt3Perm π` on `ℤ`, NO `lt3Perm π`-safe finite
prefix `P : List ℤ` can contain ANY integer `a` whose `k`-th base-3 trit is the maximal trit
at level `k` (`(π k (trit3 k a)).1 = 2`).
In particular (`k = 0`), NO `lt3Perm π`-safe prefix can contain all 3 residue classes mod 3! -/
theorem base3_cantor_trap (π : ℕ → Equiv.Perm (Fin 3)) {P : List ℤ}
    (hsafe : IsSafe (lt3Perm π) P) :
    ∀ a ∈ P, ∀ k : ℕ, (π k (trit3 k a)).1 ≠ 2 := by
  intro a haP k hmax
  -- Let u_k = (π k)⁻¹ 0 (rank 0 trit) and v_k = (π k)⁻¹ 1 (rank 1 trit), while m_k = trit3 k a (rank 2).
  let m_k : Fin 3 := trit3 k a
  let u_k : Fin 3 := (π k).symm ⟨0, by omega⟩
  let v_k : Fin 3 := (π k).symm ⟨1, by omega⟩
  have hm_ne_u : m_k ≠ u_k := by
    intro h
    have h1 := congrArg (fun x => (π k x).1) h
    simp only [m_k, u_k, Equiv.apply_symm_apply] at h1
    omega
  have hm_ne_v : m_k ≠ v_k := by
    intro h
    have h1 := congrArg (fun x => (π k x).1) h
    simp only [m_k, v_k, Equiv.apply_symm_apply] at h1
    omega
  have hu_ne_v : u_k ≠ v_k := by
    intro h
    have := congrArg (π k) h
    simp [u_k, v_k] at this
  -- Choose δ ∈ {1, 2} such that (m_k.1 + δ) % 3 = u_k.1 (hence (m_k.1 + 2*δ) % 3 = v_k.1!).
  let δ : ℤ := ((u_k.1 : ℤ) - (m_k.1 : ℤ)) % 3
  have hδ_pos : δ = 1 ∨ δ = 2 := by
    have h1 := m_k.2
    have h2 := u_k.2
    have hne : m_k.1 ≠ u_k.1 := fun h => hm_ne_u (Fin.ext h)
    dsimp only [δ]
    omega
  -- Pick t huge so d = 3^k * (3*t + δ) > max |P| - a, putting a+d, a+2d, a+3d strictly above P!
  have hP_ne : P.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr haP⟩
  let M : ℤ := P.toFinset.max' hP_ne
  let t : ℤ := max 0 (M - a) + 1
  let d : ℤ := (3 : ℤ) ^ k * (3 * t + δ)
  have h3k_pos : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
  have hd_pos : 0 < d := by
    have : 1 ≤ 3 * t + δ := by rcases hδ_pos with h | h <;> omega
    nlinarith
  have hd_gt : M - a < d := by
    have h1 : 1 ≤ (3 : ℤ) ^ k := by omega
    have h2 : M - a < 3 * t + δ := by rcases hδ_pos with h | h <;> omega
    have h3 : 0 ≤ 3 * t + δ := by omega
    nlinarith
  have hnot1 : a + d ∉ P := fun h => by
    have := Finset.le_max' P.toFinset (a + d) (List.mem_toFinset.mpr h); omega
  have hnot2 : a + 2 * d ∉ P := fun h => by
    have := Finset.le_max' P.toFinset (a + 2 * d) (List.mem_toFinset.mpr h); omega
  have hnot3 : a + 3 * d ∉ P := fun h => by
    have := Finset.le_max' P.toFinset (a + 3 * d) (List.mem_toFinset.mpr h); omega
  -- Exact 3-adic valuation of d is k:
  have hv_d : padicValInt 3 d = k := by
    apply padicValInt_eq_of_dvd_not_dvd (by omega : 1 < 3) (by omega : d ≠ 0)
    · exact ⟨3 * t + δ, rfl⟩
    · rintro ⟨q, hq⟩
      simp only [Nat.cast_ofNat] at hq
      have hpow : (3 : ℤ) ^ (k + 1) = (3 : ℤ) ^ k * 3 := pow_succ _ _
      rw [hpow] at hq
      have h1 : (3 : ℤ) ^ k * (3 * t + δ) = (3 : ℤ) ^ k * (3 * q) := by linarith
      have h2 : 3 * t + δ = 3 * q := mul_left_cancel₀ (ne_of_gt h3k_pos) h1
      rcases hδ_pos with h | h <;> omega
  -- Exact k-th trits of a+d, a+2d, a+3d are u_k, v_k, m_k!
  have htrit_shift : ∀ c : ℤ,
      ((a + c * d) / (3 : ℤ) ^ k) % 3 = ((m_k.1 : ℤ) + c * δ) % 3 := fun c => by
    have hsplit : a + c * d = a + (3 : ℤ) ^ k * (c * (3 * t + δ)) := by dsimp only [d]; ring
    rw [hsplit, Int.add_mul_ediv_left _ _ (ne_of_gt h3k_pos)]
    have hm_mod : (a / (3 : ℤ) ^ k) % 3 = (m_k.1 : ℤ) := by
      dsimp only [m_k, trit3]
      have hnn : 0 ≤ (a / (3 : ℤ) ^ k) % 3 := Int.emod_nonneg _ (by omega)
      omega
    have hstep : ((a / (3 : ℤ) ^ k) + c * (3 * t + δ)) % 3 =
        ((a / (3 : ℤ) ^ k) % 3 + (c * (3 * t + δ)) % 3) % 3 := Int.add_emod _ _ _
    rw [hstep, hm_mod]
    have hmul : (c * (3 * t + δ)) % 3 = (c * δ) % 3 := by
      have : c * (3 * t + δ) = c * δ + 3 * (c * t) := by ring
      rw [this, Int.add_mul_emod_self_left]
    rw [hmul, Int.add_emod_emod]
  have htrit1 : trit3 k (a + d) = u_k := by
    ext
    dsimp only [trit3]
    have h1 := htrit_shift 1
    simp only [one_mul] at h1
    rw [h1]
    have h2 := m_k.2
    have h3 := u_k.2
    dsimp only [δ]
    omega
  have htrit2 : trit3 k (a + 2 * d) = v_k := by
    ext
    dsimp only [trit3]
    rw [htrit_shift 2]
    have h1 := m_k.2
    have h2 := u_k.2
    have h3 := v_k.2
    have hne1 : m_k.1 ≠ u_k.1 := fun h => hm_ne_u (Fin.ext h)
    have hne2 : m_k.1 ≠ v_k.1 := fun h => hm_ne_v (Fin.ext h)
    have hne3 : u_k.1 ≠ v_k.1 := fun h => hu_ne_v (Fin.ext h)
    dsimp only [δ]
    omega
  have htrit3 : trit3 k (a + 3 * d) = m_k := by
    ext
    dsimp only [trit3]
    rw [htrit_shift 3]
    have h1 := m_k.2
    omega
  have hlt12 : lt3Perm π (a + d) (a + 2 * d) := by
    refine ⟨by omega, ?_⟩
    have hsub : (a + 2 * d) - (a + d) = d := by ring
    rw [hsub, hv_d, htrit1, htrit2]
    simp [u_k, v_k]
  have hlt23 : lt3Perm π (a + 2 * d) (a + 3 * d) := by
    refine ⟨by omega, ?_⟩
    have hsub : (a + 3 * d) - (a + 2 * d) = d := by ring
    rw [hsub, hv_d, htrit2, htrit3]
    simp [v_k, m_k, hmax]
  apply hsafe.2 a d (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [completedOrder, haP, hnot1]
  · simp [completedOrder, hnot1, hnot2, hlt12]
  · simp [completedOrder, hnot2, hnot3, hlt23]

/-- **Base-3 Mod-3 Residue Exclusion (`k = 0` Corollary)**: No `lt3Perm π`-safe finite prefix `P`
can contain all three residue classes `{0, 1, 2}` modulo 3. -/
theorem base3_safe_prefix_misses_residue (π : ℕ → Equiv.Perm (Fin 3)) {P : List ℤ}
    (hsafe : IsSafe (lt3Perm π) P) :
    ∃ r : Fin 3, ∀ a ∈ P, a % 3 ≠ (r.1 : ℤ) := by
  let r : Fin 3 := (π 0).symm ⟨2, by omega⟩
  refine ⟨r, fun a haP hmod => ?_⟩
  have htr : trit3 0 a = r := by
    ext
    dsimp only [trit3]
    simp only [pow_zero, Int.ediv_one, hmod]
    exact Int.toNat_natCast r.1
  have hbad := base3_cantor_trap π hsafe a haP 0
  rw [htr] at hbad
  simp [r] at hbad

/-! ## Section 3: Universal Base-3 Coset-Barrier No-Go Theorem (`track-fourier-coset` #208) -/

/-- **Universal Base-3 Coset-Barrier No-Go (Record-Radius Core, 8-line `omega` proof)**:
Suppose `N : ℕ → ℕ` is monotone within each mod-3 residue class (`x % 3 = y % 3 → x ≤ y → N x ≤ N y`)
and distinct mod-3 classes never share a barrier step (`x % 3 ≠ y % 3 → N x ≠ N y`).
Then at EVERY record radius `x ≥ 3` (meaning `∀ y ≥ x, N x ≤ N y` and `max (max (N 0) (N 1)) (N 2) < N x`),
there exists `a ∈ {0, 1, 2}` forming a strictly `N`-increasing 4-AP `(a, x, 2x - a, 3x - 2a)`. -/
theorem base3_coset_barrier_nogo_at_record {N : ℕ → ℕ}
    (hmono : ∀ x y : ℕ, x % 3 = y % 3 → x ≤ y → N x ≤ N y)
    (hdisj : ∀ x y : ℕ, x % 3 ≠ y % 3 → N x ≠ N y)
    {x : ℕ} (hx3 : 3 ≤ x)
    (hrec : ∀ y : ℕ, x ≤ y → N x ≤ N y)
    (hinit : N 0 < N x ∧ N 1 < N x ∧ N 2 < N x) :
    ∃ a : ℕ, a < 3 ∧
      N a < N x ∧ N x < N (2 * x - a) ∧ N (2 * x - a) < N (3 * x - 2 * a) := by
  let a₁ : ℕ := (x + 2) % 3
  let a₂ : ℕ := (x + 1) % 3
  have ha₁_lt : a₁ < 3 := Nat.mod_lt _ (by omega)
  have ha₂_lt : a₂ < 3 := Nat.mod_lt _ (by omega)
  have hNa₁ : N a₁ < N x := by
    have : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> omega
  have hNa₂ : N a₂ < N x := by
    have : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> omega
  have hNx_s₂ : N x < N (2 * x - a₁) := by
    have hle := hrec (2 * x - a₁) (by omega)
    have hne := hdisj x (2 * x - a₁) (by dsimp only [a₁]; omega)
    omega
  have hNx_t₂ : N x < N (2 * x - a₂) := by
    have hle := hrec (2 * x - a₂) (by omega)
    have hne := hdisj x (2 * x - a₂) (by dsimp only [a₂]; omega)
    omega
  have hs₂_le_t₃ : N (2 * x - a₁) ≤ N (3 * x - 2 * a₂) :=
    hmono (2 * x - a₁) (3 * x - 2 * a₂) (by dsimp only [a₁, a₂]; omega) (by omega)
  have ht₂_le_s₃ : N (2 * x - a₂) ≤ N (3 * x - 2 * a₁) :=
    hmono (2 * x - a₂) (3 * x - 2 * a₁) (by dsimp only [a₁, a₂]; omega) (by omega)
  have hs_ne : N (2 * x - a₁) ≠ N (3 * x - 2 * a₁) :=
    hdisj (2 * x - a₁) (3 * x - 2 * a₁) (by dsimp only [a₁]; omega)
  have ht_ne : N (2 * x - a₂) ≠ N (3 * x - 2 * a₂) :=
    hdisj (2 * x - a₂) (3 * x - 2 * a₂) (by dsimp only [a₂]; omega)
  by_cases h1 : N (2 * x - a₁) < N (3 * x - 2 * a₁)
  · exact ⟨a₁, ha₁_lt, hNa₁, hNx_s₂, h1⟩
  · refine ⟨a₂, ha₂_lt, hNa₂, hNx_t₂, ?_⟩
    omega

/-- **Unconditional Universal Base-3 Coset-Barrier No-Go Theorem**:
For ANY barrier schedule `N : ℕ → ℕ` with finite sublevel sets (`∀ t, {y | N y ≤ t}.Finite`)
that expands each mod-3 residue class monotonically in radius with disjoint mod-3 step sets,
there MUST exist a strictly `N`-increasing 4-term arithmetic progression `(a, a+d, a+2d, a+3d)`
(`d > 0`). (In particular, NO bijection `ℕ ≃ ℤ` or `ℕ ≃ ℕ` can avoid 4-APs via radius-monotone
mod-3 barriers at ANY growth rate!) -/
theorem base3_coset_barrier_nogo {N : ℕ → ℕ}
    (hmono : ∀ x y : ℕ, x % 3 = y % 3 → x ≤ y → N x ≤ N y)
    (hdisj : ∀ x y : ℕ, x % 3 ≠ y % 3 → N x ≠ N y)
    (hfin : ∀ t : ℕ, {y : ℕ | N y ≤ t}.Finite) :
    ∃ a d : ℕ, 0 < d ∧
      N a < N (a + d) ∧ N (a + d) < N (a + 2 * d) ∧ N (a + 2 * d) < N (a + 3 * d) := by
  classical
  -- Find M ≥ 3 above all elements with N y ≤ max (N 0) (max (N 1) (N 2)).
  let T₀ : ℕ := max (N 0) (max (N 1) (N 2))
  let S : Finset ℕ := (hfin T₀).toFinset
  let M : ℕ := max 3 (S.sup id + 1)
  have hgt_T₀ : ∀ y : ℕ, M ≤ y → T₀ < N y := by
    intro y hy
    by_contra hle
    push Not at hle
    have hyS : y ∈ S := (hfin T₀).mem_toFinset.mpr hle
    have hy_le : y ≤ S.sup id := Finset.le_sup (f := id) hyS
    omega
  -- Pick x ≥ M minimizing N x on [M, ∞): then x is a record radius!
  have hne : ∃ v : ℕ, ∃ y : ℕ, M ≤ y ∧ N y = v := ⟨N M, M, le_rfl, rfl⟩
  obtain ⟨x, hxM, hxN⟩ := Nat.find_spec hne
  have hx_min : ∀ y : ℕ, M ≤ y → N x ≤ N y := fun y hy => by
    rw [hxN]
    exact Nat.find_min' hne ⟨y, hy, rfl⟩
  have hx_gt : T₀ < N x := hgt_T₀ x hxM
  obtain ⟨a, ha3, h1, h2, h3⟩ := base3_coset_barrier_nogo_at_record hmono hdisj
    (by omega : 3 ≤ x) (fun y hy => hx_min y (by omega))
    ⟨by omega, by omega, by omega⟩
  refine ⟨a, x - a, by omega, ?_, ?_, ?_⟩
  · simpa [show a + (x - a) = x by omega] using h1
  · simpa [show a + (x - a) = x by omega, show a + 2 * (x - a) = 2 * x - a by omega] using h2
  · simpa [show a + 2 * (x - a) = 2 * x - a by omega,
           show a + 3 * (x - a) = 3 * x - 2 * a by omega] using h3

end Erdos195
