module

public import Erdos558.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem #558 — General Upper Bounds & Existence

Pure-ℕ Kővári–Sós–Turán (KST) double-counting, discrete Jensen convexity for `d ↦ d.choose s`,
general Chung–Graham upper bounds for all `k, s, t ≥ 1`, well-definedness / existence of
`R_k(K_{s,t})`, sharp `K_{2,t}` upper bounds, and the extremal rigidity characterization at
`n = (t - 1) * k^2 + k + 1` used by `Erdos558.SpectralUpperBounds`.

## Main declarations

- `sum_choose_degree_eq_sum_commonNeighbors`, `sum_choose_degree_le`:
  general KST double-counting for `K_{s,t}`-free graphs.
- `sum_degree_mul_pred_eq_sum_commonNeighbors`, `turan_k2t`:
  ordered-pair double-counting and sharp Turán bound for `K_{2,t}`-free graphs.
- `discrete_jensen_choose`: sharp discrete Jensen inequality for `d ↦ d.choose s` on `ℕ`.
- `ramseyProp_of_kst_double_count`: master multicolor KST criterion.
- `ramseyProp_kst_general`, `ramsey_le_kst_general`:
  explicit Chung–Graham bound `R_k(K_{s,t}) ≤ (t - 1) * k^s + (s * (s - 1) / 2 + 1) * k + 1`.
- `exists_isBipartiteRamsey`: existence of `R_k(K_{s,t})` for all `k, s, t ≥ 1`.
- `ramseyProp_k2t_kst`, `ramsey_le_k2t_kst`:
  sharp Chung–Graham bound `R_k(K_{2,t}) ≤ (t - 1) * k^2 + k + 2`.
- `k2t_avoiding_extremal_regular`: extremal regularity & uniform codegree at
  `n = (t - 1) * k^2 + k + 1`.
- `ramseyProp_k2t_even_k`: parity improvement `R_k(K_{2,t}) ≤ (t - 1) * k^2 + k + 1` for even `k`.
-/

@[expose] public section

namespace Erdos558

open SimpleGraph

/-! ### Kővári–Sós–Turán (KST) double counting -/

/-- Exact double-counting identity: summing `C(deg w, s)` over all vertices `w` equals summing the
number of common neighbors over all `s`-element subsets of vertices. -/
theorem sum_choose_degree_eq_sum_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℕ) :
    ∑ w : V, (G.degree w).choose s =
      ∑ A ∈ (Finset.univ : Finset V).powersetCard s,
        (Finset.univ.filter fun w => ∀ a ∈ A, G.Adj a w).card := by
  have h1 : ∀ w : V, (G.degree w).choose s =
      ∑ A ∈ (Finset.univ : Finset V).powersetCard s,
        if ∀ a ∈ A, G.Adj a w then 1 else 0 := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_powersetCard,
      Finset.card_eq_sum_ones]
    have hEq : (G.neighborFinset w).powersetCard s =
        ((Finset.univ : Finset V).powersetCard s).filter (fun A => ∀ a ∈ A, G.Adj a w) := by
      ext A
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
      rw [Finset.subset_iff]
      simp only [SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨hcard, fun a ha => (hsub ha).symm⟩
      · rintro ⟨hcard, hadj⟩
        exact ⟨fun a ha => (hadj a ha).symm, hcard⟩
    rw [hEq, Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_filter, Finset.card_eq_sum_ones]

/-- **Pure-ℕ Kővári–Sós–Turán (KST) Lemma:** any `K_{s,t}`-free graph `G` on `V` (`1 ≤ t`)
satisfies `∑ w, (G.degree w).choose s ≤ (t - 1) * (Fintype.card V).choose s`. -/
theorem sum_choose_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ}
    (ht : 1 ≤ t) (hfree : ¬ completeBipartiteGraph (Fin s) (Fin t) ⊑ G) :
    ∑ w : V, (G.degree w).choose s ≤ (t - 1) * (Fintype.card V).choose s := by
  rw [sum_choose_degree_eq_sum_commonNeighbors]
  have hbound : ∀ A ∈ (Finset.univ : Finset V).powersetCard s,
      (Finset.univ.filter fun w => ∀ a ∈ A, G.Adj a w).card ≤ t - 1 := by
    intro A hA
    have hcard : A.card = s := (Finset.mem_powersetCard.mp hA).2
    have hlt : (Finset.univ.filter fun w => ∀ a ∈ A, G.Adj a w).card < t := by
      by_contra hge
      exact hfree ((copy_completeBipartiteGraph_iff G s t).mpr ⟨A, hcard, Nat.le_of_not_lt hge⟩)
    omega
  calc
    ∑ A ∈ (Finset.univ : Finset V).powersetCard s,
        (Finset.univ.filter fun w => ∀ a ∈ A, G.Adj a w).card
        ≤ ∑ _A ∈ (Finset.univ : Finset V).powersetCard s, (t - 1) :=
      Finset.sum_le_sum hbound
    _ = ((Finset.univ : Finset V).powersetCard s).card * (t - 1) := by simp
    _ = (t - 1) * (Fintype.card V).choose s := by
      rw [Finset.card_powersetCard, Finset.card_univ, mul_comm]

/-- Ordered-pair double-counting identity for `s = 2`: summing `deg w * (deg w - 1)` over all
vertices `w` equals summing common-neighbor counts over all ordered pairs of distinct vertices. -/
theorem sum_degree_mul_pred_eq_sum_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ w : V, G.degree w * (G.degree w - 1) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card := by
  have h1 : ∀ w : V, G.degree w * (G.degree w - 1) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, if w ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0 := by
    intro w
    have hstep : ∀ u : V,
        (∑ v ∈ Finset.univ.erase u, if w ∈ G.neighborFinset u ∩ G.neighborFinset v then 1 else 0) =
          if u ∈ G.neighborFinset w then ((G.neighborFinset w).erase u).card else 0 := by
      intro u
      by_cases hu : u ∈ G.neighborFinset w
      · simp only [hu, ↓reduceIte]
        rw [Finset.card_eq_sum_ones]
        have huw : G.Adj u w := ((SimpleGraph.mem_neighborFinset G w u).mp hu).symm
        have hEq : (G.neighborFinset w).erase u =
            (Finset.univ.erase u).filter (fun v => w ∈ G.neighborFinset u ∩ G.neighborFinset v) := by
          ext v
          simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
            Finset.mem_univ, and_true, Finset.mem_inter]
          exact ⟨fun ⟨hvu, hwv⟩ => ⟨hvu, huw, hwv.symm⟩, fun ⟨hvu, _, hvw⟩ => ⟨hvu, hvw.symm⟩⟩
        rw [hEq, Finset.sum_filter]
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hnot : w ∉ G.neighborFinset u ∩ G.neighborFinset v := by
          intro hmem
          have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp hmem).1
          exact hu ((SimpleGraph.mem_neighborFinset G w u).mpr huw.symm)
        simp [hnot]
    simp_rw [hstep]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun u => u ∈ G.neighborFinset w) = G.neighborFinset w := by
      ext u; simp
    rw [hfilt]
    have hconst : ∀ u ∈ G.neighborFinset w, ((G.neighborFinset w).erase u).card = G.degree w - 1 := by
      intro u hu
      rw [Finset.card_erase_of_mem hu, SimpleGraph.card_neighborFinset_eq_degree]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter]
  have hEq : Finset.univ.filter (fun w => w ∈ G.neighborFinset u ∩ G.neighborFinset v) =
      G.neighborFinset u ∩ G.neighborFinset v := by
    ext w; simp
  rw [hEq, Finset.card_eq_sum_ones]

/-- **Sharp `K_{2,t}` Turán bound:** any `K_{2,t}`-free graph `G` on `Fin m` (`1 ≤ t`) satisfies
`∑ v, G.degree v * (G.degree v - 1) ≤ (t - 1) * m * (m - 1)`. -/
theorem turan_k2t {m t : ℕ} (ht : 1 ≤ t) (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hfree : ¬ completeBipartiteGraph (Fin 2) (Fin t) ⊑ G) :
    ∑ v : Fin m, G.degree v * (G.degree v - 1) ≤ (t - 1) * m * (m - 1) := by
  rw [sum_degree_mul_pred_eq_sum_commonNeighbors]
  have hpair := (not_completeBipartiteGraph_two_isContained_iff G t).mp hfree
  calc
    ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u, (G.neighborFinset u ∩ G.neighborFinset v).card
        ≤ ∑ u : Fin m, ∑ _v ∈ Finset.univ.erase u, (t - 1) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
          have hlt := hpair u v (Finset.ne_of_mem_erase hv).symm
          omega
    _ = ∑ u : Fin m, (Finset.univ.erase u).card * (t - 1) := by simp
    _ = (t - 1) * m * (m - 1) := by
          have hcard : ∀ u : Fin m, (Finset.univ.erase u).card = m - 1 := fun u => by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
          simp_rw [hcard]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-! ### Discrete convexity (Jensen inequality) for binomial coefficients -/

private theorem choose_tangent_ineq (x q s : ℕ) :
    ((q.choose s : ℤ) + (((q + 1).choose s : ℤ) - (q.choose s : ℤ)) * ((x : ℤ) - (q : ℤ))) ≤
      (x.choose s : ℤ) := by
  cases s with
  | zero =>
    simp
  | succ s =>
    have hdiff : ∀ n : ℕ, (((n + 1).choose (s + 1) : ℤ) - (n.choose (s + 1) : ℤ)) =
        (n.choose s : ℤ) := fun n => by
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    rw [hdiff q]
    rcases le_total q x with hqx | hxq
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqx
      clear hqx
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : ((q + d).choose s : ℤ) ≥ (q.choose s : ℤ) := by
          exact_mod_cast Nat.choose_le_choose s (Nat.le_add_right q d)
        have hrec : (((q + d + 1).choose (s + 1) : ℤ)) =
            ((q + d).choose (s + 1) : ℤ) + ((q + d).choose s : ℤ) := by
          rw [Nat.choose_succ_succ]
          push_cast
          ring
        rw [show q + (d + 1) = q + d + 1 by omega]
        rw [hrec]
        push_cast at ih ⊢
        nlinarith
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxq
      clear hxq
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep : ((x + d).choose s : ℤ) ≤ ((x + (d + 1)).choose s : ℤ) := by
          exact_mod_cast Nat.choose_le_choose s (by omega)
        have hrec : (((x + d + 1).choose (s + 1) : ℤ)) =
            ((x + d).choose (s + 1) : ℤ) + ((x + d).choose s : ℤ) := by
          rw [Nat.choose_succ_succ]
          push_cast
          ring
        have hstep' : ((x + d).choose s : ℤ) ≤ ((x + d + 1).choose s : ℤ) := by
          simpa [Nat.add_assoc] using hstep
        have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg d
        rw [show x + (d + 1) = x + d + 1 by omega]
        rw [hrec]
        push_cast at ih ⊢
        nlinarith

/-- **Sharp Discrete Jensen Inequality for `d ↦ d.choose s` on `ℕ`:**
for any `f : ι → ℕ` on a nonempty finite type of size `k`, letting `q = (∑ i, f i) / k` and
`r = (∑ i, f i) % k`, we have `r * (q + 1).choose s + (k - r) * q.choose s ≤ ∑ i, (f i).choose s`. -/
theorem discrete_jensen_choose {ι : Type*} [Fintype ι] (f : ι → ℕ) (s : ℕ)
    (hk : 0 < Fintype.card ι) :
    let k := Fintype.card ι
    let S := ∑ i, f i
    let q := S / k
    let r := S % k
    r * (q + 1).choose s + (k - r) * q.choose s ≤ ∑ i, (f i).choose s := by
  intro k S q r
  have hrlt : r < k := Nat.mod_lt S hk
  have hrle : r ≤ k := le_of_lt hrlt
  have hdiv : k * q + r = S := Nat.div_add_mod S k
  zify [hrle]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    fun i _ => choose_tangent_ineq (f i) q s
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have hS : (∑ i : ι, (f i : ℤ)) = (k : ℤ) * (q : ℤ) + (r : ℤ) := by
    have : (∑ i : ι, (f i : ℤ)) = (S : ℤ) := by simp [S]
    rw [this, ← hdiv]
    push_cast
    ring
  rw [show Fintype.card ι = k from rfl, hS] at hsum
  have hring :
      (r : ℤ) * ((q + 1).choose s : ℤ) + ((k : ℤ) - (r : ℤ)) * (q.choose s : ℤ) =
        (k : ℤ) * (q.choose s : ℤ) +
          (((q + 1).choose s : ℤ) - (q.choose s : ℤ)) *
            ((k : ℤ) * (q : ℤ) + (r : ℤ) - (k : ℤ) * (q : ℤ)) := by
    ring
  linarith

/-! ### Master double-counting criterion and general Chung–Graham upper bound -/

/-- **Master Multicolor KST Double-Counting Criterion:** if `q = (m - 1) / k`, `r = (m - 1) % k`,
and `k * (t - 1) * m.choose s < m * (r * (q + 1).choose s + (k - r) * q.choose s)`, then every
`k`-coloring of `K_m` contains a monochromatic `K_{s,t}`. -/
theorem ramseyProp_of_kst_double_count {k s t m : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hstrict :
      let q := (m - 1) / k
      let r := (m - 1) % k
      k * (t - 1) * m.choose s < m * (r * (q + 1).choose s + (k - r) * q.choose s)) :
    RamseyProp k s t m := by
  by_contra hNot
  rw [not_ramseyProp_iff] at hNot
  obtain ⟨C, hfree⟩ := hNot
  have hUpper : ∑ i : Fin k, ∑ w : Fin m, ((C.labelGraph i).degree w).choose s ≤
      k * (t - 1) * m.choose s := by
    calc
      ∑ i : Fin k, ∑ w : Fin m, ((C.labelGraph i).degree w).choose s
          ≤ ∑ _i : Fin k, (t - 1) * m.choose s := by
            refine Finset.sum_le_sum fun i _ => ?_
            simpa [Fintype.card_fin] using sum_choose_degree_le (C.labelGraph i) ht (hfree i)
      _ = k * (t - 1) * m.choose s := by
            simp [mul_assoc]
  have hLower : m * (((m - 1) % k) * ((m - 1) / k + 1).choose s +
      (k - (m - 1) % k) * ((m - 1) / k).choose s) ≤
      ∑ i : Fin k, ∑ w : Fin m, ((C.labelGraph i).degree w).choose s := by
    rw [Finset.sum_comm]
    calc
      m * (((m - 1) % k) * ((m - 1) / k + 1).choose s +
          (k - (m - 1) % k) * ((m - 1) / k).choose s)
          = ∑ _w : Fin m, (((m - 1) % k) * ((m - 1) / k + 1).choose s +
              (k - (m - 1) % k) * ((m - 1) / k).choose s) := by simp
      _ ≤ ∑ w : Fin m, ∑ i : Fin k, ((C.labelGraph i).degree w).choose s := by
            refine Finset.sum_le_sum fun w _ => ?_
            have hdeg : ∑ i : Fin k, (C.labelGraph i).degree w = m - 1 := by
              simpa [Fintype.card_fin] using sum_degree_labelGraph C w
            have hj := discrete_jensen_choose (fun i : Fin k => (C.labelGraph i).degree w) s
              (by rw [Fintype.card_fin]; omega)
            simpa only [Fintype.card_fin, hdeg] using hj
  exact not_lt_of_ge (le_trans hLower hUpper) hstrict

private theorem descFactorial_ge_pow_mul_sub (n q : ℕ) (hq : n * (n + 1) / 2 ≤ q) :
    q ^ n * (q - n * (n + 1) / 2) ≤ q.descFactorial (n + 1) := by
  induction n with
  | zero =>
    simp [Nat.descFactorial]
  | succ n ih =>
    have hT : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have h2 : 2 ∣ n * (n + 1) := Nat.even_mul_succ_self n |>.two_dvd
      have h3 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
      omega
    have hq' : (n + 1) * (n + 2) / 2 ≤ q := hq
    have hqn : n * (n + 1) / 2 ≤ q := by omega
    have hstep := ih hqn
    rw [Nat.descFactorial_succ]
    have hmul : q ^ n * (q - n * (n + 1) / 2) * (q - (n + 1)) ≤
        q.descFactorial (n + 1) * (q - (n + 1)) :=
      Nat.mul_le_mul_right _ hstep
    have halg : q ^ (n + 1) * (q - (n + 1) * (n + 2) / 2) ≤
        q ^ n * (q - n * (n + 1) / 2) * (q - (n + 1)) := by
      rw [hT, pow_succ, mul_assoc, mul_assoc]
      refine Nat.mul_le_mul_left (q ^ n) ?_
      set T := n * (n + 1) / 2
      have hle1 : T + (n + 1) ≤ q := by omega
      zify [hle1, show T ≤ q by omega, show n + 1 ≤ q by omega]
      nlinarith
    exact le_trans halg (by simpa [mul_comm] using hmul)

private theorem descFactorial_le_mul_pow (m n : ℕ) :
    m.descFactorial (n + 1) ≤ m * (m - 1) ^ n := by
  induction n with
  | zero => simp [Nat.descFactorial]
  | succ n ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    calc
      (m - (n + 1)) * m.descFactorial (n + 1)
          ≤ (m - 1) * (m * (m - 1) ^ n) :=
        Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.succ_le_succ (Nat.zero_le n)) m) ih
      _ = m * ((m - 1) ^ n * (m - 1)) := by ring

/-- **General Non-Asymptotic Chung–Graham Upper Bound:** for all `k ≥ 1`, `s ≥ 1`, `t ≥ 1`,
every `k`-coloring of `K_m` with `m = (t - 1) * k ^ s + (s * (s - 1) / 2 + 1) * k + 1`
contains a monochromatic `K_{s,t}`. -/
theorem ramseyProp_kst_general {k s t : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    RamseyProp k s t ((t - 1) * k ^ s + (s * (s - 1) / 2 + 1) * k + 1) := by
  set n := s - 1
  have hs_eq : s = n + 1 := by omega
  set q := (t - 1) * k ^ n + n * (n + 1) / 2 + 1
  have hTri : s * (s - 1) / 2 = n * (n + 1) / 2 := by
    rw [hs_eq]
    simp [mul_comm]
  have hm_eq : (t - 1) * k ^ s + (s * (s - 1) / 2 + 1) * k + 1 = k * q + 1 := by
    rw [hTri, hs_eq]
    simp only [q]
    ring
  rw [hm_eq]
  apply ramseyProp_of_kst_double_count hk ht
  have hk0 : 0 < k := hk
  have hdiv : (k * q + 1 - 1) / k = q := by
    simpa [Nat.add_sub_cancel] using Nat.mul_div_right q hk0
  have hmod : (k * q + 1 - 1) % k = 0 := by
    simp
  simp only [hdiv, hmod, zero_mul, Nat.sub_zero, zero_add]
  -- Reduce to `(t - 1) * (k * q + 1).choose s < (k * q + 1) * q.choose s`
  suffices h : (t - 1) * (k * q + 1).choose s < (k * q + 1) * q.choose s by
    have hmul := Nat.mul_lt_mul_of_pos_left h hk0
    linarith
  -- Multiply both sides by `s.factorial > 0`
  have hfac : 0 < s.factorial := Nat.factorial_pos s
  refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le s.factorial)
  have hL : (t - 1) * (k * q + 1).choose s * s.factorial =
      (t - 1) * (k * q + 1).descFactorial s := by
    rw [mul_assoc, mul_comm ((k * q + 1).choose s), ← Nat.descFactorial_eq_factorial_mul_choose]
  have hR : (k * q + 1) * q.choose s * s.factorial =
      (k * q + 1) * q.descFactorial s := by
    rw [mul_assoc, mul_comm (q.choose s), ← Nat.descFactorial_eq_factorial_mul_choose]
  rw [hL, hR, hs_eq]
  have h1 : (k * q + 1).descFactorial (n + 1) ≤ (k * q + 1) * (k * q) ^ n := by
    simpa [Nat.add_sub_cancel] using descFactorial_le_mul_pow (k * q + 1) n
  have h2 : q ^ n * ((t - 1) * k ^ n + 1) ≤ q.descFactorial (n + 1) := by
    have hsub : q - n * (n + 1) / 2 = (t - 1) * k ^ n + 1 := by omega
    have hge := descFactorial_ge_pow_mul_sub n q (by omega)
    rwa [hsub] at hge
  have hqpos : 0 < q ^ n := Nat.pow_pos (by omega)
  have hmpos : 0 < k * q + 1 := by omega
  have hstrict : (t - 1) * (k * q) ^ n < q.descFactorial (n + 1) := by
    calc
      (t - 1) * (k * q) ^ n = q ^ n * ((t - 1) * k ^ n) := by rw [mul_pow]; ring
      _ < q ^ n * ((t - 1) * k ^ n + 1) := by nlinarith
      _ ≤ q.descFactorial (n + 1) := h2
  calc
    (t - 1) * (k * q + 1).descFactorial (n + 1)
        ≤ (t - 1) * ((k * q + 1) * (k * q) ^ n) := Nat.mul_le_mul_left _ h1
    _ = (k * q + 1) * ((t - 1) * (k * q) ^ n) := by ring
    _ < (k * q + 1) * q.descFactorial (n + 1) := Nat.mul_lt_mul_of_pos_left hstrict hmpos

/-- **Existence of `R_k(K_{s,t})`:** for all `k ≥ 1`, `s ≥ 1`, `t ≥ 1`, the multicolor bipartite
Ramsey number `R_k(K_{s,t})` exists (is well-defined as a least natural number). -/
theorem exists_isBipartiteRamsey {k s t : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ R, IsBipartiteRamsey k s t R := by
  classical
  have hex : ∃ m, RamseyProp k s t m := ⟨_, ramseyProp_kst_general hk hs ht⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩

theorem ramsey_le_kst_general {k s t R : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hR : IsBipartiteRamsey k s t R) :
    R ≤ (t - 1) * k ^ s + (s * (s - 1) / 2 + 1) * k + 1 :=
  ramsey_le_of_ramseyProp hR (ramseyProp_kst_general hk hs ht)

/-! ### Sharp `K_{2,t}` upper bound & extremal rigidity at `(t - 1) * k^2 + k + 1` -/

/-- **Sharp Chung–Graham `K_{2,t}` Upper Bound:** for all `k ≥ 1` and `t ≥ 2`,
every `k`-coloring of `K_m` with `m = (t - 1) * k^2 + k + 2` contains a monochromatic `K_{2,t}`. -/
theorem ramseyProp_k2t_kst {k t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) :
    RamseyProp k 2 t ((t - 1) * k ^ 2 + k + 2) := by
  set m := (t - 1) * k ^ 2 + k + 2
  set q := (t - 1) * k + 1
  by_contra hNot
  rw [not_ramseyProp_iff] at hNot
  obtain ⟨C, hfree⟩ := hNot
  have hUpper : ∑ i : Fin k, ∑ w : Fin m, (C.labelGraph i).degree w * ((C.labelGraph i).degree w - 1) ≤
      k * ((t - 1) * m * (m - 1)) := by
    calc
      ∑ i : Fin k, ∑ w : Fin m, (C.labelGraph i).degree w * ((C.labelGraph i).degree w - 1)
          ≤ ∑ _i : Fin k, ((t - 1) * m * (m - 1)) :=
        Finset.sum_le_sum fun i _ => turan_k2t (by omega) (C.labelGraph i) (hfree i)
      _ = k * ((t - 1) * m * (m - 1)) := by simp
  have hLowerVertex : ∀ w : Fin m,
      k * (q * (q - 1)) + 2 * q ≤
        ∑ i : Fin k, (C.labelGraph i).degree w * ((C.labelGraph i).degree w - 1) := by
    intro w
    have hdeg : ∑ i : Fin k, (C.labelGraph i).degree w = k * q + 1 := by
      have h := sum_degree_labelGraph C w
      simp only [Fintype.card_fin] at h
      rw [h]
      have hm1 : m - 1 = k * q + 1 := by
        simp only [m, q]
        ring_nf
        omega
      exact hm1
    have hquad : ∀ i : Fin k,
        (q : ℤ) * ((q : ℤ) - 1) + 2 * (q : ℤ) * (((C.labelGraph i).degree w : ℤ) - (q : ℤ)) ≤
          ((C.labelGraph i).degree w : ℤ) * (((C.labelGraph i).degree w : ℤ) - 1) := by
      intro i
      set d : ℤ := ((C.labelGraph i).degree w : ℤ)
      have hconsec : (0 : ℤ) ≤ (d - (q : ℤ)) * (d - (q : ℤ) - 1) := by
        rcases le_or_gt d (q : ℤ) with hle | hgt
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · exact mul_nonneg (by linarith) (by linarith)
      linarith
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun i _ => hquad i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
    have hdegZ : (∑ i : Fin k, ((C.labelGraph i).degree w : ℤ)) = (k : ℤ) * (q : ℤ) + 1 := by
      exact_mod_cast hdeg
    rw [hdegZ] at hsum
    have hcastR : ∑ i : Fin k, ((C.labelGraph i).degree w : ℤ) * (((C.labelGraph i).degree w - 1 : ℕ) : ℤ) =
        ∑ i : Fin k, ((C.labelGraph i).degree w : ℤ) * (((C.labelGraph i).degree w : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Nat.eq_zero_or_pos ((C.labelGraph i).degree w) with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_sub hpos]; simp
    have hq1 : 1 ≤ q := by omega
    zify [hq1]
    rw [hcastR]
    linarith
  have hLower : m * (k * (q * (q - 1)) + 2 * q) ≤
      ∑ i : Fin k, ∑ w : Fin m, (C.labelGraph i).degree w * ((C.labelGraph i).degree w - 1) := by
    rw [Finset.sum_comm]
    calc
      m * (k * (q * (q - 1)) + 2 * q)
          = ∑ _w : Fin m, (k * (q * (q - 1)) + 2 * q) := by simp
      _ ≤ ∑ w : Fin m, ∑ i : Fin k,
            (C.labelGraph i).degree w * ((C.labelGraph i).degree w - 1) :=
        Finset.sum_le_sum fun w _ => hLowerVertex w
  have hCompare : k * ((t - 1) * m * (m - 1)) < m * (k * (q * (q - 1)) + 2 * q) := by
    have hm_pos : 0 < m := by omega
    have hm1 : m - 1 = (t - 1) * k ^ 2 + k + 1 := by omega
    have hq1 : q - 1 = (t - 1) * k := by omega
    rw [hm1, hq1]
    have hinner : k * (t - 1) * ((t - 1) * k ^ 2 + k + 1) < k * (q * ((t - 1) * k)) + 2 * q := by
      simp only [q]
      nlinarith
    have hmul := Nat.mul_lt_mul_of_pos_left hinner hm_pos
    linarith
  exact not_lt_of_ge (le_trans hLower hUpper) hCompare

theorem ramsey_le_k2t_kst {k t R : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hR : IsBipartiteRamsey k 2 t R) :
    R ≤ (t - 1) * k ^ 2 + k + 2 :=
  ramsey_le_of_ramseyProp hR (ramseyProp_k2t_kst hk ht)

/-- **Extremal Rigidity at `n = (t - 1) * k^2 + k + 1`:**
if a `k`-coloring of `K_n` avoids monochromatic `K_{2,t}` (`k ≥ 1`, `t ≥ 2`), then EVERY color
class `G = C.labelGraph i` is `d`-regular with `d = (t - 1) * k + 1` AND every pair of distinct
vertices has EXACTLY `t - 1` common neighbors in `G`. -/
theorem k2t_avoiding_extremal_regular {k t : ℕ} (_hk : 1 ≤ k) (ht : 2 ≤ t)
    (C : TopEdgeLabeling (Fin ((t - 1) * k ^ 2 + k + 1)) (Fin k))
    (hfree : ∀ i : Fin k, ¬ completeBipartiteGraph (Fin 2) (Fin t) ⊑ C.labelGraph i)
    (i : Fin k) :
    (∀ v, (C.labelGraph i).degree v = (t - 1) * k + 1) ∧
    (∀ u v, u ≠ v →
      ((C.labelGraph i).neighborFinset u ∩ (C.labelGraph i).neighborFinset v).card = t - 1) := by
  let n := (t - 1) * k ^ 2 + k + 1
  let d := (t - 1) * k + 1
  have hn1 : n - 1 = k * d := by
    change (t - 1) * k ^ 2 + k + 1 - 1 = k * ((t - 1) * k + 1)
    have : (t - 1) * k ^ 2 + k = k * ((t - 1) * k + 1) := by ring
    omega
  have hd1 : d - 1 = (t - 1) * k := by change (t - 1) * k + 1 - 1 = (t - 1) * k; omega
  have hId : d * (d - 1) = (t - 1) * (n - 1) := by
    rw [hn1, hd1]
    ring
  have hVertexLower : ∀ w : Fin n,
      k * (d * (d - 1)) ≤
        ∑ j : Fin k, (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) := by
    intro w
    have hdeg : ∑ j : Fin k, (C.labelGraph j).degree w = k * d := by
      have h := sum_degree_labelGraph C w
      simp only [Fintype.card_fin] at h
      exact h.trans hn1
    have hsq : ∀ j : Fin k,
        (d : ℤ) * ((d : ℤ) - 1) + (2 * (d : ℤ) - 1) * (((C.labelGraph j).degree w : ℤ) - (d : ℤ)) ≤
          ((C.labelGraph j).degree w : ℤ) * (((C.labelGraph j).degree w : ℤ) - 1) := by
      intro j
      nlinarith [sq_nonneg (((C.labelGraph j).degree w : ℤ) - (d : ℤ))]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun j _ => hsq j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
    have hdegZ : (∑ j : Fin k, ((C.labelGraph j).degree w : ℤ)) = (k : ℤ) * (d : ℤ) := by
      exact_mod_cast hdeg
    rw [hdegZ] at hsum
    have hcastR : ∑ j : Fin k, ((C.labelGraph j).degree w : ℤ) * (((C.labelGraph j).degree w - 1 : ℕ) : ℤ) =
        ∑ j : Fin k, ((C.labelGraph j).degree w : ℤ) * (((C.labelGraph j).degree w : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases Nat.eq_zero_or_pos ((C.labelGraph j).degree w) with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_sub hpos]; simp
    have hd_pos : 1 ≤ d := by change 1 ≤ (t - 1) * k + 1; omega
    zify [hd_pos]
    rw [hcastR]
    linarith
  have hColorUpper : ∀ j : Fin k,
      ∑ w : Fin n, (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) ≤
        (t - 1) * n * (n - 1) := fun j =>
    turan_k2t (by omega) (C.labelGraph j) (hfree j)
  have hTotalLower : n * (k * (d * (d - 1))) ≤
      ∑ w : Fin n, ∑ j : Fin k, (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) := by
    calc
      n * (k * (d * (d - 1))) = ∑ _w : Fin n, k * (d * (d - 1)) := by simp
      _ ≤ ∑ w : Fin n, ∑ j : Fin k,
            (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) :=
        Finset.sum_le_sum fun w _ => hVertexLower w
  have hTotalUpper : ∑ j : Fin k, ∑ w : Fin n,
      (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) ≤
      k * ((t - 1) * n * (n - 1)) := by
    calc
      ∑ j : Fin k, ∑ w : Fin n, (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1)
          ≤ ∑ _j : Fin k, ((t - 1) * n * (n - 1)) :=
        Finset.sum_le_sum fun j _ => hColorUpper j
      _ = k * ((t - 1) * n * (n - 1)) := by simp
  have hTotalEq : n * (k * (d * (d - 1))) = k * ((t - 1) * n * (n - 1)) := by
    calc
      n * (k * (d * (d - 1))) = n * (k * ((t - 1) * (n - 1))) := by rw [hId]
      _ = k * ((t - 1) * n * (n - 1)) := by ring
  have hDoubleEq :
      ∑ w : Fin n, ∑ j : Fin k, (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) =
        n * (k * (d * (d - 1))) := by
    have hcomm : ∑ w : Fin n, ∑ j : Fin k,
        (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) =
        ∑ j : Fin k, ∑ w : Fin n,
        (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) := Finset.sum_comm
    omega
  constructor
  · -- Part 1: Every vertex has degree `d` in color `i`
    intro w
    have hVertexEq : ∑ j : Fin k, (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) =
        k * (d * (d - 1)) := by
      have h := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin n)))
        (f := fun _ => k * (d * (d - 1)))
        (g := fun w => ∑ j : Fin k, (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1))
        (fun w _ => hVertexLower w)).mp (by simpa using hDoubleEq.symm)
      exact (h w (Finset.mem_univ w)).symm
    have hdeg : ∑ j : Fin k, (C.labelGraph j).degree w = k * d := by
      have h := sum_degree_labelGraph C w
      simp only [Fintype.card_fin] at h
      exact h.trans hn1
    have hSumSq : ∑ j : Fin k, (((C.labelGraph j).degree w : ℤ) - (d : ℤ)) ^ 2 = 0 := by
      have hIdSum : ∑ j : Fin k, (((C.labelGraph j).degree w : ℤ) - (d : ℤ)) ^ 2 =
          (∑ j : Fin k, ((C.labelGraph j).degree w : ℤ) * (((C.labelGraph j).degree w : ℤ) - 1)) -
          (k : ℤ) * ((d : ℤ) * ((d : ℤ) - 1)) -
          (2 * (d : ℤ) - 1) * ((∑ j : Fin k, ((C.labelGraph j).degree w : ℤ)) - (k : ℤ) * (d : ℤ)) := by
        have hpt : ∀ j : Fin k,
            (((C.labelGraph j).degree w : ℤ) - (d : ℤ)) ^ 2 =
              ((C.labelGraph j).degree w : ℤ) * (((C.labelGraph j).degree w : ℤ) - 1) -
              (d : ℤ) * ((d : ℤ) - 1) -
              (2 * (d : ℤ) - 1) * (((C.labelGraph j).degree w : ℤ) - (d : ℤ)) := by
          intro j; ring
        simp_rw [hpt]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
      rw [hIdSum]
      have hdegZ : (∑ j : Fin k, ((C.labelGraph j).degree w : ℤ)) = (k : ℤ) * (d : ℤ) := by
        exact_mod_cast hdeg
      have hcastR : ∑ j : Fin k, ((C.labelGraph j).degree w : ℤ) * (((C.labelGraph j).degree w : ℤ) - 1) =
          (k : ℤ) * ((d : ℤ) * ((d : ℤ) - 1)) := by
        have h1 : ∑ j : Fin k, (((C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) : ℕ) : ℤ) =
            (k : ℤ) * ((d : ℤ) * ((d : ℤ) - 1)) := by
          have hd_pos : 1 ≤ d := by change 1 ≤ (t - 1) * k + 1; omega
          have := congrArg (Int.ofNat) hVertexEq
          simpa [Nat.cast_sub hd_pos] using this
        have h2 : ∑ j : Fin k, (((C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) : ℕ) : ℤ) =
            ∑ j : Fin k, ((C.labelGraph j).degree w : ℤ) * (((C.labelGraph j).degree w : ℤ) - 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases Nat.eq_zero_or_pos ((C.labelGraph j).degree w) with h0 | hpos
          · simp [h0]
          · push_cast [Nat.cast_sub hpos]; ring
        linarith
      rw [hdegZ, hcastR]
      ring
    have hTermZero : (((C.labelGraph i).degree w : ℤ) - (d : ℤ)) ^ 2 = 0 := by
      have hle : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          (0 : ℤ) ≤ (((C.labelGraph j).degree w : ℤ) - (d : ℤ)) ^ 2 :=
        fun j _ => sq_nonneg _
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hSumSq
      exact hall i (Finset.mem_univ i)
    have hDiffZero : ((C.labelGraph i).degree w : ℤ) - (d : ℤ) = 0 := sq_eq_zero_iff.mp hTermZero
    exact Int.ofNat.inj (sub_eq_zero.mp hDiffZero)
  · -- Part 2: Every pair of distinct vertices has exact codegree `t - 1` in color `i`
    have hColorEq : ∑ w : Fin n, (C.labelGraph i).degree w * ((C.labelGraph i).degree w - 1) =
        (t - 1) * n * (n - 1) := by
      have hcomm : ∑ j : Fin k, ∑ w : Fin n,
          (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1) =
          k * ((t - 1) * n * (n - 1)) := by
        rw [Finset.sum_comm, hDoubleEq, hTotalEq]
      have h := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin k)))
        (f := fun j => ∑ w : Fin n, (C.labelGraph j).degree w * ((C.labelGraph j).degree w - 1))
        (g := fun _ => (t - 1) * n * (n - 1))
        (fun j _ => hColorUpper j)).mp (by simpa using hcomm)
      exact h i (Finset.mem_univ i)
    rw [sum_degree_mul_pred_eq_sum_commonNeighbors] at hColorEq
    have hpair := (not_completeBipartiteGraph_two_isContained_iff (C.labelGraph i) t).mp (hfree i)
    have hpairLe : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
        ((C.labelGraph i).neighborFinset u ∩ (C.labelGraph i).neighborFinset v).card ≤ t - 1 := by
      intro u v hv
      have := hpair u v (Finset.ne_of_mem_erase hv).symm
      omega
    have hOuterLe : ∀ u : Fin n,
        ∑ v ∈ Finset.univ.erase u,
            ((C.labelGraph i).neighborFinset u ∩ (C.labelGraph i).neighborFinset v).card ≤
          (t - 1) * (n - 1) := by
      intro u
      calc
        ∑ v ∈ Finset.univ.erase u,
            ((C.labelGraph i).neighborFinset u ∩ (C.labelGraph i).neighborFinset v).card
            ≤ ∑ _v ∈ Finset.univ.erase u, (t - 1) := Finset.sum_le_sum (hpairLe u)
        _ = (Finset.univ.erase u).card * (t - 1) := by simp
        _ = (t - 1) * (n - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
            mul_comm]
    have hSumConst : ∑ _u : Fin n, ((t - 1) * (n - 1)) = (t - 1) * n * (n - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    intro u v huv
    have hOuterEq :
        ∑ v' ∈ Finset.univ.erase u,
            ((C.labelGraph i).neighborFinset u ∩ (C.labelGraph i).neighborFinset v').card =
          (t - 1) * (n - 1) := by
      have h := (Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin n)))
        (f := fun u => ∑ v' ∈ Finset.univ.erase u,
          ((C.labelGraph i).neighborFinset u ∩ (C.labelGraph i).neighborFinset v').card)
        (g := fun _ => (t - 1) * (n - 1))
        (fun u _ => hOuterLe u)).mp (by rw [hColorEq, hSumConst])
      exact h u (Finset.mem_univ u)
    have hInnerConst : ∑ _v' ∈ Finset.univ.erase u, (t - 1) = (t - 1) * (n - 1) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    have hInner := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ.erase u)
      (f := fun v' => ((C.labelGraph i).neighborFinset u ∩ (C.labelGraph i).neighborFinset v').card)
      (g := fun _ => t - 1)
      (hpairLe u)).mp (by rw [hOuterEq, hInnerConst])
    exact hInner v (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)

/-- **Elementary Even-`k` Parity Refinement:** for all even `k ≥ 2` and `t ≥ 2`,
`R_k(K_{2,t}) ≤ (t - 1) * k^2 + k + 1` (by the handshaking lemma on color `0`). -/
theorem ramseyProp_k2t_even_k {k t : ℕ} (hk : 2 ≤ k) (heven : Even k) (ht : 2 ≤ t) :
    RamseyProp k 2 t ((t - 1) * k ^ 2 + k + 1) := by
  by_contra hNot
  rw [not_ramseyProp_iff] at hNot
  obtain ⟨C, hfree⟩ := hNot
  have hreg := (k2t_avoiding_extremal_regular (by omega) ht C hfree ⟨0, by omega⟩).1
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (C.labelGraph ⟨0, by omega⟩)
  simp_rw [hreg] at hhand
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
  obtain ⟨r, rfl⟩ := heven
  have hodd1 : ((t - 1) * (r + r) ^ 2 + (r + r) + 1) % 2 = 1 := by
    have : (t - 1) * (r + r) ^ 2 + (r + r) + 1 = 2 * ((t - 1) * (2 * r ^ 2) + r) + 1 := by ring
    omega
  have hodd2 : ((t - 1) * (r + r) + 1) % 2 = 1 := by
    have : (t - 1) * (r + r) + 1 = 2 * ((t - 1) * r) + 1 := by ring
    omega
  have hprod : (((t - 1) * (r + r) ^ 2 + (r + r) + 1) * ((t - 1) * (r + r) + 1)) % 2 = 1 := by
    rw [Nat.mul_mod, hodd1, hodd2]
  omega

end Erdos558
