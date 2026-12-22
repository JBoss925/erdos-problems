module

public import Erdos195.Basic
public import Erdos195.ForcedDigraph
public import Erdos195.LanglandsBridges
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #195 — Phase 2 Swarm Discoveries Formalized in Lean 4

This module formalizes the brand-new Phase 2 mathematical theorems discovered across Tracks 1,
3, 4, and 6:

1. **Corridor I — Digraph Convex-Hull Localization & Fixed-Point Closure `D^(∞)(P_n)`**
   (`track-digraph-percol` #204, `digraph-convex-hull-localization-and-d2-closure`):
   - `forcedEdgeWitnessEquiv`: `(a, b) ↦ (3b - 2a, 2b - a)` is an explicit bijection `ℤ × ℤ ≃ ℤ × ℤ`
     with inverse `(u, v) ↦ (3v - 2u, 2v - u)` (zero multi-edges in `D(P_n)`).
   - `convex_hull_edge_monotone` & `convex_hull_cycle_localization`: Every directed cycle in
     `D(P_n)` lies strictly inside the open convex hull `(L, R) ∩ U_n`; any filled interval
     `[L, R]` is automatically acyclic.
   - `ForcedClosure`: Inductive fixed-point closure `D^(∞)(P_n)` incorporating Level-2 (1-in-`P_n`
     rules R1, R2) and Level-3 (0-in-`P_n` monotone 3-AP forward/backward rules), proved sound
     (`forcedClosure_respects_order`) and strictly acyclic (`forcedClosure_acyclic`) for every
     4-AP-free bijection `f : ℕ ≃ ℤ`.

2. **Corridors IV & VI — Non-Well-Ordered 2-Adic Twin-Ray Solutions & Ho Interleaving Deadlocks**
   (`track-sat-tworay` #198, `track-geom-order` #206):
   - `lt2Colex` ($\triangleleft_2$) and `lt2Dual` ($\triangleright_2$): Proved globally 3-AP-free
     strict linear orders on `ℕ` satisfying `CleanRel ∧ NoCrossRel` on ALL of `ℕ`
     (`colex2_clean_and_noCrossSelf`, `dualColex2_clean_and_noCrossSelf`), proving formally why
     refuting Twin Rays requires multi-scale `ω`-well-ordering.
   - `ho_six_element_deadlock`: Zero-SAT 6-element refutation of standard 4-stream Ho interleaving.
   - `ho_twin_ray_pure_22_deadlock`: Zero-SAT 4-line purely balanced `(2+2)` crossing-rectangle
     deadlock of twin Ho rays (`(-16, -5, 6, 17)` vs `(15, 5, -5, -15)`).
   - `sign_parity_cut_no_odd_diff_4ap`: Any order placing `L = 2ℤ_{<0} ∪ (2ℤ_{≥0} + 1)` before
     `R = ℤ \ L` eliminates 100% of odd-step monotone 4-APs on all of `ℤ`.

3. **Corridor V — Zero-Overhang Coset-Averaged `limsup T_f(r)/r` Multi-Scale Cut Reduction**
   (`track-sat-tworay` #198, `sat-multiscale-cut-pi01-phase-transition-and-coset-limsup`):
   - `coset_averaged_limsup_of_weighted_cut_unsat`: Exact pigeonhole bridge turning any finite
     weighted multi-scale cut UNSAT on `[-R, R - 1]` into an unconditional asymptotic bound
     `∀ c' < c, ∀ N, ∃ r ≥ N, c' * r < rankGrowth f r`.

4. **Corridor III — Sharp Zero-Loss Fourier–Coset Contraction Theorem**
   (`track-fourier-coset` #201, `fourier-sharp-coset-contraction-and-mod3-selection`):
   - `sharp_character_coset_contraction` & `sharp_fourier_coset_contraction`: For every
     `f : ℕ ≃ ℤ`, `q ≥ 2`, `1 ≤ a < q`, and `r : ℕ`,
     `q * min_{c < q} #(P(f, r) ∩ (qℤ + c)) ≤ (rankGrowth f r + 1) - ‖∑_{x ∈ P(f, r)} e(a x / q)‖`
     with ZERO `q`-loss!
-/

@[expose] public section

namespace Erdos195

/-! ## Section 1: Digraph Edge Bijection, Convex-Hull Cycle Localization & `D^(∞)(P_n)` -/

/-- **Edge-Witness Bijection**: `(a, b) ↦ (3b - 2a, 2b - a)` is a bijection `ℤ × ℤ ≃ ℤ × ℤ`
with explicit inverse `(u, v) ↦ (3v - 2u, 2v - u)`. In particular, every edge `u → v` in
`D(P_n)` has a unique witness pair `(a, b)`. -/
def forcedEdgeWitnessEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (3 * p.2 - 2 * p.1, 2 * p.2 - p.1)
  invFun q := (3 * q.2 - 2 * q.1, 2 * q.2 - q.1)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv q := by ext <;> dsimp <;> ring

/-- Every forced edge `u → v` in `D(P_n)` determines its prefix witness `(a, b)` uniquely. -/
theorem forcedEdge_witness_unique {a₁ b₁ a₂ b₂ u v : ℤ}
    (h1 : u = 3 * b₁ - 2 * a₁ ∧ v = 2 * b₁ - a₁)
    (h2 : u = 3 * b₂ - 2 * a₂ ∧ v = 2 * b₂ - a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have heq : forcedEdgeWitnessEquiv (a₁, b₁) = forcedEdgeWitnessEquiv (a₂, b₂) := by
    ext <;> dsimp [forcedEdgeWitnessEquiv] <;> omega
  have hinj := forcedEdgeWitnessEquiv.injective heq
  exact ⟨congrArg Prod.fst hinj, congrArg Prod.snd hinj⟩

/-- **Convex-Hull Edge Monotonicity**: If every element of `P_n` lies in `[L, R]`, then every
forced edge `u → v` in `D(P_n)` with `R ≤ v` satisfies `v < u`, and every forced edge with
`v ≤ L` satisfies `u < v`. -/
theorem convex_hull_edge_monotone {f : ℕ ≃ ℤ} {n : ℕ} {L R : ℤ}
    (hhull : ∀ z : ℤ, inPrefix f n z → L ≤ z ∧ z ≤ R)
    {u v : ℤ} (he : ForcedEdge f n u v) :
    (R ≤ v → v < u) ∧ (v ≤ L → u < v) := by
  obtain ⟨_, _, a, b, hab, hbn, rfl, rfl⟩ := he
  have ha_bd := hhull a (lt_trans hab hbn)
  have hb_bd := hhull b hbn
  have hab_ne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
  constructor
  · intro hvR
    -- v = 2b - a ≥ R ≥ b ⇒ b ≥ a; since a ≠ b, b > a ⇒ u = 3b - 2a = v + (b - a) > v.
    omega
  · intro hvL
    -- v = 2b - a ≤ L ≤ b ⇒ b ≤ a; since a ≠ b, b < a ⇒ u = 3b - 2a = v + (b - a) < v.
    omega

/-- **Convex-Hull Cycle Localization Theorem**: If `P_n ⊆ [L, R]`, then NO vertex `v` outside
the open convex hull `(L, R)` can lie on any directed cycle of `D(P_n)` (even without assuming
4-AP-freeness!). -/
theorem convex_hull_cycle_localization {f : ℕ ≃ ℤ} {n : ℕ} {L R : ℤ}
    (hhull : ∀ z : ℤ, inPrefix f n z → L ≤ z ∧ z ≤ R)
    {v : ℤ} (hcyc : ForcedPath f n v v) :
    L < v ∧ v < R := by
  have hpath_hi : ∀ {x y : ℤ}, ForcedPath f n x y → R ≤ y → y < x := by
    intro x y hp
    induction hp with
    | single h => exact (convex_hull_edge_monotone hhull h).1
    | tail _ h ih =>
      intro hyR
      have hmid := (convex_hull_edge_monotone hhull h).1 hyR
      have hleft := ih (le_trans hyR (le_of_lt hmid))
      exact lt_trans hmid hleft
  have hpath_lo : ∀ {x y : ℤ}, ForcedPath f n x y → y ≤ L → x < y := by
    intro x y hp
    induction hp with
    | single h => exact (convex_hull_edge_monotone hhull h).2
    | tail _ h ih =>
      intro hyL
      have hmid := (convex_hull_edge_monotone hhull h).2 hyL
      have hleft := ih (le_trans (le_of_lt hmid) hyL)
      exact lt_trans hleft hmid
  constructor
  · by_contra hle
    push Not at hle
    exact lt_irrefl v (hpath_lo hcyc hle)
  · by_contra hge
    push Not at hge
    exact lt_irrefl v (hpath_hi hcyc hge)

/-- **Filled-Interval Automatic Acyclicity**: Whenever `P_n` covers the entire interval `[L, R]`
(i.e. `P_n = [L, R]`), `D(P_n)` is unconditionally acyclic! -/
theorem filled_interval_digraph_acyclic {f : ℕ ≃ ℤ} {n : ℕ} {L R : ℤ}
    (hhull : ∀ z : ℤ, inPrefix f n z → L ≤ z ∧ z ≤ R)
    (hfilled : ∀ z : ℤ, L ≤ z → z ≤ R → inPrefix f n z) :
    ∀ v : ℤ, ¬ ForcedPath f n v v := by
  intro v hcyc
  have hv_in := convex_hull_cycle_localization hhull hcyc
  have hv_pre : f.symm v < n := hfilled v (le_of_lt hv_in.1) (le_of_lt hv_in.2)
  have hv_unp : n ≤ f.symm v := forcedPath_left_unplaced hcyc
  omega

/-- **Fixed-Point Hyperedge Closure `D^(∞)(P_n)`**: Transitive closure of `ForcedEdge f n`
enriched with Level-2 (`1`-in-`P_n`: rules R1 & R2) and Level-3 (`0`-in-`P_n`: monotone 3-AP
forward & backward) propagation rules on `U_n`. -/
inductive ForcedClosure (f : ℕ ≃ ℤ) (n : ℕ) : ℤ → ℤ → Prop where
  | base {y x : ℤ} : ForcedEdge f n y x → ForcedClosure f n y x
  | trans {u v w : ℤ} : ForcedClosure f n u v → ForcedClosure f n v w → ForcedClosure f n u w
  | rule_R1 {u v : ℤ} : ForcedClosure f n u v →
      inPrefix f n (2 * u - v) → inUnplaced f n (2 * v - u) →
      ForcedClosure f n (2 * v - u) v
  | rule_R2 {u v : ℤ} : ForcedClosure f n u v →
      inPrefix f n (3 * u - 2 * v) → inUnplaced f n (2 * u - v) →
      ForcedClosure f n u (2 * u - v)
  | rule_L3_fwd {u v w : ℤ} : ForcedClosure f n u v → ForcedClosure f n v w →
      w = 2 * v - u → inUnplaced f n (2 * w - v) →
      ForcedClosure f n (2 * w - v) w
  | rule_L3_bwd {u v w : ℤ} : ForcedClosure f n u v → ForcedClosure f n v w →
      w = 2 * v - u → inUnplaced f n (2 * u - v) →
      ForcedClosure f n u (2 * u - v)

/-- Every `D^(∞)(P_n)` relation stays inside `U_n × U_n`. -/
theorem forcedClosure_unplaced {f : ℕ ≃ ℤ} {n : ℕ} {y x : ℤ}
    (hc : ForcedClosure f n y x) : inUnplaced f n y ∧ inUnplaced f n x := by
  induction hc with
  | base h => exact ⟨h.1, h.2.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | rule_R1 _ _ h2 ih => exact ⟨h2, ih.2⟩
  | rule_R2 _ _ h2 ih => exact ⟨ih.1, h2⟩
  | rule_L3_fwd _ _ _ h2 _ ih2 => exact ⟨h2, ih2.2⟩
  | rule_L3_bwd _ _ _ h2 ih1 _ => exact ⟨ih1.1, h2⟩

/-- **Soundness of `D^(∞)(P_n)`**: For every monotone-4-AP-free bijection `f : ℕ ≃ ℤ`, every
derived edge `y → x` in `ForcedClosure f n` forces `f.symm y < f.symm x`. -/
theorem forcedClosure_respects_order {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {n : ℕ}
    {y x : ℤ} (hc : ForcedClosure f n y x) : f.symm y < f.symm x := by
  induction hc with
  | base h => exact forced_edge_must_respect_order hno h
  | trans _ _ ih1 ih2 => exact lt_trans ih1 ih2
  | @rule_R1 u v h1 hpre _ ih =>
    have hu_unp : n ≤ f.symm u := (forcedClosure_unplaced h1).1
    have hpre_lt : f.symm (2 * u - v) < f.symm u := lt_of_lt_of_le hpre hu_unp
    exact closed_three_ap_law hno hpre_lt ih (by ring)
  | @rule_R2 u v h1 hpre h2 ih =>
    have hfree : FourFree f.symm := (fourFree_symm_iff f).mpr hno
    have hne : 2 * u - v ≠ u := by
      intro heq
      have huv : u = v := by omega
      subst huv
      exact lt_irrefl _ ih
    by_contra hle
    push Not at hle
    have hlt : f.symm (2 * u - v) < f.symm u := by
      have hneq : f.symm (2 * u - v) ≠ f.symm u := fun h => hne (f.symm.injective h)
      omega
    have h01 : f.symm (3 * u - 2 * v) < f.symm (2 * u - v) := lt_of_lt_of_le hpre h2
    have e2 : 2 * (2 * u - v) - (3 * u - 2 * v) = u := by ring
    have e3 : 3 * (2 * u - v) - 2 * (3 * u - 2 * v) = v := by ring
    exact hfree (3 * u - 2 * v) (2 * u - v) h01 (by rwa [e2]) (by rwa [e2, e3])
  | @rule_L3_fwd u v w _ _ hw _ ih1 ih2 =>
    exact closed_three_ap_law hno ih1 ih2 hw
  | @rule_L3_bwd u v w _ _ hw _ ih1 ih2 =>
    exact closed_three_ap_backward_law hno ih1 ih2 hw

/-- **Strict Acyclicity of `D^(∞)(P_n)`**: No 4-AP-free bijection can induce any directed cycle
in `ForcedClosure f n`. -/
theorem forcedClosure_acyclic {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) (n : ℕ) :
    ∀ v : ℤ, ¬ ForcedClosure f n v v := fun _ hcyc =>
  lt_irrefl _ (forcedClosure_respects_order hno hcyc)

/-! ## Section 2: 2-Adic Non-`ω` Twin-Ray Solutions & Ho Interleaving Deadlocks -/

/-- Generalization of Márquez's `Clean` predicate to an arbitrary binary relation `lt` on `ℕ`. -/
def CleanRel (lt : ℕ → ℕ → Prop) : Prop :=
  ∀ a d : ℕ, 0 < d →
    ¬ (lt a (a + d) ∧ lt (a + d) (a + 2 * d) ∧ lt (a + 2 * d) (a + 3 * d)) ∧
    ¬ (lt (a + 3 * d) (a + 2 * d) ∧ lt (a + 2 * d) (a + d) ∧ lt (a + d) a)

/-- Generalization of Márquez's `Ahead` predicate to binary relations `ltA, ltB` on `ℕ`. -/
def AheadRel (ltA ltB : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  let h := x + y + 1
  (ltA x (x + h) ∧ ltA (x + h) (x + 2 * h)) ∨
  (ltB (y + h) y ∧ ltA x (x + h)) ∨
  (ltB (y + 2 * h) (y + h) ∧ ltB (y + h) y)

/-- Generalization of Márquez's `NoCross` predicate to binary relations `ltA, ltB` on `ℕ`. -/
def NoCrossRel (ltA ltB : ℕ → ℕ → Prop) : Prop :=
  ∀ x x' y y' : ℕ,
    (x = x' ∨ ltA x x') → (y = y' ∨ ltB y y') →
    AheadRel ltA ltB x' y → AheadRel ltB ltA y' x → False

/-- The 2-adic lexicographic strict order `lt2Dual` ($\triangleright_2$, bit `0 < 1` at the
least differing bit `k = v₂(y - x)`), which has `0` as global minimum on `ℕ`. -/
def lt2Dual (x y : ℕ) : Prop :=
  x ≠ y ∧ (x / 2 ^ padicValInt 2 ((y : ℤ) - (x : ℤ))) % 2 <
          (y / 2 ^ padicValInt 2 ((y : ℤ) - (x : ℤ))) % 2

/-- Ho's reverse-colex 2-adic order `lt2Colex` ($\triangleleft_2$, bit `1 < 0` at the least
differing bit `k = v₂(y - x)`). -/
def lt2Colex (x y : ℕ) : Prop := lt2Dual y x

private theorem lt2Dual_3AP_free (a d : ℕ) (hd : 0 < d) :
    ¬ (lt2Dual a (a + d) ∧ lt2Dual (a + d) (a + 2 * d)) ∧
    ¬ (lt2Dual (a + 2 * d) (a + d) ∧ lt2Dual (a + d) a) := by
  set k : ℕ := padicValInt 2 (d : ℤ)
  have hdZ : (d : ℤ) ≠ 0 := by omega
  have hdvd : ((2 : ℤ) ^ k) ∣ (d : ℤ) := pow_padicValInt_dvd 2 (d : ℤ)
  have hndvd : ¬ ((2 : ℤ) ^ (k + 1)) ∣ (d : ℤ) :=
    not_pow_succ_padicValInt_dvd (p := 2) (by omega) hdZ
  have hdvd_nat : 2 ^ k ∣ d := by exact_mod_cast hdvd
  have hndvd_nat : ¬ 2 ^ (k + 1) ∣ d := by exact_mod_cast hndvd
  obtain ⟨u, hu⟩ := hdvd_nat
  have hu_odd : u % 2 = 1 := by
    by_contra h
    apply hndvd_nat
    refine ⟨u / 2, ?_⟩
    have hu2 : u = 2 * (u / 2) := by omega
    calc d = 2 ^ k * u := hu
      _ = 2 ^ k * (2 * (u / 2)) := congrArg (2 ^ k * ·) hu2
      _ = 2 ^ (k + 1) * (u / 2) := by rw [pow_succ]; ring
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hdiff1 : ((a + d : ℕ) : ℤ) - (a : ℤ) = (d : ℤ) := by push_cast; ring
  have hdiff2 : ((a + 2 * d : ℕ) : ℤ) - ((a + d : ℕ) : ℤ) = (d : ℤ) := by push_cast; ring
  have hdiff1' : (a : ℤ) - ((a + d : ℕ) : ℤ) = -(d : ℤ) := by push_cast; ring
  have hdiff2' : ((a + d : ℕ) : ℤ) - ((a + 2 * d : ℕ) : ℤ) = -(d : ℤ) := by push_cast; ring
  have hv_neg : padicValInt 2 (-(d : ℤ)) = k := by simp [k, padicValInt]
  have hq1 : (a + d) / 2 ^ k = a / 2 ^ k + u := by
    rw [hu, Nat.add_mul_div_left _ _ h2k_pos]
  have hq2 : (a + 2 * d) / 2 ^ k = a / 2 ^ k + 2 * u := by
    have : a + 2 * d = a + 2 ^ k * (2 * u) := by rw [hu]; ring
    rw [this, Nat.add_mul_div_left _ _ h2k_pos]
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    rw [hdiff1] at h1
    rw [hdiff2] at h2
    change (a / 2 ^ k) % 2 < ((a + d) / 2 ^ k) % 2 at h1
    change ((a + d) / 2 ^ k) % 2 < ((a + 2 * d) / 2 ^ k) % 2 at h2
    rw [hq1] at h1 h2
    rw [hq2] at h2
    omega
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    rw [hdiff2', hv_neg] at h1
    rw [hdiff1', hv_neg] at h2
    rw [hq1] at h1 h2
    rw [hq2] at h1
    omega

/-- **Bit-Complement Identity (`track-sat-tworay` #198)**: For `h = x + y + 1` and
`k = v₂(h)`, the `k`-th bits of `x` and `y` are ALWAYS equal: `(x / 2^k) % 2 = (y / 2^k) % 2`. -/
theorem bit_eq_at_v2_sum_succ (x y : ℕ) :
    let k := padicValInt 2 ((x + y + 1 : ℕ) : ℤ)
    (x / 2 ^ k) % 2 = (y / 2 ^ k) % 2 := by
  dsimp only
  set h : ℕ := x + y + 1
  set k : ℕ := padicValInt 2 (h : ℤ)
  have hh_ne : (h : ℤ) ≠ 0 := by omega
  have hdvd : 2 ^ k ∣ h := by exact_mod_cast pow_padicValInt_dvd 2 (h : ℤ)
  have hndvd : ¬ 2 ^ (k + 1) ∣ h := by
    exact_mod_cast not_pow_succ_padicValInt_dvd (p := 2) (by omega) hh_ne
  obtain ⟨u, hu⟩ := hdvd
  have hu_odd : u % 2 = 1 := by
    by_contra hne
    apply hndvd
    refine ⟨u / 2, ?_⟩
    have hu2 : u = 2 * (u / 2) := by omega
    calc h = 2 ^ k * u := hu
      _ = 2 ^ k * (2 * (u / 2)) := congrArg (2 ^ k * ·) hu2
      _ = 2 ^ (k + 1) * (u / 2) := by rw [pow_succ]; ring
  have h2k_pos : 0 < 2 ^ k := by positivity
  have hrx : x % 2 ^ k < 2 ^ k := Nat.mod_lt x h2k_pos
  have hry : y % 2 ^ k < 2 ^ k := Nat.mod_lt y h2k_pos
  have hsum_mod : (x % 2 ^ k + y % 2 ^ k + 1) % 2 ^ k = 0 := by
    have hx := Nat.div_add_mod x (2 ^ k)
    have hy := Nat.div_add_mod y (2 ^ k)
    have htot : x + y + 1 = 2 ^ k * (x / 2 ^ k + y / 2 ^ k) + (x % 2 ^ k + y % 2 ^ k + 1) := by
      linarith
    have hdiv : 2 ^ k ∣ (x % 2 ^ k + y % 2 ^ k + 1) := by
      refine ⟨u - (x / 2 ^ k + y / 2 ^ k), ?_⟩
      have hEq : 2 ^ k * (x / 2 ^ k + y / 2 ^ k) + (x % 2 ^ k + y % 2 ^ k + 1) = 2 ^ k * u := by
        rw [← htot]; exact hu
      have hle : x / 2 ^ k + y / 2 ^ k ≤ u :=
        Nat.le_of_mul_le_mul_left (by omega : 2 ^ k * (x / 2 ^ k + y / 2 ^ k) ≤ 2 ^ k * u) h2k_pos
      rw [Nat.mul_sub]
      omega
    exact Nat.mod_eq_zero_of_dvd hdiv
  have hrem_sum : x % 2 ^ k + y % 2 ^ k + 1 = 2 ^ k := by
    have hge : 1 ≤ x % 2 ^ k + y % 2 ^ k + 1 := by omega
    have hlt : x % 2 ^ k + y % 2 ^ k + 1 < 2 * 2 ^ k := by omega
    have hdiv := Nat.dvd_of_mod_eq_zero hsum_mod
    rcases hdiv with ⟨q, hq⟩
    have hq1 : q = 1 := by nlinarith
    rw [hq, hq1, mul_one]
  have hx := Nat.div_add_mod x (2 ^ k)
  have hy := Nat.div_add_mod y (2 ^ k)
  have hquot : x / 2 ^ k + y / 2 ^ k + 1 = u := by
    have h1 : 2 ^ k * (x / 2 ^ k + y / 2 ^ k + 1) = 2 ^ k * u := by
      calc 2 ^ k * (x / 2 ^ k + y / 2 ^ k + 1)
          = 2 ^ k * (x / 2 ^ k) + 2 ^ k * (y / 2 ^ k) + 2 ^ k := by ring
        _ = 2 ^ k * (x / 2 ^ k) + 2 ^ k * (y / 2 ^ k) + (x % 2 ^ k + y % 2 ^ k + 1) := by
            rw [hrem_sum]
        _ = x + y + 1 := by linarith
        _ = 2 ^ k * u := hu
    exact Nat.eq_of_mul_eq_mul_left h2k_pos h1
  omega

/-- **Global Non-`ω` 2-Adic Twin-Ray Solution (`track-sat-tworay` #198)**:
BOTH `lt2Dual` ($\triangleright_2$, with global minimum `0`) and Ho's `lt2Colex` ($\triangleleft_2$)
satisfy `CleanRel` AND `NoCrossRel` globally on ALL of `ℕ` (in fact `AheadRel` is identically
`False`!). This formally isolates why any refutation of symmetric Twin Rays MUST exploit
multi-scale `ω`-well-ordering. -/
theorem dualColex2_clean_and_noCrossSelf :
    (∀ x : ℕ, x ≠ 0 → lt2Dual 0 x) ∧
    CleanRel lt2Dual ∧
    (∀ x y : ℕ, ¬ AheadRel lt2Dual lt2Dual x y) ∧
    NoCrossRel lt2Dual lt2Dual := by
  have hmin0 : ∀ x : ℕ, x ≠ 0 → lt2Dual 0 x := by
    intro x hx
    refine ⟨hx.symm, ?_⟩
    set k := padicValInt 2 ((x : ℤ) - (0 : ℤ))
    have hxZ : (x : ℤ) - (0 : ℤ) ≠ 0 := by omega
    have hdvd : 2 ^ k ∣ x := by
      have := pow_padicValInt_dvd 2 ((x : ℤ) - (0 : ℤ))
      simp only [sub_zero] at this
      exact_mod_cast this
    have hndvd : ¬ 2 ^ (k + 1) ∣ x := by
      have := not_pow_succ_padicValInt_dvd (p := 2) (by omega) hxZ
      simp only [sub_zero] at this
      exact_mod_cast this
    obtain ⟨u, hu⟩ := hdvd
    have hu_odd : u % 2 = 1 := by
      by_contra h
      apply hndvd
      refine ⟨u / 2, ?_⟩
      have hu2 : u = 2 * (u / 2) := by omega
      calc x = 2 ^ k * u := hu
        _ = 2 ^ k * (2 * (u / 2)) := congrArg (2 ^ k * ·) hu2
        _ = 2 ^ (k + 1) * (u / 2) := by rw [pow_succ]; ring
    have h2k_pos : 0 < 2 ^ k := by positivity
    have hqx : x / 2 ^ k = u := by rw [hu, Nat.mul_div_cancel_left u h2k_pos]
    change (0 / 2 ^ k) % 2 < (x / 2 ^ k) % 2
    rw [Nat.zero_div, Nat.zero_mod, hqx, hu_odd]
    omega
  have hclean : CleanRel lt2Dual := by
    intro a d hd
    have h3 := lt2Dual_3AP_free a d hd
    exact ⟨fun ⟨h1, h2, _⟩ => h3.1 ⟨h1, h2⟩, fun ⟨_, h2, h3'⟩ => h3.2 ⟨h2, h3'⟩⟩
  have hno_ahead : ∀ x y : ℕ, ¬ AheadRel lt2Dual lt2Dual x y := by
    intro x y ha
    set h : ℕ := x + y + 1
    have hh_pos : 0 < h := by omega
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (lt2Dual_3AP_free x h hh_pos).1 ⟨h1, h2⟩
    · set k := padicValInt 2 (h : ℤ)
      have hbit := bit_eq_at_v2_sum_succ x y
      have hdvd : 2 ^ k ∣ h := by exact_mod_cast pow_padicValInt_dvd 2 (h : ℤ)
      have hndvd : ¬ 2 ^ (k + 1) ∣ h := by
        exact_mod_cast not_pow_succ_padicValInt_dvd (p := 2) (by omega) (by omega : (h : ℤ) ≠ 0)
      obtain ⟨u, hu⟩ := hdvd
      have hu_odd : u % 2 = 1 := by
        by_contra hne
        apply hndvd
        refine ⟨u / 2, ?_⟩
        have hu2 : u = 2 * (u / 2) := by omega
        calc h = 2 ^ k * u := hu
          _ = 2 ^ k * (2 * (u / 2)) := congrArg (2 ^ k * ·) hu2
          _ = 2 ^ (k + 1) * (u / 2) := by rw [pow_succ]; ring
      have h2k_pos : 0 < 2 ^ k := by positivity
      have hdiff_x : ((x + h : ℕ) : ℤ) - (x : ℤ) = (h : ℤ) := by push_cast; ring
      have hdiff_y : (y : ℤ) - ((y + h : ℕ) : ℤ) = -(h : ℤ) := by push_cast; ring
      have hv_neg : padicValInt 2 (-(h : ℤ)) = k := by simp [k, padicValInt]
      have h1' := h1.2
      have h2' := h2.2
      rw [hdiff_y, hv_neg] at h1'
      rw [hdiff_x] at h2'
      change ((y + h) / 2 ^ k) % 2 < (y / 2 ^ k) % 2 at h1'
      change (x / 2 ^ k) % 2 < ((x + h) / 2 ^ k) % 2 at h2'
      have hqx : (x + h) / 2 ^ k = x / 2 ^ k + u := by rw [hu, Nat.add_mul_div_left _ _ h2k_pos]
      have hqy : (y + h) / 2 ^ k = y / 2 ^ k + u := by rw [hu, Nat.add_mul_div_left _ _ h2k_pos]
      rw [hqy] at h1'
      rw [hqx] at h2'
      change (x / 2 ^ k) % 2 = (y / 2 ^ k) % 2 at hbit
      omega
    · exact (lt2Dual_3AP_free y h hh_pos).2 ⟨h1, h2⟩
  refine ⟨hmin0, hclean, hno_ahead, fun _ _ _ _ _ _ hxy _ => hno_ahead _ _ hxy⟩

/-- Ho's reverse-colex 2-adic order `lt2Colex` ($\triangleleft_2$) also satisfies
`CleanRel ∧ NoCrossRel` globally on ALL of `ℕ`. -/
theorem colex2_clean_and_noCrossSelf :
    CleanRel lt2Colex ∧
    (∀ x y : ℕ, ¬ AheadRel lt2Colex lt2Colex x y) ∧
    NoCrossRel lt2Colex lt2Colex := by
  have hclean : CleanRel lt2Colex := by
    intro a d hd
    have h3 := lt2Dual_3AP_free a d hd
    exact ⟨fun ⟨h1, h2, _⟩ => h3.2 ⟨h2, h1⟩, fun ⟨_, h2, h3'⟩ => h3.1 ⟨h3', h2⟩⟩
  have hno_ahead : ∀ x y : ℕ, ¬ AheadRel lt2Colex lt2Colex x y := by
    intro x y ha
    set h : ℕ := x + y + 1
    have hh_pos : 0 < h := by omega
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (lt2Dual_3AP_free x h hh_pos).2 ⟨h2, h1⟩
    · have hcomm : x + y + 1 = y + x + 1 := by omega
      rw [hcomm] at h1 h2
      exact dualColex2_clean_and_noCrossSelf.2.2.1 y x (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact (lt2Dual_3AP_free y h hh_pos).1 ⟨h2, h1⟩
  exact ⟨hclean, hno_ahead, fun _ _ _ _ _ _ hxy _ => hno_ahead _ _ hxy⟩

/-- **Zero-SAT 6-Element Deadlock of 4-Stream Ho Interleaving (`track-sat-tworay` #198)**:
For ANY nonzero offset `δ`, no 4-AP-free bijection `f : ℕ ≃ ℤ` can place `0 ≺ δ ≺ 2δ` AND
`-δ ≺ -2δ ≺ -3δ` (in particular, `δ = 2` refutes the standard 4-stream Ho interleaving
`E_+ = 2 π_Ho`, `E_- = -2 - 2 π_Ho` on just the 6 integers `{-6, -4, -2, 0, 2, 4}`). -/
theorem ho_six_element_deadlock {f : ℕ ≃ ℤ} {δ : ℤ} (hδ : δ ≠ 0)
    (hpos : f.symm 0 < f.symm δ ∧ f.symm δ < f.symm (2 * δ))
    (hneg : f.symm (-δ) < f.symm (-2 * δ) ∧ f.symm (-2 * δ) < f.symm (-3 * δ)) :
    HasMonotoneAP f 4 := by
  rw [hasMonotoneAP_four_iff]
  have hne : f.symm 0 ≠ f.symm (-δ) := fun h => hδ (by have := f.symm.injective h; omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨0, -δ, by omega, ?_, ?_, ?_⟩
    · simpa using hlt
    · simpa [show 0 + 2 * (-δ) = -2 * δ by ring] using hneg.1
    · simpa [show 0 + 2 * (-δ) = -2 * δ by ring, show 0 + 3 * (-δ) = -3 * δ by ring] using hneg.2
  · refine ⟨-δ, δ, hδ, ?_, ?_, ?_⟩
    · simpa using hgt
    · simpa [show -δ + 2 * δ = δ by ring] using hpos.1
    · simpa [show -δ + 2 * δ = δ by ring, show -δ + 3 * δ = 2 * δ by ring] using hpos.2

/-- **Zero-SAT 4-Line Purely Balanced `(2+2)` Deadlock of Twin Ho Rays (`track-geom-order` #206)**:
Using ONLY Ho's stage-3 order relations `pos(15) < pos(5) < pos(6) < pos(4)` and
`pos(4) < pos(17), pos(4) < pos(14)` on both `posRay f` and `negRay f`, the two purely balanced
`(2+2)` progressions `(-16, -5, 6, 17)` and `(15, 5, -5, -15)` force `6 ≺ -5 ≺ 5`,
contradicting `5 ≺ 6` (zero `(1+3)` or `(3+1)` clauses needed!). -/
theorem ho_twin_ray_pure_22_deadlock {f : ℕ ≃ ℤ}
    (hpos : f.symm 15 < f.symm 5 ∧ f.symm 5 < f.symm 6 ∧ f.symm 6 < f.symm 17)
    (hneg : f.symm (-16) < f.symm (-5) ∧ f.symm (-5) < f.symm (-15)) :
    HasMonotoneAP f 4 := by
  rw [hasMonotoneAP_four_iff]
  have hne : f.symm (-5) ≠ f.symm 6 := fun h => by
    have := f.symm.injective h; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- (-16, -5, 6, 17) with step +11
    refine ⟨-16, 11, by omega, ?_, ?_, ?_⟩
    · simpa using hneg.1
    · simpa using hlt
    · simpa using hpos.2.2
  · -- 6 ≺ -5 and 5 ≺ 6 gives 5 ≺ -5, forming (15, 5, -5, -15) with step -10!
    refine ⟨15, -10, by omega, ?_, ?_, ?_⟩
    · simpa using hpos.1
    · simpa using lt_trans hpos.2.1 hgt
    · simpa using hneg.2

/-- **Sign-Parity Cut Elimination of ALL Odd-Step 4-APs (`track-geom-order` #206)**:
Let `L = {x : ℤ | (x < 0 ∧ x % 2 = 0) ∨ (0 ≤ x ∧ x % 2 ≠ 0)}` and `R = ℤ \ L`.
In ANY relation `lt : ℤ → ℤ → Prop` placing `L` before `R` (`∀ x y, ¬ inL x → inL y → ¬ lt x y`),
NO monotone 4-AP `(a, a + d, a + 2d, a + 3d)` with **odd** common difference `d` can exist
anywhere in `ℤ`! -/
theorem sign_parity_cut_no_odd_diff_4ap {lt : ℤ → ℤ → Prop}
    (hcut : ∀ x y : ℤ,
      ¬ ((x < 0 ∧ x % 2 = 0) ∨ (0 ≤ x ∧ x % 2 ≠ 0)) →
      ((y < 0 ∧ y % 2 = 0) ∨ (0 ≤ y ∧ y % 2 ≠ 0)) →
      ¬ lt x y) :
    ∀ a d : ℤ, d % 2 ≠ 0 →
      ¬ (lt a (a + d) ∧ lt (a + d) (a + 2 * d) ∧ lt (a + 2 * d) (a + 3 * d)) := by
  intro a d hd ⟨h01, h12, h23⟩
  let inL : ℤ → Prop := fun x => (x < 0 ∧ x % 2 = 0) ∨ (0 ≤ x ∧ x % 2 ≠ 0)
  have hmono : ∀ x y : ℤ, lt x y → inL y → inL x := fun x y hlt hy => by
    by_contra hx
    exact hcut x y hx hy hlt
  by_cases h3 : inL (a + 3 * d)
  · have h2 : inL (a + 2 * d) := hmono _ _ h23 h3
    have h1 : inL (a + d) := hmono _ _ h12 h2
    have h0 : inL a := hmono _ _ h01 h1
    dsimp only [inL] at h0 h1 h2 h3
    omega
  · by_cases h2 : inL (a + 2 * d)
    · have h1 : inL (a + d) := hmono _ _ h12 h2
      have h0 : inL a := hmono _ _ h01 h1
      dsimp only [inL] at h0 h1 h2 h3
      omega
    · by_cases h1 : inL (a + d)
      · have h0 : inL a := hmono _ _ h01 h1
        dsimp only [inL] at h0 h1 h2 h3
        omega
      · dsimp only [inL] at h1 h2 h3
        omega

/-! ## Section 3: Zero-Overhang Coset-Averaged `limsup T_f(r)/r` Multi-Scale Cut Reduction -/

/-- **Exact Coset-Averaged Multi-Scale Cut Refutation (`track-sat-tworay` #198)**:
Fix `R ≥ 2`, finite scales `rs : Fin k → ℕ` (`1 ≤ rs i ≤ R`), weights `ws : Fin k → ℕ`
(with `0 < ∑ i, ws i * rs i`), and `c : ℝ`. Suppose NO 4-AP-free strict linear order `lt` on
`Finset.Ico (-(R : ℤ)) (R : ℤ)` admits downward-closed cuts `C i ⊆ Finset.Ico (-(R : ℤ)) (R : ℤ)`
containing `Finset.Ico (-(rs i : ℤ)) (rs i : ℤ)` with weighted outer count strictly below
`(c - 2) * ∑ i, ws i * rs i`.
Then EVERY monotone-4-AP-free bijection `f : ℕ ≃ ℤ` satisfies
`∀ c' < c, ∀ N : ℕ, ∃ r ≥ N, c' * r < rankGrowth f r` (i.e. `limsup_{r → ∞} T_f(r)/r ≥ c`)! -/
theorem coset_averaged_limsup_of_weighted_cut_unsat
    {R k : ℕ} (_hR : 2 ≤ R) (rs ws : Fin k → ℕ)
    (hrs_pos : ∀ i : Fin k, 1 ≤ rs i) (hrs_le : ∀ i : Fin k, rs i ≤ R)
    (hW_pos : 0 < ∑ i : Fin k, ws i * rs i)
    {c : ℝ}
    (hunsat :
      ∀ (lt : ℤ → ℤ → Prop),
        (∀ a d : ℤ, d ≠ 0 →
          a ∈ Finset.Ico (-(R : ℤ)) (R : ℤ) →
          a + d ∈ Finset.Ico (-(R : ℤ)) (R : ℤ) →
          a + 2 * d ∈ Finset.Ico (-(R : ℤ)) (R : ℤ) →
          a + 3 * d ∈ Finset.Ico (-(R : ℤ)) (R : ℤ) →
          ¬ (lt a (a + d) ∧ lt (a + d) (a + 2 * d) ∧ lt (a + 2 * d) (a + 3 * d))) →
        ∀ (C : Fin k → Finset ℤ),
          (∀ i, C i ⊆ Finset.Ico (-(R : ℤ)) (R : ℤ)) →
          (∀ i, Finset.Ico (-(rs i : ℤ)) (rs i : ℤ) ⊆ C i) →
          (∀ i, ∀ x ∈ Finset.Ico (-(R : ℤ)) (R : ℤ), ∀ y ∈ C i, lt x y → x ∈ C i) →
          (c - 2) * (∑ i : Fin k, (ws i : ℝ) * (rs i : ℝ)) ≤
            ∑ i : Fin k, (ws i : ℝ) *
              (((C i) \ Finset.Ico (-(rs i : ℤ)) (rs i : ℤ)).card : ℝ)) :
    ∀ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 →
      ∀ c' : ℝ, c' < c → ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ c' * (r : ℝ) < (rankGrowth f r : ℝ) := by
  intro f hno c' hc' N
  by_contra hbad
  push Not at hbad
  -- Choose m large enough that m * rs i ≥ N and (c' * m * rs i + 1) < c * m * rs i for all i!
  have hgap : 0 < c - c' := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (c - c'))
  let m : ℕ := max (max N M) 1
  have hm_pos : 0 < m := by omega
  have hm_ge_N : N ≤ m := le_trans (le_max_left N M) (le_max_left _ 1)
  have hm_ge_M : M ≤ m := le_trans (le_max_right N M) (le_max_left _ 1)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  -- For each coset s < m, define the finite box restriction and cuts:
  let box : Finset ℤ := Finset.Ico (-(R : ℤ)) (R : ℤ)
  let inner : Fin k → Finset ℤ := fun i => Finset.Ico (-(rs i : ℤ)) (rs i : ℤ)
  let C_s : ℕ → Fin k → Finset ℤ := fun s i =>
    box.filter (fun x => f.symm ((m : ℤ) * x + (s : ℤ)) ≤ rankGrowth f (m * rs i))
  -- Key zero-overhang inclusion: for x ∈ inner i and s < m, -(m*rs i) ≤ m*x + s ≤ m*rs i!
  have hinner_sub : ∀ s : ℕ, s < m → ∀ i : Fin k, inner i ⊆ C_s s i := by
    intro s hsm i x hx
    rw [Finset.mem_Ico] at hx
    have hbox_mem : x ∈ box := by
      rw [Finset.mem_Ico]
      have := hrs_le i
      omega
    refine Finset.mem_filter.mpr ⟨hbox_mem, ?_⟩
    apply le_rankGrowth_of_mem_Icc f
    have hmrs : ((m * rs i : ℕ) : ℤ) = (m : ℤ) * (rs i : ℤ) := Nat.cast_mul m (rs i)
    rw [hmrs]
    constructor <;> nlinarith
  -- For each s < m, the induced order on box is 4-AP-free and C_s s i is downward-closed!
  have hlower_s : ∀ s : ℕ, s < m →
      (c - 2) * (∑ i : Fin k, (ws i : ℝ) * (rs i : ℝ)) ≤
        ∑ i : Fin k, (ws i : ℝ) * (((C_s s i) \ inner i).card : ℝ) := by
    intro s hsm
    let lt_s : ℤ → ℤ → Prop := fun x y =>
      f.symm ((m : ℤ) * x + (s : ℤ)) < f.symm ((m : ℤ) * y + (s : ℤ))
    apply hunsat lt_s
    · intro a d hd _ _ _ _ ⟨h1, h2, h3⟩
      apply hno
      rw [hasMonotoneAP_four_iff]
      refine ⟨(m : ℤ) * a + (s : ℤ), (m : ℤ) * d, mul_ne_zero (by omega) hd, ?_, ?_, ?_⟩
      · have e1 : (m : ℤ) * a + (s : ℤ) + (m : ℤ) * d = (m : ℤ) * (a + d) + (s : ℤ) := by ring
        rwa [e1]
      · have e1 : (m : ℤ) * a + (s : ℤ) + (m : ℤ) * d = (m : ℤ) * (a + d) + (s : ℤ) := by ring
        have e2 : (m : ℤ) * a + (s : ℤ) + 2 * ((m : ℤ) * d) = (m : ℤ) * (a + 2 * d) + (s : ℤ) := by
          ring
        rwa [e1, e2]
      · have e2 : (m : ℤ) * a + (s : ℤ) + 2 * ((m : ℤ) * d) = (m : ℤ) * (a + 2 * d) + (s : ℤ) := by
          ring
        have e3 : (m : ℤ) * a + (s : ℤ) + 3 * ((m : ℤ) * d) = (m : ℤ) * (a + 3 * d) + (s : ℤ) := by
          ring
        rwa [e2, e3]
    · intro i; exact Finset.filter_subset _ _
    · exact hinner_sub s hsm
    · intro i x hxbox y hyC hlt
      have hy_bd := (Finset.mem_filter.mp hyC).2
      exact Finset.mem_filter.mpr ⟨hxbox, le_trans (le_of_lt hlt) hy_bd⟩
  -- For each i, summing |C_s s i| over s < m is ≤ rankGrowth f (m * rs i) + 1!
  have hsum_cosets : ∀ i : Fin k,
      ∑ s ∈ Finset.range m, (C_s s i).card ≤ rankGrowth f (m * rs i) + 1 := by
    intro i
    have hle_each : ∀ s ∈ Finset.range m,
        (C_s s i).card ≤ coverPrefixCosetCount f m s (m * rs i) := by
      intro s hs
      rw [Finset.mem_range] at hs
      let φ : ℤ → ℤ := fun x => (m : ℤ) * x + (s : ℤ)
      have hφ_inj : Function.Injective φ := fun x₁ x₂ h => by
        have h1 : (m : ℤ) * x₁ = (m : ℤ) * x₂ := add_right_cancel h
        exact mul_left_cancel₀ (by omega) h1
      have hsub : (C_s s i).image φ ⊆
          (coverPrefix f (m * rs i)).filter (fun z => z % (m : ℤ) = (s : ℤ)) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_filter, mem_coverPrefix_iff]
        refine ⟨(Finset.mem_filter.mp hx).2, ?_⟩
        dsimp only [φ]
        rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hs)]
      have hcard := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ hφ_inj] at hcard
    calc ∑ s ∈ Finset.range m, (C_s s i).card
        ≤ ∑ s ∈ Finset.range m, coverPrefixCosetCount f m s (m * rs i) :=
          Finset.sum_le_sum hle_each
      _ = rankGrowth f (m * rs i) + 1 := sum_coverPrefixCosetCount f hm_pos (m * rs i)
  -- Since inner i ⊆ C_s s i and |inner i| = 2 * rs i, we get the exact outer-sum upper bound!
  have hinner_card : ∀ i : Fin k, (inner i).card = 2 * rs i := fun i => by
    simp only [inner, Int.card_Ico]
    omega
  have hsum_outer_nat : ∀ i : Fin k,
      ∑ s ∈ Finset.range m, ((C_s s i) \ inner i).card + 2 * m * rs i ≤
        rankGrowth f (m * rs i) + 1 := by
    intro i
    have hsplit : ∀ s ∈ Finset.range m,
        ((C_s s i) \ inner i).card + 2 * rs i = (C_s s i).card := fun s hs => by
      rw [← hinner_card i]
      exact Finset.card_sdiff_add_card_eq_card (hinner_sub s (Finset.mem_range.mp hs) i)
    have htot := Finset.sum_congr rfl hsplit
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at htot
    have hmul : m * (2 * rs i) = 2 * m * rs i := by ring
    rw [hmul] at htot
    rw [htot]
    exact hsum_cosets i
  -- Sum hlower_s over s < m and compare with hsum_outer_nat + hbad!
  have hLHS_sum :
      (m : ℝ) * ((c - 2) * (∑ i : Fin k, (ws i : ℝ) * (rs i : ℝ))) ≤
        ∑ i : Fin k, (ws i : ℝ) *
          (∑ s ∈ Finset.range m, (((C_s s i) \ inner i).card : ℝ)) := by
    have h1 : ∑ _s ∈ Finset.range m, ((c - 2) * (∑ i : Fin k, (ws i : ℝ) * (rs i : ℝ))) ≤
        ∑ s ∈ Finset.range m, ∑ i : Fin k, (ws i : ℝ) * (((C_s s i) \ inner i).card : ℝ) :=
      Finset.sum_le_sum (fun s hs => hlower_s s (Finset.mem_range.mp hs))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    rw [Finset.sum_comm] at h1
    refine le_trans h1 (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hRHS_upper :
      ∑ i : Fin k, (ws i : ℝ) * (∑ s ∈ Finset.range m, (((C_s s i) \ inner i).card : ℝ)) <
        (m : ℝ) * ((c - 2) * (∑ i : Fin k, (ws i : ℝ) * (rs i : ℝ))) := by
    have heach_lt : ∀ i : Fin k,
        (ws i : ℝ) * (∑ s ∈ Finset.range m, (((C_s s i) \ inner i).card : ℝ)) ≤
          (ws i : ℝ) * ((c' - 2) * (m : ℝ) * (rs i : ℝ) + 1) := by
      intro i
      have hri_ge : N ≤ m * rs i := by
        have := hrs_pos i
        calc N ≤ m := hm_ge_N
          _ = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * rs i := Nat.mul_le_mul_left m this
      have hbad_i : (rankGrowth f (m * rs i) : ℝ) ≤ c' * ((m * rs i : ℕ) : ℝ) := hbad (m * rs i) hri_ge
      have hnat_i : (∑ s ∈ Finset.range m, (((C_s s i) \ inner i).card : ℝ)) +
          2 * (m : ℝ) * (rs i : ℝ) ≤ (rankGrowth f (m * rs i) : ℝ) + 1 := by
        exact_mod_cast hsum_outer_nat i
      have hcast : ((m * rs i : ℕ) : ℝ) = (m : ℝ) * (rs i : ℝ) := Nat.cast_mul m (rs i)
      rw [hcast] at hbad_i
      have hdiff : ∑ s ∈ Finset.range m, (((C_s s i) \ inner i).card : ℝ) ≤
          (c' - 2) * (m : ℝ) * (rs i : ℝ) + 1 := by linarith
      exact mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)
    have hsum1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => heach_lt i)
    have hstrict_term : ∀ i : Fin k,
        (ws i : ℝ) * ((c' - 2) * (m : ℝ) * (rs i : ℝ) + 1) ≤
          (ws i : ℝ) * ((c' - 2) * (m : ℝ) * (rs i : ℝ) + (rs i : ℝ)) := by
      intro i
      have h1 : (1 : ℝ) ≤ (rs i : ℝ) := by exact_mod_cast hrs_pos i
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith
    have hsum2 := le_trans hsum1 (Finset.sum_le_sum (fun i _ => hstrict_term i))
    have hW_real : (0 : ℝ) < ∑ i : Fin k, (ws i : ℝ) * (rs i : ℝ) := by
      exact_mod_cast hW_pos
    have hsimp : ∑ i : Fin k, (ws i : ℝ) * ((c' - 2) * (m : ℝ) * (rs i : ℝ) + (rs i : ℝ)) =
        ((c' - 2) * (m : ℝ) + 1) * (∑ i : Fin k, (ws i : ℝ) * (rs i : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsimp] at hsum2
    have hm_gt : 1 / (c - c') < (m : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hm_ge_M)
    have h1_lt : 1 < (c - c') * (m : ℝ) := by
      have := mul_lt_mul_of_pos_left hm_gt hgap
      rwa [mul_one_div_cancel (ne_of_gt hgap)] at this
    have hcoeff_lt : (c' - 2) * (m : ℝ) + 1 < (m : ℝ) * (c - 2) := by linarith
    have hfinal := mul_lt_mul_of_pos_right hcoeff_lt hW_real
    linarith
  linarith

/-! ## Section 4: Sharp Zero-Loss Fourier–Coset Contraction Theorem (`track-fourier-coset` #201) -/

/-- **Sharp Zero-Loss Character–Coset Contraction Lemma**:
For ANY bijection `f : ℕ ≃ ℤ`, modulus `q ≥ 1`, radius `r`, and ANY unit-modulus `q`-periodic
character `χ : ℤ → ℂ` with zero mean over a period (`∑ c < q, χ c = 0`), letting `μ` be any
lower bound on the residue counts `coverPrefixCosetCount f q c r`:
`q * μ + ‖∑ x ∈ coverPrefix f r, χ x‖ ≤ rankGrowth f r + 1` (with ZERO `q`-loss!). -/
theorem sharp_character_coset_contraction (f : ℕ ≃ ℤ) {q : ℕ} (hq : 0 < q) (r : ℕ)
    (χ : ℤ → ℂ)
    (hper : ∀ x : ℤ, χ x = χ (x % (q : ℤ)))
    (hunit : ∀ c : ℕ, c < q → ‖χ (c : ℤ)‖ = 1)
    (hmean : ∑ c ∈ Finset.range q, χ (c : ℤ) = 0)
    (μ : ℝ) (hμ : ∀ c : ℕ, c < q → μ ≤ (coverPrefixCosetCount f q c r : ℝ)) :
    (q : ℝ) * μ + ‖∑ x ∈ coverPrefix f r, χ x‖ ≤ (rankGrowth f r : ℝ) + 1 := by
  -- Step 1: Group ∑_{x ∈ coverPrefix f r} χ x by residue class c mod q.
  have hgroup : ∑ x ∈ coverPrefix f r, χ x =
      ∑ c ∈ Finset.range q, (coverPrefixCosetCount f q c r : ℂ) * χ (c : ℤ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := coverPrefix f r) (t := Finset.range q)
      (g := fun x : ℤ => (x % (q : ℤ)).toNat)
      (f := χ)
      (fun x _ => by
        rw [Finset.mem_range]
        have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
        have hnn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (ne_of_gt hqZ)
        have hlt : x % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos x hqZ
        omega)
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_range] at hc
    have hfilt : (coverPrefix f r).filter (fun x => (x % (q : ℤ)).toNat = c) =
        (coverPrefix f r).filter (fun x => x % (q : ℤ) = (c : ℤ)) := by
      ext x
      simp only [Finset.mem_filter]
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      have hnn : 0 ≤ x % (q : ℤ) := Int.emod_nonneg x (ne_of_gt hqZ)
      constructor <;> rintro ⟨hx, hm⟩ <;> exact ⟨hx, by omega⟩
    rw [hfilt]
    have hconst : ∑ x ∈ (coverPrefix f r).filter (fun x => x % (q : ℤ) = (c : ℤ)), χ x =
        ∑ _x ∈ (coverPrefix f r).filter (fun x => x % (q : ℤ) = (c : ℤ)), χ (c : ℤ) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hper x, (Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rfl
  -- Step 2: Subtract μ * ∑_{c < q} χ c = 0.
  have hshift : ∑ x ∈ coverPrefix f r, χ x =
      ∑ c ∈ Finset.range q, (((coverPrefixCosetCount f q c r : ℝ) - μ : ℝ) : ℂ) * χ (c : ℤ) := by
    rw [hgroup]
    have hzero : ∑ c ∈ Finset.range q, (μ : ℂ) * χ (c : ℤ) = 0 := by
      rw [← Finset.mul_sum, hmean, mul_zero]
    calc ∑ c ∈ Finset.range q, (coverPrefixCosetCount f q c r : ℂ) * χ (c : ℤ)
        = ∑ c ∈ Finset.range q, (coverPrefixCosetCount f q c r : ℂ) * χ (c : ℤ) -
            ∑ c ∈ Finset.range q, (μ : ℂ) * χ (c : ℤ) := by rw [hzero, sub_zero]
      _ = ∑ c ∈ Finset.range q, ((coverPrefixCosetCount f q c r : ℂ) - (μ : ℂ)) * χ (c : ℤ) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro c _
            ring
      _ = ∑ c ∈ Finset.range q, (((coverPrefixCosetCount f q c r : ℝ) - μ : ℝ) : ℂ) * χ (c : ℤ) := by
            apply Finset.sum_congr rfl
            intro c _
            simp
  -- Step 3: Triangle inequality!
  have htri : ‖∑ x ∈ coverPrefix f r, χ x‖ ≤
      ∑ c ∈ Finset.range q, ((coverPrefixCosetCount f q c r : ℝ) - μ) := by
    rw [hshift]
    calc ‖∑ c ∈ Finset.range q, (((coverPrefixCosetCount f q c r : ℝ) - μ : ℝ) : ℂ) * χ (c : ℤ)‖
        ≤ ∑ c ∈ Finset.range q, ‖(((coverPrefixCosetCount f q c r : ℝ) - μ : ℝ) : ℂ) * χ (c : ℤ)‖ :=
          norm_sum_le _ _
      _ = ∑ c ∈ Finset.range q, ((coverPrefixCosetCount f q c r : ℝ) - μ) := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hunit c (Finset.mem_range.mp hc),
              mul_one, abs_of_nonneg (sub_nonneg.mpr (hμ c (Finset.mem_range.mp hc)))]
  have hsum_real : ∑ c ∈ Finset.range q, (coverPrefixCosetCount f q c r : ℝ) =
      (rankGrowth f r : ℝ) + 1 := by
    exact_mod_cast sum_coverPrefixCosetCount f hq r
  rw [Finset.sum_sub_distrib, hsum_real, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htri
  linarith

/-- **Sharp Zero-Loss Fourier–Coset Contraction Theorem (Additive Characters `e(a x / q)`)**:
For every bijection `f : ℕ ≃ ℤ`, modulus `q ≥ 2`, nontrivial frequency `1 ≤ a < q`, radius `r`,
and any lower bound `μ ≤ #(P(f, r) ∩ (qℤ + c))` (`∀ c < q`):
`q * μ + ‖∑ x ∈ coverPrefix f r, Complex.exp (2 * π * I * a * x / q)‖ ≤ rankGrowth f r + 1`. -/
theorem sharp_fourier_coset_contraction (f : ℕ ≃ ℤ) {q a : ℕ} (hq : 2 ≤ q)
    (ha1 : 1 ≤ a) (haq : a < q) (r : ℕ)
    (μ : ℝ) (hμ : ∀ c : ℕ, c < q → μ ≤ (coverPrefixCosetCount f q c r : ℝ)) :
    (q : ℝ) * μ +
      ‖∑ x ∈ coverPrefix f r,
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (x : ℂ) / (q : ℂ))‖ ≤
      (rankGrowth f r : ℝ) + 1 := by
  let χ : ℤ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (x : ℂ) / (q : ℂ))
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hper : ∀ x : ℤ, χ x = χ (x % (q : ℤ)) := fun x => by
    dsimp only [χ]
    have hdiv : (x : ℂ) = (q : ℂ) * ((x / (q : ℤ) : ℤ) : ℂ) + ((x % (q : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast (Int.mul_ediv_add_emod x (q : ℤ)).symm
    have harg : 2 * ↑Real.pi * Complex.I * ↑a * ↑x / ↑q =
        2 * ↑Real.pi * Complex.I * ↑a * ↑(x % ↑q) / ↑q +
          ((a * (x / (q : ℤ)) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      rw [hdiv]
      push_cast
      field_simp [hqC]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hunit : ∀ c : ℕ, c < q → ‖χ (c : ℤ)‖ = 1 := fun c _ => by
    dsimp only [χ]
    have harg : 2 * ↑Real.pi * Complex.I * ↑a * ((c : ℤ) : ℂ) / ↑q =
        ((2 * Real.pi * (a : ℝ) * (c : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hmean : ∑ c ∈ Finset.range q, χ (c : ℤ) = 0 := by
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ))
    have hpow : ∀ c : ℕ, χ (c : ℤ) = ω ^ c := fun c => by
      dsimp only [χ, ω]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    have hωq : ω ^ q = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * ↑Real.pi * Complex.I * ↑a / ↑q) =
          (a : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hqC]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hratio : ((a : ℂ) / (q : ℂ)) * (2 * ↑Real.pi * Complex.I) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        calc ((a : ℂ) / (q : ℂ)) * (2 * ↑Real.pi * Complex.I)
            = 2 * ↑Real.pi * Complex.I * ↑a / ↑q := by ring
          _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
      have hdiv_eq : (a : ℂ) / (q : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi_ne hratio
      have hmul_eq : (a : ℂ) = (k : ℂ) * (q : ℂ) := (div_eq_iff hqC).mp hdiv_eq
      have hZ : (a : ℤ) = k * (q : ℤ) := by exact_mod_cast hmul_eq
      have hpos : 0 < k * (q : ℤ) := by omega
      have hk_pos : 1 ≤ k := by nlinarith
      nlinarith
    have hgeom : (ω - 1) * ∑ c ∈ Finset.range q, ω ^ c = ω ^ q - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hωq, sub_self] at hgeom
    have hsum0 : ∑ c ∈ Finset.range q, ω ^ c = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne1)
    calc ∑ c ∈ Finset.range q, χ (c : ℤ)
        = ∑ c ∈ Finset.range q, ω ^ c := Finset.sum_congr rfl (fun c _ => hpow c)
      _ = 0 := hsum0
  exact sharp_character_coset_contraction f (by omega) r χ hper hunit hmean μ hμ

end Erdos195
