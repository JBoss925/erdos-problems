module

public import Erdos195.CommonCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- At the least rank completing a progression for every stride through D,
some stride d still has no progression strictly below this rank. -/
private theorem stride_threshold (p : ℕ → ℕ) {k L D : ℕ} (hk : 0 < k)
    (hD : 0 < D) (hL : k*D < L) :
    ∃ t : ℕ, (∀ d : ℕ, 0 < d → d ≤ D → ∃ a : ℕ, a+k*d < L ∧
      ∀ i : ℕ, i < k → p (a+i*d) ≤ t) ∧
      ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ ∀ a : ℕ, a+k*d < L →
        ∃ i : ℕ, i < k ∧ t ≤ p (a+i*d) := by
  classical
  let P (t : ℕ) := ∀ d : ℕ, 0 < d → d ≤ D → ∃ a : ℕ, a+k*d < L ∧
    ∀ i : ℕ, i < k → p (a+i*d) ≤ t
  have hex : ∃ t, P t := by
    refine ⟨(Finset.range L).sup p,?_⟩
    intro d hd hle
    have h := (Nat.mul_le_mul_left k hle).trans_lt hL
    refine ⟨0,by omega,?_⟩
    intro i hi
    exact Finset.le_sup (f := p) (Finset.mem_range.mpr (by nlinarith))
  let t := Nat.find hex
  refine ⟨t,Nat.find_spec hex,?_⟩
  by_contra! hn
  obtain ⟨a,_,ha⟩ := hn D hD le_rfl
  have ht := ha 0 hk
  apply Nat.find_min hex (show t-1 < t by omega)
  intro d hd hle
  obtain ⟨b,hb,h⟩ := hn d hd hle
  exact ⟨b,hb,fun i hi => Nat.le_sub_one_of_lt (h i hi)⟩

/-- If every k-run of step d meets the ranks ≥t then each pair of
consecutive k-runs contains a rank strictly larger than t. -/
private theorem stride_strict {p : ℕ → ℕ} (hp : Function.Injective p)
    {k L d t : ℕ} (hd : 0 < d)
    (high : ∀ a : ℕ, a+k*d < L → ∃ i : ℕ, i < k ∧ t ≤ p (a+i*d))
    (s : ℕ) (hs : s+2*k*d < L) :
    ∃ i : ℕ, i < 2*k ∧ t < p (s+i*d) := by
  obtain ⟨i,hi,h₁⟩ := high s (by nlinarith)
  obtain ⟨j,hj,h₂⟩ := high (s+k*d) (by nlinarith)
  by_cases h : t < p (s+i*d)
  · exact ⟨i,by omega,h⟩
  refine ⟨k+j,by omega,?_⟩
  rw [show s+(k+j)*d = s+k*d+j*d by ring]
  have hne : p (s+i*d) ≠ p (s+k*d+j*d) := hp.ne (by nlinarith)
  omega

/-- In every B-point d-window a rank between the two thresholds must
occur. Color consecutive 2k-blocks by a high offset. A monochromatic
progression selects a high run whose stride is at most B*d. -/
private theorem stride_pivot {p : ℕ → ℕ} (hp : Function.Injective p)
    {k V L d t u : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hV : ∀ c : ℕ → Fin (2*k), HasMonoAP c k V)
    (high : ∀ a : ℕ, a+k*d < L → ∃ i : ℕ, i < k ∧ t ≤ p (a+i*d))
    (low : ∀ e : ℕ, 0 < e → e ≤ 2*k*(V+1)*d →
      ∀ a : ℕ, a+k*e < L → ∃ i : ℕ, i < k ∧ p (a+i*e) ≤ u)
    (s : ℕ) (hs : s+2*k*(V+1)*d < L) :
    ∃ j : ℕ, j < 2*k*(V+1) ∧ t < p (s+j*d) ∧ p (s+j*d) ≤ u := by
  classical
  have win (a : ℕ) (ha : a < V) (b : ℕ) (hb : b < 2*k) :
      2*k*a+b < 2*k*(V+1) := by nlinarith
  have color (a : ℕ) : ∃ b : Fin (2*k), a < V → t < p (s+(2*k*a+b.val)*d) := by
    by_cases ha : a < V
    · have h : 2*k*a+2*k ≤ 2*k*(V+1) := by nlinarith
      obtain ⟨i,hi,ht⟩ := stride_strict hp hd high (s+2*k*a*d) (by
        linarith [Nat.mul_le_mul_right d h])
      exact ⟨⟨i,hi⟩,fun _ => by simpa only [add_mul,add_assoc] using ht⟩
    exact ⟨⟨0,by omega⟩,fun h => (ha h).elim⟩
  choose c hc using color
  obtain ⟨a,e,he,hbound,hmono⟩ := hV c
  have hstep : 2*k*e*d ≤ 2*k*(V+1)*d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))
  have hh := win _ hbound _ (c a).isLt
  obtain ⟨i,hi,hle⟩ := low _ (by positivity) hstep (s+(2*k*a+(c a).val)*d) (by
    linarith [Nat.mul_le_mul_right d hh.le])
  have hidx : a+i*e < V := by nlinarith
  have hgt := hc _ hidx
  rw [hmono i hi] at hgt
  refine ⟨_,win _ hidx _ (c a).isLt,hgt,?_⟩
  convert hle using 2
  ring

/-- Each start in each rank band consumes a distinct (position, offset)
pair. Half the window is available for starts, so at most 2B bands fit. -/
private theorem stride_count {p T d : ℕ → ℕ} {B n : ℕ} (hn : 0 < n)
    (hT : Monotone T)
    (pivots : ∀ i : ℕ, i < 2*B+1 → ∀ s : ℕ, s < n →
      ∃ j : ℕ, j < B ∧ s+j*d i < 2*n ∧
        T i < p (s+j*d i) ∧ p (s+j*d i) ≤ T (i+1)) : False := by
  classical
  choose j hj hw ht hu using fun z : Fin (2*B+1) × Fin n =>
    pivots z.1 z.1.isLt z.2 z.2.isLt
  let encode (z : Fin (2*B+1) × Fin n) : Fin (2*n) × Fin B :=
    (⟨z.2.val+j z*d z.1,hw z⟩,⟨j z,hj z⟩)
  have hinj : Function.Injective encode := by
    intro z w he
    have hpos := congrArg (fun t : Fin (2*n) × Fin B => t.1.val) he
    have hoff := congrArg (fun t : Fin (2*n) × Fin B => t.2.val) he
    dsimp [encode] at hpos hoff
    have ei : z.1.val = w.1.val := by
      rcases lt_trichotomy z.1.val w.1.val with h | h | h
      · have h₁ := (hu z).trans (hT h)
        rw [hpos] at h₁
        exact (not_lt.mpr h₁ (ht w)).elim
      · exact h
      · have h₁ := (hu w).trans (hT h)
        rw [← hpos] at h₁
        exact (not_lt.mpr h₁ (ht z)).elim
    rw [ei,hoff] at hpos
    exact Prod.ext (Fin.ext ei) (Fin.ext (Nat.add_right_cancel hpos))
  have h := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  nlinarith

/-- Every sufficiently long injective list of ranks has two strictly
separated k-term index progressions of the *same* positive stride.
For each stride budget take the first cut completing a run for all
allowed strides. In the absence of separation, growing the budget by B
creates a rank band containing a pivot from every sufficiently early start.
There cannot be 2B+1 disjoint bands of this kind. -/
theorem equal_stride_cut (k : ℕ) (hk : 0 < k) :
    ∃ L : ℕ, 0 < L ∧ ∀ p : ℕ → ℕ, Function.Injective p →
      ∃ a b d t : ℕ, 0 < d ∧ a+k*d < L ∧ b+k*d < L ∧
        (∀ i : ℕ, i < k → p (a+i*d) ≤ t) ∧ ∀ i : ℕ, i < k → t < p (b+i*d) := by
  classical
  obtain ⟨V,hV⟩ := van_der_waerden k hk (2*k) (by omega)
  let B := 2*k*(V+1)
  have hb : 0 < B := by unfold B; positivity
  let A := 2*B+1
  let n := (k+1)*B^A
  have hn : 0 < n := by unfold n; positivity
  let D (i : ℕ) := B^(min i A)
  have hD : Monotone D := fun _ _ h => Nat.pow_le_pow_right hb (min_le_min_right _ h)
  have bound (i : ℕ) : k*D i < 2*n := by
    have h : D i ≤ B^A := Nat.pow_le_pow_right hb (min_le_right _ _)
    have hl := Nat.mul_le_mul_left k h
    have hpow : 0 < B^A := by positivity
    unfold n
    nlinarith
  refine ⟨2*n,by omega,?_⟩
  intro p hp
  choose T complete crit using fun i : ℕ =>
    stride_threshold p hk (show 0 < D i by unfold D; positivity) (bound i)
  choose d hd hd' high using crit
  have hT : Monotone T := by
    intro i j hij
    obtain ⟨a,ha,h⟩ := complete j _ (hd i) ((hd' i).trans (hD hij))
    obtain ⟨l,hl,h₁⟩ := high i a ha
    exact h₁.trans (h l hl)
  by_contra! hno
  apply stride_count (p := p) (d := d) (B := B) hn hT
  intro i hi s hs
  have he : B*d i ≤ D (i+1) := by
    have h1 : i+1 ≤ A := hi
    have h2 : i ≤ A := by omega
    unfold D
    rw [min_eq_left h1,pow_succ']
    exact Nat.mul_le_mul_left _ (by simpa only [D,min_eq_left h2] using hd' i)
  have hwindow : B*d i ≤ n := by
    have h : D (i+1) ≤ B^A := Nat.pow_le_pow_right hb (min_le_right _ _)
    exact he.trans (h.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < k+1)))
  have hlow : ∀ e : ℕ, 0 < e → e ≤ B*d i → ∀ a : ℕ, a+k*e < 2*n →
      ∃ l : ℕ, l < k ∧ p (a+l*e) ≤ T (i+1) := by
    intro e he0 he' a ha
    obtain ⟨b,hb',h⟩ := complete (i+1) e he0 (he'.trans he)
    exact hno b a e (T (i+1)) he0 hb' ha h
  obtain ⟨j,hj,hlo,hhi⟩ :=
    stride_pivot hp hk (hd i) hV (high i) hlow s (show s+B*d i < 2*n by omega)
  have hstep := (Nat.mul_le_mul_right (d i) hj.le).trans hwindow
  exact ⟨j,hj,by omega,hlo,hhi⟩

end Erdos195
