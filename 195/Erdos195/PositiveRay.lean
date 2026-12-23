module

public import Erdos195.ScaleOverlap
public import Erdos195.ScaleTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Erdos195

/-- Only the positive values of the ranking are constrained. -/
def PositiveRatio (r : ℤ → ℕ) (C K : ℝ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → C*x + K < (y : ℝ) → r x < r y

/-- No increasing four-term progression on the positive ray, parametrized
by its two middle terms. -/
def PositiveFourFree (r : ℤ → ℕ) : Prop :=
  ∀ b x : ℤ, 0 < 2*b-x → b < x →
    r (2*b-x) < r b → r b < r x → r x < r (2*x-b) → False

private theorem positive_ratio_obstruction {r : ℤ → ℕ}
    (inj : ∀ a b : ℤ, 0 < a → 0 < b → r a = r b → a = b)
    (free : PositiveFourFree r) {C : ℝ} (hc : 2 < C) (hC : C < 3)
    (hr : PositiveRatio r C 0) : False := by
  -- Work just above the half scale, so 2b-x is always positive.
  let A : ℝ := 1/2
  have ha : 0 < A := by norm_num [A]
  have hgap : A < min (4/7) ((2-A)/C) := by
    apply lt_min (by norm_num [A])
    rw [lt_div_iff₀ (by linarith : 0 < C)]
    unfold A
    linarith
  obtain ⟨B,hab,hb'⟩ := exists_between hgap
  obtain ⟨hb,hsmall⟩ := lt_min_iff.mp hb'
  have hc0 : 0 < C := by linarith
  have small := (lt_div_iff₀ hc0).mp hsmall
  have hb0 := ha.trans hab
  have hu : 0 < A/(2-B) := div_pos ha (by linarith)
  have huv : A/(2-B) < B/(2-A) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < 2-A-B by linarith)]
  let P := fun x : ℤ => ∀ b : ℤ, A*x < (b : ℝ) → (b : ℝ) < B*x → r x < r b
  have force : ∀ x : ℤ, 0 < x →
      (∀ b : ℤ, A*x < (b : ℝ) → (b : ℝ) < B*x → r x < r (2*x-b)) → P x := by
    intro x hx last b lo hi
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hb' := mul_lt_mul_of_pos_right hb hx'
    have hb0 := (mul_pos ha hx').trans lo
    have hbz : 0 < b := by exact_mod_cast hb0
    have hbx : b < x := by exact_mod_cast (show (b : ℝ) < x by linarith)
    have hfirst : 0 < 2*b-x := by
      unfold A at lo
      exact_mod_cast (show 0 < 2*(b : ℝ)-x by linarith)
    have first : r (2*b-x) < r b := by
      apply hr _ _ hfirst hbz
      push_cast
      linarith [mul_lt_mul_of_pos_right hC (show 0 < 2*(b : ℝ)-x by exact_mod_cast hfirst)]
    rcases lt_trichotomy (r x) (r b) with h | h | h
    · exact h
    · exact (hbx.ne (inj _ _ hbz hx h.symm)).elim
    · exact (free b x hfirst hbx first h (last b lo hi)).elim
  have step : ∀ x y : ℤ, 0 < x → A/(2-B)*x < (y : ℝ) →
      (y : ℝ) < B/(2-A)*x → P x → P y := by
    intro x y hx lo hi lead
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hB : 0 < 2-B := by linarith
    have hA : 0 < 2-A := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hB] at lo
    rw [div_mul_eq_mul_div, lt_div_iff₀ hA] at hi
    have hyz : 0 < y := by
      exact_mod_cast (show (0 : ℝ) < y from pos_of_mul_pos_left ((mul_pos ha hx').trans lo) hB.le)
    have hyx : r y < r x := by
      apply hr _ _ hyz hx
      apply lt_of_mul_lt_mul_right _ hA.le
      linarith [mul_lt_mul_of_pos_left hi hc0, mul_lt_mul_of_pos_right small hx']
    apply force y hyz
    intro b h₁ h₂
    exact hyx.trans (lead (2*y-b) (by push_cast; linarith) (by push_cast; linarith))
  obtain ⟨p,q,hp,hpq,hq,k,low,high⟩ := scale_overlap ha hab (by linarith) hu huv
  obtain ⟨t,ht,ht'⟩ := exists_between hab
  have hpk := pow_pos (hu.trans hp) k
  have hqk := pow_pos ((hu.trans hp).trans hpq) k
  have h₁ := mul_lt_mul_of_pos_right ht hpk
  have h₂ := mul_lt_mul_of_pos_right ht' hpk
  -- All comparisons survive rounding simultaneously beyond one cutoff.
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    ((scale_transfer hu hp (hpq.trans hq) step k).and
    ((scale_transfer hu (hp.trans hpq) hq step k).and
    ((floor_scale_lt ha low).and ((floor_lt_scale hb0 high).and
    ((floor_scale_lt ha h₁).and ((floor_lt_scale hb0 h₂).and
    (floor_scale_lt zero_lt_one (show (1 : ℝ)*0 < q^k by simpa using hqk))))))))
  classical
  have hex : ∃ i : ℕ, ∃ x : ℤ, max N 1 ≤ x ∧ r x = i :=
    ⟨r (max N 1), max N 1, le_rfl, rfl⟩
  obtain ⟨x,hx,heq⟩ := Nat.find_spec hex
  have lead : P x := by
    apply force x (by omega)
    intro b _ hi
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have bx : b < x := by exact_mod_cast
      (show (b : ℝ) < x by linarith [mul_lt_mul_of_pos_right hb hx0])
    have hle : r x ≤ r (2*x-b) := heq.symm ▸ Nat.find_min' hex ⟨2*x-b, by omega, rfl⟩
    exact lt_of_le_of_ne hle (fun h => by
      have := inj x (2*x-b) (by omega) (by omega) h
      omega)
  obtain ⟨lp,lq,l₁,l₂,l₃,l₄,l₅⟩ := hN x (by omega)
  let w := ⌊q^k * (x : ℝ)⌋
  let s := ⌊p^k * (x : ℝ)⌋
  let z := ⌊t*p^k * (x : ℝ)⌋
  have rs : r w < r s := lq lead s l₁ l₂
  have sz : r s < r z := lp lead z l₃ l₄
  have r0 : (0 : ℝ) < w := by simpa [w] using l₅
  have s0 : (0 : ℝ) < s := (mul_pos ha r0).trans l₁
  have z0 : (0 : ℝ) < z := (mul_pos ha s0).trans l₃
  have sw : (s : ℝ) < 4/7 * w := l₂.trans (mul_lt_mul_of_pos_right hb r0)
  have zs : (z : ℝ) < 4/7 * s := l₄.trans (mul_lt_mul_of_pos_right hb s0)
  apply lt_asymm (rs.trans sz)
  apply hr _ _ (by exact_mod_cast z0) (by exact_mod_cast r0)
  linarith [mul_lt_mul_of_pos_right hC z0]

/-- Every injective ranking of the positive integers avoiding increasing
four-term APs fails every positive-ray ratio bound below 3, with any slack.
Neither the ranking nor the ratio law is constrained on nonpositive inputs. -/
theorem positiveRatio_lt_three_with_slack {r : ℤ → ℕ}
    (inj : ∀ a b : ℤ, 0 < a → 0 < b → r a = r b → a = b)
    (free : PositiveFourFree r) {C K : ℝ} (hC : C < 3)
    (hr : PositiveRatio r C K) : False := by
  obtain ⟨D,hD,hD'⟩ := exists_between (max_lt hC (by norm_num : (2 : ℝ) < 3))
  obtain ⟨hCD,hD2⟩ := max_lt_iff.mp hD
  obtain ⟨m,hm⟩ := exists_int_gt (max 0 (K/(D-C)))
  obtain ⟨hm0,hK⟩ := max_lt_iff.mp hm
  have hmz : 0 < m := by exact_mod_cast hm0
  have hslack := (div_lt_iff₀ (sub_pos.mpr hCD)).mp hK
  apply positive_ratio_obstruction (r := fun x => r (m*x)) _ _ hD2 hD'
  · intro x y hx hy h
    apply hr _ _ (mul_pos hmz hx) (mul_pos hmz hy)
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    push_cast
    linarith [mul_lt_mul_of_pos_left h hm0,
      mul_le_mul_of_nonneg_left hx1 (mul_pos hm0 (sub_pos.mpr hCD)).le]
  · intro a b ha hb h
    exact mul_left_cancel₀ hmz.ne' (inj _ _ (mul_pos hmz ha) (mul_pos hmz hb) h)
  · intro b x hb hx
    have h := free (m*b) (m*x) (by
      rw [show 2*(m*b)-m*x = m*(2*b-x) by ring]
      exact mul_pos hmz hb) (mul_lt_mul_of_pos_left hx hmz)
    rwa [show 2*(m*b)-m*x = m*(2*b-x) by ring, show 2*(m*x)-m*b = m*(2*x-b) by ring] at h

/-- For listings of all integers it already suffices to bound comparisons
between positive entries. -/
theorem positiveRay_lt_three_with_slack {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C K : ℝ} (hC : C < 3) (hr : PositiveRatio f.symm C K) : False := by
  apply positiveRatio_lt_three_with_slack (r := f.symm) (fun _ _ _ _ h => f.symm.injective h) _ hC hr
  intro b x _ _ hab hbc hcd
  exact lt_asymm hcd (closed_three_ap_law hno hab hbc (by ring))

end Erdos195
