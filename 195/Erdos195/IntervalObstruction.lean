module

public import Erdos195.IntervalPropagation
public import Erdos195.ScaleOverlap
public import Erdos195.ScaleTransfer
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- Positive tail records seed an interval of comparisons. Two iterates of
the propagation rule overlap and force two consecutive drops in magnitude. -/
theorem interval_obstruction {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hc : 3 < C) (hC : C < (3 + Real.sqrt 17)/2)
    (hr : BoundedRatio f C 0) : False := by
  obtain ⟨A,B,ha,hab,hb,gap,small,huv⟩ := propagation_parameters hc hC
  have hc0 : 0 < C := by linarith
  have hb0 := ha.trans hab
  have hu : 0 < A/(2-B) := div_pos ha (by linarith)
  obtain ⟨p,q,hp,hpq,hq,k,low,high⟩ := scale_overlap ha hab (by linarith) hu huv
  have step := leads_interval_step hno hr hc0 ha hb gap hab small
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
  have hex : ∃ i : ℕ, max N 1 ≤ f i := ⟨f.symm (max N 1), by simp⟩
  let i := Nat.find hex
  have hx : max N 1 ≤ f i := Nat.find_spec hex
  have hx0 : 0 < f i := by omega
  have lead : LeadsInterval f A B (f i) := by
    apply leads_of_fourth hno hr hc0 ha hb gap hx0
    intro b _ hi
    have bx : b < f i := by
      have h : (0 : ℝ) < f i := by exact_mod_cast hx0
      exact_mod_cast (show (b : ℝ) < f i by linarith [mul_lt_mul_of_pos_right hb h])
    rw [f.symm_apply_apply]
    have hle : i ≤ f.symm (2*f i-b) := Nat.find_min' hex (by rw [f.apply_symm_apply]; omega)
    exact lt_of_le_of_ne hle (fun h => bx.ne (by
      have he := congrArg f h
      rw [f.apply_symm_apply] at he
      omega))
  obtain ⟨lp,lq,l₁,l₂,l₃,l₄,l₅⟩ := hN (f i) (by omega)
  let r := ⌊q^k * (f i : ℝ)⌋
  let s := ⌊p^k * (f i : ℝ)⌋
  let z := ⌊t*p^k * (f i : ℝ)⌋
  have rs : f.symm r < f.symm s := lq lead s l₁ l₂
  have sz : f.symm s < f.symm z := lp lead z l₃ l₄
  have r0 : (0 : ℝ) < r := by simpa [r] using l₅
  have s0 : (0 : ℝ) < s := (mul_pos ha r0).trans l₁
  have z0 : (0 : ℝ) < z := (mul_pos ha s0).trans l₃
  have sr : (s : ℝ) < 1/2 * r := l₂.trans (mul_lt_mul_of_pos_right hb r0)
  have zs : (z : ℝ) < 1/2 * s := l₄.trans (mul_lt_mul_of_pos_right hb s0)
  apply lt_asymm (rs.trans sz)
  apply hr
  rw [abs_of_pos z0, abs_of_pos r0]
  have hc4 : C < 4 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]
  linarith [mul_lt_mul_of_pos_right hc4 z0]

/-- No bounded-ratio avoiding listing below the positive root of X² - 3X - 2,
even with arbitrary real additive slack. -/
theorem boundedRatio_lt_interval_root_with_slack {f : ℕ ≃ ℤ}
    (hno : ¬ HasMonotoneAP f 4) {C K : ℝ} (hC : C < (3 + Real.sqrt 17)/2)
    (hbr : BoundedRatio f C K) : False := by
  have hweak : BoundedRatio f (max C 3) K := by
    intro x y h
    exact hbr x y (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (abs_nonneg _)) le_rfl) h)
  have h3 : (3 : ℝ) < (3 + Real.sqrt 17)/2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17), Real.sqrt_nonneg 17]
  obtain ⟨D,hD,hlt⟩ := exists_between (max_lt hC h3)
  obtain ⟨g,hg,hgbr,_⟩ := record_reduction hno hweak hD
    (le_trans (by norm_num : (0 : ℝ) ≤ 3) (le_max_right _ _)) 1 (by decide)
  exact interval_obstruction hg ((le_max_right _ _).trans_lt hD) hlt hgbr

end Erdos195
