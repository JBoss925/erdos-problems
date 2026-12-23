module

public import Erdos195.RecordReduction
public import Erdos195.BoundedRatioAndBase3
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

private theorem middle {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {a b c d : ℤ} (hab : f.symm a < f.symm b) (hcd : f.symm c < f.symm d)
    (hc : c = 2*b-a) (hd : d = 3*b-2*a) : f.symm c < f.symm b := by
  have hne : c ≠ b := by
    intro h
    exact (ne_of_lt hab) (congrArg f.symm (by omega))
  rcases lt_or_gt_of_ne (f.symm.injective.ne hne) with h | h
  · exact h
  · subst c d
    exact ((fourFree_symm_iff f).mpr hno a b hab h hcd).elim

private theorem radial {f : ℕ ≃ ℤ} {C : ℝ} (hbr : BoundedRatio f C 0)
    (hC : C < 17 / 5) (a b : ℤ) (h : 17 * |a| ≤ 5 * |b|) (hb : b ≠ 0) :
    f.symm a < f.symm b := by
  apply hbr
  have he : (17 : ℝ) * |(a : ℝ)| ≤ 5 * |(b : ℝ)| := by exact_mod_cast h
  by_cases ha : a = 0
  · simp [ha, hb]
  · have hp : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
    linarith [mul_lt_mul_of_pos_right hC hp]

/-- A finite obstruction at a positive tail record. Each derived comparison
uses transitivity or the two known steps of a four-term arithmetic progression. -/
theorem record_obstruction {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 17 / 5) (hbr : BoundedRatio f C 0)
    (rec : ∀ y : ℤ, 150 < y → f.symm 150 < f.symm y) : False := by
  have h0_2 : f.symm 0 < f.symm 2 := radial hbr hC 0 2 (by decide) (by decide)
  have h4_14 : f.symm 4 < f.symm 14 := radial hbr hC 4 14 (by decide) (by decide)
  have hm2_13 : f.symm (-2) < f.symm 13 := radial hbr hC (-2) 13 (by decide) (by decide)
  have hm1_6 : f.symm (-1) < f.symm 6 := radial hbr hC (-1) 6 (by decide) (by decide)
  have h13_45 : f.symm 13 < f.symm 45 := radial hbr hC 13 45 (by decide) (by decide)
  have hm5_20 : f.symm (-5) < f.symm 20 := radial hbr hC (-5) 20 (by decide) (by decide)
  have h45_154 : f.symm 45 < f.symm 154 := radial hbr hC 45 154 (by decide) (by decide)
  have hm11_44 : f.symm (-11) < f.symm 44 := radial hbr hC (-11) 44 (by decide) (by decide)
  have hm4_20 : f.symm (-4) < f.symm 20 := radial hbr hC (-4) 20 (by decide) (by decide)
  have h44_150 : f.symm 44 < f.symm 150 := radial hbr hC 44 150 (by decide) (by decide)
  have hm14_68 : f.symm (-14) < f.symm 68 := radial hbr hC (-14) 68 (by decide) (by decide)
  have h150_232 : f.symm 150 < f.symm 232 := rec 232 (by decide)
  have h150_68 : f.symm 150 < f.symm 68 := middle hno hm14_68 h150_232 rfl rfl
  have h44_68 : f.symm 44 < f.symm 68 := lt_trans h44_150 h150_68
  have h44_20 : f.symm 44 < f.symm 20 := middle hno hm4_20 h44_68 rfl rfl
  have h20_99 : f.symm 20 < f.symm 99 := radial hbr hC 20 99 (by decide) (by decide)
  have h44_99 : f.symm 44 < f.symm 99 := lt_trans h44_20 h20_99
  have h154_99 : f.symm 154 < f.symm 99 := closed_three_ap_law hno hm11_44 h44_99 rfl
  have h12_41 : f.symm 12 < f.symm 41 := radial hbr hC 12 41 (by decide) (by decide)
  have h41_150 : f.symm 41 < f.symm 150 := radial hbr hC 41 150 (by decide) (by decide)
  have hm10_70 : f.symm (-10) < f.symm 70 := radial hbr hC (-10) 70 (by decide) (by decide)
  have h150_230 : f.symm 150 < f.symm 230 := rec 230 (by decide)
  have h150_70 : f.symm 150 < f.symm 70 := middle hno hm10_70 h150_230 rfl rfl
  have h41_70 : f.symm 41 < f.symm 70 := lt_trans h41_150 h150_70
  have h99_70 : f.symm 99 < f.symm 70 := closed_three_ap_law hno h12_41 h41_70 rfl
  have h154_70 : f.symm 154 < f.symm 70 := lt_trans h154_99 h99_70
  have h45_70 : f.symm 45 < f.symm 70 := lt_trans h45_154 h154_70
  have h45_20 : f.symm 45 < f.symm 20 := middle hno hm5_20 h45_70 rfl rfl
  have h13_20 : f.symm 13 < f.symm 20 := lt_trans h13_45 h45_20
  have h13_6 : f.symm 13 < f.symm 6 := middle hno hm1_6 h13_20 rfl rfl
  have hm2_6 : f.symm (-2) < f.symm 6 := lt_trans hm2_13 h13_6
  have h14_48 : f.symm 14 < f.symm 48 := radial hbr hC 14 48 (by decide) (by decide)
  have hm4_22 : f.symm (-4) < f.symm 22 := radial hbr hC (-4) 22 (by decide) (by decide)
  have h48_164 : f.symm 48 < f.symm 164 := radial hbr hC 48 164 (by decide) (by decide)
  have hm13_46 : f.symm (-13) < f.symm 46 := radial hbr hC (-13) 46 (by decide) (by decide)
  have hm6_43 : f.symm (-6) < f.symm 43 := radial hbr hC (-6) 43 (by decide) (by decide)
  have hm3_20 : f.symm (-3) < f.symm 20 := radial hbr hC (-3) 20 (by decide) (by decide)
  have h43_150 : f.symm 43 < f.symm 150 := radial hbr hC 43 150 (by decide) (by decide)
  have hm18_66 : f.symm (-18) < f.symm 66 := radial hbr hC (-18) 66 (by decide) (by decide)
  have h150_234 : f.symm 150 < f.symm 234 := rec 234 (by decide)
  have h150_66 : f.symm 150 < f.symm 66 := middle hno hm18_66 h150_234 rfl rfl
  have h43_66 : f.symm 43 < f.symm 66 := lt_trans h43_150 h150_66
  have h43_20 : f.symm 43 < f.symm 20 := middle hno hm3_20 h43_66 rfl rfl
  have hm6_20 : f.symm (-6) < f.symm 20 := lt_trans hm6_43 h43_20
  have h46_159 : f.symm 46 < f.symm 159 := radial hbr hC 46 159 (by decide) (by decide)
  have hm12_45 : f.symm (-12) < f.symm 45 := radial hbr hC (-12) 45 (by decide) (by decide)
  have h20_102 : f.symm 20 < f.symm 102 := radial hbr hC 20 102 (by decide) (by decide)
  have h45_102 : f.symm 45 < f.symm 102 := lt_trans h45_20 h20_102
  have h159_102 : f.symm 159 < f.symm 102 := closed_three_ap_law hno hm12_45 h45_102 rfl
  have h12_42 : f.symm 12 < f.symm 42 := radial hbr hC 12 42 (by decide) (by decide)
  have h42_150 : f.symm 42 < f.symm 150 := radial hbr hC 42 150 (by decide) (by decide)
  have hm6_72 : f.symm (-6) < f.symm 72 := radial hbr hC (-6) 72 (by decide) (by decide)
  have h150_228 : f.symm 150 < f.symm 228 := rec 228 (by decide)
  have h150_72 : f.symm 150 < f.symm 72 := middle hno hm6_72 h150_228 rfl rfl
  have h42_72 : f.symm 42 < f.symm 72 := lt_trans h42_150 h150_72
  have h102_72 : f.symm 102 < f.symm 72 := closed_three_ap_law hno h12_42 h42_72 rfl
  have h159_72 : f.symm 159 < f.symm 72 := lt_trans h159_102 h102_72
  have h46_72 : f.symm 46 < f.symm 72 := lt_trans h46_159 h159_72
  have h46_20 : f.symm 46 < f.symm 20 := middle hno hm6_20 h46_72 rfl rfl
  have h20_105 : f.symm 20 < f.symm 105 := radial hbr hC 20 105 (by decide) (by decide)
  have h46_105 : f.symm 46 < f.symm 105 := lt_trans h46_20 h20_105
  have h164_105 : f.symm 164 < f.symm 105 := closed_three_ap_law hno hm13_46 h46_105 rfl
  have h12_43 : f.symm 12 < f.symm 43 := radial hbr hC 12 43 (by decide) (by decide)
  have hm2_74 : f.symm (-2) < f.symm 74 := radial hbr hC (-2) 74 (by decide) (by decide)
  have h150_226 : f.symm 150 < f.symm 226 := rec 226 (by decide)
  have h150_74 : f.symm 150 < f.symm 74 := middle hno hm2_74 h150_226 rfl rfl
  have h43_74 : f.symm 43 < f.symm 74 := lt_trans h43_150 h150_74
  have h105_74 : f.symm 105 < f.symm 74 := closed_three_ap_law hno h12_43 h43_74 rfl
  have h164_74 : f.symm 164 < f.symm 74 := lt_trans h164_105 h105_74
  have h48_74 : f.symm 48 < f.symm 74 := lt_trans h48_164 h164_74
  have h48_22 : f.symm 48 < f.symm 22 := middle hno hm4_22 h48_74 rfl rfl
  have h14_22 : f.symm 14 < f.symm 22 := lt_trans h14_48 h48_22
  have h14_6 : f.symm 14 < f.symm 6 := middle hno hm2_6 h14_22 rfl rfl
  have h4_6 : f.symm 4 < f.symm 6 := lt_trans h4_14 h14_6
  have h4_2 : f.symm 4 < f.symm 2 := middle hno h0_2 h4_6 rfl rfl
  have h2_12 : f.symm 2 < f.symm 12 := radial hbr hC 2 12 (by decide) (by decide)
  have h4_12 : f.symm 4 < f.symm 12 := lt_trans h4_2 h2_12
  have h12_20 : f.symm 12 < f.symm 20 := lt_trans h12_43 h43_20
  have h4_m4 : f.symm 4 < f.symm (-4) := closed_three_ap_backward_law hno h4_12 h12_20 rfl
  have hm4_14 : f.symm (-4) < f.symm 14 := radial hbr hC (-4) 14 (by decide) (by decide)
  have h6_40 : f.symm 6 < f.symm 40 := radial hbr hC 6 40 (by decide) (by decide)
  have h14_40 : f.symm 14 < f.symm 40 := lt_trans h14_6 h6_40
  have h40_150 : f.symm 40 < f.symm 150 := radial hbr hC 40 150 (by decide) (by decide)
  have h40_66 : f.symm 40 < f.symm 66 := lt_trans h40_150 h150_66
  have h14_m12 : f.symm 14 < f.symm (-12) := closed_three_ap_backward_law hno h14_40 h40_66 rfl
  have hm4_m12 : f.symm (-4) < f.symm (-12) := lt_trans hm4_14 h14_m12
  have hm20_m12 : f.symm (-20) < f.symm (-12) := closed_three_ap_law hno h4_m4 hm4_m12 rfl
  have hm12_51 : f.symm (-12) < f.symm 51 := radial hbr hC (-12) 51 (by decide) (by decide)
  have hm20_51 : f.symm (-20) < f.symm 51 := lt_trans hm20_m12 hm12_51
  have hm5_23 : f.symm (-5) < f.symm 23 := radial hbr hC (-5) 23 (by decide) (by decide)
  have h51_175 : f.symm 51 < f.symm 175 := radial hbr hC 51 175 (by decide) (by decide)
  have hm14_49 : f.symm (-14) < f.symm 49 := radial hbr hC (-14) 49 (by decide) (by decide)
  have hm3_23 : f.symm (-3) < f.symm 23 := radial hbr hC (-3) 23 (by decide) (by decide)
  have h49_167 : f.symm 49 < f.symm 167 := radial hbr hC 49 167 (by decide) (by decide)
  have hm13_47 : f.symm (-13) < f.symm 47 := radial hbr hC (-13) 47 (by decide) (by decide)
  have hm3_22 : f.symm (-3) < f.symm 22 := radial hbr hC (-3) 22 (by decide) (by decide)
  have h47_161 : f.symm 47 < f.symm 161 := radial hbr hC 47 161 (by decide) (by decide)
  have hm13_45 : f.symm (-13) < f.symm 45 := radial hbr hC (-13) 45 (by decide) (by decide)
  have h20_103 : f.symm 20 < f.symm 103 := radial hbr hC 20 103 (by decide) (by decide)
  have h45_103 : f.symm 45 < f.symm 103 := lt_trans h45_20 h20_103
  have h161_103 : f.symm 161 < f.symm 103 := closed_three_ap_law hno hm13_45 h45_103 rfl
  have h10_41 : f.symm 10 < f.symm 41 := radial hbr hC 10 41 (by decide) (by decide)
  have h41_72 : f.symm 41 < f.symm 72 := lt_trans h41_150 h150_72
  have h103_72 : f.symm 103 < f.symm 72 := closed_three_ap_law hno h10_41 h41_72 rfl
  have h161_72 : f.symm 161 < f.symm 72 := lt_trans h161_103 h103_72
  have h47_72 : f.symm 47 < f.symm 72 := lt_trans h47_161 h161_72
  have h47_22 : f.symm 47 < f.symm 22 := middle hno hm3_22 h47_72 rfl rfl
  have h22_107 : f.symm 22 < f.symm 107 := radial hbr hC 22 107 (by decide) (by decide)
  have h47_107 : f.symm 47 < f.symm 107 := lt_trans h47_22 h22_107
  have h167_107 : f.symm 167 < f.symm 107 := closed_three_ap_law hno hm13_47 h47_107 rfl
  have h11_43 : f.symm 11 < f.symm 43 := radial hbr hC 11 43 (by decide) (by decide)
  have h0_75 : f.symm 0 < f.symm 75 := radial hbr hC 0 75 (by decide) (by decide)
  have h150_225 : f.symm 150 < f.symm 225 := rec 225 (by decide)
  have h150_75 : f.symm 150 < f.symm 75 := middle hno h0_75 h150_225 rfl rfl
  have h43_75 : f.symm 43 < f.symm 75 := lt_trans h43_150 h150_75
  have h107_75 : f.symm 107 < f.symm 75 := closed_three_ap_law hno h11_43 h43_75 rfl
  have h167_75 : f.symm 167 < f.symm 75 := lt_trans h167_107 h107_75
  have h49_75 : f.symm 49 < f.symm 75 := lt_trans h49_167 h167_75
  have h49_23 : f.symm 49 < f.symm 23 := middle hno hm3_23 h49_75 rfl rfl
  have h23_112 : f.symm 23 < f.symm 112 := radial hbr hC 23 112 (by decide) (by decide)
  have h49_112 : f.symm 49 < f.symm 112 := lt_trans h49_23 h23_112
  have h175_112 : f.symm 175 < f.symm 112 := closed_three_ap_law hno hm14_49 h49_112 rfl
  have h13_46 : f.symm 13 < f.symm 46 := radial hbr hC 13 46 (by decide) (by decide)
  have h20_79 : f.symm 20 < f.symm 79 := radial hbr hC 20 79 (by decide) (by decide)
  have h46_79 : f.symm 46 < f.symm 79 := lt_trans h46_20 h20_79
  have h112_79 : f.symm 112 < f.symm 79 := closed_three_ap_law hno h13_46 h46_79 rfl
  have h175_79 : f.symm 175 < f.symm 79 := lt_trans h175_112 h112_79
  have h51_79 : f.symm 51 < f.symm 79 := lt_trans h51_175 h175_79
  have h51_23 : f.symm 51 < f.symm 23 := middle hno hm5_23 h51_79 rfl rfl
  have h23_122 : f.symm 23 < f.symm 122 := radial hbr hC 23 122 (by decide) (by decide)
  have h51_122 : f.symm 51 < f.symm 122 := lt_trans h51_23 h23_122
  have h193_122 : f.symm 193 < f.symm 122 := closed_three_ap_law hno hm20_51 h51_122 rfl
  have hm13_50 : f.symm (-13) < f.symm 50 := radial hbr hC (-13) 50 (by decide) (by decide)
  have h6_32 : f.symm 6 < f.symm 32 := radial hbr hC 6 32 (by decide) (by decide)
  have h14_32 : f.symm 14 < f.symm 32 := lt_trans h14_6 h6_32
  have h50_32 : f.symm 50 < f.symm 32 := closed_three_ap_law hno hm4_14 h14_32 rfl
  have hm13_32 : f.symm (-13) < f.symm 32 := lt_trans hm13_50 h50_32
  have h32_150 : f.symm 32 < f.symm 150 := radial hbr hC 32 150 (by decide) (by decide)
  have h4_77 : f.symm 4 < f.symm 77 := radial hbr hC 4 77 (by decide) (by decide)
  have h150_223 : f.symm 150 < f.symm 223 := rec 223 (by decide)
  have h150_77 : f.symm 150 < f.symm 77 := middle hno h4_77 h150_223 rfl rfl
  have h32_77 : f.symm 32 < f.symm 77 := lt_trans h32_150 h150_77
  have h122_77 : f.symm 122 < f.symm 77 := closed_three_ap_law hno hm13_32 h32_77 rfl
  have h6_35 : f.symm 6 < f.symm 35 := radial hbr hC 6 35 (by decide) (by decide)
  have h14_35 : f.symm 14 < f.symm 35 := lt_trans h14_6 h6_35
  have h35_127 : f.symm 35 < f.symm 127 := radial hbr hC 35 127 (by decide) (by decide)
  have hm15_56 : f.symm (-15) < f.symm 56 := radial hbr hC (-15) 56 (by decide) (by decide)
  have hm8_37 : f.symm (-8) < f.symm 37 := radial hbr hC (-8) 37 (by decide) (by decide)
  have h37_150 : f.symm 37 < f.symm 150 := radial hbr hC 37 150 (by decide) (by decide)
  have h14_82 : f.symm 14 < f.symm 82 := radial hbr hC 14 82 (by decide) (by decide)
  have h150_218 : f.symm 150 < f.symm 218 := rec 218 (by decide)
  have h150_82 : f.symm 150 < f.symm 82 := middle hno h14_82 h150_218 rfl rfl
  have h37_82 : f.symm 37 < f.symm 82 := lt_trans h37_150 h150_82
  have h127_82 : f.symm 127 < f.symm 82 := closed_three_ap_law hno hm8_37 h37_82 rfl
  have h10_34 : f.symm 10 < f.symm 34 := radial hbr hC 10 34 (by decide) (by decide)
  have h34_133 : f.symm 34 < f.symm 133 := radial hbr hC 34 133 (by decide) (by decide)
  have hm17_58 : f.symm (-17) < f.symm 58 := radial hbr hC (-17) 58 (by decide) (by decide)
  have hm5_41 : f.symm (-5) < f.symm 41 := radial hbr hC (-5) 41 (by decide) (by decide)
  have h24_87 : f.symm 24 < f.symm 87 := radial hbr hC 24 87 (by decide) (by decide)
  have h150_213 : f.symm 150 < f.symm 213 := rec 213 (by decide)
  have h150_87 : f.symm 150 < f.symm 87 := middle hno h24_87 h150_213 rfl rfl
  have h41_87 : f.symm 41 < f.symm 87 := lt_trans h41_150 h150_87
  have h133_87 : f.symm 133 < f.symm 87 := closed_three_ap_law hno hm5_41 h41_87 rfl
  have h9_35 : f.symm 9 < f.symm 35 := radial hbr hC 9 35 (by decide) (by decide)
  have h35_138 : f.symm 35 < f.symm 138 := radial hbr hC 35 138 (by decide) (by decide)
  have hm16_61 : f.symm (-16) < f.symm 61 := radial hbr hC (-16) 61 (by decide) (by decide)
  have hm6_42 : f.symm (-6) < f.symm 42 := radial hbr hC (-6) 42 (by decide) (by decide)
  have h0_10 : f.symm 0 < f.symm 10 := radial hbr hC 0 10 (by decide) (by decide)
  have h10_43 : f.symm 10 < f.symm 43 := radial hbr hC 10 43 (by decide) (by decide)
  have h10_20 : f.symm 10 < f.symm 20 := lt_trans h10_43 h43_20
  have h30_20 : f.symm 30 < f.symm 20 := closed_three_ap_law hno h0_10 h10_20 rfl
  have h20_90 : f.symm 20 < f.symm 90 := radial hbr hC 20 90 (by decide) (by decide)
  have h30_90 : f.symm 30 < f.symm 90 := lt_trans h30_20 h20_90
  have h150_210 : f.symm 150 < f.symm 210 := rec 210 (by decide)
  have h150_90 : f.symm 150 < f.symm 90 := middle hno h30_90 h150_210 rfl rfl
  have h42_90 : f.symm 42 < f.symm 90 := lt_trans h42_150 h150_90
  have h138_90 : f.symm 138 < f.symm 90 := closed_three_ap_law hno hm6_42 h42_90 rfl
  have h9_36 : f.symm 9 < f.symm 36 := radial hbr hC 9 36 (by decide) (by decide)
  have h36_144 : f.symm 36 < f.symm 144 := radial hbr hC 36 144 (by decide) (by decide)
  have hm18_63 : f.symm (-18) < f.symm 63 := radial hbr hC (-18) 63 (by decide) (by decide)
  have hm6_44 : f.symm (-6) < f.symm 44 := radial hbr hC (-6) 44 (by decide) (by decide)
  have h20_94 : f.symm 20 < f.symm 94 := radial hbr hC 20 94 (by decide) (by decide)
  have h44_94 : f.symm 44 < f.symm 94 := lt_trans h44_20 h20_94
  have h144_94 : f.symm 144 < f.symm 94 := closed_three_ap_law hno hm6_44 h44_94 rfl
  have h10_38 : f.symm 10 < f.symm 38 := radial hbr hC 10 38 (by decide) (by decide)
  have h38_150 : f.symm 38 < f.symm 150 := radial hbr hC 38 150 (by decide) (by decide)
  have h38_66 : f.symm 38 < f.symm 66 := lt_trans h38_150 h150_66
  have h94_66 : f.symm 94 < f.symm 66 := closed_three_ap_law hno h10_38 h38_66 rfl
  have h66_225 : f.symm 66 < f.symm 225 := radial hbr hC 66 225 (by decide) (by decide)
  have h94_225 : f.symm 94 < f.symm 225 := lt_trans h94_66 h66_225
  have h144_225 : f.symm 144 < f.symm 225 := lt_trans h144_94 h94_225
  have h144_63 : f.symm 144 < f.symm 63 := middle hno hm18_63 h144_225 rfl rfl
  have h36_63 : f.symm 36 < f.symm 63 := lt_trans h36_144 h144_63
  have h90_63 : f.symm 90 < f.symm 63 := closed_three_ap_law hno h9_36 h36_63 rfl
  have h63_215 : f.symm 63 < f.symm 215 := radial hbr hC 63 215 (by decide) (by decide)
  have h90_215 : f.symm 90 < f.symm 215 := lt_trans h90_63 h63_215
  have h138_215 : f.symm 138 < f.symm 215 := lt_trans h138_90 h90_215
  have h138_61 : f.symm 138 < f.symm 61 := middle hno hm16_61 h138_215 rfl rfl
  have h35_61 : f.symm 35 < f.symm 61 := lt_trans h35_138 h138_61
  have h87_61 : f.symm 87 < f.symm 61 := closed_three_ap_law hno h9_35 h35_61 rfl
  have h61_208 : f.symm 61 < f.symm 208 := radial hbr hC 61 208 (by decide) (by decide)
  have h87_208 : f.symm 87 < f.symm 208 := lt_trans h87_61 h61_208
  have h133_208 : f.symm 133 < f.symm 208 := lt_trans h133_87 h87_208
  have h133_58 : f.symm 133 < f.symm 58 := middle hno hm17_58 h133_208 rfl rfl
  have h34_58 : f.symm 34 < f.symm 58 := lt_trans h34_133 h133_58
  have h82_58 : f.symm 82 < f.symm 58 := closed_three_ap_law hno h10_34 h34_58 rfl
  have h58_198 : f.symm 58 < f.symm 198 := radial hbr hC 58 198 (by decide) (by decide)
  have h82_198 : f.symm 82 < f.symm 198 := lt_trans h82_58 h58_198
  have h127_198 : f.symm 127 < f.symm 198 := lt_trans h127_82 h82_198
  have h127_56 : f.symm 127 < f.symm 56 := middle hno hm15_56 h127_198 rfl rfl
  have h35_56 : f.symm 35 < f.symm 56 := lt_trans h35_127 h127_56
  have h77_56 : f.symm 77 < f.symm 56 := closed_three_ap_law hno h14_35 h35_56 rfl
  have h56_193 : f.symm 56 < f.symm 193 := radial hbr hC 56 193 (by decide) (by decide)
  have h77_193 : f.symm 77 < f.symm 193 := lt_trans h77_56 h56_193
  have h122_193 : f.symm 122 < f.symm 193 := lt_trans h122_77 h77_193
  exact (not_lt_of_ge h122_193.le) h193_122

/-- Even arbitrary additive slack cannot rescue a ratio below 17/5. -/
theorem boundedRatio_lt_seventeen_fifths_with_slack {f : ℕ ≃ ℤ}
    (hno : ¬ HasMonotoneAP f 4) {C K : ℝ} (hC : C < 17 / 5)
    (hbr : BoundedRatio f C K) : False := by
  have hweak : BoundedRatio f (max C 0) K := by
    intro x y h
    apply hbr
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (abs_nonneg _)) le_rfl) h
  obtain ⟨D, hD, hlt⟩ := exists_between (max_lt hC (by norm_num : (0 : ℝ) < 17 / 5))
  obtain ⟨g, hg, hratio, hrec⟩ :=
    record_reduction hno hweak hD (le_max_right _ _) 150 (by decide)
  exact record_obstruction hg hlt hratio hrec

end Erdos195
