module

public import Erdos195.RecordReduction
public import Erdos195.TailRecord
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
A finite comparison certificate for C < 71/20. A positive record at 380
supplies the initial comparisons alongside the radial bound. Read the
proof from record_obstruction_380 through part1 to part5. Each part
passes only the comparisons needed by subsequent parts. In names of
comparisons, m denotes a minus sign. The last two edges form a cycle.
-/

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
    (hC : C < 71 / 20) (a b : ℤ) (h : 71 * |a| ≤ 20 * |b|) (hb : b ≠ 0) :
    f.symm a < f.symm b := by
  apply hbr
  have he : (71 : ℝ) * |(a : ℝ)| ≤ 20 * |(b : ℝ)| := by exact_mod_cast h
  by_cases ha : a = 0
  · simp [ha, hb]
  · have hp : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
    linarith [mul_lt_mul_of_pos_right hC hp]


private theorem part5 {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 71 / 20) (hbr : BoundedRatio f C 0)
    (rec : ∀ y : ℤ, 380 < y → f.symm 380 < f.symm y)
    (h103_383 : f.symm 103 < f.symm 383)
    (h106_380 : f.symm 106 < f.symm 380)
    (h107_380 : f.symm 107 < f.symm 380)
    (h107_47 : f.symm 107 < f.symm 47)
    (h1143_501 : f.symm 1143 < f.symm 501)
    (h1145_502 : f.symm 1145 < f.symm 502)
    (h1151_505 : f.symm 1151 < f.symm 505)
    (h1179_517 : f.symm 1179 < f.symm 517)
    (h1193_523 : f.symm 1193 < f.symm 523)
    (h1299_570 : f.symm 1299 < f.symm 570)
    (h1357_606 : f.symm 1357 < f.symm 606)
    (h1360_871 : f.symm 1360 < f.symm 871)
    (h25_107 : f.symm 25 < f.symm 107)
    (h29_13 : f.symm 29 < f.symm 13)
    (h30_14 : f.symm 30 < f.symm 14)
    (h365_1299 : f.symm 365 < f.symm 1299)
    (h382_167 : f.symm 382 < f.symm 167)
    (h383_1360 : f.symm 383 < f.symm 1360)
    (h383_174 : f.symm 383 < f.symm 174)
    (h450_m699 : f.symm 450 < f.symm (-699))
    (h63_m191 : f.symm 63 < f.symm (-191))
    (h78_m527 : f.symm 78 < f.symm (-527))
    (h932_597 : f.symm 932 < f.symm 597)
    (h93_m176 : f.symm 93 < f.symm (-176))
    (hm107_383 : f.symm (-107) < f.symm 383)
    (hm11_46 : f.symm (-11) < f.symm 46)
    (hm150_m90 : f.symm (-150) < f.symm (-90))
    (hm176_m654 : f.symm (-176) < f.symm (-654))
    (hm187_290 : f.symm (-187) < f.symm 290)
    (hm191_m714 : f.symm (-191) < f.symm (-714))
    (hm402_m1737 : f.symm (-402) < f.symm (-1737))
    (hm45_160 : f.symm (-45) < f.symm 160)
    (hm535_m321 : f.symm (-535) < f.symm (-321))
    (hm63_365 : f.symm (-63) < f.symm 365)
    (hm654_m402 : f.symm (-654) < f.symm (-402))
    (hm664_m407 : f.symm (-664) < f.symm (-407))
    : False := by
  have h365_570 : f.symm 365 < f.symm 570 := lt_trans h365_1299 h1299_570
  have h365_160 : f.symm 365 < f.symm 160 := middle hno hm45_160 h365_570 rfl rfl
  have hm63_160 : f.symm (-63) < f.symm 160 := lt_trans hm63_365 h365_160
  have h76_341 : f.symm 76 < f.symm 341 := radial hbr hC 76 341 (by decide) (by decide)
  have h341_1357 : f.symm 341 < f.symm 1357 := radial hbr hC 341 1357 (by decide) (by decide)
  have h341_606 : f.symm 341 < f.symm 606 := lt_trans h341_1357 h1357_606
  have h871_606 : f.symm 871 < f.symm 606 := closed_three_ap_law hno h76_341 h341_606 rfl
  have h1360_606 : f.symm 1360 < f.symm 606 := lt_trans h1360_871 h871_606
  have h383_606 : f.symm 383 < f.symm 606 := lt_trans h383_1360 h1360_606
  have h383_160 : f.symm 383 < f.symm 160 := middle hno hm63_160 h383_606 rfl rfl
  have h103_160 : f.symm 103 < f.symm 160 := lt_trans h103_383 h383_160
  have h103_46 : f.symm 103 < f.symm 46 := middle hno hm11_46 h103_160 rfl rfl
  have h46_313 : f.symm 46 < f.symm 313 := radial hbr hC 46 313 (by decide) (by decide)
  have h103_313 : f.symm 103 < f.symm 313 := lt_trans h103_46 h46_313
  have h313_1193 : f.symm 313 < f.symm 1193 := radial hbr hC 313 1193 (by decide) (by decide)
  have h313_523 : f.symm 313 < f.symm 523 := lt_trans h313_1193 h1193_523
  have h103_m107 : f.symm 103 < f.symm (-107) := closed_three_ap_backward_law hno h103_313 h313_523 rfl
  have h174_1083 : f.symm 174 < f.symm 1083 := radial hbr hC 174 1083 (by decide) (by decide)
  have h383_1083 : f.symm 383 < f.symm 1083 := lt_trans h383_174 h174_1083
  have h33_383 : f.symm 33 < f.symm 383 := radial hbr hC 33 383 (by decide) (by decide)
  have h174_733 : f.symm 174 < f.symm 733 := radial hbr hC 174 733 (by decide) (by decide)
  have h383_733 : f.symm 383 < f.symm 733 := lt_trans h383_174 h174_733
  have h1083_733 : f.symm 1083 < f.symm 733 := closed_three_ap_law hno h33_383 h383_733 rfl
  have h40_271 : f.symm 40 < f.symm 271 := radial hbr hC 40 271 (by decide) (by decide)
  have h271_1145 : f.symm 271 < f.symm 1145 := radial hbr hC 271 1145 (by decide) (by decide)
  have h271_502 : f.symm 271 < f.symm 502 := lt_trans h271_1145 h1145_502
  have h733_502 : f.symm 733 < f.symm 502 := closed_three_ap_law hno h40_271 h271_502 rfl
  have h1083_502 : f.symm 1083 < f.symm 502 := lt_trans h1083_733 h733_502
  have h502_1783 : f.symm 502 < f.symm 1783 := radial hbr hC 502 1783 (by decide) (by decide)
  have h1083_1783 : f.symm 1083 < f.symm 1783 := lt_trans h1083_502 h502_1783
  have h383_m317 : f.symm 383 < f.symm (-317) := closed_three_ap_backward_law hno h383_1083 h1083_1783 rfl
  have hm107_m317 : f.symm (-107) < f.symm (-317) := lt_trans hm107_383 h383_m317
  have hm527_m317 : f.symm (-527) < f.symm (-317) := closed_three_ap_law hno h103_m107 hm107_m317 rfl
  have hm317_m1132 : f.symm (-317) < f.symm (-1132) := radial hbr hC (-317) (-1132) (by decide) (by decide)
  have hm527_m1132 : f.symm (-527) < f.symm (-1132) := lt_trans hm527_m317 hm317_m1132
  have hm1737_m1132 : f.symm (-1737) < f.symm (-1132) := closed_three_ap_law hno h78_m527 hm527_m1132 rfl
  have hm402_m1132 : f.symm (-402) < f.symm (-1132) := lt_trans hm402_m1737 hm1737_m1132
  have hm654_m1132 : f.symm (-654) < f.symm (-1132) := lt_trans hm654_m402 hm402_m1132
  have hm176_302 : f.symm (-176) < f.symm 302 := closed_three_ap_backward_law hno hm176_m654 hm654_m1132 rfl
  have h8_106 : f.symm 8 < f.symm 106 := radial hbr hC 8 106 (by decide) (by decide)
  have h28_204 : f.symm 28 < f.symm 204 := radial hbr hC 28 204 (by decide) (by decide)
  have h380_556 : f.symm 380 < f.symm 556 := rec 556 (by decide)
  have h380_204 : f.symm 380 < f.symm 204 := middle hno h28_204 h380_556 rfl rfl
  have h106_204 : f.symm 106 < f.symm 204 := lt_trans h106_380 h380_204
  have h302_204 : f.symm 302 < f.symm 204 := closed_three_ap_law hno h8_106 h106_204 rfl
  have h204_1049 : f.symm 204 < f.symm 1049 := radial hbr hC 204 1049 (by decide) (by decide)
  have h302_1049 : f.symm 302 < f.symm 1049 := lt_trans h302_204 h204_1049
  have h50_383 : f.symm 50 < f.symm 383 := radial hbr hC 50 383 (by decide) (by decide)
  have h174_716 : f.symm 174 < f.symm 716 := radial hbr hC 174 716 (by decide) (by decide)
  have h383_716 : f.symm 383 < f.symm 716 := lt_trans h383_174 h174_716
  have h1049_716 : f.symm 1049 < f.symm 716 := closed_three_ap_law hno h50_383 h383_716 rfl
  have hm4_25 : f.symm (-4) < f.symm 25 := radial hbr hC (-4) 25 (by decide) (by decide)
  have h1_54 : f.symm 1 < f.symm 54 := radial hbr hC 1 54 (by decide) (by decide)
  have h47_365 : f.symm 47 < f.symm 365 := radial hbr hC 47 365 (by decide) (by decide)
  have h107_365 : f.symm 107 < f.symm 365 := lt_trans h107_47 h47_365
  have h107_160 : f.symm 107 < f.symm 160 := lt_trans h107_365 h365_160
  have h107_54 : f.symm 107 < f.symm 54 := middle hno h1_54 h107_160 rfl rfl
  have h25_54 : f.symm 25 < f.symm 54 := lt_trans h25_107 h107_54
  have h83_54 : f.symm 83 < f.symm 54 := closed_three_ap_law hno hm4_25 h25_54 rfl
  have h54_294 : f.symm 54 < f.symm 294 := radial hbr hC 54 294 (by decide) (by decide)
  have h83_294 : f.symm 83 < f.symm 294 := lt_trans h83_54 h54_294
  have h294_1151 : f.symm 294 < f.symm 1151 := radial hbr hC 294 1151 (by decide) (by decide)
  have h294_505 : f.symm 294 < f.symm 505 := lt_trans h294_1151 h1151_505
  have h716_505 : f.symm 716 < f.symm 505 := closed_three_ap_law hno h83_294 h294_505 rfl
  have h1049_505 : f.symm 1049 < f.symm 505 := lt_trans h1049_716 h716_505
  have h505_1796 : f.symm 505 < f.symm 1796 := radial hbr hC 505 1796 (by decide) (by decide)
  have h1049_1796 : f.symm 1049 < f.symm 1796 := lt_trans h1049_505 h505_1796
  have h302_m445 : f.symm 302 < f.symm (-445) := closed_three_ap_backward_law hno h302_1049 h1049_1796 rfl
  have hm176_m445 : f.symm (-176) < f.symm (-445) := lt_trans hm176_302 h302_m445
  have hm714_m445 : f.symm (-714) < f.symm (-445) := closed_three_ap_law hno h93_m176 hm176_m445 rfl
  have hm191_m445 : f.symm (-191) < f.symm (-445) := lt_trans hm191_m714 hm714_m445
  have hm699_m445 : f.symm (-699) < f.symm (-445) := closed_three_ap_law hno h63_m191 hm191_m445 rfl
  have hm52_m187 : f.symm (-52) < f.symm (-187) := radial hbr hC (-52) (-187) (by decide) (by decide)
  have h290_1074 : f.symm 290 < f.symm 1074 := radial hbr hC 290 1074 (by decide) (by decide)
  have h33_380 : f.symm 33 < f.symm 380 := radial hbr hC 33 380 (by decide) (by decide)
  have h380_727 : f.symm 380 < f.symm 727 := rec 727 (by decide)
  have h1074_727 : f.symm 1074 < f.symm 727 := closed_three_ap_law hno h33_380 h380_727 rfl
  have h727_2878 : f.symm 727 < f.symm 2878 := radial hbr hC 727 2878 (by decide) (by decide)
  have h1074_2878 : f.symm 1074 < f.symm 2878 := lt_trans h1074_727 h727_2878
  have hm182_838 : f.symm (-182) < f.symm 838 := radial hbr hC (-182) 838 (by decide) (by decide)
  have hm107_380 : f.symm (-107) < f.symm 380 := radial hbr hC (-107) 380 (by decide) (by decide)
  have h36_208 : f.symm 36 < f.symm 208 := radial hbr hC 36 208 (by decide) (by decide)
  have h380_552 : f.symm 380 < f.symm 552 := rec 552 (by decide)
  have h380_208 : f.symm 380 < f.symm 208 := middle hno h36_208 h380_552 rfl rfl
  have hm107_208 : f.symm (-107) < f.symm 208 := lt_trans hm107_380 h380_208
  have h208_1193 : f.symm 208 < f.symm 1193 := radial hbr hC 208 1193 (by decide) (by decide)
  have h208_523 : f.symm 208 < f.symm 523 := lt_trans h208_1193 h1193_523
  have h838_523 : f.symm 838 < f.symm 523 := closed_three_ap_law hno hm107_208 h208_523 rfl
  have h523_1858 : f.symm 523 < f.symm 1858 := radial hbr hC 523 1858 (by decide) (by decide)
  have h838_1858 : f.symm 838 < f.symm 1858 := lt_trans h838_523 h523_1858
  have h2878_1858 : f.symm 2878 < f.symm 1858 := closed_three_ap_law hno hm182_838 h838_1858 rfl
  have h1074_1858 : f.symm 1074 < f.symm 1858 := lt_trans h1074_2878 h2878_1858
  have h290_m494 : f.symm 290 < f.symm (-494) := closed_three_ap_backward_law hno h290_1074 h1074_1858 rfl
  have h22_m150 : f.symm 22 < f.symm (-150) := radial hbr hC 22 (-150) (by decide) (by decide)
  have hm90_m322 : f.symm (-90) < f.symm (-322) := radial hbr hC (-90) (-322) (by decide) (by decide)
  have hm150_m322 : f.symm (-150) < f.symm (-322) := lt_trans hm150_m90 hm90_m322
  have hm494_m322 : f.symm (-494) < f.symm (-322) := closed_three_ap_law hno h22_m150 hm150_m322 rfl
  have h290_m322 : f.symm 290 < f.symm (-322) := lt_trans h290_m494 hm494_m322
  have hm187_m322 : f.symm (-187) < f.symm (-322) := lt_trans hm187_290 h290_m322
  have hm52_83 : f.symm (-52) < f.symm 83 := closed_three_ap_backward_law hno hm52_m187 hm187_m322 rfl
  have h83_349 : f.symm 83 < f.symm 349 := radial hbr hC 83 349 (by decide) (by decide)
  have hm14_107 : f.symm (-14) < f.symm 107 := radial hbr hC (-14) 107 (by decide) (by decide)
  have h47_228 : f.symm 47 < f.symm 228 := radial hbr hC 47 228 (by decide) (by decide)
  have h107_228 : f.symm 107 < f.symm 228 := lt_trans h107_47 h47_228
  have h349_228 : f.symm 349 < f.symm 228 := closed_three_ap_law hno hm14_107 h107_228 rfl
  have h228_960 : f.symm 228 < f.symm 960 := radial hbr hC 228 960 (by decide) (by decide)
  have hm75_270 : f.symm (-75) < f.symm 270 := radial hbr hC (-75) 270 (by decide) (by decide)
  have hm21_76 : f.symm (-21) < f.symm 76 := radial hbr hC (-21) 76 (by decide) (by decide)
  have h76_380 : f.symm 76 < f.symm 380 := radial hbr hC 76 380 (by decide) (by decide)
  have hm34_173 : f.symm (-34) < f.symm 173 := radial hbr hC (-34) 173 (by decide) (by decide)
  have h380_587 : f.symm 380 < f.symm 587 := rec 587 (by decide)
  have h380_173 : f.symm 380 < f.symm 173 := middle hno hm34_173 h380_587 rfl rfl
  have h76_173 : f.symm 76 < f.symm 173 := lt_trans h76_380 h380_173
  have h270_173 : f.symm 270 < f.symm 173 := closed_three_ap_law hno hm21_76 h76_173 rfl
  have h173_615 : f.symm 173 < f.symm 615 := radial hbr hC 173 615 (by decide) (by decide)
  have h270_615 : f.symm 270 < f.symm 615 := lt_trans h270_173 h173_615
  have h960_615 : f.symm 960 < f.symm 615 := closed_three_ap_law hno hm75_270 h270_615 rfl
  have h228_615 : f.symm 228 < f.symm 615 := lt_trans h228_960 h960_615
  have h349_615 : f.symm 349 < f.symm 615 := lt_trans h349_228 h228_615
  have h83_m183 : f.symm 83 < f.symm (-183) := closed_three_ap_backward_law hno h83_349 h349_615 rfl
  have hm52_m183 : f.symm (-52) < f.symm (-183) := lt_trans hm52_83 h83_m183
  have hm183_m735 : f.symm (-183) < f.symm (-735) := radial hbr hC (-183) (-735) (by decide) (by decide)
  have h47_m314 : f.symm 47 < f.symm (-314) := radial hbr hC 47 (-314) (by decide) (by decide)
  have h107_m314 : f.symm 107 < f.symm (-314) := lt_trans h107_47 h47_m314
  have hm735_m2632 : f.symm (-735) < f.symm (-2632) := radial hbr hC (-735) (-2632) (by decide) (by decide)
  have h320_1304 : f.symm 320 < f.symm 1304 := radial hbr hC 320 1304 (by decide) (by decide)
  have hm82_380 : f.symm (-82) < f.symm 380 := radial hbr hC (-82) 380 (by decide) (by decide)
  have h380_842 : f.symm 380 < f.symm 842 := rec 842 (by decide)
  have h1304_842 : f.symm 1304 < f.symm 842 := closed_three_ap_law hno hm82_380 h380_842 rfl
  have h842_3572 : f.symm 842 < f.symm 3572 := radial hbr hC 842 3572 (by decide) (by decide)
  have h1304_3572 : f.symm 1304 < f.symm 3572 := lt_trans h1304_842 h842_3572
  have hm280_1004 : f.symm (-280) < f.symm 1004 := radial hbr hC (-280) 1004 (by decide) (by decide)
  have hm79_282 : f.symm (-79) < f.symm 282 := radial hbr hC (-79) 282 (by decide) (by decide)
  have hm21_80 : f.symm (-21) < f.symm 80 := radial hbr hC (-21) 80 (by decide) (by decide)
  have h80_380 : f.symm 80 < f.symm 380 := radial hbr hC 80 380 (by decide) (by decide)
  have hm18_181 : f.symm (-18) < f.symm 181 := radial hbr hC (-18) 181 (by decide) (by decide)
  have h380_579 : f.symm 380 < f.symm 579 := rec 579 (by decide)
  have h380_181 : f.symm 380 < f.symm 181 := middle hno hm18_181 h380_579 rfl rfl
  have h80_181 : f.symm 80 < f.symm 181 := lt_trans h80_380 h380_181
  have h282_181 : f.symm 282 < f.symm 181 := closed_three_ap_law hno hm21_80 h80_181 rfl
  have h181_643 : f.symm 181 < f.symm 643 := radial hbr hC 181 643 (by decide) (by decide)
  have h282_643 : f.symm 282 < f.symm 643 := lt_trans h282_181 h181_643
  have h1004_643 : f.symm 1004 < f.symm 643 := closed_three_ap_law hno hm79_282 h282_643 rfl
  have h643_2288 : f.symm 643 < f.symm 2288 := radial hbr hC 643 2288 (by decide) (by decide)
  have h1004_2288 : f.symm 1004 < f.symm 2288 := lt_trans h1004_643 h643_2288
  have h3572_2288 : f.symm 3572 < f.symm 2288 := closed_three_ap_law hno hm280_1004 h1004_2288 rfl
  have h1304_2288 : f.symm 1304 < f.symm 2288 := lt_trans h1304_3572 h3572_2288
  have h320_m664 : f.symm 320 < f.symm (-664) := closed_three_ap_backward_law hno h320_1304 h1304_2288 rfl
  have hm407_m1648 : f.symm (-407) < f.symm (-1648) := radial hbr hC (-407) (-1648) (by decide) (by decide)
  have hm664_m1648 : f.symm (-664) < f.symm (-1648) := lt_trans hm664_m407 hm407_m1648
  have hm2632_m1648 : f.symm (-2632) < f.symm (-1648) := closed_three_ap_law hno h320_m664 hm664_m1648 rfl
  have hm735_m1648 : f.symm (-735) < f.symm (-1648) := lt_trans hm735_m2632 hm2632_m1648
  have hm172_m664 : f.symm (-172) < f.symm (-664) := radial hbr hC (-172) (-664) (by decide) (by decide)
  have hm407_m1777 : f.symm (-407) < f.symm (-1777) := radial hbr hC (-407) (-1777) (by decide) (by decide)
  have h86_m535 : f.symm 86 < f.symm (-535) := radial hbr hC 86 (-535) (by decide) (by decide)
  have hm321_m1156 : f.symm (-321) < f.symm (-1156) := radial hbr hC (-321) (-1156) (by decide) (by decide)
  have hm535_m1156 : f.symm (-535) < f.symm (-1156) := lt_trans hm535_m321 hm321_m1156
  have hm1777_m1156 : f.symm (-1777) < f.symm (-1156) := closed_three_ap_law hno h86_m535 hm535_m1156 rfl
  have hm407_m1156 : f.symm (-407) < f.symm (-1156) := lt_trans hm407_m1777 hm1777_m1156
  have hm664_m1156 : f.symm (-664) < f.symm (-1156) := lt_trans hm664_m407 hm407_m1156
  have hm1648_m1156 : f.symm (-1648) < f.symm (-1156) := closed_three_ap_law hno hm172_m664 hm664_m1156 rfl
  have hm735_m1156 : f.symm (-735) < f.symm (-1156) := lt_trans hm735_m1648 hm1648_m1156
  have hm735_m314 : f.symm (-735) < f.symm (-314) := middle hno h107_m314 hm735_m1156 rfl rfl
  have hm183_m314 : f.symm (-183) < f.symm (-314) := lt_trans hm183_m735 hm735_m314
  have hm445_m314 : f.symm (-445) < f.symm (-314) := closed_three_ap_law hno hm52_m183 hm183_m314 rfl
  have hm314_1116 : f.symm (-314) < f.symm 1116 := radial hbr hC (-314) 1116 (by decide) (by decide)
  have hm445_1116 : f.symm (-445) < f.symm 1116 := lt_trans hm445_m314 hm314_1116
  have hm699_1116 : f.symm (-699) < f.symm 1116 := lt_trans hm699_m445 hm445_1116
  have h14_m52 : f.symm 14 < f.symm (-52) := radial hbr hC 14 (-52) (by decide) (by decide)
  have h30_m52 : f.symm 30 < f.symm (-52) := lt_trans h30_14 h14_m52
  have h83_300 : f.symm 83 < f.symm 300 := radial hbr hC 83 300 (by decide) (by decide)
  have h300_1179 : f.symm 300 < f.symm 1179 := radial hbr hC 300 1179 (by decide) (by decide)
  have h300_517 : f.symm 300 < f.symm 517 := lt_trans h300_1179 h1179_517
  have h83_m134 : f.symm 83 < f.symm (-134) := closed_three_ap_backward_law hno h83_300 h300_517 rfl
  have hm52_m134 : f.symm (-52) < f.symm (-134) := lt_trans hm52_83 h83_m134
  have hm216_m134 : f.symm (-216) < f.symm (-134) := closed_three_ap_law hno h30_m52 hm52_m134 rfl
  have hm134_m648 : f.symm (-134) < f.symm (-648) := radial hbr hC (-134) (-648) (by decide) (by decide)
  have hm6_29 : f.symm (-6) < f.symm 29 := radial hbr hC (-6) 29 (by decide) (by decide)
  have h13_64 : f.symm 13 < f.symm 64 := radial hbr hC 13 64 (by decide) (by decide)
  have h29_64 : f.symm 29 < f.symm 64 := lt_trans h29_13 h13_64
  have h99_64 : f.symm 99 < f.symm 64 := closed_three_ap_law hno hm6_29 h29_64 rfl
  have h64_348 : f.symm 64 < f.symm 348 := radial hbr hC 64 348 (by decide) (by decide)
  have h99_348 : f.symm 99 < f.symm 348 := lt_trans h99_64 h64_348
  have h348_1354 : f.symm 348 < f.symm 1354 := radial hbr hC 348 1354 (by decide) (by decide)
  have h380_867 : f.symm 380 < f.symm 867 := rec 867 (by decide)
  have h1354_867 : f.symm 1354 < f.symm 867 := closed_three_ap_law hno hm107_380 h380_867 rfl
  have h348_867 : f.symm 348 < f.symm 867 := lt_trans h348_1354 h1354_867
  have h57_327 : f.symm 57 < f.symm 327 := radial hbr hC 57 327 (by decide) (by decide)
  have hm3_107 : f.symm (-3) < f.symm 107 := radial hbr hC (-3) 107 (by decide) (by decide)
  have h54_217 : f.symm 54 < f.symm 217 := radial hbr hC 54 217 (by decide) (by decide)
  have h380_543 : f.symm 380 < f.symm 543 := rec 543 (by decide)
  have h380_217 : f.symm 380 < f.symm 217 := middle hno h54_217 h380_543 rfl rfl
  have h107_217 : f.symm 107 < f.symm 217 := lt_trans h107_380 h380_217
  have h327_217 : f.symm 327 < f.symm 217 := closed_three_ap_law hno hm3_107 h107_217 rfl
  have h217_932 : f.symm 217 < f.symm 932 := radial hbr hC 217 932 (by decide) (by decide)
  have h327_932 : f.symm 327 < f.symm 932 := lt_trans h327_217 h217_932
  have h327_597 : f.symm 327 < f.symm 597 := lt_trans h327_932 h932_597
  have h867_597 : f.symm 867 < f.symm 597 := closed_three_ap_law hno h57_327 h327_597 rfl
  have h348_597 : f.symm 348 < f.symm 597 := lt_trans h348_867 h867_597
  have h99_m150 : f.symm 99 < f.symm (-150) := closed_three_ap_backward_law hno h99_348 h348_597 rfl
  have hm90_m399 : f.symm (-90) < f.symm (-399) := radial hbr hC (-90) (-399) (by decide) (by decide)
  have hm150_m399 : f.symm (-150) < f.symm (-399) := lt_trans hm150_m90 hm90_m399
  have hm648_m399 : f.symm (-648) < f.symm (-399) := closed_three_ap_law hno h99_m150 hm150_m399 rfl
  have hm399_m1789 : f.symm (-399) < f.symm (-1789) := radial hbr hC (-399) (-1789) (by decide) (by decide)
  have h92_m535 : f.symm 92 < f.symm (-535) := radial hbr hC 92 (-535) (by decide) (by decide)
  have hm321_m1162 : f.symm (-321) < f.symm (-1162) := radial hbr hC (-321) (-1162) (by decide) (by decide)
  have hm535_m1162 : f.symm (-535) < f.symm (-1162) := lt_trans hm535_m321 hm321_m1162
  have hm1789_m1162 : f.symm (-1789) < f.symm (-1162) := closed_three_ap_law hno h92_m535 hm535_m1162 rfl
  have hm399_m1162 : f.symm (-399) < f.symm (-1162) := lt_trans hm399_m1789 hm1789_m1162
  have hm648_m1162 : f.symm (-648) < f.symm (-1162) := lt_trans hm648_m399 hm399_m1162
  have hm134_380 : f.symm (-134) < f.symm 380 := closed_three_ap_backward_law hno hm134_m648 hm648_m1162 rfl
  have h380_450 : f.symm 380 < f.symm 450 := rec 450 (by decide)
  have hm134_450 : f.symm (-134) < f.symm 450 := lt_trans hm134_380 h380_450
  have hm216_450 : f.symm (-216) < f.symm 450 := lt_trans hm216_m134 hm134_450
  have h15_382 : f.symm 15 < f.symm 382 := radial hbr hC 15 382 (by decide) (by decide)
  have h167_749 : f.symm 167 < f.symm 749 := radial hbr hC 167 749 (by decide) (by decide)
  have h382_749 : f.symm 382 < f.symm 749 := lt_trans h382_167 h167_749
  have h1116_749 : f.symm 1116 < f.symm 749 := closed_three_ap_law hno h15_382 h382_749 rfl
  have h5_253 : f.symm 5 < f.symm 253 := radial hbr hC 5 253 (by decide) (by decide)
  have h253_1143 : f.symm 253 < f.symm 1143 := radial hbr hC 253 1143 (by decide) (by decide)
  have h253_501 : f.symm 253 < f.symm 501 := lt_trans h253_1143 h1143_501
  have h749_501 : f.symm 749 < f.symm 501 := closed_three_ap_law hno h5_253 h253_501 rfl
  have h1116_501 : f.symm 1116 < f.symm 501 := lt_trans h1116_749 h749_501
  have h501_1782 : f.symm 501 < f.symm 1782 := radial hbr hC 501 1782 (by decide) (by decide)
  have h1116_1782 : f.symm 1116 < f.symm 1782 := lt_trans h1116_501 h501_1782
  have h1116_450 : f.symm 1116 < f.symm 450 := middle hno hm216_450 h1116_1782 rfl rfl
  have hm699_450 : f.symm (-699) < f.symm 450 := lt_trans hm699_1116 h1116_450
  exact (not_lt_of_ge hm699_450.le) h450_m699

private theorem part4 {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 71 / 20) (hbr : BoundedRatio f C 0)
    (rec : ∀ y : ℤ, 380 < y → f.symm 380 < f.symm y)
    (h107_304 : f.symm 107 < f.symm 304)
    (h107_380 : f.symm 107 < f.symm 380)
    (h107_47 : f.symm 107 < f.symm 47)
    (h107_m150 : f.symm 107 < f.symm (-150))
    (h1143_763 : f.symm 1143 < f.symm 763)
    (h1145_503 : f.symm 1145 < f.symm 503)
    (h1149_504 : f.symm 1149 < f.symm 504)
    (h1151_505 : f.symm 1151 < f.symm 505)
    (h1153_506 : f.symm 1153 < f.symm 506)
    (h1179_517 : f.symm 1179 < f.symm 517)
    (h1193_523 : f.symm 1193 < f.symm 523)
    (h1195_524 : f.symm 1195 < f.symm 524)
    (h1219_535 : f.symm 1219 < f.symm 535)
    (h1243_545 : f.symm 1243 < f.symm 545)
    (h1277_560 : f.symm 1277 < f.symm 560)
    (h1289_565 : f.symm 1289 < f.symm 565)
    (h1299_570 : f.symm 1299 < f.symm 570)
    (h1301_571 : f.symm 1301 < f.symm 571)
    (h1357_869 : f.symm 1357 < f.symm 869)
    (h1360_871 : f.symm 1360 < f.symm 871)
    (h18_m51 : f.symm 18 < f.symm (-51))
    (h241_1145 : f.symm 241 < f.symm 1145)
    (h304_1143 : f.symm 304 < f.symm 1143)
    (h30_14 : f.symm 30 < f.symm 14)
    (h30_m30 : f.symm 30 < f.symm (-30))
    (h369_162 : f.symm 369 < f.symm 162)
    (h380_167 : f.symm 380 < f.symm 167)
    (h380_169 : f.symm 380 < f.symm 169)
    (h382_167 : f.symm 382 < f.symm 167)
    (h383_1360 : f.symm 383 < f.symm 1360)
    (h383_174 : f.symm 383 < f.symm 174)
    (h450_1599 : f.symm 450 < f.symm 1599)
    (h504_1791 : f.symm 504 < f.symm 1791)
    (h926_593 : f.symm 926 < f.symm 593)
    (h932_597 : f.symm 932 < f.symm 597)
    (hm141_501 : f.symm (-141) < f.symm 501)
    (hm141_502 : f.symm (-141) < f.symm 502)
    (hm187_m664 : f.symm (-187) < f.symm (-664))
    (hm20_241 : f.symm (-20) < f.symm 241)
    (hm30_107 : f.symm (-30) < f.symm 107)
    (hm51_m187 : f.symm (-51) < f.symm (-187))
    : False := by
  have h503_1788 : f.symm 503 < f.symm 1788 := radial hbr hC 503 1788 (by decide) (by decide)
  have h1145_1788 : f.symm 1145 < f.symm 1788 := lt_trans h1145_503 h503_1788
  have h1145_502 : f.symm 1145 < f.symm 502 := middle hno hm141_502 h1145_1788 rfl rfl
  have h241_502 : f.symm 241 < f.symm 502 := lt_trans h241_1145 h1145_502
  have h763_502 : f.symm 763 < f.symm 502 := closed_three_ap_law hno hm20_241 h241_502 rfl
  have h1143_502 : f.symm 1143 < f.symm 502 := lt_trans h1143_763 h763_502
  have h502_1785 : f.symm 502 < f.symm 1785 := radial hbr hC 502 1785 (by decide) (by decide)
  have h1143_1785 : f.symm 1143 < f.symm 1785 := lt_trans h1143_502 h502_1785
  have h1143_501 : f.symm 1143 < f.symm 501 := middle hno hm141_501 h1143_1785 rfl rfl
  have h304_501 : f.symm 304 < f.symm 501 := lt_trans h304_1143 h1143_501
  have h107_m90 : f.symm 107 < f.symm (-90) := closed_three_ap_backward_law hno h107_304 h304_501 rfl
  have hm30_m90 : f.symm (-30) < f.symm (-90) := lt_trans hm30_107 h107_m90
  have hm150_m90 : f.symm (-150) < f.symm (-90) := closed_three_ap_law hno h30_m30 hm30_m90 rfl
  have hm90_m407 : f.symm (-90) < f.symm (-407) := radial hbr hC (-90) (-407) (by decide) (by decide)
  have hm150_m407 : f.symm (-150) < f.symm (-407) := lt_trans hm150_m90 hm90_m407
  have hm664_m407 : f.symm (-664) < f.symm (-407) := closed_three_ap_law hno h107_m150 hm150_m407 rfl
  have hm407_m1747 : f.symm (-407) < f.symm (-1747) := radial hbr hC (-407) (-1747) (by decide) (by decide)
  have h71_m535 : f.symm 71 < f.symm (-535) := radial hbr hC 71 (-535) (by decide) (by decide)
  have h47_321 : f.symm 47 < f.symm 321 := radial hbr hC 47 321 (by decide) (by decide)
  have h107_321 : f.symm 107 < f.symm 321 := lt_trans h107_47 h47_321
  have h321_1219 : f.symm 321 < f.symm 1219 := radial hbr hC 321 1219 (by decide) (by decide)
  have h321_535 : f.symm 321 < f.symm 535 := lt_trans h321_1219 h1219_535
  have h107_m107 : f.symm 107 < f.symm (-107) := closed_three_ap_backward_law hno h107_321 h321_535 rfl
  have hm107_383 : f.symm (-107) < f.symm 383 := radial hbr hC (-107) 383 (by decide) (by decide)
  have h174_1087 : f.symm 174 < f.symm 1087 := radial hbr hC 174 1087 (by decide) (by decide)
  have h383_1087 : f.symm 383 < f.symm 1087 := lt_trans h383_174 h174_1087
  have h31_383 : f.symm 31 < f.symm 383 := radial hbr hC 31 383 (by decide) (by decide)
  have h174_735 : f.symm 174 < f.symm 735 := radial hbr hC 174 735 (by decide) (by decide)
  have h383_735 : f.symm 383 < f.symm 735 := lt_trans h383_174 h174_735
  have h1087_735 : f.symm 1087 < f.symm 735 := closed_three_ap_law hno h31_383 h383_735 rfl
  have h42_273 : f.symm 42 < f.symm 273 := radial hbr hC 42 273 (by decide) (by decide)
  have h273_1149 : f.symm 273 < f.symm 1149 := radial hbr hC 273 1149 (by decide) (by decide)
  have h273_504 : f.symm 273 < f.symm 504 := lt_trans h273_1149 h1149_504
  have h735_504 : f.symm 735 < f.symm 504 := closed_three_ap_law hno h42_273 h273_504 rfl
  have h1087_504 : f.symm 1087 < f.symm 504 := lt_trans h1087_735 h735_504
  have h1087_1791 : f.symm 1087 < f.symm 1791 := lt_trans h1087_504 h504_1791
  have h383_m321 : f.symm 383 < f.symm (-321) := closed_three_ap_backward_law hno h383_1087 h1087_1791 rfl
  have hm107_m321 : f.symm (-107) < f.symm (-321) := lt_trans hm107_383 h383_m321
  have hm535_m321 : f.symm (-535) < f.symm (-321) := closed_three_ap_law hno h107_m107 hm107_m321 rfl
  have hm321_m1141 : f.symm (-321) < f.symm (-1141) := radial hbr hC (-321) (-1141) (by decide) (by decide)
  have hm535_m1141 : f.symm (-535) < f.symm (-1141) := lt_trans hm535_m321 hm321_m1141
  have hm1747_m1141 : f.symm (-1747) < f.symm (-1141) := closed_three_ap_law hno h71_m535 hm535_m1141 rfl
  have hm407_m1141 : f.symm (-407) < f.symm (-1141) := lt_trans hm407_m1747 hm1747_m1141
  have hm664_m1141 : f.symm (-664) < f.symm (-1141) := lt_trans hm664_m407 hm407_m1141
  have hm187_290 : f.symm (-187) < f.symm 290 := closed_three_ap_backward_law hno hm187_m664 hm664_m1141 rfl
  have h290_1076 : f.symm 290 < f.symm 1076 := radial hbr hC 290 1076 (by decide) (by decide)
  have h32_380 : f.symm 32 < f.symm 380 := radial hbr hC 32 380 (by decide) (by decide)
  have h380_728 : f.symm 380 < f.symm 728 := rec 728 (by decide)
  have h1076_728 : f.symm 1076 < f.symm 728 := closed_three_ap_law hno h32_380 h380_728 rfl
  have h728_2885 : f.symm 728 < f.symm 2885 := radial hbr hC 728 2885 (by decide) (by decide)
  have h1076_2885 : f.symm 1076 < f.symm 2885 := lt_trans h1076_728 h728_2885
  have hm184_839 : f.symm (-184) < f.symm 839 := radial hbr hC (-184) 839 (by decide) (by decide)
  have hm106_380 : f.symm (-106) < f.symm 380 := radial hbr hC (-106) 380 (by decide) (by decide)
  have h38_209 : f.symm 38 < f.symm 209 := radial hbr hC 38 209 (by decide) (by decide)
  have h380_551 : f.symm 380 < f.symm 551 := rec 551 (by decide)
  have h380_209 : f.symm 380 < f.symm 209 := middle hno h38_209 h380_551 rfl rfl
  have hm106_209 : f.symm (-106) < f.symm 209 := lt_trans hm106_380 h380_209
  have h209_1195 : f.symm 209 < f.symm 1195 := radial hbr hC 209 1195 (by decide) (by decide)
  have h209_524 : f.symm 209 < f.symm 524 := lt_trans h209_1195 h1195_524
  have h839_524 : f.symm 839 < f.symm 524 := closed_three_ap_law hno hm106_209 h209_524 rfl
  have h524_1862 : f.symm 524 < f.symm 1862 := radial hbr hC 524 1862 (by decide) (by decide)
  have h839_1862 : f.symm 839 < f.symm 1862 := lt_trans h839_524 h524_1862
  have h2885_1862 : f.symm 2885 < f.symm 1862 := closed_three_ap_law hno hm184_839 h839_1862 rfl
  have h1076_1862 : f.symm 1076 < f.symm 1862 := lt_trans h1076_2885 h2885_1862
  have h290_m496 : f.symm 290 < f.symm (-496) := closed_three_ap_backward_law hno h290_1076 h1076_1862 rfl
  have h23_m150 : f.symm 23 < f.symm (-150) := radial hbr hC 23 (-150) (by decide) (by decide)
  have hm90_m323 : f.symm (-90) < f.symm (-323) := radial hbr hC (-90) (-323) (by decide) (by decide)
  have hm150_m323 : f.symm (-150) < f.symm (-323) := lt_trans hm150_m90 hm90_m323
  have hm496_m323 : f.symm (-496) < f.symm (-323) := closed_three_ap_law hno h23_m150 hm150_m323 rfl
  have h290_m323 : f.symm 290 < f.symm (-323) := lt_trans h290_m496 hm496_m323
  have hm187_m323 : f.symm (-187) < f.symm (-323) := lt_trans hm187_290 h290_m323
  have hm51_85 : f.symm (-51) < f.symm 85 := closed_three_ap_backward_law hno hm51_m187 hm187_m323 rfl
  have hm5_25 : f.symm (-5) < f.symm 25 := radial hbr hC (-5) 25 (by decide) (by decide)
  have h25_107 : f.symm 25 < f.symm 107 := radial hbr hC 25 107 (by decide) (by decide)
  have h3_55 : f.symm 3 < f.symm 55 := radial hbr hC 3 55 (by decide) (by decide)
  have h47_362 : f.symm 47 < f.symm 362 := radial hbr hC 47 362 (by decide) (by decide)
  have h107_362 : f.symm 107 < f.symm 362 := lt_trans h107_47 h47_362
  have hm44_159 : f.symm (-44) < f.symm 159 := radial hbr hC (-44) 159 (by decide) (by decide)
  have h362_1289 : f.symm 362 < f.symm 1289 := radial hbr hC 362 1289 (by decide) (by decide)
  have h362_565 : f.symm 362 < f.symm 565 := lt_trans h362_1289 h1289_565
  have h362_159 : f.symm 362 < f.symm 159 := middle hno hm44_159 h362_565 rfl rfl
  have h107_159 : f.symm 107 < f.symm 159 := lt_trans h107_362 h362_159
  have h107_55 : f.symm 107 < f.symm 55 := middle hno h3_55 h107_159 rfl rfl
  have h25_55 : f.symm 25 < f.symm 55 := lt_trans h25_107 h107_55
  have h85_55 : f.symm 85 < f.symm 55 := closed_three_ap_law hno hm5_25 h25_55 rfl
  have h55_290 : f.symm 55 < f.symm 290 := radial hbr hC 55 290 (by decide) (by decide)
  have h85_290 : f.symm 85 < f.symm 290 := lt_trans h85_55 h55_290
  have h290_1140 : f.symm 290 < f.symm 1140 := radial hbr hC 290 1140 (by decide) (by decide)
  have hm90_495 : f.symm (-90) < f.symm 495 := radial hbr hC (-90) 495 (by decide) (by decide)
  have hm150_495 : f.symm (-150) < f.symm 495 := lt_trans hm150_m90 hm90_495
  have h3_382 : f.symm 3 < f.symm 382 := radial hbr hC 3 382 (by decide) (by decide)
  have h167_761 : f.symm 167 < f.symm 761 := radial hbr hC 167 761 (by decide) (by decide)
  have h382_761 : f.symm 382 < f.symm 761 := lt_trans h382_167 h167_761
  have h1140_761 : f.symm 1140 < f.symm 761 := closed_three_ap_law hno h3_382 h382_761 rfl
  have hm16_243 : f.symm (-16) < f.symm 243 := radial hbr hC (-16) 243 (by decide) (by decide)
  have h243_1145 : f.symm 243 < f.symm 1145 := radial hbr hC 243 1145 (by decide) (by decide)
  have h243_502 : f.symm 243 < f.symm 502 := lt_trans h243_1145 h1145_502
  have h761_502 : f.symm 761 < f.symm 502 := closed_three_ap_law hno hm16_243 h243_502 rfl
  have h1140_502 : f.symm 1140 < f.symm 502 := lt_trans h1140_761 h761_502
  have h1140_1785 : f.symm 1140 < f.symm 1785 := lt_trans h1140_502 h502_1785
  have h1140_495 : f.symm 1140 < f.symm 495 := middle hno hm150_495 h1140_1785 rfl rfl
  have h290_495 : f.symm 290 < f.symm 495 := lt_trans h290_1140 h1140_495
  have h85_m120 : f.symm 85 < f.symm (-120) := closed_three_ap_backward_law hno h85_290 h290_495 rfl
  have hm51_m120 : f.symm (-51) < f.symm (-120) := lt_trans hm51_85 h85_m120
  have hm189_m120 : f.symm (-189) < f.symm (-120) := closed_three_ap_law hno h18_m51 hm51_m120 rfl
  have hm120_m647 : f.symm (-120) < f.symm (-647) := radial hbr hC (-120) (-647) (by decide) (by decide)
  have hm647_m2704 : f.symm (-647) < f.symm (-2704) := radial hbr hC (-647) (-2704) (by decide) (by decide)
  have hm19_106 : f.symm (-19) < f.symm 106 := radial hbr hC (-19) 106 (by decide) (by decide)
  have h106_380 : f.symm 106 < f.symm 380 := radial hbr hC 106 380 (by decide) (by decide)
  have h82_355 : f.symm 82 < f.symm 355 := radial hbr hC 82 355 (by decide) (by decide)
  have hm17_107 : f.symm (-17) < f.symm 107 := radial hbr hC (-17) 107 (by decide) (by decide)
  have h47_231 : f.symm 47 < f.symm 231 := radial hbr hC 47 231 (by decide) (by decide)
  have h107_231 : f.symm 107 < f.symm 231 := lt_trans h107_47 h47_231
  have h355_231 : f.symm 355 < f.symm 231 := closed_three_ap_law hno hm17_107 h107_231 rfl
  have h82_231 : f.symm 82 < f.symm 231 := lt_trans h82_355 h355_231
  have h380_529 : f.symm 380 < f.symm 529 := rec 529 (by decide)
  have h380_231 : f.symm 380 < f.symm 231 := middle hno h82_231 h380_529 rfl rfl
  have h106_231 : f.symm 106 < f.symm 231 := lt_trans h106_380 h380_231
  have h356_231 : f.symm 356 < f.symm 231 := closed_three_ap_law hno hm19_106 h106_231 rfl
  have h24_93 : f.symm 24 < f.symm 93 := radial hbr hC 24 93 (by decide) (by decide)
  have h93_369 : f.symm 93 < f.symm 369 := radial hbr hC 93 369 (by decide) (by decide)
  have h93_162 : f.symm 93 < f.symm 162 := lt_trans h93_369 h369_162
  have h231_162 : f.symm 231 < f.symm 162 := closed_three_ap_law hno h24_93 h93_162 rfl
  have h162_m664 : f.symm 162 < f.symm (-664) := radial hbr hC 162 (-664) (by decide) (by decide)
  have h231_m664 : f.symm 231 < f.symm (-664) := lt_trans h231_162 h162_m664
  have h356_m664 : f.symm 356 < f.symm (-664) := lt_trans h356_231 h231_m664
  have hm407_m1684 : f.symm (-407) < f.symm (-1684) := radial hbr hC (-407) (-1684) (by decide) (by decide)
  have hm664_m1684 : f.symm (-664) < f.symm (-1684) := lt_trans hm664_m407 hm407_m1684
  have hm2704_m1684 : f.symm (-2704) < f.symm (-1684) := closed_three_ap_law hno h356_m664 hm664_m1684 rfl
  have hm647_m1684 : f.symm (-647) < f.symm (-1684) := lt_trans hm647_m2704 hm2704_m1684
  have hm154_m664 : f.symm (-154) < f.symm (-664) := radial hbr hC (-154) (-664) (by decide) (by decide)
  have hm407_m1813 : f.symm (-407) < f.symm (-1813) := radial hbr hC (-407) (-1813) (by decide) (by decide)
  have h104_m535 : f.symm 104 < f.symm (-535) := radial hbr hC 104 (-535) (by decide) (by decide)
  have hm321_m1174 : f.symm (-321) < f.symm (-1174) := radial hbr hC (-321) (-1174) (by decide) (by decide)
  have hm535_m1174 : f.symm (-535) < f.symm (-1174) := lt_trans hm535_m321 hm321_m1174
  have hm1813_m1174 : f.symm (-1813) < f.symm (-1174) := closed_three_ap_law hno h104_m535 hm535_m1174 rfl
  have hm407_m1174 : f.symm (-407) < f.symm (-1174) := lt_trans hm407_m1813 hm1813_m1174
  have hm664_m1174 : f.symm (-664) < f.symm (-1174) := lt_trans hm664_m407 hm407_m1174
  have hm1684_m1174 : f.symm (-1684) < f.symm (-1174) := closed_three_ap_law hno hm154_m664 hm664_m1174 rfl
  have hm647_m1174 : f.symm (-647) < f.symm (-1174) := lt_trans hm647_m1684 hm1684_m1174
  have hm120_407 : f.symm (-120) < f.symm 407 := closed_three_ap_backward_law hno hm120_m647 hm647_m1174 rfl
  have hm189_407 : f.symm (-189) < f.symm 407 := lt_trans hm189_m120 hm120_407
  have hm7_29 : f.symm (-7) < f.symm 29 := radial hbr hC (-7) 29 (by decide) (by decide)
  have hm3_13 : f.symm (-3) < f.symm 13 := radial hbr hC (-3) 13 (by decide) (by decide)
  have h29_107 : f.symm 29 < f.symm 107 := radial hbr hC 29 107 (by decide) (by decide)
  have hm17_102 : f.symm (-17) < f.symm 102 := radial hbr hC (-17) 102 (by decide) (by decide)
  have hm12_45 : f.symm (-12) < f.symm 45 := radial hbr hC (-12) 45 (by decide) (by decide)
  have hm6_30 : f.symm (-6) < f.symm 30 := radial hbr hC (-6) 30 (by decide) (by decide)
  have h14_66 : f.symm 14 < f.symm 66 := radial hbr hC 14 66 (by decide) (by decide)
  have h30_66 : f.symm 30 < f.symm 66 := lt_trans h30_14 h14_66
  have h102_66 : f.symm 102 < f.symm 66 := closed_three_ap_law hno hm6_30 h30_66 rfl
  have h66_362 : f.symm 66 < f.symm 362 := radial hbr hC 66 362 (by decide) (by decide)
  have h102_362 : f.symm 102 < f.symm 362 := lt_trans h102_66 h66_362
  have h102_159 : f.symm 102 < f.symm 159 := lt_trans h102_362 h362_159
  have h102_45 : f.symm 102 < f.symm 45 := middle hno hm12_45 h102_159 rfl rfl
  have hm17_45 : f.symm (-17) < f.symm 45 := lt_trans hm17_102 h102_45
  have h107_169 : f.symm 107 < f.symm 169 := lt_trans h107_380 h380_169
  have h107_45 : f.symm 107 < f.symm 45 := middle hno hm17_45 h107_169 rfl rfl
  have h29_45 : f.symm 29 < f.symm 45 := lt_trans h29_107 h107_45
  have h29_13 : f.symm 29 < f.symm 13 := middle hno hm3_13 h29_45 rfl rfl
  have h13_65 : f.symm 13 < f.symm 65 := radial hbr hC 13 65 (by decide) (by decide)
  have h29_65 : f.symm 29 < f.symm 65 := lt_trans h29_13 h13_65
  have h101_65 : f.symm 101 < f.symm 65 := closed_three_ap_law hno hm7_29 h29_65 rfl
  have h65_254 : f.symm 65 < f.symm 254 := radial hbr hC 65 254 (by decide) (by decide)
  have h101_254 : f.symm 101 < f.symm 254 := lt_trans h101_65 h65_254
  have h407_1446 : f.symm 407 < f.symm 1446 := radial hbr hC 407 1446 (by decide) (by decide)
  have hm90_382 : f.symm (-90) < f.symm 382 := radial hbr hC (-90) 382 (by decide) (by decide)
  have hm150_382 : f.symm (-150) < f.symm 382 := lt_trans hm150_m90 hm90_382
  have h167_914 : f.symm 167 < f.symm 914 := radial hbr hC 167 914 (by decide) (by decide)
  have h382_914 : f.symm 382 < f.symm 914 := lt_trans h382_167 h167_914
  have h1446_914 : f.symm 1446 < f.symm 914 := closed_three_ap_law hno hm150_382 h382_914 rfl
  have h407_914 : f.symm 407 < f.symm 914 := lt_trans h407_1446 h1446_914
  have hm1_8 : f.symm (-1) < f.symm 8 := radial hbr hC (-1) 8 (by decide) (by decide)
  have h8_30 : f.symm 8 < f.symm 30 := radial hbr hC 8 30 (by decide) (by decide)
  have h4_17 : f.symm 4 < f.symm 17 := radial hbr hC 4 17 (by decide) (by decide)
  have h14_98 : f.symm 14 < f.symm 98 := radial hbr hC 14 98 (by decide) (by decide)
  have h30_98 : f.symm 30 < f.symm 98 := lt_trans h30_14 h14_98
  have hm12_43 : f.symm (-12) < f.symm 43 := radial hbr hC (-12) 43 (by decide) (by decide)
  have h98_349 : f.symm 98 < f.symm 349 := radial hbr hC 98 349 (by decide) (by decide)
  have hm43_153 : f.symm (-43) < f.symm 153 := radial hbr hC (-43) 153 (by decide) (by decide)
  have h349_1243 : f.symm 349 < f.symm 1243 := radial hbr hC 349 1243 (by decide) (by decide)
  have h349_545 : f.symm 349 < f.symm 545 := lt_trans h349_1243 h1243_545
  have h349_153 : f.symm 349 < f.symm 153 := middle hno hm43_153 h349_545 rfl rfl
  have h98_153 : f.symm 98 < f.symm 153 := lt_trans h98_349 h349_153
  have h98_43 : f.symm 98 < f.symm 43 := middle hno hm12_43 h98_153 rfl rfl
  have h30_43 : f.symm 30 < f.symm 43 := lt_trans h30_98 h98_43
  have h30_17 : f.symm 30 < f.symm 17 := middle hno h4_17 h30_43 rfl rfl
  have h8_17 : f.symm 8 < f.symm 17 := lt_trans h8_30 h30_17
  have h26_17 : f.symm 26 < f.symm 17 := closed_three_ap_law hno hm1_8 h8_17 rfl
  have h17_84 : f.symm 17 < f.symm 84 := radial hbr hC 17 84 (by decide) (by decide)
  have h26_84 : f.symm 26 < f.symm 84 := lt_trans h26_17 h17_84
  have h84_324 : f.symm 84 < f.symm 324 := radial hbr hC 84 324 (by decide) (by decide)
  have hm40_142 : f.symm (-40) < f.symm 142 := radial hbr hC (-40) 142 (by decide) (by decide)
  have h324_1153 : f.symm 324 < f.symm 1153 := radial hbr hC 324 1153 (by decide) (by decide)
  have h324_506 : f.symm 324 < f.symm 506 := lt_trans h324_1153 h1153_506
  have h324_142 : f.symm 324 < f.symm 142 := middle hno hm40_142 h324_506 rfl rfl
  have h84_142 : f.symm 84 < f.symm 142 := lt_trans h84_324 h324_142
  have h26_m32 : f.symm 26 < f.symm (-32) := closed_three_ap_backward_law hno h26_84 h84_142 rfl
  have hm32_m150 : f.symm (-32) < f.symm (-150) := radial hbr hC (-32) (-150) (by decide) (by decide)
  have hm32_m90 : f.symm (-32) < f.symm (-90) := lt_trans hm32_m150 hm150_m90
  have hm148_m90 : f.symm (-148) < f.symm (-90) := closed_three_ap_law hno h26_m32 hm32_m90 rfl
  have hm90_380 : f.symm (-90) < f.symm 380 := radial hbr hC (-90) 380 (by decide) (by decide)
  have h32_206 : f.symm 32 < f.symm 206 := radial hbr hC 32 206 (by decide) (by decide)
  have h380_554 : f.symm 380 < f.symm 554 := rec 554 (by decide)
  have h380_206 : f.symm 380 < f.symm 206 := middle hno h32_206 h380_554 rfl rfl
  have hm90_206 : f.symm (-90) < f.symm 206 := lt_trans hm90_380 h380_206
  have hm148_206 : f.symm (-148) < f.symm 206 := lt_trans hm148_m90 hm90_206
  have h206_1277 : f.symm 206 < f.symm 1277 := radial hbr hC 206 1277 (by decide) (by decide)
  have h206_560 : f.symm 206 < f.symm 560 := lt_trans h206_1277 h1277_560
  have h914_560 : f.symm 914 < f.symm 560 := closed_three_ap_law hno hm148_206 h206_560 rfl
  have h407_560 : f.symm 407 < f.symm 560 := lt_trans h407_914 h914_560
  have h407_254 : f.symm 407 < f.symm 254 := middle hno h101_254 h407_560 rfl rfl
  have h254_1003 : f.symm 254 < f.symm 1003 := radial hbr hC 254 1003 (by decide) (by decide)
  have h407_1003 : f.symm 407 < f.symm 1003 := lt_trans h407_254 h254_1003
  have h1599_1003 : f.symm 1599 < f.symm 1003 := closed_three_ap_law hno hm189_407 h407_1003 rfl
  have hm47_303 : f.symm (-47) < f.symm 303 := radial hbr hC (-47) 303 (by decide) (by decide)
  have hm21_87 : f.symm (-21) < f.symm 87 := radial hbr hC (-21) 87 (by decide) (by decide)
  have h87_380 : f.symm 87 < f.symm 380 := radial hbr hC 87 380 (by decide) (by decide)
  have h10_195 : f.symm 10 < f.symm 195 := radial hbr hC 10 195 (by decide) (by decide)
  have h380_565 : f.symm 380 < f.symm 565 := rec 565 (by decide)
  have h380_195 : f.symm 380 < f.symm 195 := middle hno h10_195 h380_565 rfl rfl
  have h87_195 : f.symm 87 < f.symm 195 := lt_trans h87_380 h380_195
  have h303_195 : f.symm 303 < f.symm 195 := closed_three_ap_law hno hm21_87 h87_195 rfl
  have h195_926 : f.symm 195 < f.symm 926 := radial hbr hC 195 926 (by decide) (by decide)
  have h380_653 : f.symm 380 < f.symm 653 := rec 653 (by decide)
  have h926_653 : f.symm 926 < f.symm 653 := closed_three_ap_law hno h107_380 h380_653 rfl
  have h195_653 : f.symm 195 < f.symm 653 := lt_trans h195_926 h926_653
  have h303_653 : f.symm 303 < f.symm 653 := lt_trans h303_195 h195_653
  have h1003_653 : f.symm 1003 < f.symm 653 := closed_three_ap_law hno hm47_303 h303_653 rfl
  have h653_2748 : f.symm 653 < f.symm 2748 := radial hbr hC 653 2748 (by decide) (by decide)
  have h1003_2748 : f.symm 1003 < f.symm 2748 := lt_trans h1003_653 h653_2748
  have h1599_2748 : f.symm 1599 < f.symm 2748 := lt_trans h1599_1003 h1003_2748
  have h450_m699 : f.symm 450 < f.symm (-699) := closed_three_ap_backward_law hno h450_1599 h1599_2748 rfl
  have h63_317 : f.symm 63 < f.symm 317 := radial hbr hC 63 317 (by decide) (by decide)
  have h317_1301 : f.symm 317 < f.symm 1301 := radial hbr hC 317 1301 (by decide) (by decide)
  have h317_571 : f.symm 317 < f.symm 571 := lt_trans h317_1301 h1301_571
  have h63_m191 : f.symm 63 < f.symm (-191) := closed_three_ap_backward_law hno h63_317 h317_571 rfl
  have hm191_m714 : f.symm (-191) < f.symm (-714) := radial hbr hC (-191) (-714) (by decide) (by decide)
  have h93_362 : f.symm 93 < f.symm 362 := radial hbr hC 93 362 (by decide) (by decide)
  have hm28_102 : f.symm (-28) < f.symm 102 := radial hbr hC (-28) 102 (by decide) (by decide)
  have h102_380 : f.symm 102 < f.symm 380 := radial hbr hC 102 380 (by decide) (by decide)
  have h84_357 : f.symm 84 < f.symm 357 := radial hbr hC 84 357 (by decide) (by decide)
  have hm18_107 : f.symm (-18) < f.symm 107 := radial hbr hC (-18) 107 (by decide) (by decide)
  have h47_232 : f.symm 47 < f.symm 232 := radial hbr hC 47 232 (by decide) (by decide)
  have h107_232 : f.symm 107 < f.symm 232 := lt_trans h107_47 h47_232
  have h357_232 : f.symm 357 < f.symm 232 := closed_three_ap_law hno hm18_107 h107_232 rfl
  have h84_232 : f.symm 84 < f.symm 232 := lt_trans h84_357 h357_232
  have h380_528 : f.symm 380 < f.symm 528 := rec 528 (by decide)
  have h380_232 : f.symm 380 < f.symm 232 := middle hno h84_232 h380_528 rfl rfl
  have h102_232 : f.symm 102 < f.symm 232 := lt_trans h102_380 h380_232
  have h362_232 : f.symm 362 < f.symm 232 := closed_three_ap_law hno hm28_102 h102_232 rfl
  have h232_895 : f.symm 232 < f.symm 895 := radial hbr hC 232 895 (by decide) (by decide)
  have h103_367 : f.symm 103 < f.symm 367 := radial hbr hC 103 367 (by decide) (by decide)
  have hm23_107 : f.symm (-23) < f.symm 107 := radial hbr hC (-23) 107 (by decide) (by decide)
  have h47_237 : f.symm 47 < f.symm 237 := radial hbr hC 47 237 (by decide) (by decide)
  have h107_237 : f.symm 107 < f.symm 237 := lt_trans h107_47 h47_237
  have h367_237 : f.symm 367 < f.symm 237 := closed_three_ap_law hno hm23_107 h107_237 rfl
  have h27_97 : f.symm 27 < f.symm 97 := radial hbr hC 27 97 (by decide) (by decide)
  have h97_380 : f.symm 97 < f.symm 380 := radial hbr hC 97 380 (by decide) (by decide)
  have h97_167 : f.symm 97 < f.symm 167 := lt_trans h97_380 h380_167
  have h237_167 : f.symm 237 < f.symm 167 := closed_three_ap_law hno h27_97 h97_167 rfl
  have h167_631 : f.symm 167 < f.symm 631 := radial hbr hC 167 631 (by decide) (by decide)
  have h237_631 : f.symm 237 < f.symm 631 := lt_trans h237_167 h167_631
  have h367_631 : f.symm 367 < f.symm 631 := lt_trans h367_237 h237_631
  have h895_631 : f.symm 895 < f.symm 631 := closed_three_ap_law hno h103_367 h367_631 rfl
  have h232_631 : f.symm 232 < f.symm 631 := lt_trans h232_895 h895_631
  have h362_631 : f.symm 362 < f.symm 631 := lt_trans h362_232 h232_631
  have h93_m176 : f.symm 93 < f.symm (-176) := closed_three_ap_backward_law hno h93_362 h362_631 rfl
  have hm176_m654 : f.symm (-176) < f.symm (-654) := radial hbr hC (-176) (-654) (by decide) (by decide)
  have h66_354 : f.symm 66 < f.symm 354 := radial hbr hC 66 354 (by decide) (by decide)
  have h102_354 : f.symm 102 < f.symm 354 := lt_trans h102_66 h66_354
  have h354_1357 : f.symm 354 < f.symm 1357 := radial hbr hC 354 1357 (by decide) (by decide)
  have hm145_606 : f.symm (-145) < f.symm 606 := radial hbr hC (-145) 606 (by decide) (by decide)
  have h41_317 : f.symm 41 < f.symm 317 := radial hbr hC 41 317 (by decide) (by decide)
  have h2_107 : f.symm 2 < f.symm 107 := radial hbr hC 2 107 (by decide) (by decide)
  have h44_212 : f.symm 44 < f.symm 212 := radial hbr hC 44 212 (by decide) (by decide)
  have h380_548 : f.symm 380 < f.symm 548 := rec 548 (by decide)
  have h380_212 : f.symm 380 < f.symm 212 := middle hno h44_212 h380_548 rfl rfl
  have h107_212 : f.symm 107 < f.symm 212 := lt_trans h107_380 h380_212
  have h317_212 : f.symm 317 < f.symm 212 := closed_three_ap_law hno h2_107 h107_212 rfl
  have h212_926 : f.symm 212 < f.symm 926 := radial hbr hC 212 926 (by decide) (by decide)
  have h317_926 : f.symm 317 < f.symm 926 := lt_trans h317_212 h212_926
  have h317_593 : f.symm 317 < f.symm 593 := lt_trans h317_926 h926_593
  have h869_593 : f.symm 869 < f.symm 593 := closed_three_ap_law hno h41_317 h317_593 rfl
  have h593_2108 : f.symm 593 < f.symm 2108 := radial hbr hC 593 2108 (by decide) (by decide)
  have h869_2108 : f.symm 869 < f.symm 2108 := lt_trans h869_593 h593_2108
  have h1357_2108 : f.symm 1357 < f.symm 2108 := lt_trans h1357_869 h869_2108
  have h1357_606 : f.symm 1357 < f.symm 606 := middle hno hm145_606 h1357_2108 rfl rfl
  have h354_606 : f.symm 354 < f.symm 606 := lt_trans h354_1357 h1357_606
  have h102_m150 : f.symm 102 < f.symm (-150) := closed_three_ap_backward_law hno h102_354 h354_606 rfl
  have hm90_m402 : f.symm (-90) < f.symm (-402) := radial hbr hC (-90) (-402) (by decide) (by decide)
  have hm150_m402 : f.symm (-150) < f.symm (-402) := lt_trans hm150_m90 hm90_m402
  have hm654_m402 : f.symm (-654) < f.symm (-402) := closed_three_ap_law hno h102_m150 hm150_m402 rfl
  have hm402_m1737 : f.symm (-402) < f.symm (-1737) := radial hbr hC (-402) (-1737) (by decide) (by decide)
  have h78_m527 : f.symm 78 < f.symm (-527) := radial hbr hC 78 (-527) (by decide) (by decide)
  have hm11_46 : f.symm (-11) < f.symm 46 := radial hbr hC (-11) 46 (by decide) (by decide)
  have h103_383 : f.symm 103 < f.symm 383 := radial hbr hC 103 383 (by decide) (by decide)
  have hm63_365 : f.symm (-63) < f.symm 365 := radial hbr hC (-63) 365 (by decide) (by decide)
  have hm45_160 : f.symm (-45) < f.symm 160 := radial hbr hC (-45) 160 (by decide) (by decide)
  have h365_1299 : f.symm 365 < f.symm 1299 := radial hbr hC 365 1299 (by decide) (by decide)
  exact part5 hno hC hbr rec h103_383 h106_380 h107_380 h107_47 h1143_501 h1145_502 h1151_505
    h1179_517 h1193_523 h1299_570 h1357_606 h1360_871 h25_107 h29_13 h30_14 h365_1299 h382_167
    h383_1360 h383_174 h450_m699 h63_m191 h78_m527 h932_597 h93_m176 hm107_383 hm11_46 hm150_m90
    hm176_m654 hm187_290 hm191_m714 hm402_m1737 hm45_160 hm535_m321 hm63_365 hm654_m402 hm664_m407

private theorem part3 {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 71 / 20) (hbr : BoundedRatio f C 0)
    (rec : ∀ y : ℤ, 380 < y → f.symm 380 < f.symm y)
    (h107_304 : f.symm 107 < f.symm 304)
    (h107_380 : f.symm 107 < f.symm 380)
    (h107_47 : f.symm 107 < f.symm 47)
    (h107_m150 : f.symm 107 < f.symm (-150))
    (h1143_763 : f.symm 1143 < f.symm 763)
    (h1145_764 : f.symm 1145 < f.symm 764)
    (h1147_765 : f.symm 1147 < f.symm 765)
    (h1149_766 : f.symm 1149 < f.symm 766)
    (h1151_767 : f.symm 1151 < f.symm 767)
    (h1153_768 : f.symm 1153 < f.symm 768)
    (h1156_769 : f.symm 1156 < f.symm 769)
    (h1159_771 : f.symm 1159 < f.symm 771)
    (h1161_772 : f.symm 1161 < f.symm 772)
    (h1163_773 : f.symm 1163 < f.symm 773)
    (h1165_774 : f.symm 1165 < f.symm 774)
    (h1167_775 : f.symm 1167 < f.symm 775)
    (h1169_776 : f.symm 1169 < f.symm 776)
    (h1172_777 : f.symm 1172 < f.symm 777)
    (h1175_779 : f.symm 1175 < f.symm 779)
    (h1177_780 : f.symm 1177 < f.symm 780)
    (h1179_781 : f.symm 1179 < f.symm 781)
    (h1217_534 : f.symm 1217 < f.symm 534)
    (h1219_535 : f.symm 1219 < f.symm 535)
    (h1243_545 : f.symm 1243 < f.symm 545)
    (h1277_560 : f.symm 1277 < f.symm 560)
    (h1289_565 : f.symm 1289 < f.symm 565)
    (h1299_570 : f.symm 1299 < f.symm 570)
    (h1301_571 : f.symm 1301 < f.symm 571)
    (h1357_869 : f.symm 1357 < f.symm 869)
    (h1360_871 : f.symm 1360 < f.symm 871)
    (h18_m51 : f.symm 18 < f.symm (-51))
    (h241_1145 : f.symm 241 < f.symm 1145)
    (h242_1147 : f.symm 242 < f.symm 1147)
    (h243_1149 : f.symm 243 < f.symm 1149)
    (h244_1151 : f.symm 244 < f.symm 1151)
    (h245_1153 : f.symm 245 < f.symm 1153)
    (h246_1156 : f.symm 246 < f.symm 1156)
    (h247_1159 : f.symm 247 < f.symm 1159)
    (h247_1161 : f.symm 247 < f.symm 1161)
    (h248_1163 : f.symm 248 < f.symm 1163)
    (h249_1165 : f.symm 249 < f.symm 1165)
    (h250_1167 : f.symm 250 < f.symm 1167)
    (h251_1169 : f.symm 251 < f.symm 1169)
    (h252_1172 : f.symm 252 < f.symm 1172)
    (h253_1175 : f.symm 253 < f.symm 1175)
    (h253_1177 : f.symm 253 < f.symm 1177)
    (h254_1179 : f.symm 254 < f.symm 1179)
    (h255_1181 : f.symm 255 < f.symm 1181)
    (h304_1143 : f.symm 304 < f.symm 1143)
    (h30_14 : f.symm 30 < f.symm 14)
    (h30_m30 : f.symm 30 < f.symm (-30))
    (h369_162 : f.symm 369 < f.symm 162)
    (h380_167 : f.symm 380 < f.symm 167)
    (h380_169 : f.symm 380 < f.symm 169)
    (h382_167 : f.symm 382 < f.symm 167)
    (h383_1360 : f.symm 383 < f.symm 1360)
    (h383_174 : f.symm 383 < f.symm 174)
    (h450_1599 : f.symm 450 < f.symm 1599)
    (h926_593 : f.symm 926 < f.symm 593)
    (h932_597 : f.symm 932 < f.symm 597)
    (hm10_252 : f.symm (-10) < f.symm 252)
    (hm10_253 : f.symm (-10) < f.symm 253)
    (hm11_251 : f.symm (-11) < f.symm 251)
    (hm12_250 : f.symm (-12) < f.symm 250)
    (hm13_249 : f.symm (-13) < f.symm 249)
    (hm141_501 : f.symm (-141) < f.symm 501)
    (hm141_502 : f.symm (-141) < f.symm 502)
    (hm141_503 : f.symm (-141) < f.symm 503)
    (hm141_504 : f.symm (-141) < f.symm 504)
    (hm141_505 : f.symm (-141) < f.symm 505)
    (hm141_506 : f.symm (-141) < f.symm 506)
    (hm142_507 : f.symm (-142) < f.symm 507)
    (hm143_508 : f.symm (-143) < f.symm 508)
    (hm143_509 : f.symm (-143) < f.symm 509)
    (hm143_510 : f.symm (-143) < f.symm 510)
    (hm143_511 : f.symm (-143) < f.symm 511)
    (hm143_512 : f.symm (-143) < f.symm 512)
    (hm143_513 : f.symm (-143) < f.symm 513)
    (hm144_514 : f.symm (-144) < f.symm 514)
    (hm145_515 : f.symm (-145) < f.symm 515)
    (hm145_516 : f.symm (-145) < f.symm 516)
    (hm145_517 : f.symm (-145) < f.symm 517)
    (hm145_518 : f.symm (-145) < f.symm 518)
    (hm14_247 : f.symm (-14) < f.symm 247)
    (hm14_248 : f.symm (-14) < f.symm 248)
    (hm15_246 : f.symm (-15) < f.symm 246)
    (hm15_247 : f.symm (-15) < f.symm 247)
    (hm16_245 : f.symm (-16) < f.symm 245)
    (hm17_244 : f.symm (-17) < f.symm 244)
    (hm187_m664 : f.symm (-187) < f.symm (-664))
    (hm18_243 : f.symm (-18) < f.symm 243)
    (hm19_242 : f.symm (-19) < f.symm 242)
    (hm20_241 : f.symm (-20) < f.symm 241)
    (hm30_107 : f.symm (-30) < f.symm 107)
    (hm51_m187 : f.symm (-51) < f.symm (-187))
    (hm8_255 : f.symm (-8) < f.symm 255)
    (hm9_253 : f.symm (-9) < f.symm 253)
    (hm9_254 : f.symm (-9) < f.symm 254)
    : False := by
  have hm16_383 : f.symm (-16) < f.symm 383 := radial hbr hC (-16) 383 (by decide) (by decide)
  have h174_782 : f.symm 174 < f.symm 782 := radial hbr hC 174 782 (by decide) (by decide)
  have h383_782 : f.symm 383 < f.symm 782 := lt_trans h383_174 h174_782
  have h1181_782 : f.symm 1181 < f.symm 782 := closed_three_ap_law hno hm16_383 h383_782 rfl
  have hm7_256 : f.symm (-7) < f.symm 256 := radial hbr hC (-7) 256 (by decide) (by decide)
  have h256_1183 : f.symm 256 < f.symm 1183 := radial hbr hC 256 1183 (by decide) (by decide)
  have hm145_519 : f.symm (-145) < f.symm 519 := radial hbr hC (-145) 519 (by decide) (by decide)
  have hm17_383 : f.symm (-17) < f.symm 383 := radial hbr hC (-17) 383 (by decide) (by decide)
  have h174_783 : f.symm 174 < f.symm 783 := radial hbr hC 174 783 (by decide) (by decide)
  have h383_783 : f.symm 383 < f.symm 783 := lt_trans h383_174 h174_783
  have h1183_783 : f.symm 1183 < f.symm 783 := closed_three_ap_law hno hm17_383 h383_783 rfl
  have hm6_257 : f.symm (-6) < f.symm 257 := radial hbr hC (-6) 257 (by decide) (by decide)
  have h257_1185 : f.symm 257 < f.symm 1185 := radial hbr hC 257 1185 (by decide) (by decide)
  have hm145_520 : f.symm (-145) < f.symm 520 := radial hbr hC (-145) 520 (by decide) (by decide)
  have hm18_383 : f.symm (-18) < f.symm 383 := radial hbr hC (-18) 383 (by decide) (by decide)
  have h174_784 : f.symm 174 < f.symm 784 := radial hbr hC 174 784 (by decide) (by decide)
  have h383_784 : f.symm 383 < f.symm 784 := lt_trans h383_174 h174_784
  have h1185_784 : f.symm 1185 < f.symm 784 := closed_three_ap_law hno hm18_383 h383_784 rfl
  have hm5_258 : f.symm (-5) < f.symm 258 := radial hbr hC (-5) 258 (by decide) (by decide)
  have h258_1188 : f.symm 258 < f.symm 1188 := radial hbr hC 258 1188 (by decide) (by decide)
  have hm146_521 : f.symm (-146) < f.symm 521 := radial hbr hC (-146) 521 (by decide) (by decide)
  have hm21_382 : f.symm (-21) < f.symm 382 := radial hbr hC (-21) 382 (by decide) (by decide)
  have h167_785 : f.symm 167 < f.symm 785 := radial hbr hC 167 785 (by decide) (by decide)
  have h382_785 : f.symm 382 < f.symm 785 := lt_trans h382_167 h167_785
  have h1188_785 : f.symm 1188 < f.symm 785 := closed_three_ap_law hno hm21_382 h382_785 rfl
  have hm4_259 : f.symm (-4) < f.symm 259 := radial hbr hC (-4) 259 (by decide) (by decide)
  have h259_1191 : f.symm 259 < f.symm 1191 := radial hbr hC 259 1191 (by decide) (by decide)
  have hm147_522 : f.symm (-147) < f.symm 522 := radial hbr hC (-147) 522 (by decide) (by decide)
  have hm21_383 : f.symm (-21) < f.symm 383 := radial hbr hC (-21) 383 (by decide) (by decide)
  have h174_787 : f.symm 174 < f.symm 787 := radial hbr hC 174 787 (by decide) (by decide)
  have h383_787 : f.symm 383 < f.symm 787 := lt_trans h383_174 h174_787
  have h1191_787 : f.symm 1191 < f.symm 787 := closed_three_ap_law hno hm21_383 h383_787 rfl
  have hm5_259 : f.symm (-5) < f.symm 259 := radial hbr hC (-5) 259 (by decide) (by decide)
  have h259_1193 : f.symm 259 < f.symm 1193 := radial hbr hC 259 1193 (by decide) (by decide)
  have hm147_523 : f.symm (-147) < f.symm 523 := radial hbr hC (-147) 523 (by decide) (by decide)
  have hm22_383 : f.symm (-22) < f.symm 383 := radial hbr hC (-22) 383 (by decide) (by decide)
  have h174_788 : f.symm 174 < f.symm 788 := radial hbr hC 174 788 (by decide) (by decide)
  have h383_788 : f.symm 383 < f.symm 788 := lt_trans h383_174 h174_788
  have h1193_788 : f.symm 1193 < f.symm 788 := closed_three_ap_law hno hm22_383 h383_788 rfl
  have hm4_260 : f.symm (-4) < f.symm 260 := radial hbr hC (-4) 260 (by decide) (by decide)
  have h260_1195 : f.symm 260 < f.symm 1195 := radial hbr hC 260 1195 (by decide) (by decide)
  have hm147_524 : f.symm (-147) < f.symm 524 := radial hbr hC (-147) 524 (by decide) (by decide)
  have hm23_383 : f.symm (-23) < f.symm 383 := radial hbr hC (-23) 383 (by decide) (by decide)
  have h174_789 : f.symm 174 < f.symm 789 := radial hbr hC 174 789 (by decide) (by decide)
  have h383_789 : f.symm 383 < f.symm 789 := lt_trans h383_174 h174_789
  have h1195_789 : f.symm 1195 < f.symm 789 := closed_three_ap_law hno hm23_383 h383_789 rfl
  have hm3_261 : f.symm (-3) < f.symm 261 := radial hbr hC (-3) 261 (by decide) (by decide)
  have h261_1197 : f.symm 261 < f.symm 1197 := radial hbr hC 261 1197 (by decide) (by decide)
  have hm147_525 : f.symm (-147) < f.symm 525 := radial hbr hC (-147) 525 (by decide) (by decide)
  have hm24_383 : f.symm (-24) < f.symm 383 := radial hbr hC (-24) 383 (by decide) (by decide)
  have h174_790 : f.symm 174 < f.symm 790 := radial hbr hC 174 790 (by decide) (by decide)
  have h383_790 : f.symm 383 < f.symm 790 := lt_trans h383_174 h174_790
  have h1197_790 : f.symm 1197 < f.symm 790 := closed_three_ap_law hno hm24_383 h383_790 rfl
  have hm2_262 : f.symm (-2) < f.symm 262 := radial hbr hC (-2) 262 (by decide) (by decide)
  have h262_1199 : f.symm 262 < f.symm 1199 := radial hbr hC 262 1199 (by decide) (by decide)
  have hm147_526 : f.symm (-147) < f.symm 526 := radial hbr hC (-147) 526 (by decide) (by decide)
  have hm25_383 : f.symm (-25) < f.symm 383 := radial hbr hC (-25) 383 (by decide) (by decide)
  have h174_791 : f.symm 174 < f.symm 791 := radial hbr hC 174 791 (by decide) (by decide)
  have h383_791 : f.symm 383 < f.symm 791 := lt_trans h383_174 h174_791
  have h1199_791 : f.symm 1199 < f.symm 791 := closed_three_ap_law hno hm25_383 h383_791 rfl
  have hm1_263 : f.symm (-1) < f.symm 263 := radial hbr hC (-1) 263 (by decide) (by decide)
  have h263_1201 : f.symm 263 < f.symm 1201 := radial hbr hC 263 1201 (by decide) (by decide)
  have hm147_527 : f.symm (-147) < f.symm 527 := radial hbr hC (-147) 527 (by decide) (by decide)
  have hm26_383 : f.symm (-26) < f.symm 383 := radial hbr hC (-26) 383 (by decide) (by decide)
  have h174_792 : f.symm 174 < f.symm 792 := radial hbr hC 174 792 (by decide) (by decide)
  have h383_792 : f.symm 383 < f.symm 792 := lt_trans h383_174 h174_792
  have h1201_792 : f.symm 1201 < f.symm 792 := closed_three_ap_law hno hm26_383 h383_792 rfl
  have h0_264 : f.symm 0 < f.symm 264 := radial hbr hC 0 264 (by decide) (by decide)
  have h264_1203 : f.symm 264 < f.symm 1203 := radial hbr hC 264 1203 (by decide) (by decide)
  have hm147_528 : f.symm (-147) < f.symm 528 := radial hbr hC (-147) 528 (by decide) (by decide)
  have hm27_383 : f.symm (-27) < f.symm 383 := radial hbr hC (-27) 383 (by decide) (by decide)
  have h174_793 : f.symm 174 < f.symm 793 := radial hbr hC 174 793 (by decide) (by decide)
  have h383_793 : f.symm 383 < f.symm 793 := lt_trans h383_174 h174_793
  have h1203_793 : f.symm 1203 < f.symm 793 := closed_three_ap_law hno hm27_383 h383_793 rfl
  have h1_265 : f.symm 1 < f.symm 265 := radial hbr hC 1 265 (by decide) (by decide)
  have h265_1207 : f.symm 265 < f.symm 1207 := radial hbr hC 265 1207 (by decide) (by decide)
  have hm149_529 : f.symm (-149) < f.symm 529 := radial hbr hC (-149) 529 (by decide) (by decide)
  have hm29_383 : f.symm (-29) < f.symm 383 := radial hbr hC (-29) 383 (by decide) (by decide)
  have h174_795 : f.symm 174 < f.symm 795 := radial hbr hC 174 795 (by decide) (by decide)
  have h383_795 : f.symm 383 < f.symm 795 := lt_trans h383_174 h174_795
  have h1207_795 : f.symm 1207 < f.symm 795 := closed_three_ap_law hno hm29_383 h383_795 rfl
  have h0_265 : f.symm 0 < f.symm 265 := radial hbr hC 0 265 (by decide) (by decide)
  have h265_1209 : f.symm 265 < f.symm 1209 := radial hbr hC 265 1209 (by decide) (by decide)
  have hm149_530 : f.symm (-149) < f.symm 530 := radial hbr hC (-149) 530 (by decide) (by decide)
  have hm30_383 : f.symm (-30) < f.symm 383 := radial hbr hC (-30) 383 (by decide) (by decide)
  have h174_796 : f.symm 174 < f.symm 796 := radial hbr hC 174 796 (by decide) (by decide)
  have h383_796 : f.symm 383 < f.symm 796 := lt_trans h383_174 h174_796
  have h1209_796 : f.symm 1209 < f.symm 796 := closed_three_ap_law hno hm30_383 h383_796 rfl
  have h1_266 : f.symm 1 < f.symm 266 := radial hbr hC 1 266 (by decide) (by decide)
  have h266_1211 : f.symm 266 < f.symm 1211 := radial hbr hC 266 1211 (by decide) (by decide)
  have hm149_531 : f.symm (-149) < f.symm 531 := radial hbr hC (-149) 531 (by decide) (by decide)
  have hm31_383 : f.symm (-31) < f.symm 383 := radial hbr hC (-31) 383 (by decide) (by decide)
  have h174_797 : f.symm 174 < f.symm 797 := radial hbr hC 174 797 (by decide) (by decide)
  have h383_797 : f.symm 383 < f.symm 797 := lt_trans h383_174 h174_797
  have h1211_797 : f.symm 1211 < f.symm 797 := closed_three_ap_law hno hm31_383 h383_797 rfl
  have h2_267 : f.symm 2 < f.symm 267 := radial hbr hC 2 267 (by decide) (by decide)
  have h267_1213 : f.symm 267 < f.symm 1213 := radial hbr hC 267 1213 (by decide) (by decide)
  have hm149_532 : f.symm (-149) < f.symm 532 := radial hbr hC (-149) 532 (by decide) (by decide)
  have hm32_383 : f.symm (-32) < f.symm 383 := radial hbr hC (-32) 383 (by decide) (by decide)
  have h174_798 : f.symm 174 < f.symm 798 := radial hbr hC 174 798 (by decide) (by decide)
  have h383_798 : f.symm 383 < f.symm 798 := lt_trans h383_174 h174_798
  have h1213_798 : f.symm 1213 < f.symm 798 := closed_three_ap_law hno hm32_383 h383_798 rfl
  have h3_268 : f.symm 3 < f.symm 268 := radial hbr hC 3 268 (by decide) (by decide)
  have h268_1215 : f.symm 268 < f.symm 1215 := radial hbr hC 268 1215 (by decide) (by decide)
  have hm149_533 : f.symm (-149) < f.symm 533 := radial hbr hC (-149) 533 (by decide) (by decide)
  have hm33_383 : f.symm (-33) < f.symm 383 := radial hbr hC (-33) 383 (by decide) (by decide)
  have h174_799 : f.symm 174 < f.symm 799 := radial hbr hC 174 799 (by decide) (by decide)
  have h383_799 : f.symm 383 < f.symm 799 := lt_trans h383_174 h174_799
  have h1215_799 : f.symm 1215 < f.symm 799 := closed_three_ap_law hno hm33_383 h383_799 rfl
  have h4_269 : f.symm 4 < f.symm 269 := radial hbr hC 4 269 (by decide) (by decide)
  have h269_1217 : f.symm 269 < f.symm 1217 := radial hbr hC 269 1217 (by decide) (by decide)
  have h269_534 : f.symm 269 < f.symm 534 := lt_trans h269_1217 h1217_534
  have h799_534 : f.symm 799 < f.symm 534 := closed_three_ap_law hno h4_269 h269_534 rfl
  have h1215_534 : f.symm 1215 < f.symm 534 := lt_trans h1215_799 h799_534
  have h534_1897 : f.symm 534 < f.symm 1897 := radial hbr hC 534 1897 (by decide) (by decide)
  have h1215_1897 : f.symm 1215 < f.symm 1897 := lt_trans h1215_534 h534_1897
  have h1215_533 : f.symm 1215 < f.symm 533 := middle hno hm149_533 h1215_1897 rfl rfl
  have h268_533 : f.symm 268 < f.symm 533 := lt_trans h268_1215 h1215_533
  have h798_533 : f.symm 798 < f.symm 533 := closed_three_ap_law hno h3_268 h268_533 rfl
  have h1213_533 : f.symm 1213 < f.symm 533 := lt_trans h1213_798 h798_533
  have h533_1894 : f.symm 533 < f.symm 1894 := radial hbr hC 533 1894 (by decide) (by decide)
  have h1213_1894 : f.symm 1213 < f.symm 1894 := lt_trans h1213_533 h533_1894
  have h1213_532 : f.symm 1213 < f.symm 532 := middle hno hm149_532 h1213_1894 rfl rfl
  have h267_532 : f.symm 267 < f.symm 532 := lt_trans h267_1213 h1213_532
  have h797_532 : f.symm 797 < f.symm 532 := closed_three_ap_law hno h2_267 h267_532 rfl
  have h1211_532 : f.symm 1211 < f.symm 532 := lt_trans h1211_797 h797_532
  have h532_1891 : f.symm 532 < f.symm 1891 := radial hbr hC 532 1891 (by decide) (by decide)
  have h1211_1891 : f.symm 1211 < f.symm 1891 := lt_trans h1211_532 h532_1891
  have h1211_531 : f.symm 1211 < f.symm 531 := middle hno hm149_531 h1211_1891 rfl rfl
  have h266_531 : f.symm 266 < f.symm 531 := lt_trans h266_1211 h1211_531
  have h796_531 : f.symm 796 < f.symm 531 := closed_three_ap_law hno h1_266 h266_531 rfl
  have h1209_531 : f.symm 1209 < f.symm 531 := lt_trans h1209_796 h796_531
  have h531_1888 : f.symm 531 < f.symm 1888 := radial hbr hC 531 1888 (by decide) (by decide)
  have h1209_1888 : f.symm 1209 < f.symm 1888 := lt_trans h1209_531 h531_1888
  have h1209_530 : f.symm 1209 < f.symm 530 := middle hno hm149_530 h1209_1888 rfl rfl
  have h265_530 : f.symm 265 < f.symm 530 := lt_trans h265_1209 h1209_530
  have h795_530 : f.symm 795 < f.symm 530 := closed_three_ap_law hno h0_265 h265_530 rfl
  have h1207_530 : f.symm 1207 < f.symm 530 := lt_trans h1207_795 h795_530
  have h530_1885 : f.symm 530 < f.symm 1885 := radial hbr hC 530 1885 (by decide) (by decide)
  have h1207_1885 : f.symm 1207 < f.symm 1885 := lt_trans h1207_530 h530_1885
  have h1207_529 : f.symm 1207 < f.symm 529 := middle hno hm149_529 h1207_1885 rfl rfl
  have h265_529 : f.symm 265 < f.symm 529 := lt_trans h265_1207 h1207_529
  have h793_529 : f.symm 793 < f.symm 529 := closed_three_ap_law hno h1_265 h265_529 rfl
  have h1203_529 : f.symm 1203 < f.symm 529 := lt_trans h1203_793 h793_529
  have h529_1878 : f.symm 529 < f.symm 1878 := radial hbr hC 529 1878 (by decide) (by decide)
  have h1203_1878 : f.symm 1203 < f.symm 1878 := lt_trans h1203_529 h529_1878
  have h1203_528 : f.symm 1203 < f.symm 528 := middle hno hm147_528 h1203_1878 rfl rfl
  have h264_528 : f.symm 264 < f.symm 528 := lt_trans h264_1203 h1203_528
  have h792_528 : f.symm 792 < f.symm 528 := closed_three_ap_law hno h0_264 h264_528 rfl
  have h1201_528 : f.symm 1201 < f.symm 528 := lt_trans h1201_792 h792_528
  have h528_1875 : f.symm 528 < f.symm 1875 := radial hbr hC 528 1875 (by decide) (by decide)
  have h1201_1875 : f.symm 1201 < f.symm 1875 := lt_trans h1201_528 h528_1875
  have h1201_527 : f.symm 1201 < f.symm 527 := middle hno hm147_527 h1201_1875 rfl rfl
  have h263_527 : f.symm 263 < f.symm 527 := lt_trans h263_1201 h1201_527
  have h791_527 : f.symm 791 < f.symm 527 := closed_three_ap_law hno hm1_263 h263_527 rfl
  have h1199_527 : f.symm 1199 < f.symm 527 := lt_trans h1199_791 h791_527
  have h527_1872 : f.symm 527 < f.symm 1872 := radial hbr hC 527 1872 (by decide) (by decide)
  have h1199_1872 : f.symm 1199 < f.symm 1872 := lt_trans h1199_527 h527_1872
  have h1199_526 : f.symm 1199 < f.symm 526 := middle hno hm147_526 h1199_1872 rfl rfl
  have h262_526 : f.symm 262 < f.symm 526 := lt_trans h262_1199 h1199_526
  have h790_526 : f.symm 790 < f.symm 526 := closed_three_ap_law hno hm2_262 h262_526 rfl
  have h1197_526 : f.symm 1197 < f.symm 526 := lt_trans h1197_790 h790_526
  have h526_1869 : f.symm 526 < f.symm 1869 := radial hbr hC 526 1869 (by decide) (by decide)
  have h1197_1869 : f.symm 1197 < f.symm 1869 := lt_trans h1197_526 h526_1869
  have h1197_525 : f.symm 1197 < f.symm 525 := middle hno hm147_525 h1197_1869 rfl rfl
  have h261_525 : f.symm 261 < f.symm 525 := lt_trans h261_1197 h1197_525
  have h789_525 : f.symm 789 < f.symm 525 := closed_three_ap_law hno hm3_261 h261_525 rfl
  have h1195_525 : f.symm 1195 < f.symm 525 := lt_trans h1195_789 h789_525
  have h525_1866 : f.symm 525 < f.symm 1866 := radial hbr hC 525 1866 (by decide) (by decide)
  have h1195_1866 : f.symm 1195 < f.symm 1866 := lt_trans h1195_525 h525_1866
  have h1195_524 : f.symm 1195 < f.symm 524 := middle hno hm147_524 h1195_1866 rfl rfl
  have h260_524 : f.symm 260 < f.symm 524 := lt_trans h260_1195 h1195_524
  have h788_524 : f.symm 788 < f.symm 524 := closed_three_ap_law hno hm4_260 h260_524 rfl
  have h1193_524 : f.symm 1193 < f.symm 524 := lt_trans h1193_788 h788_524
  have h524_1863 : f.symm 524 < f.symm 1863 := radial hbr hC 524 1863 (by decide) (by decide)
  have h1193_1863 : f.symm 1193 < f.symm 1863 := lt_trans h1193_524 h524_1863
  have h1193_523 : f.symm 1193 < f.symm 523 := middle hno hm147_523 h1193_1863 rfl rfl
  have h259_523 : f.symm 259 < f.symm 523 := lt_trans h259_1193 h1193_523
  have h787_523 : f.symm 787 < f.symm 523 := closed_three_ap_law hno hm5_259 h259_523 rfl
  have h1191_523 : f.symm 1191 < f.symm 523 := lt_trans h1191_787 h787_523
  have h523_1860 : f.symm 523 < f.symm 1860 := radial hbr hC 523 1860 (by decide) (by decide)
  have h1191_1860 : f.symm 1191 < f.symm 1860 := lt_trans h1191_523 h523_1860
  have h1191_522 : f.symm 1191 < f.symm 522 := middle hno hm147_522 h1191_1860 rfl rfl
  have h259_522 : f.symm 259 < f.symm 522 := lt_trans h259_1191 h1191_522
  have h785_522 : f.symm 785 < f.symm 522 := closed_three_ap_law hno hm4_259 h259_522 rfl
  have h1188_522 : f.symm 1188 < f.symm 522 := lt_trans h1188_785 h785_522
  have h522_1855 : f.symm 522 < f.symm 1855 := radial hbr hC 522 1855 (by decide) (by decide)
  have h1188_1855 : f.symm 1188 < f.symm 1855 := lt_trans h1188_522 h522_1855
  have h1188_521 : f.symm 1188 < f.symm 521 := middle hno hm146_521 h1188_1855 rfl rfl
  have h258_521 : f.symm 258 < f.symm 521 := lt_trans h258_1188 h1188_521
  have h784_521 : f.symm 784 < f.symm 521 := closed_three_ap_law hno hm5_258 h258_521 rfl
  have h1185_521 : f.symm 1185 < f.symm 521 := lt_trans h1185_784 h784_521
  have h521_1850 : f.symm 521 < f.symm 1850 := radial hbr hC 521 1850 (by decide) (by decide)
  have h1185_1850 : f.symm 1185 < f.symm 1850 := lt_trans h1185_521 h521_1850
  have h1185_520 : f.symm 1185 < f.symm 520 := middle hno hm145_520 h1185_1850 rfl rfl
  have h257_520 : f.symm 257 < f.symm 520 := lt_trans h257_1185 h1185_520
  have h783_520 : f.symm 783 < f.symm 520 := closed_three_ap_law hno hm6_257 h257_520 rfl
  have h1183_520 : f.symm 1183 < f.symm 520 := lt_trans h1183_783 h783_520
  have h520_1847 : f.symm 520 < f.symm 1847 := radial hbr hC 520 1847 (by decide) (by decide)
  have h1183_1847 : f.symm 1183 < f.symm 1847 := lt_trans h1183_520 h520_1847
  have h1183_519 : f.symm 1183 < f.symm 519 := middle hno hm145_519 h1183_1847 rfl rfl
  have h256_519 : f.symm 256 < f.symm 519 := lt_trans h256_1183 h1183_519
  have h782_519 : f.symm 782 < f.symm 519 := closed_three_ap_law hno hm7_256 h256_519 rfl
  have h1181_519 : f.symm 1181 < f.symm 519 := lt_trans h1181_782 h782_519
  have h519_1844 : f.symm 519 < f.symm 1844 := radial hbr hC 519 1844 (by decide) (by decide)
  have h1181_1844 : f.symm 1181 < f.symm 1844 := lt_trans h1181_519 h519_1844
  have h1181_518 : f.symm 1181 < f.symm 518 := middle hno hm145_518 h1181_1844 rfl rfl
  have h255_518 : f.symm 255 < f.symm 518 := lt_trans h255_1181 h1181_518
  have h781_518 : f.symm 781 < f.symm 518 := closed_three_ap_law hno hm8_255 h255_518 rfl
  have h1179_518 : f.symm 1179 < f.symm 518 := lt_trans h1179_781 h781_518
  have h518_1841 : f.symm 518 < f.symm 1841 := radial hbr hC 518 1841 (by decide) (by decide)
  have h1179_1841 : f.symm 1179 < f.symm 1841 := lt_trans h1179_518 h518_1841
  have h1179_517 : f.symm 1179 < f.symm 517 := middle hno hm145_517 h1179_1841 rfl rfl
  have h254_517 : f.symm 254 < f.symm 517 := lt_trans h254_1179 h1179_517
  have h780_517 : f.symm 780 < f.symm 517 := closed_three_ap_law hno hm9_254 h254_517 rfl
  have h1177_517 : f.symm 1177 < f.symm 517 := lt_trans h1177_780 h780_517
  have h517_1838 : f.symm 517 < f.symm 1838 := radial hbr hC 517 1838 (by decide) (by decide)
  have h1177_1838 : f.symm 1177 < f.symm 1838 := lt_trans h1177_517 h517_1838
  have h1177_516 : f.symm 1177 < f.symm 516 := middle hno hm145_516 h1177_1838 rfl rfl
  have h253_516 : f.symm 253 < f.symm 516 := lt_trans h253_1177 h1177_516
  have h779_516 : f.symm 779 < f.symm 516 := closed_three_ap_law hno hm10_253 h253_516 rfl
  have h1175_516 : f.symm 1175 < f.symm 516 := lt_trans h1175_779 h779_516
  have h516_1835 : f.symm 516 < f.symm 1835 := radial hbr hC 516 1835 (by decide) (by decide)
  have h1175_1835 : f.symm 1175 < f.symm 1835 := lt_trans h1175_516 h516_1835
  have h1175_515 : f.symm 1175 < f.symm 515 := middle hno hm145_515 h1175_1835 rfl rfl
  have h253_515 : f.symm 253 < f.symm 515 := lt_trans h253_1175 h1175_515
  have h777_515 : f.symm 777 < f.symm 515 := closed_three_ap_law hno hm9_253 h253_515 rfl
  have h1172_515 : f.symm 1172 < f.symm 515 := lt_trans h1172_777 h777_515
  have h515_1830 : f.symm 515 < f.symm 1830 := radial hbr hC 515 1830 (by decide) (by decide)
  have h1172_1830 : f.symm 1172 < f.symm 1830 := lt_trans h1172_515 h515_1830
  have h1172_514 : f.symm 1172 < f.symm 514 := middle hno hm144_514 h1172_1830 rfl rfl
  have h252_514 : f.symm 252 < f.symm 514 := lt_trans h252_1172 h1172_514
  have h776_514 : f.symm 776 < f.symm 514 := closed_three_ap_law hno hm10_252 h252_514 rfl
  have h1169_514 : f.symm 1169 < f.symm 514 := lt_trans h1169_776 h776_514
  have h514_1825 : f.symm 514 < f.symm 1825 := radial hbr hC 514 1825 (by decide) (by decide)
  have h1169_1825 : f.symm 1169 < f.symm 1825 := lt_trans h1169_514 h514_1825
  have h1169_513 : f.symm 1169 < f.symm 513 := middle hno hm143_513 h1169_1825 rfl rfl
  have h251_513 : f.symm 251 < f.symm 513 := lt_trans h251_1169 h1169_513
  have h775_513 : f.symm 775 < f.symm 513 := closed_three_ap_law hno hm11_251 h251_513 rfl
  have h1167_513 : f.symm 1167 < f.symm 513 := lt_trans h1167_775 h775_513
  have h513_1822 : f.symm 513 < f.symm 1822 := radial hbr hC 513 1822 (by decide) (by decide)
  have h1167_1822 : f.symm 1167 < f.symm 1822 := lt_trans h1167_513 h513_1822
  have h1167_512 : f.symm 1167 < f.symm 512 := middle hno hm143_512 h1167_1822 rfl rfl
  have h250_512 : f.symm 250 < f.symm 512 := lt_trans h250_1167 h1167_512
  have h774_512 : f.symm 774 < f.symm 512 := closed_three_ap_law hno hm12_250 h250_512 rfl
  have h1165_512 : f.symm 1165 < f.symm 512 := lt_trans h1165_774 h774_512
  have h512_1819 : f.symm 512 < f.symm 1819 := radial hbr hC 512 1819 (by decide) (by decide)
  have h1165_1819 : f.symm 1165 < f.symm 1819 := lt_trans h1165_512 h512_1819
  have h1165_511 : f.symm 1165 < f.symm 511 := middle hno hm143_511 h1165_1819 rfl rfl
  have h249_511 : f.symm 249 < f.symm 511 := lt_trans h249_1165 h1165_511
  have h773_511 : f.symm 773 < f.symm 511 := closed_three_ap_law hno hm13_249 h249_511 rfl
  have h1163_511 : f.symm 1163 < f.symm 511 := lt_trans h1163_773 h773_511
  have h511_1816 : f.symm 511 < f.symm 1816 := radial hbr hC 511 1816 (by decide) (by decide)
  have h1163_1816 : f.symm 1163 < f.symm 1816 := lt_trans h1163_511 h511_1816
  have h1163_510 : f.symm 1163 < f.symm 510 := middle hno hm143_510 h1163_1816 rfl rfl
  have h248_510 : f.symm 248 < f.symm 510 := lt_trans h248_1163 h1163_510
  have h772_510 : f.symm 772 < f.symm 510 := closed_three_ap_law hno hm14_248 h248_510 rfl
  have h1161_510 : f.symm 1161 < f.symm 510 := lt_trans h1161_772 h772_510
  have h510_1813 : f.symm 510 < f.symm 1813 := radial hbr hC 510 1813 (by decide) (by decide)
  have h1161_1813 : f.symm 1161 < f.symm 1813 := lt_trans h1161_510 h510_1813
  have h1161_509 : f.symm 1161 < f.symm 509 := middle hno hm143_509 h1161_1813 rfl rfl
  have h247_509 : f.symm 247 < f.symm 509 := lt_trans h247_1161 h1161_509
  have h771_509 : f.symm 771 < f.symm 509 := closed_three_ap_law hno hm15_247 h247_509 rfl
  have h1159_509 : f.symm 1159 < f.symm 509 := lt_trans h1159_771 h771_509
  have h509_1810 : f.symm 509 < f.symm 1810 := radial hbr hC 509 1810 (by decide) (by decide)
  have h1159_1810 : f.symm 1159 < f.symm 1810 := lt_trans h1159_509 h509_1810
  have h1159_508 : f.symm 1159 < f.symm 508 := middle hno hm143_508 h1159_1810 rfl rfl
  have h247_508 : f.symm 247 < f.symm 508 := lt_trans h247_1159 h1159_508
  have h769_508 : f.symm 769 < f.symm 508 := closed_three_ap_law hno hm14_247 h247_508 rfl
  have h1156_508 : f.symm 1156 < f.symm 508 := lt_trans h1156_769 h769_508
  have h508_1805 : f.symm 508 < f.symm 1805 := radial hbr hC 508 1805 (by decide) (by decide)
  have h1156_1805 : f.symm 1156 < f.symm 1805 := lt_trans h1156_508 h508_1805
  have h1156_507 : f.symm 1156 < f.symm 507 := middle hno hm142_507 h1156_1805 rfl rfl
  have h246_507 : f.symm 246 < f.symm 507 := lt_trans h246_1156 h1156_507
  have h768_507 : f.symm 768 < f.symm 507 := closed_three_ap_law hno hm15_246 h246_507 rfl
  have h1153_507 : f.symm 1153 < f.symm 507 := lt_trans h1153_768 h768_507
  have h507_1800 : f.symm 507 < f.symm 1800 := radial hbr hC 507 1800 (by decide) (by decide)
  have h1153_1800 : f.symm 1153 < f.symm 1800 := lt_trans h1153_507 h507_1800
  have h1153_506 : f.symm 1153 < f.symm 506 := middle hno hm141_506 h1153_1800 rfl rfl
  have h245_506 : f.symm 245 < f.symm 506 := lt_trans h245_1153 h1153_506
  have h767_506 : f.symm 767 < f.symm 506 := closed_three_ap_law hno hm16_245 h245_506 rfl
  have h1151_506 : f.symm 1151 < f.symm 506 := lt_trans h1151_767 h767_506
  have h506_1797 : f.symm 506 < f.symm 1797 := radial hbr hC 506 1797 (by decide) (by decide)
  have h1151_1797 : f.symm 1151 < f.symm 1797 := lt_trans h1151_506 h506_1797
  have h1151_505 : f.symm 1151 < f.symm 505 := middle hno hm141_505 h1151_1797 rfl rfl
  have h244_505 : f.symm 244 < f.symm 505 := lt_trans h244_1151 h1151_505
  have h766_505 : f.symm 766 < f.symm 505 := closed_three_ap_law hno hm17_244 h244_505 rfl
  have h1149_505 : f.symm 1149 < f.symm 505 := lt_trans h1149_766 h766_505
  have h505_1794 : f.symm 505 < f.symm 1794 := radial hbr hC 505 1794 (by decide) (by decide)
  have h1149_1794 : f.symm 1149 < f.symm 1794 := lt_trans h1149_505 h505_1794
  have h1149_504 : f.symm 1149 < f.symm 504 := middle hno hm141_504 h1149_1794 rfl rfl
  have h243_504 : f.symm 243 < f.symm 504 := lt_trans h243_1149 h1149_504
  have h765_504 : f.symm 765 < f.symm 504 := closed_three_ap_law hno hm18_243 h243_504 rfl
  have h1147_504 : f.symm 1147 < f.symm 504 := lt_trans h1147_765 h765_504
  have h504_1791 : f.symm 504 < f.symm 1791 := radial hbr hC 504 1791 (by decide) (by decide)
  have h1147_1791 : f.symm 1147 < f.symm 1791 := lt_trans h1147_504 h504_1791
  have h1147_503 : f.symm 1147 < f.symm 503 := middle hno hm141_503 h1147_1791 rfl rfl
  have h242_503 : f.symm 242 < f.symm 503 := lt_trans h242_1147 h1147_503
  have h764_503 : f.symm 764 < f.symm 503 := closed_three_ap_law hno hm19_242 h242_503 rfl
  have h1145_503 : f.symm 1145 < f.symm 503 := lt_trans h1145_764 h764_503
  exact part4 hno hC hbr rec h107_304 h107_380 h107_47 h107_m150 h1143_763 h1145_503 h1149_504
    h1151_505 h1153_506 h1179_517 h1193_523 h1195_524 h1219_535 h1243_545 h1277_560 h1289_565
    h1299_570 h1301_571 h1357_869 h1360_871 h18_m51 h241_1145 h304_1143 h30_14 h30_m30 h369_162
    h380_167 h380_169 h382_167 h383_1360 h383_174 h450_1599 h504_1791 h926_593 h932_597 hm141_501
    hm141_502 hm187_m664 hm20_241 hm30_107 hm51_m187

private theorem part2 {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 71 / 20) (hbr : BoundedRatio f C 0)
    (rec : ∀ y : ℤ, 380 < y → f.symm 380 < f.symm y)
    (h107_380 : f.symm 107 < f.symm 380)
    (h107_47 : f.symm 107 < f.symm 47)
    (h107_m150 : f.symm 107 < f.symm (-150))
    (h10_276 : f.symm 10 < f.symm 276)
    (h11_277 : f.symm 11 < f.symm 277)
    (h1217_800 : f.symm 1217 < f.symm 800)
    (h1219_801 : f.symm 1219 < f.symm 801)
    (h1222_802 : f.symm 1222 < f.symm 802)
    (h1225_804 : f.symm 1225 < f.symm 804)
    (h1227_805 : f.symm 1227 < f.symm 805)
    (h1229_806 : f.symm 1229 < f.symm 806)
    (h1231_807 : f.symm 1231 < f.symm 807)
    (h1233_808 : f.symm 1233 < f.symm 808)
    (h1235_809 : f.symm 1235 < f.symm 809)
    (h1238_810 : f.symm 1238 < f.symm 810)
    (h1264_554 : f.symm 1264 < f.symm 554)
    (h1277_560 : f.symm 1277 < f.symm 560)
    (h1289_565 : f.symm 1289 < f.symm 565)
    (h1299_570 : f.symm 1299 < f.symm 570)
    (h12_278 : f.symm 12 < f.symm 278)
    (h1301_571 : f.symm 1301 < f.symm 571)
    (h1357_869 : f.symm 1357 < f.symm 869)
    (h1360_871 : f.symm 1360 < f.symm 871)
    (h18_m51 : f.symm 18 < f.symm (-51))
    (h270_1219 : f.symm 270 < f.symm 1219)
    (h271_1222 : f.symm 271 < f.symm 1222)
    (h272_1225 : f.symm 272 < f.symm 1225)
    (h272_1227 : f.symm 272 < f.symm 1227)
    (h273_1229 : f.symm 273 < f.symm 1229)
    (h274_1231 : f.symm 274 < f.symm 1231)
    (h275_1233 : f.symm 275 < f.symm 1233)
    (h276_1235 : f.symm 276 < f.symm 1235)
    (h277_1238 : f.symm 277 < f.symm 1238)
    (h278_1241 : f.symm 278 < f.symm 1241)
    (h30_14 : f.symm 30 < f.symm 14)
    (h30_90 : f.symm 30 < f.symm 90)
    (h342_1217 : f.symm 342 < f.symm 1217)
    (h369_162 : f.symm 369 < f.symm 162)
    (h380_167 : f.symm 380 < f.symm 167)
    (h380_169 : f.symm 380 < f.symm 169)
    (h382_167 : f.symm 382 < f.symm 167)
    (h383_1360 : f.symm 383 < f.symm 1360)
    (h383_174 : f.symm 383 < f.symm 174)
    (h383_812 : f.symm 383 < f.symm 812)
    (h450_1599 : f.symm 450 < f.symm 1599)
    (h5_270 : f.symm 5 < f.symm 270)
    (h6_271 : f.symm 6 < f.symm 271)
    (h6_272 : f.symm 6 < f.symm 272)
    (h7_272 : f.symm 7 < f.symm 272)
    (h7_273 : f.symm 7 < f.symm 273)
    (h8_274 : f.symm 8 < f.symm 274)
    (h90_342 : f.symm 90 < f.symm 342)
    (h926_593 : f.symm 926 < f.symm 593)
    (h932_597 : f.symm 932 < f.symm 597)
    (h9_275 : f.symm 9 < f.symm 275)
    (hm149_534 : f.symm (-149) < f.symm 534)
    (hm149_535 : f.symm (-149) < f.symm 535)
    (hm150_536 : f.symm (-150) < f.symm 536)
    (hm151_537 : f.symm (-151) < f.symm 537)
    (hm151_538 : f.symm (-151) < f.symm 538)
    (hm151_539 : f.symm (-151) < f.symm 539)
    (hm151_540 : f.symm (-151) < f.symm 540)
    (hm151_541 : f.symm (-151) < f.symm 541)
    (hm151_542 : f.symm (-151) < f.symm 542)
    (hm152_543 : f.symm (-152) < f.symm 543)
    (hm153_544 : f.symm (-153) < f.symm 544)
    (hm187_m664 : f.symm (-187) < f.symm (-664))
    (hm30_107 : f.symm (-30) < f.symm 107)
    (hm42_150 : f.symm (-42) < f.symm 150)
    (hm46_383 : f.symm (-46) < f.symm 383)
    (hm51_m187 : f.symm (-51) < f.symm (-187))
    : False := by
  have h1241_812 : f.symm 1241 < f.symm 812 := closed_three_ap_law hno hm46_383 h383_812 rfl
  have h11_278 : f.symm 11 < f.symm 278 := radial hbr hC 11 278 (by decide) (by decide)
  have h278_1243 : f.symm 278 < f.symm 1243 := radial hbr hC 278 1243 (by decide) (by decide)
  have hm153_545 : f.symm (-153) < f.symm 545 := radial hbr hC (-153) 545 (by decide) (by decide)
  have hm47_383 : f.symm (-47) < f.symm 383 := radial hbr hC (-47) 383 (by decide) (by decide)
  have h174_813 : f.symm 174 < f.symm 813 := radial hbr hC 174 813 (by decide) (by decide)
  have h383_813 : f.symm 383 < f.symm 813 := lt_trans h383_174 h174_813
  have h1243_813 : f.symm 1243 < f.symm 813 := closed_three_ap_law hno hm47_383 h383_813 rfl
  have h12_279 : f.symm 12 < f.symm 279 := radial hbr hC 12 279 (by decide) (by decide)
  have h279_1245 : f.symm 279 < f.symm 1245 := radial hbr hC 279 1245 (by decide) (by decide)
  have hm153_546 : f.symm (-153) < f.symm 546 := radial hbr hC (-153) 546 (by decide) (by decide)
  have hm48_383 : f.symm (-48) < f.symm 383 := radial hbr hC (-48) 383 (by decide) (by decide)
  have h174_814 : f.symm 174 < f.symm 814 := radial hbr hC 174 814 (by decide) (by decide)
  have h383_814 : f.symm 383 < f.symm 814 := lt_trans h383_174 h174_814
  have h1245_814 : f.symm 1245 < f.symm 814 := closed_three_ap_law hno hm48_383 h383_814 rfl
  have h13_280 : f.symm 13 < f.symm 280 := radial hbr hC 13 280 (by decide) (by decide)
  have h280_1248 : f.symm 280 < f.symm 1248 := radial hbr hC 280 1248 (by decide) (by decide)
  have hm154_547 : f.symm (-154) < f.symm 547 := radial hbr hC (-154) 547 (by decide) (by decide)
  have hm51_382 : f.symm (-51) < f.symm 382 := radial hbr hC (-51) 382 (by decide) (by decide)
  have h167_815 : f.symm 167 < f.symm 815 := radial hbr hC 167 815 (by decide) (by decide)
  have h382_815 : f.symm 382 < f.symm 815 := lt_trans h382_167 h167_815
  have h1248_815 : f.symm 1248 < f.symm 815 := closed_three_ap_law hno hm51_382 h382_815 rfl
  have h17_283 : f.symm 17 < f.symm 283 := radial hbr hC 17 283 (by decide) (by decide)
  have h283_1251 : f.symm 283 < f.symm 1251 := radial hbr hC 283 1251 (by decide) (by decide)
  have hm153_549 : f.symm (-153) < f.symm 549 := radial hbr hC (-153) 549 (by decide) (by decide)
  have hm51_383 : f.symm (-51) < f.symm 383 := radial hbr hC (-51) 383 (by decide) (by decide)
  have h174_817 : f.symm 174 < f.symm 817 := radial hbr hC 174 817 (by decide) (by decide)
  have h383_817 : f.symm 383 < f.symm 817 := lt_trans h383_174 h174_817
  have h1251_817 : f.symm 1251 < f.symm 817 := closed_three_ap_law hno hm51_383 h383_817 rfl
  have h16_283 : f.symm 16 < f.symm 283 := radial hbr hC 16 283 (by decide) (by decide)
  have h283_1254 : f.symm 283 < f.symm 1254 := radial hbr hC 283 1254 (by decide) (by decide)
  have hm154_550 : f.symm (-154) < f.symm 550 := radial hbr hC (-154) 550 (by decide) (by decide)
  have hm54_382 : f.symm (-54) < f.symm 382 := radial hbr hC (-54) 382 (by decide) (by decide)
  have h167_818 : f.symm 167 < f.symm 818 := radial hbr hC 167 818 (by decide) (by decide)
  have h382_818 : f.symm 382 < f.symm 818 := lt_trans h382_167 h167_818
  have h1254_818 : f.symm 1254 < f.symm 818 := closed_three_ap_law hno hm54_382 h382_818 rfl
  have h17_284 : f.symm 17 < f.symm 284 := radial hbr hC 17 284 (by decide) (by decide)
  have h284_1257 : f.symm 284 < f.symm 1257 := radial hbr hC 284 1257 (by decide) (by decide)
  have hm155_551 : f.symm (-155) < f.symm 551 := radial hbr hC (-155) 551 (by decide) (by decide)
  have hm54_383 : f.symm (-54) < f.symm 383 := radial hbr hC (-54) 383 (by decide) (by decide)
  have h174_820 : f.symm 174 < f.symm 820 := radial hbr hC 174 820 (by decide) (by decide)
  have h383_820 : f.symm 383 < f.symm 820 := lt_trans h383_174 h174_820
  have h1257_820 : f.symm 1257 < f.symm 820 := closed_three_ap_law hno hm54_383 h383_820 rfl
  have h16_284 : f.symm 16 < f.symm 284 := radial hbr hC 16 284 (by decide) (by decide)
  have h284_1259 : f.symm 284 < f.symm 1259 := radial hbr hC 284 1259 (by decide) (by decide)
  have hm155_552 : f.symm (-155) < f.symm 552 := radial hbr hC (-155) 552 (by decide) (by decide)
  have hm55_383 : f.symm (-55) < f.symm 383 := radial hbr hC (-55) 383 (by decide) (by decide)
  have h174_821 : f.symm 174 < f.symm 821 := radial hbr hC 174 821 (by decide) (by decide)
  have h383_821 : f.symm 383 < f.symm 821 := lt_trans h383_174 h174_821
  have h1259_821 : f.symm 1259 < f.symm 821 := closed_three_ap_law hno hm55_383 h383_821 rfl
  have h17_285 : f.symm 17 < f.symm 285 := radial hbr hC 17 285 (by decide) (by decide)
  have h285_1261 : f.symm 285 < f.symm 1261 := radial hbr hC 285 1261 (by decide) (by decide)
  have hm155_553 : f.symm (-155) < f.symm 553 := radial hbr hC (-155) 553 (by decide) (by decide)
  have hm56_383 : f.symm (-56) < f.symm 383 := radial hbr hC (-56) 383 (by decide) (by decide)
  have h174_822 : f.symm 174 < f.symm 822 := radial hbr hC 174 822 (by decide) (by decide)
  have h383_822 : f.symm 383 < f.symm 822 := lt_trans h383_174 h174_822
  have h1261_822 : f.symm 1261 < f.symm 822 := closed_three_ap_law hno hm56_383 h383_822 rfl
  have h18_286 : f.symm 18 < f.symm 286 := radial hbr hC 18 286 (by decide) (by decide)
  have h286_1264 : f.symm 286 < f.symm 1264 := radial hbr hC 286 1264 (by decide) (by decide)
  have h286_554 : f.symm 286 < f.symm 554 := lt_trans h286_1264 h1264_554
  have h822_554 : f.symm 822 < f.symm 554 := closed_three_ap_law hno h18_286 h286_554 rfl
  have h1261_554 : f.symm 1261 < f.symm 554 := lt_trans h1261_822 h822_554
  have h554_1969 : f.symm 554 < f.symm 1969 := radial hbr hC 554 1969 (by decide) (by decide)
  have h1261_1969 : f.symm 1261 < f.symm 1969 := lt_trans h1261_554 h554_1969
  have h1261_553 : f.symm 1261 < f.symm 553 := middle hno hm155_553 h1261_1969 rfl rfl
  have h285_553 : f.symm 285 < f.symm 553 := lt_trans h285_1261 h1261_553
  have h821_553 : f.symm 821 < f.symm 553 := closed_three_ap_law hno h17_285 h285_553 rfl
  have h1259_553 : f.symm 1259 < f.symm 553 := lt_trans h1259_821 h821_553
  have h553_1966 : f.symm 553 < f.symm 1966 := radial hbr hC 553 1966 (by decide) (by decide)
  have h1259_1966 : f.symm 1259 < f.symm 1966 := lt_trans h1259_553 h553_1966
  have h1259_552 : f.symm 1259 < f.symm 552 := middle hno hm155_552 h1259_1966 rfl rfl
  have h284_552 : f.symm 284 < f.symm 552 := lt_trans h284_1259 h1259_552
  have h820_552 : f.symm 820 < f.symm 552 := closed_three_ap_law hno h16_284 h284_552 rfl
  have h1257_552 : f.symm 1257 < f.symm 552 := lt_trans h1257_820 h820_552
  have h552_1963 : f.symm 552 < f.symm 1963 := radial hbr hC 552 1963 (by decide) (by decide)
  have h1257_1963 : f.symm 1257 < f.symm 1963 := lt_trans h1257_552 h552_1963
  have h1257_551 : f.symm 1257 < f.symm 551 := middle hno hm155_551 h1257_1963 rfl rfl
  have h284_551 : f.symm 284 < f.symm 551 := lt_trans h284_1257 h1257_551
  have h818_551 : f.symm 818 < f.symm 551 := closed_three_ap_law hno h17_284 h284_551 rfl
  have h1254_551 : f.symm 1254 < f.symm 551 := lt_trans h1254_818 h818_551
  have h551_1958 : f.symm 551 < f.symm 1958 := radial hbr hC 551 1958 (by decide) (by decide)
  have h1254_1958 : f.symm 1254 < f.symm 1958 := lt_trans h1254_551 h551_1958
  have h1254_550 : f.symm 1254 < f.symm 550 := middle hno hm154_550 h1254_1958 rfl rfl
  have h283_550 : f.symm 283 < f.symm 550 := lt_trans h283_1254 h1254_550
  have h817_550 : f.symm 817 < f.symm 550 := closed_three_ap_law hno h16_283 h283_550 rfl
  have h1251_550 : f.symm 1251 < f.symm 550 := lt_trans h1251_817 h817_550
  have h550_1953 : f.symm 550 < f.symm 1953 := radial hbr hC 550 1953 (by decide) (by decide)
  have h1251_1953 : f.symm 1251 < f.symm 1953 := lt_trans h1251_550 h550_1953
  have h1251_549 : f.symm 1251 < f.symm 549 := middle hno hm153_549 h1251_1953 rfl rfl
  have h283_549 : f.symm 283 < f.symm 549 := lt_trans h283_1251 h1251_549
  have h815_549 : f.symm 815 < f.symm 549 := closed_three_ap_law hno h17_283 h283_549 rfl
  have h1248_549 : f.symm 1248 < f.symm 549 := lt_trans h1248_815 h815_549
  have h549_1949 : f.symm 549 < f.symm 1949 := radial hbr hC 549 1949 (by decide) (by decide)
  have h1248_1949 : f.symm 1248 < f.symm 1949 := lt_trans h1248_549 h549_1949
  have h1248_547 : f.symm 1248 < f.symm 547 := middle hno hm154_547 h1248_1949 rfl rfl
  have h280_547 : f.symm 280 < f.symm 547 := lt_trans h280_1248 h1248_547
  have h814_547 : f.symm 814 < f.symm 547 := closed_three_ap_law hno h13_280 h280_547 rfl
  have h1245_547 : f.symm 1245 < f.symm 547 := lt_trans h1245_814 h814_547
  have h547_1944 : f.symm 547 < f.symm 1944 := radial hbr hC 547 1944 (by decide) (by decide)
  have h1245_1944 : f.symm 1245 < f.symm 1944 := lt_trans h1245_547 h547_1944
  have h1245_546 : f.symm 1245 < f.symm 546 := middle hno hm153_546 h1245_1944 rfl rfl
  have h279_546 : f.symm 279 < f.symm 546 := lt_trans h279_1245 h1245_546
  have h813_546 : f.symm 813 < f.symm 546 := closed_three_ap_law hno h12_279 h279_546 rfl
  have h1243_546 : f.symm 1243 < f.symm 546 := lt_trans h1243_813 h813_546
  have h546_1941 : f.symm 546 < f.symm 1941 := radial hbr hC 546 1941 (by decide) (by decide)
  have h1243_1941 : f.symm 1243 < f.symm 1941 := lt_trans h1243_546 h546_1941
  have h1243_545 : f.symm 1243 < f.symm 545 := middle hno hm153_545 h1243_1941 rfl rfl
  have h278_545 : f.symm 278 < f.symm 545 := lt_trans h278_1243 h1243_545
  have h812_545 : f.symm 812 < f.symm 545 := closed_three_ap_law hno h11_278 h278_545 rfl
  have h1241_545 : f.symm 1241 < f.symm 545 := lt_trans h1241_812 h812_545
  have h545_1938 : f.symm 545 < f.symm 1938 := radial hbr hC 545 1938 (by decide) (by decide)
  have h1241_1938 : f.symm 1241 < f.symm 1938 := lt_trans h1241_545 h545_1938
  have h1241_544 : f.symm 1241 < f.symm 544 := middle hno hm153_544 h1241_1938 rfl rfl
  have h278_544 : f.symm 278 < f.symm 544 := lt_trans h278_1241 h1241_544
  have h810_544 : f.symm 810 < f.symm 544 := closed_three_ap_law hno h12_278 h278_544 rfl
  have h1238_544 : f.symm 1238 < f.symm 544 := lt_trans h1238_810 h810_544
  have h544_1933 : f.symm 544 < f.symm 1933 := radial hbr hC 544 1933 (by decide) (by decide)
  have h1238_1933 : f.symm 1238 < f.symm 1933 := lt_trans h1238_544 h544_1933
  have h1238_543 : f.symm 1238 < f.symm 543 := middle hno hm152_543 h1238_1933 rfl rfl
  have h277_543 : f.symm 277 < f.symm 543 := lt_trans h277_1238 h1238_543
  have h809_543 : f.symm 809 < f.symm 543 := closed_three_ap_law hno h11_277 h277_543 rfl
  have h1235_543 : f.symm 1235 < f.symm 543 := lt_trans h1235_809 h809_543
  have h543_1928 : f.symm 543 < f.symm 1928 := radial hbr hC 543 1928 (by decide) (by decide)
  have h1235_1928 : f.symm 1235 < f.symm 1928 := lt_trans h1235_543 h543_1928
  have h1235_542 : f.symm 1235 < f.symm 542 := middle hno hm151_542 h1235_1928 rfl rfl
  have h276_542 : f.symm 276 < f.symm 542 := lt_trans h276_1235 h1235_542
  have h808_542 : f.symm 808 < f.symm 542 := closed_three_ap_law hno h10_276 h276_542 rfl
  have h1233_542 : f.symm 1233 < f.symm 542 := lt_trans h1233_808 h808_542
  have h542_1925 : f.symm 542 < f.symm 1925 := radial hbr hC 542 1925 (by decide) (by decide)
  have h1233_1925 : f.symm 1233 < f.symm 1925 := lt_trans h1233_542 h542_1925
  have h1233_541 : f.symm 1233 < f.symm 541 := middle hno hm151_541 h1233_1925 rfl rfl
  have h275_541 : f.symm 275 < f.symm 541 := lt_trans h275_1233 h1233_541
  have h807_541 : f.symm 807 < f.symm 541 := closed_three_ap_law hno h9_275 h275_541 rfl
  have h1231_541 : f.symm 1231 < f.symm 541 := lt_trans h1231_807 h807_541
  have h541_1922 : f.symm 541 < f.symm 1922 := radial hbr hC 541 1922 (by decide) (by decide)
  have h1231_1922 : f.symm 1231 < f.symm 1922 := lt_trans h1231_541 h541_1922
  have h1231_540 : f.symm 1231 < f.symm 540 := middle hno hm151_540 h1231_1922 rfl rfl
  have h274_540 : f.symm 274 < f.symm 540 := lt_trans h274_1231 h1231_540
  have h806_540 : f.symm 806 < f.symm 540 := closed_three_ap_law hno h8_274 h274_540 rfl
  have h1229_540 : f.symm 1229 < f.symm 540 := lt_trans h1229_806 h806_540
  have h540_1919 : f.symm 540 < f.symm 1919 := radial hbr hC 540 1919 (by decide) (by decide)
  have h1229_1919 : f.symm 1229 < f.symm 1919 := lt_trans h1229_540 h540_1919
  have h1229_539 : f.symm 1229 < f.symm 539 := middle hno hm151_539 h1229_1919 rfl rfl
  have h273_539 : f.symm 273 < f.symm 539 := lt_trans h273_1229 h1229_539
  have h805_539 : f.symm 805 < f.symm 539 := closed_three_ap_law hno h7_273 h273_539 rfl
  have h1227_539 : f.symm 1227 < f.symm 539 := lt_trans h1227_805 h805_539
  have h539_1916 : f.symm 539 < f.symm 1916 := radial hbr hC 539 1916 (by decide) (by decide)
  have h1227_1916 : f.symm 1227 < f.symm 1916 := lt_trans h1227_539 h539_1916
  have h1227_538 : f.symm 1227 < f.symm 538 := middle hno hm151_538 h1227_1916 rfl rfl
  have h272_538 : f.symm 272 < f.symm 538 := lt_trans h272_1227 h1227_538
  have h804_538 : f.symm 804 < f.symm 538 := closed_three_ap_law hno h6_272 h272_538 rfl
  have h1225_538 : f.symm 1225 < f.symm 538 := lt_trans h1225_804 h804_538
  have h538_1913 : f.symm 538 < f.symm 1913 := radial hbr hC 538 1913 (by decide) (by decide)
  have h1225_1913 : f.symm 1225 < f.symm 1913 := lt_trans h1225_538 h538_1913
  have h1225_537 : f.symm 1225 < f.symm 537 := middle hno hm151_537 h1225_1913 rfl rfl
  have h272_537 : f.symm 272 < f.symm 537 := lt_trans h272_1225 h1225_537
  have h802_537 : f.symm 802 < f.symm 537 := closed_three_ap_law hno h7_272 h272_537 rfl
  have h1222_537 : f.symm 1222 < f.symm 537 := lt_trans h1222_802 h802_537
  have h537_1908 : f.symm 537 < f.symm 1908 := radial hbr hC 537 1908 (by decide) (by decide)
  have h1222_1908 : f.symm 1222 < f.symm 1908 := lt_trans h1222_537 h537_1908
  have h1222_536 : f.symm 1222 < f.symm 536 := middle hno hm150_536 h1222_1908 rfl rfl
  have h271_536 : f.symm 271 < f.symm 536 := lt_trans h271_1222 h1222_536
  have h801_536 : f.symm 801 < f.symm 536 := closed_three_ap_law hno h6_271 h271_536 rfl
  have h1219_536 : f.symm 1219 < f.symm 536 := lt_trans h1219_801 h801_536
  have h536_1903 : f.symm 536 < f.symm 1903 := radial hbr hC 536 1903 (by decide) (by decide)
  have h1219_1903 : f.symm 1219 < f.symm 1903 := lt_trans h1219_536 h536_1903
  have h1219_535 : f.symm 1219 < f.symm 535 := middle hno hm149_535 h1219_1903 rfl rfl
  have h270_535 : f.symm 270 < f.symm 535 := lt_trans h270_1219 h1219_535
  have h800_535 : f.symm 800 < f.symm 535 := closed_three_ap_law hno h5_270 h270_535 rfl
  have h1217_535 : f.symm 1217 < f.symm 535 := lt_trans h1217_800 h800_535
  have h535_1900 : f.symm 535 < f.symm 1900 := radial hbr hC 535 1900 (by decide) (by decide)
  have h1217_1900 : f.symm 1217 < f.symm 1900 := lt_trans h1217_535 h535_1900
  have h1217_534 : f.symm 1217 < f.symm 534 := middle hno hm149_534 h1217_1900 rfl rfl
  have h342_534 : f.symm 342 < f.symm 534 := lt_trans h342_1217 h1217_534
  have h342_150 : f.symm 342 < f.symm 150 := middle hno hm42_150 h342_534 rfl rfl
  have h90_150 : f.symm 90 < f.symm 150 := lt_trans h90_342 h342_150
  have h30_m30 : f.symm 30 < f.symm (-30) := closed_three_ap_backward_law hno h30_90 h90_150 rfl
  have h47_304 : f.symm 47 < f.symm 304 := radial hbr hC 47 304 (by decide) (by decide)
  have h107_304 : f.symm 107 < f.symm 304 := lt_trans h107_47 h47_304
  have h304_1143 : f.symm 304 < f.symm 1143 := radial hbr hC 304 1143 (by decide) (by decide)
  have hm141_501 : f.symm (-141) < f.symm 501 := radial hbr hC (-141) 501 (by decide) (by decide)
  have h3_383 : f.symm 3 < f.symm 383 := radial hbr hC 3 383 (by decide) (by decide)
  have h174_763 : f.symm 174 < f.symm 763 := radial hbr hC 174 763 (by decide) (by decide)
  have h383_763 : f.symm 383 < f.symm 763 := lt_trans h383_174 h174_763
  have h1143_763 : f.symm 1143 < f.symm 763 := closed_three_ap_law hno h3_383 h383_763 rfl
  have hm20_241 : f.symm (-20) < f.symm 241 := radial hbr hC (-20) 241 (by decide) (by decide)
  have h241_1145 : f.symm 241 < f.symm 1145 := radial hbr hC 241 1145 (by decide) (by decide)
  have hm141_502 : f.symm (-141) < f.symm 502 := radial hbr hC (-141) 502 (by decide) (by decide)
  have h2_383 : f.symm 2 < f.symm 383 := radial hbr hC 2 383 (by decide) (by decide)
  have h174_764 : f.symm 174 < f.symm 764 := radial hbr hC 174 764 (by decide) (by decide)
  have h383_764 : f.symm 383 < f.symm 764 := lt_trans h383_174 h174_764
  have h1145_764 : f.symm 1145 < f.symm 764 := closed_three_ap_law hno h2_383 h383_764 rfl
  have hm19_242 : f.symm (-19) < f.symm 242 := radial hbr hC (-19) 242 (by decide) (by decide)
  have h242_1147 : f.symm 242 < f.symm 1147 := radial hbr hC 242 1147 (by decide) (by decide)
  have hm141_503 : f.symm (-141) < f.symm 503 := radial hbr hC (-141) 503 (by decide) (by decide)
  have h1_383 : f.symm 1 < f.symm 383 := radial hbr hC 1 383 (by decide) (by decide)
  have h174_765 : f.symm 174 < f.symm 765 := radial hbr hC 174 765 (by decide) (by decide)
  have h383_765 : f.symm 383 < f.symm 765 := lt_trans h383_174 h174_765
  have h1147_765 : f.symm 1147 < f.symm 765 := closed_three_ap_law hno h1_383 h383_765 rfl
  have hm18_243 : f.symm (-18) < f.symm 243 := radial hbr hC (-18) 243 (by decide) (by decide)
  have h243_1149 : f.symm 243 < f.symm 1149 := radial hbr hC 243 1149 (by decide) (by decide)
  have hm141_504 : f.symm (-141) < f.symm 504 := radial hbr hC (-141) 504 (by decide) (by decide)
  have h0_383 : f.symm 0 < f.symm 383 := radial hbr hC 0 383 (by decide) (by decide)
  have h174_766 : f.symm 174 < f.symm 766 := radial hbr hC 174 766 (by decide) (by decide)
  have h383_766 : f.symm 383 < f.symm 766 := lt_trans h383_174 h174_766
  have h1149_766 : f.symm 1149 < f.symm 766 := closed_three_ap_law hno h0_383 h383_766 rfl
  have hm17_244 : f.symm (-17) < f.symm 244 := radial hbr hC (-17) 244 (by decide) (by decide)
  have h244_1151 : f.symm 244 < f.symm 1151 := radial hbr hC 244 1151 (by decide) (by decide)
  have hm141_505 : f.symm (-141) < f.symm 505 := radial hbr hC (-141) 505 (by decide) (by decide)
  have hm1_383 : f.symm (-1) < f.symm 383 := radial hbr hC (-1) 383 (by decide) (by decide)
  have h174_767 : f.symm 174 < f.symm 767 := radial hbr hC 174 767 (by decide) (by decide)
  have h383_767 : f.symm 383 < f.symm 767 := lt_trans h383_174 h174_767
  have h1151_767 : f.symm 1151 < f.symm 767 := closed_three_ap_law hno hm1_383 h383_767 rfl
  have hm16_245 : f.symm (-16) < f.symm 245 := radial hbr hC (-16) 245 (by decide) (by decide)
  have h245_1153 : f.symm 245 < f.symm 1153 := radial hbr hC 245 1153 (by decide) (by decide)
  have hm141_506 : f.symm (-141) < f.symm 506 := radial hbr hC (-141) 506 (by decide) (by decide)
  have hm2_383 : f.symm (-2) < f.symm 383 := radial hbr hC (-2) 383 (by decide) (by decide)
  have h174_768 : f.symm 174 < f.symm 768 := radial hbr hC 174 768 (by decide) (by decide)
  have h383_768 : f.symm 383 < f.symm 768 := lt_trans h383_174 h174_768
  have h1153_768 : f.symm 1153 < f.symm 768 := closed_three_ap_law hno hm2_383 h383_768 rfl
  have hm15_246 : f.symm (-15) < f.symm 246 := radial hbr hC (-15) 246 (by decide) (by decide)
  have h246_1156 : f.symm 246 < f.symm 1156 := radial hbr hC 246 1156 (by decide) (by decide)
  have hm142_507 : f.symm (-142) < f.symm 507 := radial hbr hC (-142) 507 (by decide) (by decide)
  have hm5_382 : f.symm (-5) < f.symm 382 := radial hbr hC (-5) 382 (by decide) (by decide)
  have h167_769 : f.symm 167 < f.symm 769 := radial hbr hC 167 769 (by decide) (by decide)
  have h382_769 : f.symm 382 < f.symm 769 := lt_trans h382_167 h167_769
  have h1156_769 : f.symm 1156 < f.symm 769 := closed_three_ap_law hno hm5_382 h382_769 rfl
  have hm14_247 : f.symm (-14) < f.symm 247 := radial hbr hC (-14) 247 (by decide) (by decide)
  have h247_1159 : f.symm 247 < f.symm 1159 := radial hbr hC 247 1159 (by decide) (by decide)
  have hm143_508 : f.symm (-143) < f.symm 508 := radial hbr hC (-143) 508 (by decide) (by decide)
  have hm5_383 : f.symm (-5) < f.symm 383 := radial hbr hC (-5) 383 (by decide) (by decide)
  have h174_771 : f.symm 174 < f.symm 771 := radial hbr hC 174 771 (by decide) (by decide)
  have h383_771 : f.symm 383 < f.symm 771 := lt_trans h383_174 h174_771
  have h1159_771 : f.symm 1159 < f.symm 771 := closed_three_ap_law hno hm5_383 h383_771 rfl
  have hm15_247 : f.symm (-15) < f.symm 247 := radial hbr hC (-15) 247 (by decide) (by decide)
  have h247_1161 : f.symm 247 < f.symm 1161 := radial hbr hC 247 1161 (by decide) (by decide)
  have hm143_509 : f.symm (-143) < f.symm 509 := radial hbr hC (-143) 509 (by decide) (by decide)
  have hm6_383 : f.symm (-6) < f.symm 383 := radial hbr hC (-6) 383 (by decide) (by decide)
  have h174_772 : f.symm 174 < f.symm 772 := radial hbr hC 174 772 (by decide) (by decide)
  have h383_772 : f.symm 383 < f.symm 772 := lt_trans h383_174 h174_772
  have h1161_772 : f.symm 1161 < f.symm 772 := closed_three_ap_law hno hm6_383 h383_772 rfl
  have hm14_248 : f.symm (-14) < f.symm 248 := radial hbr hC (-14) 248 (by decide) (by decide)
  have h248_1163 : f.symm 248 < f.symm 1163 := radial hbr hC 248 1163 (by decide) (by decide)
  have hm143_510 : f.symm (-143) < f.symm 510 := radial hbr hC (-143) 510 (by decide) (by decide)
  have hm7_383 : f.symm (-7) < f.symm 383 := radial hbr hC (-7) 383 (by decide) (by decide)
  have h174_773 : f.symm 174 < f.symm 773 := radial hbr hC 174 773 (by decide) (by decide)
  have h383_773 : f.symm 383 < f.symm 773 := lt_trans h383_174 h174_773
  have h1163_773 : f.symm 1163 < f.symm 773 := closed_three_ap_law hno hm7_383 h383_773 rfl
  have hm13_249 : f.symm (-13) < f.symm 249 := radial hbr hC (-13) 249 (by decide) (by decide)
  have h249_1165 : f.symm 249 < f.symm 1165 := radial hbr hC 249 1165 (by decide) (by decide)
  have hm143_511 : f.symm (-143) < f.symm 511 := radial hbr hC (-143) 511 (by decide) (by decide)
  have hm8_383 : f.symm (-8) < f.symm 383 := radial hbr hC (-8) 383 (by decide) (by decide)
  have h174_774 : f.symm 174 < f.symm 774 := radial hbr hC 174 774 (by decide) (by decide)
  have h383_774 : f.symm 383 < f.symm 774 := lt_trans h383_174 h174_774
  have h1165_774 : f.symm 1165 < f.symm 774 := closed_three_ap_law hno hm8_383 h383_774 rfl
  have hm12_250 : f.symm (-12) < f.symm 250 := radial hbr hC (-12) 250 (by decide) (by decide)
  have h250_1167 : f.symm 250 < f.symm 1167 := radial hbr hC 250 1167 (by decide) (by decide)
  have hm143_512 : f.symm (-143) < f.symm 512 := radial hbr hC (-143) 512 (by decide) (by decide)
  have hm9_383 : f.symm (-9) < f.symm 383 := radial hbr hC (-9) 383 (by decide) (by decide)
  have h174_775 : f.symm 174 < f.symm 775 := radial hbr hC 174 775 (by decide) (by decide)
  have h383_775 : f.symm 383 < f.symm 775 := lt_trans h383_174 h174_775
  have h1167_775 : f.symm 1167 < f.symm 775 := closed_three_ap_law hno hm9_383 h383_775 rfl
  have hm11_251 : f.symm (-11) < f.symm 251 := radial hbr hC (-11) 251 (by decide) (by decide)
  have h251_1169 : f.symm 251 < f.symm 1169 := radial hbr hC 251 1169 (by decide) (by decide)
  have hm143_513 : f.symm (-143) < f.symm 513 := radial hbr hC (-143) 513 (by decide) (by decide)
  have hm10_383 : f.symm (-10) < f.symm 383 := radial hbr hC (-10) 383 (by decide) (by decide)
  have h174_776 : f.symm 174 < f.symm 776 := radial hbr hC 174 776 (by decide) (by decide)
  have h383_776 : f.symm 383 < f.symm 776 := lt_trans h383_174 h174_776
  have h1169_776 : f.symm 1169 < f.symm 776 := closed_three_ap_law hno hm10_383 h383_776 rfl
  have hm10_252 : f.symm (-10) < f.symm 252 := radial hbr hC (-10) 252 (by decide) (by decide)
  have h252_1172 : f.symm 252 < f.symm 1172 := radial hbr hC 252 1172 (by decide) (by decide)
  have hm144_514 : f.symm (-144) < f.symm 514 := radial hbr hC (-144) 514 (by decide) (by decide)
  have hm13_382 : f.symm (-13) < f.symm 382 := radial hbr hC (-13) 382 (by decide) (by decide)
  have h167_777 : f.symm 167 < f.symm 777 := radial hbr hC 167 777 (by decide) (by decide)
  have h382_777 : f.symm 382 < f.symm 777 := lt_trans h382_167 h167_777
  have h1172_777 : f.symm 1172 < f.symm 777 := closed_three_ap_law hno hm13_382 h382_777 rfl
  have hm9_253 : f.symm (-9) < f.symm 253 := radial hbr hC (-9) 253 (by decide) (by decide)
  have h253_1175 : f.symm 253 < f.symm 1175 := radial hbr hC 253 1175 (by decide) (by decide)
  have hm145_515 : f.symm (-145) < f.symm 515 := radial hbr hC (-145) 515 (by decide) (by decide)
  have hm13_383 : f.symm (-13) < f.symm 383 := radial hbr hC (-13) 383 (by decide) (by decide)
  have h174_779 : f.symm 174 < f.symm 779 := radial hbr hC 174 779 (by decide) (by decide)
  have h383_779 : f.symm 383 < f.symm 779 := lt_trans h383_174 h174_779
  have h1175_779 : f.symm 1175 < f.symm 779 := closed_three_ap_law hno hm13_383 h383_779 rfl
  have hm10_253 : f.symm (-10) < f.symm 253 := radial hbr hC (-10) 253 (by decide) (by decide)
  have h253_1177 : f.symm 253 < f.symm 1177 := radial hbr hC 253 1177 (by decide) (by decide)
  have hm145_516 : f.symm (-145) < f.symm 516 := radial hbr hC (-145) 516 (by decide) (by decide)
  have hm14_383 : f.symm (-14) < f.symm 383 := radial hbr hC (-14) 383 (by decide) (by decide)
  have h174_780 : f.symm 174 < f.symm 780 := radial hbr hC 174 780 (by decide) (by decide)
  have h383_780 : f.symm 383 < f.symm 780 := lt_trans h383_174 h174_780
  have h1177_780 : f.symm 1177 < f.symm 780 := closed_three_ap_law hno hm14_383 h383_780 rfl
  have hm9_254 : f.symm (-9) < f.symm 254 := radial hbr hC (-9) 254 (by decide) (by decide)
  have h254_1179 : f.symm 254 < f.symm 1179 := radial hbr hC 254 1179 (by decide) (by decide)
  have hm145_517 : f.symm (-145) < f.symm 517 := radial hbr hC (-145) 517 (by decide) (by decide)
  have hm15_383 : f.symm (-15) < f.symm 383 := radial hbr hC (-15) 383 (by decide) (by decide)
  have h174_781 : f.symm 174 < f.symm 781 := radial hbr hC 174 781 (by decide) (by decide)
  have h383_781 : f.symm 383 < f.symm 781 := lt_trans h383_174 h174_781
  have h1179_781 : f.symm 1179 < f.symm 781 := closed_three_ap_law hno hm15_383 h383_781 rfl
  have hm8_255 : f.symm (-8) < f.symm 255 := radial hbr hC (-8) 255 (by decide) (by decide)
  have h255_1181 : f.symm 255 < f.symm 1181 := radial hbr hC 255 1181 (by decide) (by decide)
  have hm145_518 : f.symm (-145) < f.symm 518 := radial hbr hC (-145) 518 (by decide) (by decide)
  exact part3 hno hC hbr rec h107_304 h107_380 h107_47 h107_m150 h1143_763 h1145_764 h1147_765
    h1149_766 h1151_767 h1153_768 h1156_769 h1159_771 h1161_772 h1163_773 h1165_774 h1167_775
    h1169_776 h1172_777 h1175_779 h1177_780 h1179_781 h1217_534 h1219_535 h1243_545 h1277_560
    h1289_565 h1299_570 h1301_571 h1357_869 h1360_871 h18_m51 h241_1145 h242_1147 h243_1149
    h244_1151 h245_1153 h246_1156 h247_1159 h247_1161 h248_1163 h249_1165 h250_1167 h251_1169
    h252_1172 h253_1175 h253_1177 h254_1179 h255_1181 h304_1143 h30_14 h30_m30 h369_162 h380_167
    h380_169 h382_167 h383_1360 h383_174 h450_1599 h926_593 h932_597 hm10_252 hm10_253 hm11_251
    hm12_250 hm13_249 hm141_501 hm141_502 hm141_503 hm141_504 hm141_505 hm141_506 hm142_507
    hm143_508 hm143_509 hm143_510 hm143_511 hm143_512 hm143_513 hm144_514 hm145_515 hm145_516
    hm145_517 hm145_518 hm14_247 hm14_248 hm15_246 hm15_247 hm16_245 hm17_244 hm187_m664 hm18_243
    hm19_242 hm20_241 hm30_107 hm51_m187 hm8_255 hm9_253 hm9_254

private theorem part1 {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 71 / 20) (hbr : BoundedRatio f C 0)
    (rec : ∀ y : ℤ, 380 < y → f.symm 380 < f.symm y)
    (h107_380 : f.symm 107 < f.symm 380)
    (h107_47 : f.symm 107 < f.symm 47)
    (h1264_823 : f.symm 1264 < f.symm 823)
    (h1267_825 : f.symm 1267 < f.symm 825)
    (h1269_826 : f.symm 1269 < f.symm 826)
    (h1273_828 : f.symm 1273 < f.symm 828)
    (h1277_830 : f.symm 1277 < f.symm 830)
    (h1280_831 : f.symm 1280 < f.symm 831)
    (h1283_833 : f.symm 1283 < f.symm 833)
    (h1285_834 : f.symm 1285 < f.symm 834)
    (h1289_836 : f.symm 1289 < f.symm 836)
    (h1293_838 : f.symm 1293 < f.symm 838)
    (h1296_839 : f.symm 1296 < f.symm 839)
    (h1299_841 : f.symm 1299 < f.symm 841)
    (h1301_842 : f.symm 1301 < f.symm 842)
    (h1305_844 : f.symm 1305 < f.symm 844)
    (h1309_846 : f.symm 1309 < f.symm 846)
    (h1311_847 : f.symm 1311 < f.symm 847)
    (h1314_848 : f.symm 1314 < f.symm 848)
    (h1317_850 : f.symm 1317 < f.symm 850)
    (h1321_852 : f.symm 1321 < f.symm 852)
    (h1325_854 : f.symm 1325 < f.symm 854)
    (h1327_855 : f.symm 1327 < f.symm 855)
    (h1330_856 : f.symm 1330 < f.symm 856)
    (h1333_586 : f.symm 1333 < f.symm 586)
    (h1346_590 : f.symm 1346 < f.symm 590)
    (h1357_869 : f.symm 1357 < f.symm 869)
    (h1360_871 : f.symm 1360 < f.symm 871)
    (h18_87 : f.symm 18 < f.symm 87)
    (h21_289 : f.symm 21 < f.symm 289)
    (h22_289 : f.symm 22 < f.symm 289)
    (h22_290 : f.symm 22 < f.symm 290)
    (h23_292 : f.symm 23 < f.symm 292)
    (h24_292 : f.symm 24 < f.symm 292)
    (h26_295 : f.symm 26 < f.symm 295)
    (h27_295 : f.symm 27 < f.symm 295)
    (h27_296 : f.symm 27 < f.symm 296)
    (h289_1267 : f.symm 289 < f.symm 1267)
    (h289_1269 : f.symm 289 < f.symm 1269)
    (h28_298 : f.symm 28 < f.symm 298)
    (h290_1273 : f.symm 290 < f.symm 1273)
    (h292_1277 : f.symm 292 < f.symm 1277)
    (h292_1280 : f.symm 292 < f.symm 1280)
    (h295_1283 : f.symm 295 < f.symm 1283)
    (h295_1285 : f.symm 295 < f.symm 1285)
    (h296_1289 : f.symm 296 < f.symm 1289)
    (h298_1293 : f.symm 298 < f.symm 1293)
    (h298_1296 : f.symm 298 < f.symm 1296)
    (h29_298 : f.symm 29 < f.symm 298)
    (h301_1299 : f.symm 301 < f.symm 1299)
    (h301_1301 : f.symm 301 < f.symm 1301)
    (h302_1305 : f.symm 302 < f.symm 1305)
    (h304_1309 : f.symm 304 < f.symm 1309)
    (h304_1311 : f.symm 304 < f.symm 1311)
    (h305_1314 : f.symm 305 < f.symm 1314)
    (h308_1317 : f.symm 308 < f.symm 1317)
    (h308_1321 : f.symm 308 < f.symm 1321)
    (h310_1325 : f.symm 310 < f.symm 1325)
    (h310_1327 : f.symm 310 < f.symm 1327)
    (h311_1330 : f.symm 311 < f.symm 1330)
    (h314_1333 : f.symm 314 < f.symm 1333)
    (h31_301 : f.symm 31 < f.symm 301)
    (h32_301 : f.symm 32 < f.symm 301)
    (h32_302 : f.symm 32 < f.symm 302)
    (h33_304 : f.symm 33 < f.symm 304)
    (h34_304 : f.symm 34 < f.symm 304)
    (h34_305 : f.symm 34 < f.symm 305)
    (h355_1264 : f.symm 355 < f.symm 1264)
    (h37_308 : f.symm 37 < f.symm 308)
    (h380_167 : f.symm 380 < f.symm 167)
    (h380_168 : f.symm 380 < f.symm 168)
    (h382_167 : f.symm 382 < f.symm 167)
    (h383_1360 : f.symm 383 < f.symm 1360)
    (h383_174 : f.symm 383 < f.symm 174)
    (h38_308 : f.symm 38 < f.symm 308)
    (h38_310 : f.symm 38 < f.symm 310)
    (h39_310 : f.symm 39 < f.symm 310)
    (h39_311 : f.symm 39 < f.symm 311)
    (h43_314 : f.symm 43 < f.symm 314)
    (h450_1599 : f.symm 450 < f.symm 1599)
    (h87_355 : f.symm 87 < f.symm 355)
    (h926_593 : f.symm 926 < f.symm 593)
    (h932_597 : f.symm 932 < f.symm 597)
    (hm155_556 : f.symm (-155) < f.symm 556)
    (hm155_557 : f.symm (-155) < f.symm 557)
    (hm156_554 : f.symm (-156) < f.symm 554)
    (hm157_558 : f.symm (-157) < f.symm 558)
    (hm157_560 : f.symm (-157) < f.symm 560)
    (hm157_563 : f.symm (-157) < f.symm 563)
    (hm157_564 : f.symm (-157) < f.symm 564)
    (hm158_561 : f.symm (-158) < f.symm 561)
    (hm159_565 : f.symm (-159) < f.symm 565)
    (hm159_567 : f.symm (-159) < f.symm 567)
    (hm159_570 : f.symm (-159) < f.symm 570)
    (hm159_571 : f.symm (-159) < f.symm 571)
    (hm160_568 : f.symm (-160) < f.symm 568)
    (hm161_572 : f.symm (-161) < f.symm 572)
    (hm161_574 : f.symm (-161) < f.symm 574)
    (hm161_575 : f.symm (-161) < f.symm 575)
    (hm161_578 : f.symm (-161) < f.symm 578)
    (hm162_576 : f.symm (-162) < f.symm 576)
    (hm163_579 : f.symm (-163) < f.symm 579)
    (hm163_581 : f.symm (-163) < f.symm 581)
    (hm163_582 : f.symm (-163) < f.symm 582)
    (hm163_585 : f.symm (-163) < f.symm 585)
    (hm164_583 : f.symm (-164) < f.symm 583)
    (hm30_107 : f.symm (-30) < f.symm 107)
    (hm43_156 : f.symm (-43) < f.symm 156)
    : False := by
  have h586_2081 : f.symm 586 < f.symm 2081 := radial hbr hC 586 2081 (by decide) (by decide)
  have h1333_2081 : f.symm 1333 < f.symm 2081 := lt_trans h1333_586 h586_2081
  have h1333_585 : f.symm 1333 < f.symm 585 := middle hno hm163_585 h1333_2081 rfl rfl
  have h314_585 : f.symm 314 < f.symm 585 := lt_trans h314_1333 h1333_585
  have h856_585 : f.symm 856 < f.symm 585 := closed_three_ap_law hno h43_314 h314_585 rfl
  have h1330_585 : f.symm 1330 < f.symm 585 := lt_trans h1330_856 h856_585
  have h585_2077 : f.symm 585 < f.symm 2077 := radial hbr hC 585 2077 (by decide) (by decide)
  have h1330_2077 : f.symm 1330 < f.symm 2077 := lt_trans h1330_585 h585_2077
  have h1330_583 : f.symm 1330 < f.symm 583 := middle hno hm164_583 h1330_2077 rfl rfl
  have h311_583 : f.symm 311 < f.symm 583 := lt_trans h311_1330 h1330_583
  have h855_583 : f.symm 855 < f.symm 583 := closed_three_ap_law hno h39_311 h311_583 rfl
  have h1327_583 : f.symm 1327 < f.symm 583 := lt_trans h1327_855 h855_583
  have h583_2072 : f.symm 583 < f.symm 2072 := radial hbr hC 583 2072 (by decide) (by decide)
  have h1327_2072 : f.symm 1327 < f.symm 2072 := lt_trans h1327_583 h583_2072
  have h1327_582 : f.symm 1327 < f.symm 582 := middle hno hm163_582 h1327_2072 rfl rfl
  have h310_582 : f.symm 310 < f.symm 582 := lt_trans h310_1327 h1327_582
  have h854_582 : f.symm 854 < f.symm 582 := closed_three_ap_law hno h38_310 h310_582 rfl
  have h1325_582 : f.symm 1325 < f.symm 582 := lt_trans h1325_854 h854_582
  have h582_2069 : f.symm 582 < f.symm 2069 := radial hbr hC 582 2069 (by decide) (by decide)
  have h1325_2069 : f.symm 1325 < f.symm 2069 := lt_trans h1325_582 h582_2069
  have h1325_581 : f.symm 1325 < f.symm 581 := middle hno hm163_581 h1325_2069 rfl rfl
  have h310_581 : f.symm 310 < f.symm 581 := lt_trans h310_1325 h1325_581
  have h852_581 : f.symm 852 < f.symm 581 := closed_three_ap_law hno h39_310 h310_581 rfl
  have h1321_581 : f.symm 1321 < f.symm 581 := lt_trans h1321_852 h852_581
  have h581_2063 : f.symm 581 < f.symm 2063 := radial hbr hC 581 2063 (by decide) (by decide)
  have h1321_2063 : f.symm 1321 < f.symm 2063 := lt_trans h1321_581 h581_2063
  have h1321_579 : f.symm 1321 < f.symm 579 := middle hno hm163_579 h1321_2063 rfl rfl
  have h308_579 : f.symm 308 < f.symm 579 := lt_trans h308_1321 h1321_579
  have h850_579 : f.symm 850 < f.symm 579 := closed_three_ap_law hno h37_308 h308_579 rfl
  have h1317_579 : f.symm 1317 < f.symm 579 := lt_trans h1317_850 h850_579
  have h579_2056 : f.symm 579 < f.symm 2056 := radial hbr hC 579 2056 (by decide) (by decide)
  have h1317_2056 : f.symm 1317 < f.symm 2056 := lt_trans h1317_579 h579_2056
  have h1317_578 : f.symm 1317 < f.symm 578 := middle hno hm161_578 h1317_2056 rfl rfl
  have h308_578 : f.symm 308 < f.symm 578 := lt_trans h308_1317 h1317_578
  have h848_578 : f.symm 848 < f.symm 578 := closed_three_ap_law hno h38_308 h308_578 rfl
  have h1314_578 : f.symm 1314 < f.symm 578 := lt_trans h1314_848 h848_578
  have h578_2052 : f.symm 578 < f.symm 2052 := radial hbr hC 578 2052 (by decide) (by decide)
  have h1314_2052 : f.symm 1314 < f.symm 2052 := lt_trans h1314_578 h578_2052
  have h1314_576 : f.symm 1314 < f.symm 576 := middle hno hm162_576 h1314_2052 rfl rfl
  have h305_576 : f.symm 305 < f.symm 576 := lt_trans h305_1314 h1314_576
  have h847_576 : f.symm 847 < f.symm 576 := closed_three_ap_law hno h34_305 h305_576 rfl
  have h1311_576 : f.symm 1311 < f.symm 576 := lt_trans h1311_847 h847_576
  have h576_2047 : f.symm 576 < f.symm 2047 := radial hbr hC 576 2047 (by decide) (by decide)
  have h1311_2047 : f.symm 1311 < f.symm 2047 := lt_trans h1311_576 h576_2047
  have h1311_575 : f.symm 1311 < f.symm 575 := middle hno hm161_575 h1311_2047 rfl rfl
  have h304_575 : f.symm 304 < f.symm 575 := lt_trans h304_1311 h1311_575
  have h846_575 : f.symm 846 < f.symm 575 := closed_three_ap_law hno h33_304 h304_575 rfl
  have h1309_575 : f.symm 1309 < f.symm 575 := lt_trans h1309_846 h846_575
  have h575_2044 : f.symm 575 < f.symm 2044 := radial hbr hC 575 2044 (by decide) (by decide)
  have h1309_2044 : f.symm 1309 < f.symm 2044 := lt_trans h1309_575 h575_2044
  have h1309_574 : f.symm 1309 < f.symm 574 := middle hno hm161_574 h1309_2044 rfl rfl
  have h304_574 : f.symm 304 < f.symm 574 := lt_trans h304_1309 h1309_574
  have h844_574 : f.symm 844 < f.symm 574 := closed_three_ap_law hno h34_304 h304_574 rfl
  have h1305_574 : f.symm 1305 < f.symm 574 := lt_trans h1305_844 h844_574
  have h574_2038 : f.symm 574 < f.symm 2038 := radial hbr hC 574 2038 (by decide) (by decide)
  have h1305_2038 : f.symm 1305 < f.symm 2038 := lt_trans h1305_574 h574_2038
  have h1305_572 : f.symm 1305 < f.symm 572 := middle hno hm161_572 h1305_2038 rfl rfl
  have h302_572 : f.symm 302 < f.symm 572 := lt_trans h302_1305 h1305_572
  have h842_572 : f.symm 842 < f.symm 572 := closed_three_ap_law hno h32_302 h302_572 rfl
  have h1301_572 : f.symm 1301 < f.symm 572 := lt_trans h1301_842 h842_572
  have h572_2031 : f.symm 572 < f.symm 2031 := radial hbr hC 572 2031 (by decide) (by decide)
  have h1301_2031 : f.symm 1301 < f.symm 2031 := lt_trans h1301_572 h572_2031
  have h1301_571 : f.symm 1301 < f.symm 571 := middle hno hm159_571 h1301_2031 rfl rfl
  have h301_571 : f.symm 301 < f.symm 571 := lt_trans h301_1301 h1301_571
  have h841_571 : f.symm 841 < f.symm 571 := closed_three_ap_law hno h31_301 h301_571 rfl
  have h1299_571 : f.symm 1299 < f.symm 571 := lt_trans h1299_841 h841_571
  have h571_2028 : f.symm 571 < f.symm 2028 := radial hbr hC 571 2028 (by decide) (by decide)
  have h1299_2028 : f.symm 1299 < f.symm 2028 := lt_trans h1299_571 h571_2028
  have h1299_570 : f.symm 1299 < f.symm 570 := middle hno hm159_570 h1299_2028 rfl rfl
  have h301_570 : f.symm 301 < f.symm 570 := lt_trans h301_1299 h1299_570
  have h839_570 : f.symm 839 < f.symm 570 := closed_three_ap_law hno h32_301 h301_570 rfl
  have h1296_570 : f.symm 1296 < f.symm 570 := lt_trans h1296_839 h839_570
  have h570_2024 : f.symm 570 < f.symm 2024 := radial hbr hC 570 2024 (by decide) (by decide)
  have h1296_2024 : f.symm 1296 < f.symm 2024 := lt_trans h1296_570 h570_2024
  have h1296_568 : f.symm 1296 < f.symm 568 := middle hno hm160_568 h1296_2024 rfl rfl
  have h298_568 : f.symm 298 < f.symm 568 := lt_trans h298_1296 h1296_568
  have h838_568 : f.symm 838 < f.symm 568 := closed_three_ap_law hno h28_298 h298_568 rfl
  have h1293_568 : f.symm 1293 < f.symm 568 := lt_trans h1293_838 h838_568
  have h568_2019 : f.symm 568 < f.symm 2019 := radial hbr hC 568 2019 (by decide) (by decide)
  have h1293_2019 : f.symm 1293 < f.symm 2019 := lt_trans h1293_568 h568_2019
  have h1293_567 : f.symm 1293 < f.symm 567 := middle hno hm159_567 h1293_2019 rfl rfl
  have h298_567 : f.symm 298 < f.symm 567 := lt_trans h298_1293 h1293_567
  have h836_567 : f.symm 836 < f.symm 567 := closed_three_ap_law hno h29_298 h298_567 rfl
  have h1289_567 : f.symm 1289 < f.symm 567 := lt_trans h1289_836 h836_567
  have h567_2013 : f.symm 567 < f.symm 2013 := radial hbr hC 567 2013 (by decide) (by decide)
  have h1289_2013 : f.symm 1289 < f.symm 2013 := lt_trans h1289_567 h567_2013
  have h1289_565 : f.symm 1289 < f.symm 565 := middle hno hm159_565 h1289_2013 rfl rfl
  have h296_565 : f.symm 296 < f.symm 565 := lt_trans h296_1289 h1289_565
  have h834_565 : f.symm 834 < f.symm 565 := closed_three_ap_law hno h27_296 h296_565 rfl
  have h1285_565 : f.symm 1285 < f.symm 565 := lt_trans h1285_834 h834_565
  have h565_2006 : f.symm 565 < f.symm 2006 := radial hbr hC 565 2006 (by decide) (by decide)
  have h1285_2006 : f.symm 1285 < f.symm 2006 := lt_trans h1285_565 h565_2006
  have h1285_564 : f.symm 1285 < f.symm 564 := middle hno hm157_564 h1285_2006 rfl rfl
  have h295_564 : f.symm 295 < f.symm 564 := lt_trans h295_1285 h1285_564
  have h833_564 : f.symm 833 < f.symm 564 := closed_three_ap_law hno h26_295 h295_564 rfl
  have h1283_564 : f.symm 1283 < f.symm 564 := lt_trans h1283_833 h833_564
  have h564_2003 : f.symm 564 < f.symm 2003 := radial hbr hC 564 2003 (by decide) (by decide)
  have h1283_2003 : f.symm 1283 < f.symm 2003 := lt_trans h1283_564 h564_2003
  have h1283_563 : f.symm 1283 < f.symm 563 := middle hno hm157_563 h1283_2003 rfl rfl
  have h295_563 : f.symm 295 < f.symm 563 := lt_trans h295_1283 h1283_563
  have h831_563 : f.symm 831 < f.symm 563 := closed_three_ap_law hno h27_295 h295_563 rfl
  have h1280_563 : f.symm 1280 < f.symm 563 := lt_trans h1280_831 h831_563
  have h563_1999 : f.symm 563 < f.symm 1999 := radial hbr hC 563 1999 (by decide) (by decide)
  have h1280_1999 : f.symm 1280 < f.symm 1999 := lt_trans h1280_563 h563_1999
  have h1280_561 : f.symm 1280 < f.symm 561 := middle hno hm158_561 h1280_1999 rfl rfl
  have h292_561 : f.symm 292 < f.symm 561 := lt_trans h292_1280 h1280_561
  have h830_561 : f.symm 830 < f.symm 561 := closed_three_ap_law hno h23_292 h292_561 rfl
  have h1277_561 : f.symm 1277 < f.symm 561 := lt_trans h1277_830 h830_561
  have h561_1994 : f.symm 561 < f.symm 1994 := radial hbr hC 561 1994 (by decide) (by decide)
  have h1277_1994 : f.symm 1277 < f.symm 1994 := lt_trans h1277_561 h561_1994
  have h1277_560 : f.symm 1277 < f.symm 560 := middle hno hm157_560 h1277_1994 rfl rfl
  have h292_560 : f.symm 292 < f.symm 560 := lt_trans h292_1277 h1277_560
  have h828_560 : f.symm 828 < f.symm 560 := closed_three_ap_law hno h24_292 h292_560 rfl
  have h1273_560 : f.symm 1273 < f.symm 560 := lt_trans h1273_828 h828_560
  have h560_1988 : f.symm 560 < f.symm 1988 := radial hbr hC 560 1988 (by decide) (by decide)
  have h1273_1988 : f.symm 1273 < f.symm 1988 := lt_trans h1273_560 h560_1988
  have h1273_558 : f.symm 1273 < f.symm 558 := middle hno hm157_558 h1273_1988 rfl rfl
  have h290_558 : f.symm 290 < f.symm 558 := lt_trans h290_1273 h1273_558
  have h826_558 : f.symm 826 < f.symm 558 := closed_three_ap_law hno h22_290 h290_558 rfl
  have h1269_558 : f.symm 1269 < f.symm 558 := lt_trans h1269_826 h826_558
  have h558_1981 : f.symm 558 < f.symm 1981 := radial hbr hC 558 1981 (by decide) (by decide)
  have h1269_1981 : f.symm 1269 < f.symm 1981 := lt_trans h1269_558 h558_1981
  have h1269_557 : f.symm 1269 < f.symm 557 := middle hno hm155_557 h1269_1981 rfl rfl
  have h289_557 : f.symm 289 < f.symm 557 := lt_trans h289_1269 h1269_557
  have h825_557 : f.symm 825 < f.symm 557 := closed_three_ap_law hno h21_289 h289_557 rfl
  have h1267_557 : f.symm 1267 < f.symm 557 := lt_trans h1267_825 h825_557
  have h557_1978 : f.symm 557 < f.symm 1978 := radial hbr hC 557 1978 (by decide) (by decide)
  have h1267_1978 : f.symm 1267 < f.symm 1978 := lt_trans h1267_557 h557_1978
  have h1267_556 : f.symm 1267 < f.symm 556 := middle hno hm155_556 h1267_1978 rfl rfl
  have h289_556 : f.symm 289 < f.symm 556 := lt_trans h289_1267 h1267_556
  have h823_556 : f.symm 823 < f.symm 556 := closed_three_ap_law hno h22_289 h289_556 rfl
  have h1264_556 : f.symm 1264 < f.symm 556 := lt_trans h1264_823 h823_556
  have h556_1974 : f.symm 556 < f.symm 1974 := radial hbr hC 556 1974 (by decide) (by decide)
  have h1264_1974 : f.symm 1264 < f.symm 1974 := lt_trans h1264_556 h556_1974
  have h1264_554 : f.symm 1264 < f.symm 554 := middle hno hm156_554 h1264_1974 rfl rfl
  have h355_554 : f.symm 355 < f.symm 554 := lt_trans h355_1264 h1264_554
  have h355_156 : f.symm 355 < f.symm 156 := middle hno hm43_156 h355_554 rfl rfl
  have h87_156 : f.symm 87 < f.symm 156 := lt_trans h87_355 h355_156
  have h18_m51 : f.symm 18 < f.symm (-51) := closed_three_ap_backward_law hno h18_87 h87_156 rfl
  have hm51_m187 : f.symm (-51) < f.symm (-187) := radial hbr hC (-51) (-187) (by decide) (by decide)
  have hm187_m664 : f.symm (-187) < f.symm (-664) := radial hbr hC (-187) (-664) (by decide) (by decide)
  have h47_364 : f.symm 47 < f.symm 364 := radial hbr hC 47 364 (by decide) (by decide)
  have h107_364 : f.symm 107 < f.symm 364 := lt_trans h107_47 h47_364
  have h364_1360 : f.symm 364 < f.symm 1360 := radial hbr hC 364 1360 (by decide) (by decide)
  have hm118_621 : f.symm (-118) < f.symm 621 := radial hbr hC (-118) 621 (by decide) (by decide)
  have hm180_1346 : f.symm (-180) < f.symm 1346 := radial hbr hC (-180) 1346 (by decide) (by decide)
  have hm180_590 : f.symm (-180) < f.symm 590 := lt_trans hm180_1346 h1346_590
  have h58_329 : f.symm 58 < f.symm 329 := radial hbr hC 58 329 (by decide) (by decide)
  have hm4_107 : f.symm (-4) < f.symm 107 := radial hbr hC (-4) 107 (by decide) (by decide)
  have h56_218 : f.symm 56 < f.symm 218 := radial hbr hC 56 218 (by decide) (by decide)
  have h380_542 : f.symm 380 < f.symm 542 := rec 542 (by decide)
  have h380_218 : f.symm 380 < f.symm 218 := middle hno h56_218 h380_542 rfl rfl
  have h107_218 : f.symm 107 < f.symm 218 := lt_trans h107_380 h380_218
  have h329_218 : f.symm 329 < f.symm 218 := closed_three_ap_law hno hm4_107 h107_218 rfl
  have h218_937 : f.symm 218 < f.symm 937 := radial hbr hC 218 937 (by decide) (by decide)
  have h329_937 : f.symm 329 < f.symm 937 := lt_trans h329_218 h218_937
  have hm74_263 : f.symm (-74) < f.symm 263 := radial hbr hC (-74) 263 (by decide) (by decide)
  have hm19_75 : f.symm (-19) < f.symm 75 := radial hbr hC (-19) 75 (by decide) (by decide)
  have h75_380 : f.symm 75 < f.symm 380 := radial hbr hC 75 380 (by decide) (by decide)
  have hm42_169 : f.symm (-42) < f.symm 169 := radial hbr hC (-42) 169 (by decide) (by decide)
  have h380_591 : f.symm 380 < f.symm 591 := rec 591 (by decide)
  have h380_169 : f.symm 380 < f.symm 169 := middle hno hm42_169 h380_591 rfl rfl
  have h75_169 : f.symm 75 < f.symm 169 := lt_trans h75_380 h380_169
  have h263_169 : f.symm 263 < f.symm 169 := closed_three_ap_law hno hm19_75 h75_169 rfl
  have h169_600 : f.symm 169 < f.symm 600 := radial hbr hC 169 600 (by decide) (by decide)
  have h263_600 : f.symm 263 < f.symm 600 := lt_trans h263_169 h169_600
  have h937_600 : f.symm 937 < f.symm 600 := closed_three_ap_law hno hm74_263 h263_600 rfl
  have h329_600 : f.symm 329 < f.symm 600 := lt_trans h329_937 h937_600
  have h871_600 : f.symm 871 < f.symm 600 := closed_three_ap_law hno h58_329 h329_600 rfl
  have h600_2130 : f.symm 600 < f.symm 2130 := radial hbr hC 600 2130 (by decide) (by decide)
  have h871_2130 : f.symm 871 < f.symm 2130 := lt_trans h871_600 h600_2130
  have h1360_2130 : f.symm 1360 < f.symm 2130 := lt_trans h1360_871 h871_2130
  have h1360_590 : f.symm 1360 < f.symm 590 := middle hno hm180_590 h1360_2130 rfl rfl
  have h590_2099 : f.symm 590 < f.symm 2099 := radial hbr hC 590 2099 (by decide) (by decide)
  have h1360_2099 : f.symm 1360 < f.symm 2099 := lt_trans h1360_590 h590_2099
  have h1360_621 : f.symm 1360 < f.symm 621 := middle hno hm118_621 h1360_2099 rfl rfl
  have h364_621 : f.symm 364 < f.symm 621 := lt_trans h364_1360 h1360_621
  have h107_m150 : f.symm 107 < f.symm (-150) := closed_three_ap_backward_law hno h107_364 h364_621 rfl
  have hm2_14 : f.symm (-2) < f.symm 14 := radial hbr hC (-2) 14 (by decide) (by decide)
  have h30_107 : f.symm 30 < f.symm 107 := radial hbr hC 30 107 (by decide) (by decide)
  have hm15_104 : f.symm (-15) < f.symm 104 := radial hbr hC (-15) 104 (by decide) (by decide)
  have hm12_46 : f.symm (-12) < f.symm 46 := radial hbr hC (-12) 46 (by decide) (by decide)
  have h104_383 : f.symm 104 < f.symm 383 := radial hbr hC 104 383 (by decide) (by decide)
  have hm59_369 : f.symm (-59) < f.symm 369 := radial hbr hC (-59) 369 (by decide) (by decide)
  have hm45_162 : f.symm (-45) < f.symm 162 := radial hbr hC (-45) 162 (by decide) (by decide)
  have h369_1314 : f.symm 369 < f.symm 1314 := radial hbr hC 369 1314 (by decide) (by decide)
  have h369_576 : f.symm 369 < f.symm 576 := lt_trans h369_1314 h1314_576
  have h369_162 : f.symm 369 < f.symm 162 := middle hno hm45_162 h369_576 rfl rfl
  have hm59_162 : f.symm (-59) < f.symm 162 := lt_trans hm59_369 h369_162
  have h383_871 : f.symm 383 < f.symm 871 := lt_trans h383_1360 h1360_871
  have h70_337 : f.symm 70 < f.symm 337 := radial hbr hC 70 337 (by decide) (by decide)
  have hm11_105 : f.symm (-11) < f.symm 105 := radial hbr hC (-11) 105 (by decide) (by decide)
  have h105_380 : f.symm 105 < f.symm 380 := radial hbr hC 105 380 (by decide) (by decide)
  have h62_221 : f.symm 62 < f.symm 221 := radial hbr hC 62 221 (by decide) (by decide)
  have h380_539 : f.symm 380 < f.symm 539 := rec 539 (by decide)
  have h380_221 : f.symm 380 < f.symm 221 := middle hno h62_221 h380_539 rfl rfl
  have h105_221 : f.symm 105 < f.symm 221 := lt_trans h105_380 h380_221
  have h337_221 : f.symm 337 < f.symm 221 := closed_three_ap_law hno hm11_105 h105_221 rfl
  have h221_943 : f.symm 221 < f.symm 943 := radial hbr hC 221 943 (by decide) (by decide)
  have h337_943 : f.symm 337 < f.symm 943 := lt_trans h337_221 h221_943
  have hm74_265 : f.symm (-74) < f.symm 265 := radial hbr hC (-74) 265 (by decide) (by decide)
  have hm20_75 : f.symm (-20) < f.symm 75 := radial hbr hC (-20) 75 (by decide) (by decide)
  have hm40_170 : f.symm (-40) < f.symm 170 := radial hbr hC (-40) 170 (by decide) (by decide)
  have h380_590 : f.symm 380 < f.symm 590 := rec 590 (by decide)
  have h380_170 : f.symm 380 < f.symm 170 := middle hno hm40_170 h380_590 rfl rfl
  have h75_170 : f.symm 75 < f.symm 170 := lt_trans h75_380 h380_170
  have h265_170 : f.symm 265 < f.symm 170 := closed_three_ap_law hno hm20_75 h75_170 rfl
  have h170_604 : f.symm 170 < f.symm 604 := radial hbr hC 170 604 (by decide) (by decide)
  have h265_604 : f.symm 265 < f.symm 604 := lt_trans h265_170 h170_604
  have h943_604 : f.symm 943 < f.symm 604 := closed_three_ap_law hno hm74_265 h265_604 rfl
  have h337_604 : f.symm 337 < f.symm 604 := lt_trans h337_943 h943_604
  have h871_604 : f.symm 871 < f.symm 604 := closed_three_ap_law hno h70_337 h337_604 rfl
  have h383_604 : f.symm 383 < f.symm 604 := lt_trans h383_871 h871_604
  have h383_162 : f.symm 383 < f.symm 162 := middle hno hm59_162 h383_604 rfl rfl
  have h104_162 : f.symm 104 < f.symm 162 := lt_trans h104_383 h383_162
  have h104_46 : f.symm 104 < f.symm 46 := middle hno hm12_46 h104_162 rfl rfl
  have hm15_46 : f.symm (-15) < f.symm 46 := lt_trans hm15_104 h104_46
  have h107_168 : f.symm 107 < f.symm 168 := lt_trans h107_380 h380_168
  have h107_46 : f.symm 107 < f.symm 46 := middle hno hm15_46 h107_168 rfl rfl
  have h30_46 : f.symm 30 < f.symm 46 := lt_trans h30_107 h107_46
  have h30_14 : f.symm 30 < f.symm 14 := middle hno hm2_14 h30_46 rfl rfl
  have h14_90 : f.symm 14 < f.symm 90 := radial hbr hC 14 90 (by decide) (by decide)
  have h30_90 : f.symm 30 < f.symm 90 := lt_trans h30_14 h14_90
  have h90_342 : f.symm 90 < f.symm 342 := radial hbr hC 90 342 (by decide) (by decide)
  have hm42_150 : f.symm (-42) < f.symm 150 := radial hbr hC (-42) 150 (by decide) (by decide)
  have h342_1217 : f.symm 342 < f.symm 1217 := radial hbr hC 342 1217 (by decide) (by decide)
  have hm149_534 : f.symm (-149) < f.symm 534 := radial hbr hC (-149) 534 (by decide) (by decide)
  have hm34_383 : f.symm (-34) < f.symm 383 := radial hbr hC (-34) 383 (by decide) (by decide)
  have h174_800 : f.symm 174 < f.symm 800 := radial hbr hC 174 800 (by decide) (by decide)
  have h383_800 : f.symm 383 < f.symm 800 := lt_trans h383_174 h174_800
  have h1217_800 : f.symm 1217 < f.symm 800 := closed_three_ap_law hno hm34_383 h383_800 rfl
  have h5_270 : f.symm 5 < f.symm 270 := radial hbr hC 5 270 (by decide) (by decide)
  have h270_1219 : f.symm 270 < f.symm 1219 := radial hbr hC 270 1219 (by decide) (by decide)
  have hm149_535 : f.symm (-149) < f.symm 535 := radial hbr hC (-149) 535 (by decide) (by decide)
  have hm35_383 : f.symm (-35) < f.symm 383 := radial hbr hC (-35) 383 (by decide) (by decide)
  have h174_801 : f.symm 174 < f.symm 801 := radial hbr hC 174 801 (by decide) (by decide)
  have h383_801 : f.symm 383 < f.symm 801 := lt_trans h383_174 h174_801
  have h1219_801 : f.symm 1219 < f.symm 801 := closed_three_ap_law hno hm35_383 h383_801 rfl
  have h6_271 : f.symm 6 < f.symm 271 := radial hbr hC 6 271 (by decide) (by decide)
  have h271_1222 : f.symm 271 < f.symm 1222 := radial hbr hC 271 1222 (by decide) (by decide)
  have hm150_536 : f.symm (-150) < f.symm 536 := radial hbr hC (-150) 536 (by decide) (by decide)
  have hm38_382 : f.symm (-38) < f.symm 382 := radial hbr hC (-38) 382 (by decide) (by decide)
  have h167_802 : f.symm 167 < f.symm 802 := radial hbr hC 167 802 (by decide) (by decide)
  have h382_802 : f.symm 382 < f.symm 802 := lt_trans h382_167 h167_802
  have h1222_802 : f.symm 1222 < f.symm 802 := closed_three_ap_law hno hm38_382 h382_802 rfl
  have h7_272 : f.symm 7 < f.symm 272 := radial hbr hC 7 272 (by decide) (by decide)
  have h272_1225 : f.symm 272 < f.symm 1225 := radial hbr hC 272 1225 (by decide) (by decide)
  have hm151_537 : f.symm (-151) < f.symm 537 := radial hbr hC (-151) 537 (by decide) (by decide)
  have hm38_383 : f.symm (-38) < f.symm 383 := radial hbr hC (-38) 383 (by decide) (by decide)
  have h174_804 : f.symm 174 < f.symm 804 := radial hbr hC 174 804 (by decide) (by decide)
  have h383_804 : f.symm 383 < f.symm 804 := lt_trans h383_174 h174_804
  have h1225_804 : f.symm 1225 < f.symm 804 := closed_three_ap_law hno hm38_383 h383_804 rfl
  have h6_272 : f.symm 6 < f.symm 272 := radial hbr hC 6 272 (by decide) (by decide)
  have h272_1227 : f.symm 272 < f.symm 1227 := radial hbr hC 272 1227 (by decide) (by decide)
  have hm151_538 : f.symm (-151) < f.symm 538 := radial hbr hC (-151) 538 (by decide) (by decide)
  have hm39_383 : f.symm (-39) < f.symm 383 := radial hbr hC (-39) 383 (by decide) (by decide)
  have h174_805 : f.symm 174 < f.symm 805 := radial hbr hC 174 805 (by decide) (by decide)
  have h383_805 : f.symm 383 < f.symm 805 := lt_trans h383_174 h174_805
  have h1227_805 : f.symm 1227 < f.symm 805 := closed_three_ap_law hno hm39_383 h383_805 rfl
  have h7_273 : f.symm 7 < f.symm 273 := radial hbr hC 7 273 (by decide) (by decide)
  have h273_1229 : f.symm 273 < f.symm 1229 := radial hbr hC 273 1229 (by decide) (by decide)
  have hm151_539 : f.symm (-151) < f.symm 539 := radial hbr hC (-151) 539 (by decide) (by decide)
  have hm40_383 : f.symm (-40) < f.symm 383 := radial hbr hC (-40) 383 (by decide) (by decide)
  have h174_806 : f.symm 174 < f.symm 806 := radial hbr hC 174 806 (by decide) (by decide)
  have h383_806 : f.symm 383 < f.symm 806 := lt_trans h383_174 h174_806
  have h1229_806 : f.symm 1229 < f.symm 806 := closed_three_ap_law hno hm40_383 h383_806 rfl
  have h8_274 : f.symm 8 < f.symm 274 := radial hbr hC 8 274 (by decide) (by decide)
  have h274_1231 : f.symm 274 < f.symm 1231 := radial hbr hC 274 1231 (by decide) (by decide)
  have hm151_540 : f.symm (-151) < f.symm 540 := radial hbr hC (-151) 540 (by decide) (by decide)
  have hm41_383 : f.symm (-41) < f.symm 383 := radial hbr hC (-41) 383 (by decide) (by decide)
  have h174_807 : f.symm 174 < f.symm 807 := radial hbr hC 174 807 (by decide) (by decide)
  have h383_807 : f.symm 383 < f.symm 807 := lt_trans h383_174 h174_807
  have h1231_807 : f.symm 1231 < f.symm 807 := closed_three_ap_law hno hm41_383 h383_807 rfl
  have h9_275 : f.symm 9 < f.symm 275 := radial hbr hC 9 275 (by decide) (by decide)
  have h275_1233 : f.symm 275 < f.symm 1233 := radial hbr hC 275 1233 (by decide) (by decide)
  have hm151_541 : f.symm (-151) < f.symm 541 := radial hbr hC (-151) 541 (by decide) (by decide)
  have hm42_383 : f.symm (-42) < f.symm 383 := radial hbr hC (-42) 383 (by decide) (by decide)
  have h174_808 : f.symm 174 < f.symm 808 := radial hbr hC 174 808 (by decide) (by decide)
  have h383_808 : f.symm 383 < f.symm 808 := lt_trans h383_174 h174_808
  have h1233_808 : f.symm 1233 < f.symm 808 := closed_three_ap_law hno hm42_383 h383_808 rfl
  have h10_276 : f.symm 10 < f.symm 276 := radial hbr hC 10 276 (by decide) (by decide)
  have h276_1235 : f.symm 276 < f.symm 1235 := radial hbr hC 276 1235 (by decide) (by decide)
  have hm151_542 : f.symm (-151) < f.symm 542 := radial hbr hC (-151) 542 (by decide) (by decide)
  have hm43_383 : f.symm (-43) < f.symm 383 := radial hbr hC (-43) 383 (by decide) (by decide)
  have h174_809 : f.symm 174 < f.symm 809 := radial hbr hC 174 809 (by decide) (by decide)
  have h383_809 : f.symm 383 < f.symm 809 := lt_trans h383_174 h174_809
  have h1235_809 : f.symm 1235 < f.symm 809 := closed_three_ap_law hno hm43_383 h383_809 rfl
  have h11_277 : f.symm 11 < f.symm 277 := radial hbr hC 11 277 (by decide) (by decide)
  have h277_1238 : f.symm 277 < f.symm 1238 := radial hbr hC 277 1238 (by decide) (by decide)
  have hm152_543 : f.symm (-152) < f.symm 543 := radial hbr hC (-152) 543 (by decide) (by decide)
  have hm46_382 : f.symm (-46) < f.symm 382 := radial hbr hC (-46) 382 (by decide) (by decide)
  have h167_810 : f.symm 167 < f.symm 810 := radial hbr hC 167 810 (by decide) (by decide)
  have h382_810 : f.symm 382 < f.symm 810 := lt_trans h382_167 h167_810
  have h1238_810 : f.symm 1238 < f.symm 810 := closed_three_ap_law hno hm46_382 h382_810 rfl
  have h12_278 : f.symm 12 < f.symm 278 := radial hbr hC 12 278 (by decide) (by decide)
  have h278_1241 : f.symm 278 < f.symm 1241 := radial hbr hC 278 1241 (by decide) (by decide)
  have hm153_544 : f.symm (-153) < f.symm 544 := radial hbr hC (-153) 544 (by decide) (by decide)
  have hm46_383 : f.symm (-46) < f.symm 383 := radial hbr hC (-46) 383 (by decide) (by decide)
  have h174_812 : f.symm 174 < f.symm 812 := radial hbr hC 174 812 (by decide) (by decide)
  have h383_812 : f.symm 383 < f.symm 812 := lt_trans h383_174 h174_812
  exact part2 hno hC hbr rec h107_380 h107_47 h107_m150 h10_276 h11_277 h1217_800 h1219_801
    h1222_802 h1225_804 h1227_805 h1229_806 h1231_807 h1233_808 h1235_809 h1238_810 h1264_554
    h1277_560 h1289_565 h1299_570 h12_278 h1301_571 h1357_869 h1360_871 h18_m51 h270_1219
    h271_1222 h272_1225 h272_1227 h273_1229 h274_1231 h275_1233 h276_1235 h277_1238 h278_1241
    h30_14 h30_90 h342_1217 h369_162 h380_167 h380_169 h382_167 h383_1360 h383_174 h383_812
    h450_1599 h5_270 h6_271 h6_272 h7_272 h7_273 h8_274 h90_342 h926_593 h932_597 h9_275 hm149_534
    hm149_535 hm150_536 hm151_537 hm151_538 hm151_539 hm151_540 hm151_541 hm151_542 hm152_543
    hm153_544 hm187_m664 hm30_107 hm42_150 hm46_383 hm51_m187

/-- A finite obstruction at a positive tail record. Each derived comparison
uses transitivity or the two known steps of a four-term arithmetic progression. -/
theorem record_obstruction_380 {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {C : ℝ} (hC : C < 71 / 20) (hbr : BoundedRatio f C 0)
    (rec : ∀ y : ℤ, 380 < y → f.symm 380 < f.symm y) : False := by
  have h450_1599 : f.symm 450 < f.symm 1599 := radial hbr hC 450 1599 (by decide) (by decide)
  have h18_87 : f.symm 18 < f.symm 87 := radial hbr hC 18 87 (by decide) (by decide)
  have h87_355 : f.symm 87 < f.symm 355 := radial hbr hC 87 355 (by decide) (by decide)
  have hm43_156 : f.symm (-43) < f.symm 156 := radial hbr hC (-43) 156 (by decide) (by decide)
  have h355_1264 : f.symm 355 < f.symm 1264 := radial hbr hC 355 1264 (by decide) (by decide)
  have hm156_554 : f.symm (-156) < f.symm 554 := radial hbr hC (-156) 554 (by decide) (by decide)
  have hm59_382 : f.symm (-59) < f.symm 382 := radial hbr hC (-59) 382 (by decide) (by decide)
  have hm48_380 : f.symm (-48) < f.symm 380 := radial hbr hC (-48) 380 (by decide) (by decide)
  have hm46_167 : f.symm (-46) < f.symm 167 := radial hbr hC (-46) 167 (by decide) (by decide)
  have h380_593 : f.symm 380 < f.symm 593 := rec 593 (by decide)
  have h380_167 : f.symm 380 < f.symm 167 := middle hno hm46_167 h380_593 rfl rfl
  have hm48_167 : f.symm (-48) < f.symm 167 := lt_trans hm48_380 h380_167
  have h382_1357 : f.symm 382 < f.symm 1357 := radial hbr hC 382 1357 (by decide) (by decide)
  have hm107_381 : f.symm (-107) < f.symm 381 := radial hbr hC (-107) 381 (by decide) (by decide)
  have hm30_107 : f.symm (-30) < f.symm 107 := radial hbr hC (-30) 107 (by decide) (by decide)
  have hm13_47 : f.symm (-13) < f.symm 47 := radial hbr hC (-13) 47 (by decide) (by decide)
  have h107_380 : f.symm 107 < f.symm 380 := radial hbr hC 107 380 (by decide) (by decide)
  have h107_167 : f.symm 107 < f.symm 167 := lt_trans h107_380 h380_167
  have h107_47 : f.symm 107 < f.symm 47 := middle hno hm13_47 h107_167 rfl rfl
  have h47_244 : f.symm 47 < f.symm 244 := radial hbr hC 47 244 (by decide) (by decide)
  have h107_244 : f.symm 107 < f.symm 244 := lt_trans h107_47 h47_244
  have h381_244 : f.symm 381 < f.symm 244 := closed_three_ap_law hno hm30_107 h107_244 rfl
  have h244_869 : f.symm 244 < f.symm 869 := radial hbr hC 244 869 (by decide) (by decide)
  have h381_869 : f.symm 381 < f.symm 869 := lt_trans h381_244 h244_869
  have h1357_869 : f.symm 1357 < f.symm 869 := closed_three_ap_law hno hm107_381 h381_869 rfl
  have h53_325 : f.symm 53 < f.symm 325 := radial hbr hC 53 325 (by decide) (by decide)
  have hm2_107 : f.symm (-2) < f.symm 107 := radial hbr hC (-2) 107 (by decide) (by decide)
  have h52_216 : f.symm 52 < f.symm 216 := radial hbr hC 52 216 (by decide) (by decide)
  have h380_544 : f.symm 380 < f.symm 544 := rec 544 (by decide)
  have h380_216 : f.symm 380 < f.symm 216 := middle hno h52_216 h380_544 rfl rfl
  have h107_216 : f.symm 107 < f.symm 216 := lt_trans h107_380 h380_216
  have h325_216 : f.symm 325 < f.symm 216 := closed_three_ap_law hno hm2_107 h107_216 rfl
  have h216_932 : f.symm 216 < f.symm 932 := radial hbr hC 216 932 (by decide) (by decide)
  have h325_932 : f.symm 325 < f.symm 932 := lt_trans h325_216 h216_932
  have hm73_262 : f.symm (-73) < f.symm 262 := radial hbr hC (-73) 262 (by decide) (by decide)
  have hm20_74 : f.symm (-20) < f.symm 74 := radial hbr hC (-20) 74 (by decide) (by decide)
  have h74_380 : f.symm 74 < f.symm 380 := radial hbr hC 74 380 (by decide) (by decide)
  have hm44_168 : f.symm (-44) < f.symm 168 := radial hbr hC (-44) 168 (by decide) (by decide)
  have h380_592 : f.symm 380 < f.symm 592 := rec 592 (by decide)
  have h380_168 : f.symm 380 < f.symm 168 := middle hno hm44_168 h380_592 rfl rfl
  have h74_168 : f.symm 74 < f.symm 168 := lt_trans h74_380 h380_168
  have h262_168 : f.symm 262 < f.symm 168 := closed_three_ap_law hno hm20_74 h74_168 rfl
  have h168_597 : f.symm 168 < f.symm 597 := radial hbr hC 168 597 (by decide) (by decide)
  have h262_597 : f.symm 262 < f.symm 597 := lt_trans h262_168 h168_597
  have h932_597 : f.symm 932 < f.symm 597 := closed_three_ap_law hno hm73_262 h262_597 rfl
  have h325_597 : f.symm 325 < f.symm 597 := lt_trans h325_932 h932_597
  have h869_597 : f.symm 869 < f.symm 597 := closed_three_ap_law hno h53_325 h325_597 rfl
  have h1357_597 : f.symm 1357 < f.symm 597 := lt_trans h1357_869 h869_597
  have h382_597 : f.symm 382 < f.symm 597 := lt_trans h382_1357 h1357_597
  have h382_167 : f.symm 382 < f.symm 167 := middle hno hm48_167 h382_597 rfl rfl
  have h167_823 : f.symm 167 < f.symm 823 := radial hbr hC 167 823 (by decide) (by decide)
  have h382_823 : f.symm 382 < f.symm 823 := lt_trans h382_167 h167_823
  have h1264_823 : f.symm 1264 < f.symm 823 := closed_three_ap_law hno hm59_382 h382_823 rfl
  have h22_289 : f.symm 22 < f.symm 289 := radial hbr hC 22 289 (by decide) (by decide)
  have h289_1267 : f.symm 289 < f.symm 1267 := radial hbr hC 289 1267 (by decide) (by decide)
  have hm155_556 : f.symm (-155) < f.symm 556 := radial hbr hC (-155) 556 (by decide) (by decide)
  have hm59_383 : f.symm (-59) < f.symm 383 := radial hbr hC (-59) 383 (by decide) (by decide)
  have hm35_174 : f.symm (-35) < f.symm 174 := radial hbr hC (-35) 174 (by decide) (by decide)
  have h383_1360 : f.symm 383 < f.symm 1360 := radial hbr hC 383 1360 (by decide) (by decide)
  have hm107_382 : f.symm (-107) < f.symm 382 := radial hbr hC (-107) 382 (by decide) (by decide)
  have h167_871 : f.symm 167 < f.symm 871 := radial hbr hC 167 871 (by decide) (by decide)
  have h382_871 : f.symm 382 < f.symm 871 := lt_trans h382_167 h167_871
  have h1360_871 : f.symm 1360 < f.symm 871 := closed_three_ap_law hno hm107_382 h382_871 rfl
  have h34_313 : f.symm 34 < f.symm 313 := radial hbr hC 34 313 (by decide) (by decide)
  have h313_1349 : f.symm 313 < f.symm 1349 := radial hbr hC 313 1349 (by decide) (by decide)
  have hm165_592 : f.symm (-165) < f.symm 592 := radial hbr hC (-165) 592 (by decide) (by decide)
  have hm106_379 : f.symm (-106) < f.symm 379 := radial hbr hC (-106) 379 (by decide) (by decide)
  have h379_1348 : f.symm 379 < f.symm 1348 := radial hbr hC 379 1348 (by decide) (by decide)
  have hm104_380 : f.symm (-104) < f.symm 380 := radial hbr hC (-104) 380 (by decide) (by decide)
  have h380_864 : f.symm 380 < f.symm 864 := rec 864 (by decide)
  have h1348_864 : f.symm 1348 < f.symm 864 := closed_three_ap_law hno hm104_380 h380_864 rfl
  have h379_864 : f.symm 379 < f.symm 864 := lt_trans h379_1348 h1348_864
  have h1349_864 : f.symm 1349 < f.symm 864 := closed_three_ap_law hno hm106_379 h379_864 rfl
  have h864_3286 : f.symm 864 < f.symm 3286 := radial hbr hC 864 3286 (by decide) (by decide)
  have h1349_3286 : f.symm 1349 < f.symm 3286 := lt_trans h1349_864 h864_3286
  have hm254_926 : f.symm (-254) < f.symm 926 := radial hbr hC (-254) 926 (by decide) (by decide)
  have hm73_260 : f.symm (-73) < f.symm 260 := radial hbr hC (-73) 260 (by decide) (by decide)
  have hm19_74 : f.symm (-19) < f.symm 74 := radial hbr hC (-19) 74 (by decide) (by decide)
  have h74_167 : f.symm 74 < f.symm 167 := lt_trans h74_380 h380_167
  have h260_167 : f.symm 260 < f.symm 167 := closed_three_ap_law hno hm19_74 h74_167 rfl
  have h167_593 : f.symm 167 < f.symm 593 := radial hbr hC 167 593 (by decide) (by decide)
  have h260_593 : f.symm 260 < f.symm 593 := lt_trans h260_167 h167_593
  have h926_593 : f.symm 926 < f.symm 593 := closed_three_ap_law hno hm73_260 h260_593 rfl
  have h593_2106 : f.symm 593 < f.symm 2106 := radial hbr hC 593 2106 (by decide) (by decide)
  have h926_2106 : f.symm 926 < f.symm 2106 := lt_trans h926_593 h593_2106
  have h3286_2106 : f.symm 3286 < f.symm 2106 := closed_three_ap_law hno hm254_926 h926_2106 rfl
  have h1349_2106 : f.symm 1349 < f.symm 2106 := lt_trans h1349_3286 h3286_2106
  have h1349_592 : f.symm 1349 < f.symm 592 := middle hno hm165_592 h1349_2106 rfl rfl
  have h313_592 : f.symm 313 < f.symm 592 := lt_trans h313_1349 h1349_592
  have h871_592 : f.symm 871 < f.symm 592 := closed_three_ap_law hno h34_313 h313_592 rfl
  have h1360_592 : f.symm 1360 < f.symm 592 := lt_trans h1360_871 h871_592
  have h383_592 : f.symm 383 < f.symm 592 := lt_trans h383_1360 h1360_592
  have h383_174 : f.symm 383 < f.symm 174 := middle hno hm35_174 h383_592 rfl rfl
  have h174_825 : f.symm 174 < f.symm 825 := radial hbr hC 174 825 (by decide) (by decide)
  have h383_825 : f.symm 383 < f.symm 825 := lt_trans h383_174 h174_825
  have h1267_825 : f.symm 1267 < f.symm 825 := closed_three_ap_law hno hm59_383 h383_825 rfl
  have h21_289 : f.symm 21 < f.symm 289 := radial hbr hC 21 289 (by decide) (by decide)
  have h289_1269 : f.symm 289 < f.symm 1269 := radial hbr hC 289 1269 (by decide) (by decide)
  have hm155_557 : f.symm (-155) < f.symm 557 := radial hbr hC (-155) 557 (by decide) (by decide)
  have hm60_383 : f.symm (-60) < f.symm 383 := radial hbr hC (-60) 383 (by decide) (by decide)
  have h174_826 : f.symm 174 < f.symm 826 := radial hbr hC 174 826 (by decide) (by decide)
  have h383_826 : f.symm 383 < f.symm 826 := lt_trans h383_174 h174_826
  have h1269_826 : f.symm 1269 < f.symm 826 := closed_three_ap_law hno hm60_383 h383_826 rfl
  have h22_290 : f.symm 22 < f.symm 290 := radial hbr hC 22 290 (by decide) (by decide)
  have h290_1273 : f.symm 290 < f.symm 1273 := radial hbr hC 290 1273 (by decide) (by decide)
  have hm157_558 : f.symm (-157) < f.symm 558 := radial hbr hC (-157) 558 (by decide) (by decide)
  have hm62_383 : f.symm (-62) < f.symm 383 := radial hbr hC (-62) 383 (by decide) (by decide)
  have h174_828 : f.symm 174 < f.symm 828 := radial hbr hC 174 828 (by decide) (by decide)
  have h383_828 : f.symm 383 < f.symm 828 := lt_trans h383_174 h174_828
  have h1273_828 : f.symm 1273 < f.symm 828 := closed_three_ap_law hno hm62_383 h383_828 rfl
  have h24_292 : f.symm 24 < f.symm 292 := radial hbr hC 24 292 (by decide) (by decide)
  have h292_1277 : f.symm 292 < f.symm 1277 := radial hbr hC 292 1277 (by decide) (by decide)
  have hm157_560 : f.symm (-157) < f.symm 560 := radial hbr hC (-157) 560 (by decide) (by decide)
  have hm64_383 : f.symm (-64) < f.symm 383 := radial hbr hC (-64) 383 (by decide) (by decide)
  have h174_830 : f.symm 174 < f.symm 830 := radial hbr hC 174 830 (by decide) (by decide)
  have h383_830 : f.symm 383 < f.symm 830 := lt_trans h383_174 h174_830
  have h1277_830 : f.symm 1277 < f.symm 830 := closed_three_ap_law hno hm64_383 h383_830 rfl
  have h23_292 : f.symm 23 < f.symm 292 := radial hbr hC 23 292 (by decide) (by decide)
  have h292_1280 : f.symm 292 < f.symm 1280 := radial hbr hC 292 1280 (by decide) (by decide)
  have hm158_561 : f.symm (-158) < f.symm 561 := radial hbr hC (-158) 561 (by decide) (by decide)
  have hm67_382 : f.symm (-67) < f.symm 382 := radial hbr hC (-67) 382 (by decide) (by decide)
  have h167_831 : f.symm 167 < f.symm 831 := radial hbr hC 167 831 (by decide) (by decide)
  have h382_831 : f.symm 382 < f.symm 831 := lt_trans h382_167 h167_831
  have h1280_831 : f.symm 1280 < f.symm 831 := closed_three_ap_law hno hm67_382 h382_831 rfl
  have h27_295 : f.symm 27 < f.symm 295 := radial hbr hC 27 295 (by decide) (by decide)
  have h295_1283 : f.symm 295 < f.symm 1283 := radial hbr hC 295 1283 (by decide) (by decide)
  have hm157_563 : f.symm (-157) < f.symm 563 := radial hbr hC (-157) 563 (by decide) (by decide)
  have hm67_383 : f.symm (-67) < f.symm 383 := radial hbr hC (-67) 383 (by decide) (by decide)
  have h174_833 : f.symm 174 < f.symm 833 := radial hbr hC 174 833 (by decide) (by decide)
  have h383_833 : f.symm 383 < f.symm 833 := lt_trans h383_174 h174_833
  have h1283_833 : f.symm 1283 < f.symm 833 := closed_three_ap_law hno hm67_383 h383_833 rfl
  have h26_295 : f.symm 26 < f.symm 295 := radial hbr hC 26 295 (by decide) (by decide)
  have h295_1285 : f.symm 295 < f.symm 1285 := radial hbr hC 295 1285 (by decide) (by decide)
  have hm157_564 : f.symm (-157) < f.symm 564 := radial hbr hC (-157) 564 (by decide) (by decide)
  have hm68_383 : f.symm (-68) < f.symm 383 := radial hbr hC (-68) 383 (by decide) (by decide)
  have h174_834 : f.symm 174 < f.symm 834 := radial hbr hC 174 834 (by decide) (by decide)
  have h383_834 : f.symm 383 < f.symm 834 := lt_trans h383_174 h174_834
  have h1285_834 : f.symm 1285 < f.symm 834 := closed_three_ap_law hno hm68_383 h383_834 rfl
  have h27_296 : f.symm 27 < f.symm 296 := radial hbr hC 27 296 (by decide) (by decide)
  have h296_1289 : f.symm 296 < f.symm 1289 := radial hbr hC 296 1289 (by decide) (by decide)
  have hm159_565 : f.symm (-159) < f.symm 565 := radial hbr hC (-159) 565 (by decide) (by decide)
  have hm70_383 : f.symm (-70) < f.symm 383 := radial hbr hC (-70) 383 (by decide) (by decide)
  have h174_836 : f.symm 174 < f.symm 836 := radial hbr hC 174 836 (by decide) (by decide)
  have h383_836 : f.symm 383 < f.symm 836 := lt_trans h383_174 h174_836
  have h1289_836 : f.symm 1289 < f.symm 836 := closed_three_ap_law hno hm70_383 h383_836 rfl
  have h29_298 : f.symm 29 < f.symm 298 := radial hbr hC 29 298 (by decide) (by decide)
  have h298_1293 : f.symm 298 < f.symm 1293 := radial hbr hC 298 1293 (by decide) (by decide)
  have hm159_567 : f.symm (-159) < f.symm 567 := radial hbr hC (-159) 567 (by decide) (by decide)
  have hm72_383 : f.symm (-72) < f.symm 383 := radial hbr hC (-72) 383 (by decide) (by decide)
  have h174_838 : f.symm 174 < f.symm 838 := radial hbr hC 174 838 (by decide) (by decide)
  have h383_838 : f.symm 383 < f.symm 838 := lt_trans h383_174 h174_838
  have h1293_838 : f.symm 1293 < f.symm 838 := closed_three_ap_law hno hm72_383 h383_838 rfl
  have h28_298 : f.symm 28 < f.symm 298 := radial hbr hC 28 298 (by decide) (by decide)
  have h298_1296 : f.symm 298 < f.symm 1296 := radial hbr hC 298 1296 (by decide) (by decide)
  have hm160_568 : f.symm (-160) < f.symm 568 := radial hbr hC (-160) 568 (by decide) (by decide)
  have hm75_382 : f.symm (-75) < f.symm 382 := radial hbr hC (-75) 382 (by decide) (by decide)
  have h167_839 : f.symm 167 < f.symm 839 := radial hbr hC 167 839 (by decide) (by decide)
  have h382_839 : f.symm 382 < f.symm 839 := lt_trans h382_167 h167_839
  have h1296_839 : f.symm 1296 < f.symm 839 := closed_three_ap_law hno hm75_382 h382_839 rfl
  have h32_301 : f.symm 32 < f.symm 301 := radial hbr hC 32 301 (by decide) (by decide)
  have h301_1299 : f.symm 301 < f.symm 1299 := radial hbr hC 301 1299 (by decide) (by decide)
  have hm159_570 : f.symm (-159) < f.symm 570 := radial hbr hC (-159) 570 (by decide) (by decide)
  have hm75_383 : f.symm (-75) < f.symm 383 := radial hbr hC (-75) 383 (by decide) (by decide)
  have h174_841 : f.symm 174 < f.symm 841 := radial hbr hC 174 841 (by decide) (by decide)
  have h383_841 : f.symm 383 < f.symm 841 := lt_trans h383_174 h174_841
  have h1299_841 : f.symm 1299 < f.symm 841 := closed_three_ap_law hno hm75_383 h383_841 rfl
  have h31_301 : f.symm 31 < f.symm 301 := radial hbr hC 31 301 (by decide) (by decide)
  have h301_1301 : f.symm 301 < f.symm 1301 := radial hbr hC 301 1301 (by decide) (by decide)
  have hm159_571 : f.symm (-159) < f.symm 571 := radial hbr hC (-159) 571 (by decide) (by decide)
  have hm76_383 : f.symm (-76) < f.symm 383 := radial hbr hC (-76) 383 (by decide) (by decide)
  have h174_842 : f.symm 174 < f.symm 842 := radial hbr hC 174 842 (by decide) (by decide)
  have h383_842 : f.symm 383 < f.symm 842 := lt_trans h383_174 h174_842
  have h1301_842 : f.symm 1301 < f.symm 842 := closed_three_ap_law hno hm76_383 h383_842 rfl
  have h32_302 : f.symm 32 < f.symm 302 := radial hbr hC 32 302 (by decide) (by decide)
  have h302_1305 : f.symm 302 < f.symm 1305 := radial hbr hC 302 1305 (by decide) (by decide)
  have hm161_572 : f.symm (-161) < f.symm 572 := radial hbr hC (-161) 572 (by decide) (by decide)
  have hm78_383 : f.symm (-78) < f.symm 383 := radial hbr hC (-78) 383 (by decide) (by decide)
  have h174_844 : f.symm 174 < f.symm 844 := radial hbr hC 174 844 (by decide) (by decide)
  have h383_844 : f.symm 383 < f.symm 844 := lt_trans h383_174 h174_844
  have h1305_844 : f.symm 1305 < f.symm 844 := closed_three_ap_law hno hm78_383 h383_844 rfl
  have h34_304 : f.symm 34 < f.symm 304 := radial hbr hC 34 304 (by decide) (by decide)
  have h304_1309 : f.symm 304 < f.symm 1309 := radial hbr hC 304 1309 (by decide) (by decide)
  have hm161_574 : f.symm (-161) < f.symm 574 := radial hbr hC (-161) 574 (by decide) (by decide)
  have hm80_383 : f.symm (-80) < f.symm 383 := radial hbr hC (-80) 383 (by decide) (by decide)
  have h174_846 : f.symm 174 < f.symm 846 := radial hbr hC 174 846 (by decide) (by decide)
  have h383_846 : f.symm 383 < f.symm 846 := lt_trans h383_174 h174_846
  have h1309_846 : f.symm 1309 < f.symm 846 := closed_three_ap_law hno hm80_383 h383_846 rfl
  have h33_304 : f.symm 33 < f.symm 304 := radial hbr hC 33 304 (by decide) (by decide)
  have h304_1311 : f.symm 304 < f.symm 1311 := radial hbr hC 304 1311 (by decide) (by decide)
  have hm161_575 : f.symm (-161) < f.symm 575 := radial hbr hC (-161) 575 (by decide) (by decide)
  have hm81_383 : f.symm (-81) < f.symm 383 := radial hbr hC (-81) 383 (by decide) (by decide)
  have h174_847 : f.symm 174 < f.symm 847 := radial hbr hC 174 847 (by decide) (by decide)
  have h383_847 : f.symm 383 < f.symm 847 := lt_trans h383_174 h174_847
  have h1311_847 : f.symm 1311 < f.symm 847 := closed_three_ap_law hno hm81_383 h383_847 rfl
  have h34_305 : f.symm 34 < f.symm 305 := radial hbr hC 34 305 (by decide) (by decide)
  have h305_1314 : f.symm 305 < f.symm 1314 := radial hbr hC 305 1314 (by decide) (by decide)
  have hm162_576 : f.symm (-162) < f.symm 576 := radial hbr hC (-162) 576 (by decide) (by decide)
  have hm84_382 : f.symm (-84) < f.symm 382 := radial hbr hC (-84) 382 (by decide) (by decide)
  have h167_848 : f.symm 167 < f.symm 848 := radial hbr hC 167 848 (by decide) (by decide)
  have h382_848 : f.symm 382 < f.symm 848 := lt_trans h382_167 h167_848
  have h1314_848 : f.symm 1314 < f.symm 848 := closed_three_ap_law hno hm84_382 h382_848 rfl
  have h38_308 : f.symm 38 < f.symm 308 := radial hbr hC 38 308 (by decide) (by decide)
  have h308_1317 : f.symm 308 < f.symm 1317 := radial hbr hC 308 1317 (by decide) (by decide)
  have hm161_578 : f.symm (-161) < f.symm 578 := radial hbr hC (-161) 578 (by decide) (by decide)
  have hm84_383 : f.symm (-84) < f.symm 383 := radial hbr hC (-84) 383 (by decide) (by decide)
  have h174_850 : f.symm 174 < f.symm 850 := radial hbr hC 174 850 (by decide) (by decide)
  have h383_850 : f.symm 383 < f.symm 850 := lt_trans h383_174 h174_850
  have h1317_850 : f.symm 1317 < f.symm 850 := closed_three_ap_law hno hm84_383 h383_850 rfl
  have h37_308 : f.symm 37 < f.symm 308 := radial hbr hC 37 308 (by decide) (by decide)
  have h308_1321 : f.symm 308 < f.symm 1321 := radial hbr hC 308 1321 (by decide) (by decide)
  have hm163_579 : f.symm (-163) < f.symm 579 := radial hbr hC (-163) 579 (by decide) (by decide)
  have hm86_383 : f.symm (-86) < f.symm 383 := radial hbr hC (-86) 383 (by decide) (by decide)
  have h174_852 : f.symm 174 < f.symm 852 := radial hbr hC 174 852 (by decide) (by decide)
  have h383_852 : f.symm 383 < f.symm 852 := lt_trans h383_174 h174_852
  have h1321_852 : f.symm 1321 < f.symm 852 := closed_three_ap_law hno hm86_383 h383_852 rfl
  have h39_310 : f.symm 39 < f.symm 310 := radial hbr hC 39 310 (by decide) (by decide)
  have h310_1325 : f.symm 310 < f.symm 1325 := radial hbr hC 310 1325 (by decide) (by decide)
  have hm163_581 : f.symm (-163) < f.symm 581 := radial hbr hC (-163) 581 (by decide) (by decide)
  have hm88_383 : f.symm (-88) < f.symm 383 := radial hbr hC (-88) 383 (by decide) (by decide)
  have h174_854 : f.symm 174 < f.symm 854 := radial hbr hC 174 854 (by decide) (by decide)
  have h383_854 : f.symm 383 < f.symm 854 := lt_trans h383_174 h174_854
  have h1325_854 : f.symm 1325 < f.symm 854 := closed_three_ap_law hno hm88_383 h383_854 rfl
  have h38_310 : f.symm 38 < f.symm 310 := radial hbr hC 38 310 (by decide) (by decide)
  have h310_1327 : f.symm 310 < f.symm 1327 := radial hbr hC 310 1327 (by decide) (by decide)
  have hm163_582 : f.symm (-163) < f.symm 582 := radial hbr hC (-163) 582 (by decide) (by decide)
  have hm89_383 : f.symm (-89) < f.symm 383 := radial hbr hC (-89) 383 (by decide) (by decide)
  have h174_855 : f.symm 174 < f.symm 855 := radial hbr hC 174 855 (by decide) (by decide)
  have h383_855 : f.symm 383 < f.symm 855 := lt_trans h383_174 h174_855
  have h1327_855 : f.symm 1327 < f.symm 855 := closed_three_ap_law hno hm89_383 h383_855 rfl
  have h39_311 : f.symm 39 < f.symm 311 := radial hbr hC 39 311 (by decide) (by decide)
  have h311_1330 : f.symm 311 < f.symm 1330 := radial hbr hC 311 1330 (by decide) (by decide)
  have hm164_583 : f.symm (-164) < f.symm 583 := radial hbr hC (-164) 583 (by decide) (by decide)
  have hm92_382 : f.symm (-92) < f.symm 382 := radial hbr hC (-92) 382 (by decide) (by decide)
  have h167_856 : f.symm 167 < f.symm 856 := radial hbr hC 167 856 (by decide) (by decide)
  have h382_856 : f.symm 382 < f.symm 856 := lt_trans h382_167 h167_856
  have h1330_856 : f.symm 1330 < f.symm 856 := closed_three_ap_law hno hm92_382 h382_856 rfl
  have h43_314 : f.symm 43 < f.symm 314 := radial hbr hC 43 314 (by decide) (by decide)
  have h314_1333 : f.symm 314 < f.symm 1333 := radial hbr hC 314 1333 (by decide) (by decide)
  have hm163_585 : f.symm (-163) < f.symm 585 := radial hbr hC (-163) 585 (by decide) (by decide)
  have hm92_383 : f.symm (-92) < f.symm 383 := radial hbr hC (-92) 383 (by decide) (by decide)
  have h174_858 : f.symm 174 < f.symm 858 := radial hbr hC 174 858 (by decide) (by decide)
  have h383_858 : f.symm 383 < f.symm 858 := lt_trans h383_174 h174_858
  have h1333_858 : f.symm 1333 < f.symm 858 := closed_three_ap_law hno hm92_383 h383_858 rfl
  have h42_314 : f.symm 42 < f.symm 314 := radial hbr hC 42 314 (by decide) (by decide)
  have h314_1337 : f.symm 314 < f.symm 1337 := radial hbr hC 314 1337 (by decide) (by decide)
  have hm165_586 : f.symm (-165) < f.symm 586 := radial hbr hC (-165) 586 (by decide) (by decide)
  have hm94_383 : f.symm (-94) < f.symm 383 := radial hbr hC (-94) 383 (by decide) (by decide)
  have h174_860 : f.symm 174 < f.symm 860 := radial hbr hC 174 860 (by decide) (by decide)
  have h383_860 : f.symm 383 < f.symm 860 := lt_trans h383_174 h174_860
  have h1337_860 : f.symm 1337 < f.symm 860 := closed_three_ap_law hno hm94_383 h383_860 rfl
  have h44_316 : f.symm 44 < f.symm 316 := radial hbr hC 44 316 (by decide) (by decide)
  have h316_1341 : f.symm 316 < f.symm 1341 := radial hbr hC 316 1341 (by decide) (by decide)
  have hm165_588 : f.symm (-165) < f.symm 588 := radial hbr hC (-165) 588 (by decide) (by decide)
  have hm96_383 : f.symm (-96) < f.symm 383 := radial hbr hC (-96) 383 (by decide) (by decide)
  have h174_862 : f.symm 174 < f.symm 862 := radial hbr hC 174 862 (by decide) (by decide)
  have h383_862 : f.symm 383 < f.symm 862 := lt_trans h383_174 h174_862
  have h1341_862 : f.symm 1341 < f.symm 862 := closed_three_ap_law hno hm96_383 h383_862 rfl
  have h43_316 : f.symm 43 < f.symm 316 := radial hbr hC 43 316 (by decide) (by decide)
  have h316_1343 : f.symm 316 < f.symm 1343 := radial hbr hC 316 1343 (by decide) (by decide)
  have hm165_589 : f.symm (-165) < f.symm 589 := radial hbr hC (-165) 589 (by decide) (by decide)
  have hm97_383 : f.symm (-97) < f.symm 383 := radial hbr hC (-97) 383 (by decide) (by decide)
  have h174_863 : f.symm 174 < f.symm 863 := radial hbr hC 174 863 (by decide) (by decide)
  have h383_863 : f.symm 383 < f.symm 863 := lt_trans h383_174 h174_863
  have h1343_863 : f.symm 1343 < f.symm 863 := closed_three_ap_law hno hm97_383 h383_863 rfl
  have h44_317 : f.symm 44 < f.symm 317 := radial hbr hC 44 317 (by decide) (by decide)
  have h317_1346 : f.symm 317 < f.symm 1346 := radial hbr hC 317 1346 (by decide) (by decide)
  have hm166_590 : f.symm (-166) < f.symm 590 := radial hbr hC (-166) 590 (by decide) (by decide)
  have hm100_382 : f.symm (-100) < f.symm 382 := radial hbr hC (-100) 382 (by decide) (by decide)
  have h167_864 : f.symm 167 < f.symm 864 := radial hbr hC 167 864 (by decide) (by decide)
  have h382_864 : f.symm 382 < f.symm 864 := lt_trans h382_167 h167_864
  have h1346_864 : f.symm 1346 < f.symm 864 := closed_three_ap_law hno hm100_382 h382_864 rfl
  have h48_320 : f.symm 48 < f.symm 320 := radial hbr hC 48 320 (by decide) (by decide)
  have h320_1349 : f.symm 320 < f.symm 1349 := radial hbr hC 320 1349 (by decide) (by decide)
  have h320_592 : f.symm 320 < f.symm 592 := lt_trans h320_1349 h1349_592
  have h864_592 : f.symm 864 < f.symm 592 := closed_three_ap_law hno h48_320 h320_592 rfl
  have h592_2102 : f.symm 592 < f.symm 2102 := radial hbr hC 592 2102 (by decide) (by decide)
  have h864_2102 : f.symm 864 < f.symm 2102 := lt_trans h864_592 h592_2102
  have h1346_2102 : f.symm 1346 < f.symm 2102 := lt_trans h1346_864 h864_2102
  have h1346_590 : f.symm 1346 < f.symm 590 := middle hno hm166_590 h1346_2102 rfl rfl
  have h317_590 : f.symm 317 < f.symm 590 := lt_trans h317_1346 h1346_590
  have h863_590 : f.symm 863 < f.symm 590 := closed_three_ap_law hno h44_317 h317_590 rfl
  have h590_2097 : f.symm 590 < f.symm 2097 := radial hbr hC 590 2097 (by decide) (by decide)
  have h863_2097 : f.symm 863 < f.symm 2097 := lt_trans h863_590 h590_2097
  have h1343_2097 : f.symm 1343 < f.symm 2097 := lt_trans h1343_863 h863_2097
  have h1343_589 : f.symm 1343 < f.symm 589 := middle hno hm165_589 h1343_2097 rfl rfl
  have h316_589 : f.symm 316 < f.symm 589 := lt_trans h316_1343 h1343_589
  have h862_589 : f.symm 862 < f.symm 589 := closed_three_ap_law hno h43_316 h316_589 rfl
  have h1341_589 : f.symm 1341 < f.symm 589 := lt_trans h1341_862 h862_589
  have h589_2094 : f.symm 589 < f.symm 2094 := radial hbr hC 589 2094 (by decide) (by decide)
  have h1341_2094 : f.symm 1341 < f.symm 2094 := lt_trans h1341_589 h589_2094
  have h1341_588 : f.symm 1341 < f.symm 588 := middle hno hm165_588 h1341_2094 rfl rfl
  have h316_588 : f.symm 316 < f.symm 588 := lt_trans h316_1341 h1341_588
  have h860_588 : f.symm 860 < f.symm 588 := closed_three_ap_law hno h44_316 h316_588 rfl
  have h1337_588 : f.symm 1337 < f.symm 588 := lt_trans h1337_860 h860_588
  have h588_2088 : f.symm 588 < f.symm 2088 := radial hbr hC 588 2088 (by decide) (by decide)
  have h1337_2088 : f.symm 1337 < f.symm 2088 := lt_trans h1337_588 h588_2088
  have h1337_586 : f.symm 1337 < f.symm 586 := middle hno hm165_586 h1337_2088 rfl rfl
  have h314_586 : f.symm 314 < f.symm 586 := lt_trans h314_1337 h1337_586
  have h858_586 : f.symm 858 < f.symm 586 := closed_three_ap_law hno h42_314 h314_586 rfl
  have h1333_586 : f.symm 1333 < f.symm 586 := lt_trans h1333_858 h858_586
  exact part1 hno hC hbr rec h107_380 h107_47 h1264_823 h1267_825 h1269_826 h1273_828 h1277_830
    h1280_831 h1283_833 h1285_834 h1289_836 h1293_838 h1296_839 h1299_841 h1301_842 h1305_844
    h1309_846 h1311_847 h1314_848 h1317_850 h1321_852 h1325_854 h1327_855 h1330_856 h1333_586
    h1346_590 h1357_869 h1360_871 h18_87 h21_289 h22_289 h22_290 h23_292 h24_292 h26_295 h27_295
    h27_296 h289_1267 h289_1269 h28_298 h290_1273 h292_1277 h292_1280 h295_1283 h295_1285
    h296_1289 h298_1293 h298_1296 h29_298 h301_1299 h301_1301 h302_1305 h304_1309 h304_1311
    h305_1314 h308_1317 h308_1321 h310_1325 h310_1327 h311_1330 h314_1333 h31_301 h32_301 h32_302
    h33_304 h34_304 h34_305 h355_1264 h37_308 h380_167 h380_168 h382_167 h383_1360 h383_174
    h38_308 h38_310 h39_310 h39_311 h43_314 h450_1599 h87_355 h926_593 h932_597 hm155_556
    hm155_557 hm156_554 hm157_558 hm157_560 hm157_563 hm157_564 hm158_561 hm159_565 hm159_567
    hm159_570 hm159_571 hm160_568 hm161_572 hm161_574 hm161_575 hm161_578 hm162_576 hm163_579
    hm163_581 hm163_582 hm163_585 hm164_583 hm30_107 hm43_156
/-- Even arbitrary additive slack cannot rescue a ratio below 71/20. -/
theorem boundedRatio_lt_seventy_one_twentieths_with_slack {f : ℕ ≃ ℤ}
    (hno : ¬ HasMonotoneAP f 4) {C K : ℝ} (hC : C < 71 / 20)
    (hbr : BoundedRatio f C K) : False := by
  have hweak : BoundedRatio f (max C 0) K := by
    intro x y h
    apply hbr
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (abs_nonneg _)) le_rfl) h
  obtain ⟨D, hD, hlt⟩ := exists_between (max_lt hC (by norm_num : (0 : ℝ) < 71 / 20))
  obtain ⟨g, hg, hratio, hrec⟩ :=
    record_reduction hno hweak hD (le_max_right _ _) 380 (by decide)
  exact record_obstruction_380 hg hlt hratio hrec

/-- The silver-ratio endpoint is excluded for every additive slack. -/
theorem boundedRatio_silverRatio_with_slack {f : ℕ ≃ ℤ}
    (hno : ¬ HasMonotoneAP f 4) {K : ℝ}
    (hbr : BoundedRatio f (1 + Real.sqrt 2) K) : False := by
  apply boundedRatio_lt_seventy_one_twentieths_with_slack hno _ hbr
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Erdos195
