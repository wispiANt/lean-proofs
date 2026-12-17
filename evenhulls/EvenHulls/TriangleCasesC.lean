module
public import EvenHulls.TriangleRat

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle.Approx
open Real

set_option maxHeartbeats 800000

lemma w13_6 : 663121/1000000 ≤ wave 13 6 ∧ wave 13 6 ≤ 663124/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=663121) (u:=663124) (m:=13) (k:=6)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w13_7 : 748509/1000000 ≤ wave 13 7 ∧ wave 13 7 ≤ 748512/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=748509) (u:=748512) (m:=13) (k:=7)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w13_12 : 992707/1000000 ≤ wave 13 12 ∧ wave 13 12 ≤ 992710/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=992707) (u:=992710) (m:=13) (k:=12)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad13 : 503669/1000000 ≤ radius 13 ∧ radius 13 ≤ 503676/1000000 :=
  interval_radius (by decide) w13_12 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_13_3 : Comparison 13 3 := by
  apply finite_compare (by decide) (B:=503669/1000000) ![3,6,9] rad13 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 13)]
  linarith only [w13_6.1, w13_7.1, w13_12.1]

lemma w14_6 : 623488/1000000 ≤ wave 14 6 ∧ wave 14 6 ≤ 623491/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=623488) (u:=623491) (m:=14) (k:=6)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w14_7 : 707105/1000000 ≤ wave 14 7 ∧ wave 14 7 ≤ 707108/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=707105) (u:=707108) (m:=14) (k:=7)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w14_8 : 781830/1000000 ≤ wave 14 8 ∧ wave 14 8 ≤ 781833/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=781830) (u:=781833) (m:=14) (k:=8)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w14_13 : 993711/1000000 ≤ wave 14 13 ∧ wave 14 13 ≤ 993714/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=993711) (u:=993714) (m:=14) (k:=13)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad14 : 503160/1000000 ≤ radius 14 ∧ radius 14 ≤ 503167/1000000 :=
  interval_radius (by decide) w14_13 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_14_3 : Comparison 14 3 := by
  apply finite_compare (by decide) (B:=1/2) ![3,6,10] rad14 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 14)]
  linarith only [w14_6.1, w14_7.1, w14_8.1, w14_13.1]

lemma w15_7 : 669129/1000000 ≤ wave 15 7 ∧ wave 15 7 ≤ 669132/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=669129) (u:=669132) (m:=15) (k:=7)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w15_8 : 743143/1000000 ≤ wave 15 8 ∧ wave 15 8 ≤ 743146/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=743143) (u:=743146) (m:=15) (k:=8)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w15_14 : 994520/1000000 ≤ wave 15 14 ∧ wave 15 14 ≤ 994523/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=994520) (u:=994523) (m:=15) (k:=14)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad15 : 502751/1000000 ≤ radius 15 ∧ radius 15 ≤ 502758/1000000 :=
  interval_radius (by decide) w15_14 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_15_3 : Comparison 15 3 := by
  apply finite_compare (by decide) (B:=502751/1000000) ![3,7,11] rad15 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 15)]
  linarith only [w15_7.1, w15_8.1, w15_14.1]

lemma w16_7 : 634392/1000000 ≤ wave 16 7 ∧ wave 16 7 ≤ 634395/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=634392) (u:=634395) (m:=16) (k:=7)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w16_8 : 707105/1000000 ≤ wave 16 8 ∧ wave 16 8 ≤ 707108/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=707105) (u:=707108) (m:=16) (k:=8)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w16_9 : 773009/1000000 ≤ wave 16 9 ∧ wave 16 9 ≤ 773012/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=773009) (u:=773012) (m:=16) (k:=9)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w16_15 : 995183/1000000 ≤ wave 16 15 ∧ wave 16 15 ≤ 995186/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=995183) (u:=995186) (m:=16) (k:=15)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad16 : 502416/1000000 ≤ radius 16 ∧ radius 16 ≤ 502423/1000000 :=
  interval_radius (by decide) w16_15 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_16_3 : Comparison 16 3 := by
  apply finite_compare (by decide) (B:=1/2) ![3,7,11] rad16 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 16)]
  linarith only [w16_7.1, w16_8.1, w16_9.1, w16_15.1]

lemma w17_8 : 673694/1000000 ≤ wave 17 8 ∧ wave 17 8 ≤ 673697/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=673694) (u:=673697) (m:=17) (k:=8)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w17_9 : 739007/1000000 ≤ wave 17 9 ∧ wave 17 9 ≤ 739010/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=739007) (u:=739010) (m:=17) (k:=9)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w17_16 : 995733/1000000 ≤ wave 17 16 ∧ wave 17 16 ≤ 995736/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=995733) (u:=995736) (m:=17) (k:=16)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad17 : 502139/1000000 ≤ radius 17 ∧ radius 17 ≤ 502146/1000000 :=
  interval_radius (by decide) w17_16 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_17_3 : Comparison 17 3 := by
  apply finite_compare (by decide) (B:=502139/1000000) ![4,8,12] rad17 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 17)]
  linarith only [w17_8.1, w17_9.1, w17_16.1]

lemma w18_8 : 642786/1000000 ≤ wave 18 8 ∧ wave 18 8 ≤ 642789/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=642786) (u:=642789) (m:=18) (k:=8)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w18_9 : 707105/1000000 ≤ wave 18 9 ∧ wave 18 9 ≤ 707108/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=707105) (u:=707108) (m:=18) (k:=9)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w18_10 : 766043/1000000 ≤ wave 18 10 ∧ wave 18 10 ≤ 766046/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=766043) (u:=766046) (m:=18) (k:=10)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w18_17 : 996193/1000000 ≤ wave 18 17 ∧ wave 18 17 ≤ 996196/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=996193) (u:=996196) (m:=18) (k:=17)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad18 : 501906/1000000 ≤ radius 18 ∧ radius 18 ≤ 501913/1000000 :=
  interval_radius (by decide) w18_17 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_18_3 : Comparison 18 3 := by
  apply finite_compare (by decide) (B:=1/2) ![4,8,13] rad18 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 18)]
  linarith only [w18_8.1, w18_9.1, w18_10.1, w18_17.1]

lemma w19_9 : 677280/1000000 ≤ wave 19 9 ∧ wave 19 9 ≤ 677283/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=677280) (u:=677283) (m:=19) (k:=9)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w19_10 : 735722/1000000 ≤ wave 19 10 ∧ wave 19 10 ≤ 735725/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=735722) (u:=735725) (m:=19) (k:=10)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w19_18 : 996583/1000000 ≤ wave 19 18 ∧ wave 19 18 ≤ 996586/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=996583) (u:=996586) (m:=19) (k:=18)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad19 : 501710/1000000 ≤ radius 19 ∧ radius 19 ≤ 501717/1000000 :=
  interval_radius (by decide) w19_18 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_19_3 : Comparison 19 3 := by
  apply finite_compare (by decide) (B:=501710/1000000) ![4,9,14] rad19 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 19)]
  linarith only [w19_9.1, w19_10.1, w19_18.1]
end EvenHulls.Triangle.Approx
