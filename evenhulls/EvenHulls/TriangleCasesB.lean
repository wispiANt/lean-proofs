module
public import EvenHulls.TriangleRat

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle.Approx
open Real

set_option maxHeartbeats 800000

lemma w9_2 : 342019/1000000 ≤ wave 9 2 ∧ wave 9 2 ≤ 342022/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=342019) (u:=342022) (m:=9) (k:=2)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w9_3 : 499998/1000000 ≤ wave 9 3 ∧ wave 9 3 ≤ 500001/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=499998) (u:=500001) (m:=9) (k:=3)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w9_4 : 642786/1000000 ≤ wave 9 4 ∧ wave 9 4 ≤ 642789/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=642786) (u:=642789) (m:=9) (k:=4)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w9_5 : 766043/1000000 ≤ wave 9 5 ∧ wave 9 5 ≤ 766046/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=766043) (u:=766046) (m:=9) (k:=5)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w9_6 : 866024/1000000 ≤ wave 9 6 ∧ wave 9 6 ≤ 866027/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=866024) (u:=866027) (m:=9) (k:=6)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w9_7 : 939691/1000000 ≤ wave 9 7 ∧ wave 9 7 ≤ 939694/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=939691) (u:=939694) (m:=9) (k:=7)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w9_8 : 984806/1000000 ≤ wave 9 8 ∧ wave 9 8 ≤ 984809/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=984806) (u:=984809) (m:=9) (k:=8)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad9 : 507710/1000000 ≤ radius 9 ∧ radius 9 ≤ 507717/1000000 :=
  interval_radius (by decide) w9_8 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_9_3 : Comparison 9 3 := by
  apply finite_compare (by decide) (B:=507710/1000000) ![2,4,6] rad9 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 9)]
  linarith only [w9_4.1, w9_5.1, w9_8.1]

lemma cert_9_4 : Comparison 9 4 := by
  apply finite_compare (by decide) (B:=507710/1000000) ![1,3,5,7] rad9 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 9)]
  linarith only [w9_3.1, w9_4.1, w9_6.1, w9_7.1, w9_8.1]

lemma cert_9_5 : Comparison 9 5 := by
  apply finite_compare (by decide) (B:=507710/1000000) ![1,2,4,5,7] rad9 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 9)]
  linarith only [w9_2.1, w9_3.1, w9_4.1, w9_5.1, w9_6.1, w9_7.1, w9_8.1]

lemma w10_3 : 453989/1000000 ≤ wave 10 3 ∧ wave 10 3 ≤ 453992/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=453989) (u:=453992) (m:=10) (k:=3)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w10_4 : 587784/1000000 ≤ wave 10 4 ∧ wave 10 4 ≤ 587787/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=587784) (u:=587787) (m:=10) (k:=4)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w10_5 : 707105/1000000 ≤ wave 10 5 ∧ wave 10 5 ≤ 707108/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=707105) (u:=707108) (m:=10) (k:=5)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w10_7 : 891005/1000000 ≤ wave 10 7 ∧ wave 10 7 ≤ 891008/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=891005) (u:=891008) (m:=10) (k:=7)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w10_8 : 951055/1000000 ≤ wave 10 8 ∧ wave 10 8 ≤ 951058/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=951055) (u:=951058) (m:=10) (k:=8)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w10_9 : 987687/1000000 ≤ wave 10 9 ∧ wave 10 9 ≤ 987690/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=987687) (u:=987690) (m:=10) (k:=9)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad10 : 506229/1000000 ≤ radius 10 ∧ radius 10 ≤ 506236/1000000 :=
  interval_radius (by decide) w10_9 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_10_4 : Comparison 10 4 := by
  apply finite_compare (by decide) (B:=1/2) ![1,3,5,7] rad10 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 10)]
  linarith only [w10_3.1, w10_4.1, w10_5.1, w10_7.1, w10_8.1, w10_9.1]

lemma w11_4 : 540639/1000000 ≤ wave 11 4 ∧ wave 11 4 ≤ 540642/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=540639) (u:=540642) (m:=11) (k:=4)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w11_5 : 654859/1000000 ≤ wave 11 5 ∧ wave 11 5 ≤ 654862/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=654859) (u:=654862) (m:=11) (k:=5)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w11_6 : 755748/1000000 ≤ wave 11 6 ∧ wave 11 6 ≤ 755751/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=755748) (u:=755751) (m:=11) (k:=6)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w11_8 : 909630/1000000 ≤ wave 11 8 ∧ wave 11 8 ≤ 909633/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=909630) (u:=909633) (m:=11) (k:=8)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w11_9 : 959491/1000000 ≤ wave 11 9 ∧ wave 11 9 ≤ 959494/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=959491) (u:=959494) (m:=11) (k:=9)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w11_10 : 989820/1000000 ≤ wave 11 10 ∧ wave 11 10 ≤ 989823/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=989820) (u:=989823) (m:=11) (k:=10)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad11 : 505138/1000000 ≤ radius 11 ∧ radius 11 ≤ 505145/1000000 :=
  interval_radius (by decide) w11_10 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_11_3 : Comparison 11 3 := by
  apply finite_compare (by decide) (B:=505138/1000000) ![2,5,8] rad11 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 11)]
  linarith only [w11_5.1, w11_6.1, w11_10.1]

lemma cert_11_4 : Comparison 11 4 := by
  apply finite_compare (by decide) (B:=505138/1000000) ![2,4,6,8] rad11 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 11)]
  linarith only [w11_4.1, w11_5.1, w11_8.1, w11_9.1, w11_10.1]
end EvenHulls.Triangle.Approx
