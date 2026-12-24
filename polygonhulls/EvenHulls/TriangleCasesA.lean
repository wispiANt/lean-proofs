module
public import EvenHulls.TriangleRat

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle.Approx
open Real

set_option maxHeartbeats 800000

lemma w8_1 : 195089/1000000 ≤ wave 8 1 ∧ wave 8 1 ≤ 195092/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=195089) (u:=195092) (m:=8) (k:=1)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w8_2 : 382682/1000000 ≤ wave 8 2 ∧ wave 8 2 ≤ 382685/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=382682) (u:=382685) (m:=8) (k:=2)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w8_3 : 555569/1000000 ≤ wave 8 3 ∧ wave 8 3 ≤ 555572/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=555569) (u:=555572) (m:=8) (k:=3)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w8_4 : 707105/1000000 ≤ wave 8 4 ∧ wave 8 4 ≤ 707108/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=707105) (u:=707108) (m:=8) (k:=4)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w8_5 : 831468/1000000 ≤ wave 8 5 ∧ wave 8 5 ≤ 831471/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=831468) (u:=831471) (m:=8) (k:=5)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w8_6 : 923878/1000000 ≤ wave 8 6 ∧ wave 8 6 ≤ 923881/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=923878) (u:=923881) (m:=8) (k:=6)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma w8_7 : 980784/1000000 ≤ wave 8 7 ∧ wave 8 7 ≤ 980787/1000000 := by
  simpa only [Int.cast_ofNat] using approx_check (l:=980784) (u:=980787) (m:=8) (k:=7)
    (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

lemma rad8 : 509792/1000000 ≤ radius 8 ∧ radius 8 ≤ 509799/1000000 :=
  interval_radius (by decide) w8_7 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma cert_8_4 : Comparison 8 4 := by
  apply finite_compare (by decide) (B:=1/2) ![1,3,4,6] rad8 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 8)]
  linarith only [w8_2.1, w8_3.1, w8_4.1, w8_6.1, w8_7.1]

lemma cert_8_5 : Comparison 8 5 := by
  apply finite_compare (by decide) (B:=1/2) ![1,2,3,5,6] rad8 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 8)]
  linarith only [w8_2.1, w8_3.1, w8_4.1, w8_5.1, w8_6.1, w8_7.1]

lemma cert_8_6 : Comparison 8 6 := by
  apply finite_compare (by decide) (B:=1/2) ![1,2,3,4,5,6] rad8 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 8)]
  linarith only [w8_2.1, w8_3.1, w8_4.1, w8_5.1, w8_6.1, w8_7.1]

lemma cert_8_8 : Comparison 8 8 := by
  apply finite_compare (by decide) (B:=1/2) ![0,1,2,3,4,5,6,7] rad8 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 8)]
  linarith only [w8_1.1, w8_2.1, w8_3.1, w8_4.1, w8_5.1, w8_6.1, w8_7.1]

lemma cert_8_9 : Comparison 8 9 := by
  apply finite_compare (by decide) (B:=1/2) ![0,1,2,3,3,4,5,6,7] rad8 (by norm_num)
  norm_num [Fin.sum_univ_succ, foldWave, wave_zero, wave_self (by decide : 0 < 8)]
  linarith only [w8_1.1, w8_2.1, w8_3.1, w8_4.1, w8_5.1, w8_6.1, w8_7.1]
end EvenHulls.Triangle.Approx
