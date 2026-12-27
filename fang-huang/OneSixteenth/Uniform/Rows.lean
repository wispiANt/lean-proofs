module
public import OneSixteenth.Uniform.Rows.R60
public import OneSixteenth.Uniform.Rows.R80
public import OneSixteenth.Uniform.Rows.R100
public import OneSixteenth.Uniform.Rows.R120
public import OneSixteenth.Uniform.Rows.R140
public import OneSixteenth.Uniform.Rows.R160
public import OneSixteenth.Uniform.Rows.R180
public import OneSixteenth.Uniform.Rows.R200
public import OneSixteenth.Uniform.Rows.R220
public import OneSixteenth.Uniform.Rows.R240
public import OneSixteenth.Uniform.Rows.R260
public import OneSixteenth.Uniform.Rows.R280
public import OneSixteenth.Uniform.Rows.R300
public import OneSixteenth.Uniform.Rows.R320
public import OneSixteenth.Uniform.Rows.R340
public import OneSixteenth.Uniform.Rows.R360
public import OneSixteenth.Uniform.Rows.R380
public import OneSixteenth.Uniform.Rows.R400
public import OneSixteenth.Uniform.Rows.R420
public import OneSixteenth.Uniform.Rows.R440
public import OneSixteenth.Uniform.Rows.R460
public import OneSixteenth.Uniform.Rows.R480

@[expose] public section

namespace FangHuang.Fast

theorem rows (n : ℕ) (h1 : 60 ≤ n) (h2 : n < 500) :
    row (n-2) (exAt n) = true := by
  by_cases h60 : n < 80
  · exact block60 n (by omega) h60
  by_cases h80 : n < 100
  · exact block80 n (by omega) h80
  by_cases h100 : n < 120
  · exact block100 n (by omega) h100
  by_cases h120 : n < 140
  · exact block120 n (by omega) h120
  by_cases h140 : n < 160
  · exact block140 n (by omega) h140
  by_cases h160 : n < 180
  · exact block160 n (by omega) h160
  by_cases h180 : n < 200
  · exact block180 n (by omega) h180
  by_cases h200 : n < 220
  · exact block200 n (by omega) h200
  by_cases h220 : n < 240
  · exact block220 n (by omega) h220
  by_cases h240 : n < 260
  · exact block240 n (by omega) h240
  by_cases h260 : n < 280
  · exact block260 n (by omega) h260
  by_cases h280 : n < 300
  · exact block280 n (by omega) h280
  by_cases h300 : n < 320
  · exact block300 n (by omega) h300
  by_cases h320 : n < 340
  · exact block320 n (by omega) h320
  by_cases h340 : n < 360
  · exact block340 n (by omega) h340
  by_cases h360 : n < 380
  · exact block360 n (by omega) h360
  by_cases h380 : n < 400
  · exact block380 n (by omega) h380
  by_cases h400 : n < 420
  · exact block400 n (by omega) h400
  by_cases h420 : n < 440
  · exact block420 n (by omega) h420
  by_cases h440 : n < 460
  · exact block440 n (by omega) h440
  by_cases h460 : n < 480
  · exact block460 n (by omega) h460
  exact block480 n (by omega) h2

theorem finite_dual (N t : ℕ) (hn : 60 ≤ N+2) (hu : N+2 < 500)
    (h3 : 3 ≤ t) (h4 : t+4 ≤ N+2) (ht : t ∉ exAt (N+2)) :
    Nonempty (UDual (N+2) (xv N (t-1)) (yv N (t-1)) (KK N (t-1) 2) (Zv N (t-1))
      (35/1000) (398/100)) := by
  have r := rows (N+2) hn hu
  rw [show N+2-2 = N by omega] at r
  exact row_sound N (by omega) _ r t h3 h4 ht

end FangHuang.Fast
