module

public import KneserGrundy.Bounds

public section

namespace KneserGrundy.Finite

theorem balanced_4_14 {n : Nat} (hl : 14 ≤ n) (hm : n ≤ 17) :
    Balanced n 4 :=
  interval (u := 4) (hi := 35) (bs :=
      [12, 17, 35])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_4 {n : Nat} (hl : 14 ≤ n) (hm : n ≤ 17) :
    Balanced n 4 := by
  exact balanced_4_14 (by omega) hm

theorem balanced_5_17 {n : Nat} (hl : 17 ≤ n) (hm : n ≤ 19) :
    Balanced n 5 :=
  interval (u := 5) (hi := 126) (bs :=
      [20, 77, 105, 126])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_5_20 {n : Nat} (hl : 20 ≤ n) (hm : n ≤ 21) :
    Balanced n 5 :=
  interval (u := 5) (hi := 126) (bs :=
      [126])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_5 {n : Nat} (hl : 17 ≤ n) (hm : n ≤ 21) :
    Balanced n 5 := by
  by_cases h19 : n ≤ 19
  · exact balanced_5_17 (by omega) h19
  exact balanced_5_20 (by omega) hm

theorem balanced_6_20 {n : Nat} (hl : 20 ≤ n) (hm : n ≤ 25) :
    Balanced n 6 :=
  interval (u := 6) (hi := 462) (bs :=
      [30, 150, 231, 462])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_6 {n : Nat} (hl : 20 ≤ n) (hm : n ≤ 25) :
    Balanced n 6 := by
  exact balanced_6_20 (by omega) hm

theorem balanced_7_22 {n : Nat} (hl : 22 ≤ n) (hm : n ≤ 23) :
    Balanced n 7 :=
  interval (u := 6) (hi := 1723) (bs :=
      [12, 42, 175, 519, 850, 1349, 1723])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_7_24 {n : Nat} (hl : 24 ≤ n) (hm : n ≤ 29) :
    Balanced n 7 :=
  interval (u := 7) (hi := 1716) (bs :=
      [115, 857, 1716])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_7 {n : Nat} (hl : 22 ≤ n) (hm : n ≤ 29) :
    Balanced n 7 := by
  by_cases h23 : n ≤ 23
  · exact balanced_7_22 (by omega) h23
  exact balanced_7_24 (by omega) hm

theorem balanced_8_25 {n : Nat} (hl : 25 ≤ n) (hm : n ≤ 25) :
    Balanced n 8 :=
  interval (u := 7) (hi := 6443) (bs :=
      [14, 60, 340, 1383, 3784, 5710, 6443])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_8_26 {n : Nat} (hl : 26 ≤ n) (hm : n ≤ 33) :
    Balanced n 8 :=
  interval (u := 8) (hi := 6435) (bs :=
      [56, 651, 2607, 3217, 5164, 6435])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_8 {n : Nat} (hl : 25 ≤ n) (hm : n ≤ 33) :
    Balanced n 8 := by
  by_cases h25 : n ≤ 25
  · exact balanced_8_25 (by omega) h25
  exact balanced_8_26 (by omega) hm

theorem balanced_9_28 {n : Nat} (hl : 28 ≤ n) (hm : n ≤ 30) :
    Balanced n 9 :=
  interval (u := 8) (hi := 24319) (bs :=
      [16, 82, 587, 2443, 7351, 12100, 19448, 24319])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_9_31 {n : Nat} (hl : 31 ≤ n) (hm : n ≤ 37) :
    Balanced n 9 :=
  interval (u := 9) (hi := 24310) (bs :=
      [682, 14371, 24310])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_9 {n : Nat} (hl : 28 ≤ n) (hm : n ≤ 37) :
    Balanced n 9 := by
  by_cases h30 : n ≤ 30
  · exact balanced_9_28 (by omega) h30
  exact balanced_9_31 (by omega) hm

theorem balanced_10_30 {n : Nat} (hl : 30 ≤ n) (hm : n ≤ 30) :
    Balanced n 10 :=
  interval (u := 8) (hi := 92483) (bs :=
      [2, 4, 12, 27, 89, 287, 967, 2418, 6348, 11990, 26464, 43191, 59715, 92483])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_10_31 {n : Nat} (hl : 31 ≤ n) (hm : n ≤ 33) :
    Balanced n 10 :=
  interval (u := 9) (hi := 92388) (bs :=
      [18, 110, 945, 4932, 18929, 49859, 82548, 92388])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_10_34 {n : Nat} (hl : 34 ≤ n) (hm : n ≤ 41) :
    Balanced n 10 :=
  interval (u := 10) (hi := 92378) (bs :=
      [1017, 36381, 92378])
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hl hm

theorem balanced_row_10 {n : Nat} (hl : 30 ≤ n) (hm : n ≤ 41) :
    Balanced n 10 := by
  by_cases h30 : n ≤ 30
  · exact balanced_10_30 (by omega) h30
  by_cases h33 : n ≤ 33
  · exact balanced_10_31 (by omega) h33
  exact balanced_10_34 (by omega) hm

end KneserGrundy.Finite
