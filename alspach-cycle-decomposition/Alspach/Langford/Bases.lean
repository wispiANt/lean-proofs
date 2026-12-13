module

public import Alspach.Langford.Basic

@[expose] public section

/-! # Base sequences, checked by the kernel

Each list gives the first positions `a d, a (d+1), …`; `check` (proved sound in `Basic`)
verifies that the `2m` ends fill the position set. Found by computer search. -/

namespace Alspach.Langford

theorem base_H_4_9 : Hooked 4 9 :=
  hooked_of_check (L := [2, 11, 8, 3, 7, 4, 9, 1, 5]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_10 : Hooked 4 10 :=
  hooked_of_check (L := [14, 1, 5, 10, 7, 3, 9, 2, 4, 8]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_13 : Hooked 4 13 :=
  hooked_of_check (L := [1, 17, 21, 12, 10, 4, 6, 3, 8, 2, 11, 9, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_14 : Hooked 4 14 :=
  hooked_of_check (L := [19, 20, 1, 2, 6, 12, 16, 4, 5, 11, 8, 3, 13, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_17 : Hooked 4 17 :=
  hooked_of_check (L := [5, 10, 27, 23, 8, 2, 19, 24, 14, 4, 18, 7, 12, 3, 13, 6, 1]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_18 : Hooked 4 18 :=
  hooked_of_check (L := [2, 27, 29, 3, 14, 24, 7, 5, 8, 18, 9, 11, 12, 13, 19, 15, 1, 4]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_21 : Hooked 4 21 :=
  hooked_of_check (L := [32, 2, 6, 34, 22, 1, 28, 5, 14, 20, 15, 8, 9, 4, 19, 24, 11, 18, 13, 17, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_22 : Hooked 4 22 :=
  hooked_of_check (L := [39, 11, 34, 2, 27, 29, 12, 31, 13, 20, 4, 6, 3, 28, 8, 5, 10, 15, 1, 14, 17, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_25 : Hooked 4 25 :=
  hooked_of_check (L := [7, 42, 30, 16, 12, 1, 33, 40, 22, 4, 32, 6, 3, 18, 26, 29, 5, 24, 27, 8, 15, 13, 2, 14, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_26 : Hooked 4 26 :=
  hooked_of_check (L := [2, 44, 40, 35, 18, 34, 1, 9, 4, 17, 39, 8, 12, 5, 29, 19, 13, 27, 10, 14, 21, 25, 15, 24, 3, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_29 : Hooked 4 29 :=
  hooked_of_check (L := [55, 7, 48, 2, 37, 34, 28, 4, 6, 11, 19, 1, 5, 40, 14, 30, 31, 25, 20, 27, 17, 22, 26, 29, 8, 10, 23, 13, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_30 : Hooked 4 30 :=
  hooked_of_check (L := [38, 54, 49, 46, 15, 3, 51, 36, 10, 5, 13, 41, 16, 17, 39, 26, 24, 9, 6, 8, 1, 33, 14, 2, 7, 19, 20, 21, 11, 4]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_33 : Hooked 4 33 :=
  hooked_of_check (L := [18, 43, 50, 2, 6, 23, 53, 1, 52, 46, 11, 21, 41, 10, 8, 39, 40, 24, 33, 44, 13, 17, 4, 35, 3, 5, 19, 7, 15, 28, 20, 16, 29]) rfl (by norm_num) (by decide +kernel)

theorem base_H_4_34 : Hooked 4 34 :=
  hooked_of_check (L := [54, 62, 4, 6, 1, 37, 56, 25, 49, 11, 29, 8, 12, 15, 21, 45, 18, 48, 41, 42, 7, 22, 33, 17, 27, 5, 30, 26, 20, 2, 19, 16, 14, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_P_4_7 : Perfect 4 7 :=
  perfect_of_check (L := [6, 4, 2, 7, 5, 3, 1]) rfl (by decide +kernel)

theorem base_P_4_11 : Perfect 4 11 :=
  perfect_of_check (L := [2, 9, 15, 11, 12, 1, 3, 5, 7, 4, 8]) rfl (by decide +kernel)

theorem base_P_4_15 : Perfect 4 15 :=
  perfect_of_check (L := [2, 8, 24, 22, 17, 7, 11, 3, 15, 10, 4, 5, 12, 9, 1]) rfl (by decide +kernel)

theorem base_P_4_19 : Perfect 4 19 :=
  perfect_of_check (L := [30, 28, 9, 7, 19, 4, 1, 20, 26, 8, 23, 2, 6, 12, 18, 16, 5, 3, 10]) rfl (by decide +kernel)

theorem base_P_4_23 : Perfect 4 23 :=
  perfect_of_check (L := [10, 1, 33, 29, 3, 32, 2, 27, 4, 7, 26, 13, 15, 18, 19, 23, 5, 24, 8, 21, 22, 9, 17]) rfl (by decide +kernel)

theorem base_P_4_27 : Perfect 4 27 :=
  perfect_of_check (L := [8, 35, 45, 43, 38, 10, 7, 26, 6, 3, 11, 39, 36, 13, 4, 14, 24, 21, 27, 9, 23, 28, 15, 2, 20, 5, 1]) rfl (by decide +kernel)

theorem base_H_5_10 : Hooked 5 10 :=
  hooked_of_check (L := [6, 4, 9, 13, 8, 2, 7, 3, 1, 5]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_11 : Hooked 5 11 :=
  hooked_of_check (L := [6, 3, 14, 12, 10, 7, 5, 1, 2, 4, 8]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_14 : Hooked 5 14 :=
  hooked_of_check (L := [24, 15, 12, 5, 2, 17, 3, 6, 10, 8, 1, 4, 9, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_15 : Hooked 5 15 :=
  hooked_of_check (L := [21, 2, 4, 16, 19, 15, 3, 5, 9, 6, 12, 7, 1, 13, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_18 : Hooked 5 18 :=
  hooked_of_check (L := [2, 24, 10, 8, 26, 4, 21, 22, 12, 5, 3, 15, 20, 11, 9, 13, 6, 1]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_19 : Hooked 5 19 :=
  hooked_of_check (L := [31, 7, 28, 10, 6, 24, 11, 9, 26, 2, 17, 3, 20, 12, 14, 5, 8, 1, 4]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_22 : Hooked 5 22 :=
  hooked_of_check (L := [10, 39, 5, 35, 31, 28, 23, 8, 19, 22, 1, 14, 9, 6, 2, 7, 4, 11, 18, 13, 17, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_23 : Hooked 5 23 :=
  hooked_of_check (L := [35, 21, 3, 1, 32, 2, 31, 33, 15, 16, 4, 8, 20, 11, 6, 18, 5, 22, 13, 23, 14, 17, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_26 : Hooked 5 26 :=
  hooked_of_check (L := [15, 47, 6, 32, 37, 38, 11, 7, 3, 21, 34, 26, 1, 23, 5, 25, 12, 28, 8, 27, 4, 10, 17, 2, 14, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_27 : Hooked 5 27 :=
  hooked_of_check (L := [46, 5, 48, 41, 9, 34, 1, 19, 10, 8, 35, 14, 28, 29, 20, 17, 21, 4, 13, 16, 2, 6, 25, 15, 24, 3, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_30 : Hooked 5 30 :=
  hooked_of_check (L := [43, 51, 14, 16, 6, 12, 38, 8, 32, 39, 2, 42, 35, 1, 40, 9, 5, 25, 27, 30, 11, 18, 7, 28, 4, 31, 10, 23, 13, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_31 : Hooked 5 31 :=
  hooked_of_check (L := [10, 55, 5, 41, 47, 53, 46, 25, 14, 18, 33, 34, 2, 6, 3, 23, 30, 7, 17, 36, 1, 16, 8, 31, 9, 28, 13, 20, 21, 11, 4]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_34 : Hooked 5 34 :=
  hooked_of_check (L := [12, 54, 51, 1, 2, 36, 19, 45, 24, 13, 48, 50, 5, 7, 40, 3, 26, 33, 39, 4, 6, 35, 14, 21, 15, 34, 38, 10, 32, 18, 8, 20, 16, 29]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_35 : Hooked 5 35 :=
  hooked_of_check (L := [1, 24, 43, 10, 4, 49, 46, 54, 8, 12, 5, 47, 51, 9, 25, 17, 2, 19, 48, 38, 15, 32, 33, 28, 35, 31, 36, 7, 22, 11, 34, 29, 16, 14, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_38 : Hooked 5 38 :=
  hooked_of_check (L := [4, 33, 57, 24, 12, 65, 59, 61, 13, 5, 62, 53, 37, 27, 36, 8, 46, 22, 2, 14, 47, 3, 41, 35, 23, 1, 43, 34, 17, 6, 7, 15, 11, 18, 10, 20, 30, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_5_39 : Hooked 5 39 :=
  hooked_of_check (L := [3, 4, 16, 62, 66, 20, 40, 67, 43, 57, 9, 34, 2, 7, 14, 32, 53, 5, 42, 48, 44, 35, 22, 11, 17, 6, 28, 45, 31, 21, 12, 37, 26, 38, 29, 1, 13, 18, 15]) rfl (by norm_num) (by decide +kernel)

theorem base_P_5_9 : Perfect 5 9 :=
  perfect_of_check (L := [6, 4, 5, 8, 9, 7, 3, 1, 2]) rfl (by decide +kernel)

theorem base_P_5_13 : Perfect 5 13 :=
  perfect_of_check (L := [18, 15, 7, 16, 2, 3, 1, 8, 4, 5, 10, 6, 9]) rfl (by decide +kernel)

theorem base_P_5_17 : Perfect 5 17 :=
  perfect_of_check (L := [12, 4, 27, 25, 15, 21, 5, 8, 1, 18, 13, 6, 2, 11, 7, 3, 9]) rfl (by decide +kernel)

theorem base_P_5_21 : Perfect 5 21 :=
  perfect_of_check (L := [17, 5, 30, 28, 4, 8, 1, 27, 2, 21, 23, 16, 24, 7, 14, 9, 19, 20, 3, 10, 6]) rfl (by decide +kernel)

theorem base_P_5_25 : Perfect 5 25 :=
  perfect_of_check (L := [1, 7, 33, 36, 32, 8, 15, 2, 9, 24, 30, 34, 20, 3, 29, 11, 25, 5, 12, 4, 17, 23, 16, 19, 10]) rfl (by decide +kernel)

theorem base_P_5_29 : Perfect 5 29 :=
  perfect_of_check (L := [12, 8, 48, 49, 20, 44, 24, 41, 37, 42, 1, 31, 13, 4, 21, 6, 2, 11, 9, 28, 18, 25, 19, 10, 5, 15, 27, 7, 3]) rfl (by decide +kernel)

theorem base_P_5_33 : Perfect 5 33 :=
  perfect_of_check (L := [19, 7, 46, 10, 8, 5, 11, 2, 16, 48, 50, 28, 47, 41, 42, 35, 39, 23, 34, 25, 33, 26, 27, 9, 3, 21, 12, 4, 30, 6, 31, 20, 1]) rfl (by decide +kernel)

theorem base_E7_7_13 : Extended 7 13 (2 * 13 - 3) :=
  extended_of_check (L := [11, 9, 3, 14, 5, 13, 2, 6, 7, 10, 4, 1, 8]) rfl (by norm_num) (by decide +kernel)

theorem base_E7_7_14 : Extended 7 14 (2 * 14 - 2) :=
  extended_of_check (L := [17, 11, 12, 4, 5, 1, 15, 6, 8, 2, 10, 7, 3, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_E7_7_15 : Extended 7 15 (2 * 15 - 2) :=
  extended_of_check (L := [22, 9, 11, 6, 2, 15, 8, 12, 4, 14, 1, 7, 5, 3, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_E7_7_16 : Extended 7 16 (2 * 16 - 3) :=
  extended_of_check (L := [24, 9, 6, 16, 7, 2, 19, 11, 13, 5, 10, 4, 1, 3, 12, 8]) rfl (by norm_num) (by decide +kernel)

theorem base_E7_7_52 : Extended 7 52 (2 * 52 - 3) :=
  extended_of_check (L := [29, 80, 89, 77, 13, 59, 21, 18, 2, 83, 58, 82, 67, 11, 28, 62, 70, 68, 25, 1, 20, 5, 8, 60, 63, 23, 45, 69, 3, 4, 44, 41, 7, 26, 12, 30, 14, 61, 51, 6, 9, 54, 15, 35, 22, 39, 42, 43, 10, 48, 19, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_E7_7_54 : Extended 7 54 (2 * 54 - 2) :=
  extended_of_check (L := [54, 5, 17, 89, 14, 81, 87, 91, 33, 39, 86, 64, 10, 1, 73, 74, 65, 18, 83, 8, 45, 28, 12, 77, 49, 38, 4, 23, 31, 68, 3, 52, 63, 19, 51, 20, 15, 6, 2, 7, 32, 27, 60, 35, 46, 24, 16, 30, 43, 22, 44, 9, 36, 11]) rfl (by norm_num) (by decide +kernel)

theorem base_E7_7_55 : Extended 7 55 (2 * 55 - 2) :=
  extended_of_check (L := [73, 92, 75, 71, 4, 27, 11, 5, 88, 21, 89, 86, 34, 18, 70, 77, 49, 6, 85, 25, 29, 79, 12, 46, 1, 65, 62, 2, 7, 54, 10, 20, 43, 26, 28, 17, 55, 57, 64, 22, 3, 13, 45, 33, 16, 8, 40, 9, 23, 31, 48, 44, 52, 14, 35]) rfl (by norm_num) (by decide +kernel)

theorem base_E7_7_56 : Extended 7 56 (2 * 56 - 3) :=
  extended_of_check (L := [95, 13, 15, 97, 3, 94, 43, 77, 38, 84, 88, 45, 73, 6, 19, 81, 11, 1, 46, 10, 30, 55, 49, 31, 4, 37, 80, 65, 58, 5, 75, 66, 8, 20, 33, 48, 9, 7, 42, 64, 54, 28, 62, 22, 16, 44, 17, 32, 27, 12, 2, 50, 39, 29, 18, 23]) rfl (by norm_num) (by decide +kernel)

theorem base_E7_7_60 : Extended 7 60 (2 * 60 - 3) :=
  extended_of_check (L := [11, 1, 74, 89, 14, 31, 101, 72, 92, 19, 13, 16, 38, 93, 15, 80, 53, 20, 56, 7, 77, 12, 90, 91, 8, 41, 75, 17, 70, 60, 26, 82, 27, 29, 65, 58, 52, 6, 4, 42, 71, 61, 67, 48, 64, 10, 2, 5, 24, 22, 54, 45, 28, 37, 23, 32, 47, 21, 3, 46]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_14 : Hooked 7 14 :=
  hooked_of_check (L := [14, 15, 2, 7, 5, 10, 13, 4, 12, 8, 3, 1, 6, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_15 : Hooked 7 15 :=
  hooked_of_check (L := [11, 14, 3, 16, 17, 1, 6, 15, 9, 5, 8, 2, 4, 7, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_18 : Hooked 7 18 :=
  hooked_of_check (L := [3, 27, 20, 5, 7, 19, 13, 14, 6, 8, 16, 4, 11, 17, 2, 12, 9, 1]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_19 : Hooked 7 19 :=
  hooked_of_check (L := [32, 7, 24, 2, 10, 18, 16, 11, 5, 19, 6, 13, 17, 8, 1, 4, 14, 3, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_22 : Hooked 7 22 :=
  hooked_of_check (L := [34, 35, 4, 27, 12, 2, 6, 15, 11, 8, 16, 21, 17, 22, 7, 18, 9, 1, 20, 5, 3, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_23 : Hooked 7 23 :=
  hooked_of_check (L := [34, 7, 11, 12, 25, 4, 1, 29, 18, 8, 30, 27, 21, 19, 23, 9, 3, 13, 17, 2, 5, 10, 6]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_26 : Hooked 7 26 :=
  hooked_of_check (L := [41, 38, 11, 35, 1, 21, 34, 10, 4, 2, 27, 14, 6, 22, 8, 28, 16, 13, 26, 5, 3, 15, 7, 23, 9, 17]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_27 : Hooked 7 27 :=
  hooked_of_check (L := [35, 44, 24, 7, 38, 1, 15, 41, 5, 34, 22, 3, 12, 25, 27, 4, 9, 6, 11, 14, 2, 18, 8, 23, 16, 19, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_30 : Hooked 7 30 :=
  hooked_of_check (L := [50, 18, 46, 51, 3, 4, 34, 25, 9, 6, 35, 23, 8, 33, 38, 10, 7, 12, 17, 19, 29, 21, 2, 28, 13, 11, 15, 20, 5, 1]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_31 : Hooked 7 31 :=
  hooked_of_check (L := [53, 8, 18, 9, 50, 2, 11, 37, 44, 32, 12, 21, 38, 6, 31, 34, 35, 4, 22, 23, 15, 5, 17, 25, 10, 13, 30, 20, 1, 7, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_34 : Hooked 7 34 :=
  hooked_of_check (L := [59, 16, 56, 15, 12, 34, 6, 50, 54, 4, 10, 39, 14, 40, 21, 30, 22, 43, 38, 32, 8, 1, 26, 31, 18, 5, 3, 28, 9, 17, 11, 13, 2, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_35 : Hooked 7 35 :=
  hooked_of_check (L := [56, 15, 52, 8, 58, 53, 41, 16, 29, 51, 11, 4, 5, 37, 47, 40, 12, 25, 6, 13, 7, 17, 19, 36, 2, 27, 10, 21, 3, 14, 9, 26, 32, 20, 1]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_38 : Hooked 7 38 :=
  hooked_of_check (L := [46, 42, 6, 20, 59, 2, 51, 4, 19, 55, 57, 47, 56, 8, 27, 40, 1, 9, 36, 11, 5, 17, 39, 43, 7, 3, 21, 10, 23, 41, 12, 31, 13, 26, 22, 25, 29, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_39 : Hooked 7 39 :=
  hooked_of_check (L := [23, 2, 35, 67, 37, 57, 8, 6, 53, 15, 59, 1, 9, 13, 58, 42, 4, 41, 25, 47, 36, 32, 22, 45, 43, 7, 29, 38, 5, 34, 12, 18, 16, 14, 11, 24, 3, 17, 26]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_42 : Hooked 7 42 :=
  hooked_of_check (L := [57, 9, 12, 16, 19, 38, 70, 58, 62, 55, 48, 4, 59, 54, 13, 18, 2, 37, 3, 56, 14, 51, 6, 43, 44, 10, 27, 29, 1, 11, 15, 31, 7, 45, 8, 39, 24, 32, 23, 20, 33, 5]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_43 : Hooked 7 43 :=
  hooked_of_check (L := [17, 70, 22, 77, 21, 8, 71, 67, 18, 58, 59, 62, 25, 55, 16, 47, 11, 3, 13, 57, 52, 14, 43, 35, 29, 36, 12, 19, 28, 5, 2, 23, 46, 26, 7, 40, 30, 10, 6, 4, 9, 1, 15]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_46 : Hooked 7 46 :=
  hooked_of_check (L := [80, 85, 77, 4, 12, 66, 70, 17, 5, 11, 46, 72, 32, 34, 67, 26, 13, 60, 25, 9, 6, 45, 40, 29, 24, 30, 49, 3, 39, 53, 38, 41, 42, 18, 15, 1, 21, 8, 2, 22, 44, 28, 16, 7, 10, 19]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_47 : Hooked 7 47 :=
  hooked_of_check (L := [7, 20, 18, 12, 21, 30, 74, 81, 23, 72, 73, 61, 67, 64, 62, 54, 29, 58, 9, 25, 53, 31, 6, 39, 40, 4, 44, 15, 56, 1, 8, 55, 46, 26, 2, 50, 5, 3, 33, 11, 16, 41, 19, 10, 24, 13, 17]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_50 : Hooked 7 50 :=
  hooked_of_check (L := [20, 86, 62, 34, 14, 42, 6, 61, 76, 79, 47, 81, 78, 8, 66, 9, 51, 69, 7, 70, 58, 17, 10, 5, 29, 24, 22, 67, 1, 13, 3, 52, 26, 43, 41, 4, 16, 48, 53, 11, 33, 2, 23, 38, 12, 37, 15, 30, 18, 21]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_51 : Hooked 7 51 :=
  hooked_of_check (L := [76, 26, 68, 81, 8, 9, 11, 70, 40, 2, 13, 4, 28, 69, 73, 58, 63, 66, 78, 67, 71, 23, 32, 3, 6, 43, 17, 65, 29, 20, 15, 1, 10, 45, 16, 54, 36, 44, 27, 14, 12, 5, 25, 42, 31, 35, 48, 46, 7, 41, 38]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_54 : Hooked 7 54 :=
  hooked_of_check (L := [102, 5, 29, 97, 77, 14, 93, 86, 17, 83, 49, 39, 61, 1, 68, 52, 82, 18, 54, 8, 64, 20, 12, 73, 63, 55, 4, 56, 25, 10, 3, 27, 31, 19, 51, 62, 15, 6, 2, 7, 28, 33, 23, 35, 45, 24, 16, 30, 43, 22, 44, 9, 36, 11]) rfl (by norm_num) (by decide +kernel)

theorem base_H_7_55 : Hooked 7 55 :=
  hooked_of_check (L := [21, 76, 17, 91, 4, 85, 67, 58, 12, 13, 62, 82, 88, 83, 39, 20, 30, 70, 73, 7, 19, 43, 66, 11, 1, 77, 75, 22, 2, 8, 55, 9, 24, 5, 61, 48, 38, 25, 59, 40, 3, 51, 16, 18, 6, 54, 34, 10, 23, 49, 36, 31, 52, 14, 35]) rfl (by norm_num) (by decide +kernel)

theorem base_P_7_13 : Perfect 7 13 :=
  perfect_of_check (L := [8, 11, 9, 4, 12, 13, 3, 10, 6, 1, 5, 2, 7]) rfl (by decide +kernel)

theorem base_P_7_17 : Perfect 7 17 :=
  perfect_of_check (L := [2, 6, 19, 16, 21, 17, 5, 13, 15, 8, 3, 7, 4, 11, 1, 12, 10]) rfl (by decide +kernel)

theorem base_P_7_21 : Perfect 7 21 :=
  perfect_of_check (L := [6, 7, 9, 28, 3, 25, 26, 8, 19, 20, 23, 17, 11, 12, 21, 2, 10, 5, 16, 1, 4]) rfl (by decide +kernel)

theorem base_P_7_25 : Perfect 7 25 :=
  perfect_of_check (L := [3, 33, 12, 39, 31, 34, 11, 16, 5, 29, 2, 18, 6, 28, 23, 15, 4, 8, 1, 9, 13, 22, 14, 17, 7]) rfl (by decide +kernel)

theorem base_P_7_29 : Perfect 7 29 :=
  perfect_of_check (L := [9, 6, 48, 43, 30, 27, 4, 36, 11, 13, 1, 28, 2, 35, 31, 22, 10, 34, 15, 23, 5, 19, 25, 8, 20, 24, 12, 3, 7]) rfl (by decide +kernel)

theorem base_P_7_33 : Perfect 7 33 :=
  perfect_of_check (L := [18, 53, 7, 38, 41, 1, 17, 40, 8, 46, 5, 42, 10, 37, 45, 9, 12, 27, 3, 39, 6, 19, 34, 14, 24, 32, 26, 2, 15, 20, 21, 11, 4]) rfl (by decide +kernel)

theorem base_P_7_37 : Perfect 7 37 :=
  perfect_of_check (L := [25, 63, 55, 58, 54, 62, 53, 33, 44, 51, 2, 8, 11, 21, 24, 5, 13, 4, 12, 9, 7, 15, 20, 1, 39, 40, 17, 18, 38, 6, 23, 10, 22, 29, 16, 14, 3]) rfl (by decide +kernel)

theorem base_P_7_41 : Perfect 7 41 :=
  perfect_of_check (L := [4, 73, 70, 2, 16, 54, 59, 23, 56, 33, 65, 1, 21, 48, 53, 30, 9, 10, 14, 17, 28, 22, 7, 46, 47, 31, 24, 26, 6, 44, 38, 29, 3, 5, 20, 35, 8, 25, 13, 18, 15]) rfl (by decide +kernel)

theorem base_P_7_45 : Perfect 7 45 :=
  perfect_of_check (L := [66, 53, 9, 2, 21, 78, 75, 10, 34, 13, 16, 58, 62, 11, 27, 1, 59, 63, 60, 41, 20, 44, 7, 56, 37, 42, 5, 6, 45, 19, 17, 14, 25, 30, 43, 35, 46, 39, 26, 4, 22, 3, 8, 15, 28]) rfl (by decide +kernel)

theorem base_P_7_49 : Perfect 7 49 :=
  perfect_of_check (L := [77, 11, 79, 76, 69, 25, 20, 15, 66, 73, 61, 4, 2, 54, 26, 8, 64, 34, 70, 1, 35, 14, 28, 45, 18, 65, 60, 16, 6, 7, 3, 56, 46, 32, 51, 13, 9, 39, 23, 17, 24, 5, 10, 48, 31, 44, 38, 36, 12]) rfl (by decide +kernel)

theorem base_E8_8_15 : Extended 8 15 (2 * 15 - 3) :=
  extended_of_check (L := [10, 12, 15, 11, 2, 4, 16, 5, 13, 6, 1, 7, 8, 3, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_E8_8_16 : Extended 8 16 (2 * 16 - 3) :=
  extended_of_check (L := [16, 14, 1, 9, 7, 15, 17, 6, 2, 13, 4, 8, 12, 5, 3, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_E8_8_17 : Extended 8 17 (2 * 17 - 4) :=
  extended_of_check (L := [27, 7, 10, 12, 9, 15, 4, 14, 3, 17, 13, 5, 6, 1, 11, 2, 8]) rfl (by norm_num) (by decide +kernel)

theorem base_E8_8_18 : Extended 8 18 (2 * 18 - 4) :=
  extended_of_check (L := [17, 7, 9, 26, 21, 14, 1, 5, 13, 18, 12, 3, 4, 2, 6, 8, 10, 11]) rfl (by norm_num) (by decide +kernel)

theorem base_E8_8_60 : Extended 8 60 (2 * 60 - 3) :=
  extended_of_check (L := [9, 23, 93, 110, 97, 24, 92, 13, 54, 66, 62, 68, 11, 91, 29, 88, 77, 15, 4, 59, 10, 5, 85, 19, 58, 14, 79, 6, 53, 20, 61, 39, 2, 73, 3, 21, 75, 71, 35, 55, 26, 69, 22, 49, 8, 52, 44, 12, 48, 25, 7, 36, 16, 46, 1, 33, 56, 43, 18, 27]) rfl (by norm_num) (by decide +kernel)

theorem base_E8_8_61 : Extended 8 61 (2 * 61 - 4) :=
  extended_of_check (L := [101, 62, 82, 79, 24, 76, 106, 49, 107, 91, 16, 94, 85, 98, 66, 4, 97, 14, 19, 15, 83, 93, 5, 7, 8, 18, 81, 13, 59, 67, 6, 41, 20, 17, 31, 25, 30, 55, 26, 28, 29, 12, 2, 33, 50, 1, 9, 10, 22, 53, 11, 57, 43, 56, 37, 23, 32, 47, 21, 3, 46]) rfl (by norm_num) (by decide +kernel)

theorem base_E8_8_62 : Extended 8 62 (2 * 62 - 4) :=
  extended_of_check (L := [104, 7, 106, 89, 3, 4, 13, 81, 102, 105, 14, 84, 40, 31, 11, 23, 6, 67, 65, 10, 82, 25, 26, 8, 53, 90, 41, 63, 44, 62, 34, 38, 5, 70, 9, 43, 64, 79, 42, 21, 47, 76, 71, 58, 61, 20, 12, 2, 18, 36, 49, 19, 59, 22, 55, 24, 50, 29, 35, 48, 1, 28]) rfl (by norm_num) (by decide +kernel)

theorem base_E8_8_65 : Extended 8 65 (2 * 65 - 4) :=
  extended_of_check (L := [19, 113, 98, 119, 14, 92, 11, 24, 20, 70, 75, 16, 107, 7, 106, 8, 72, 95, 47, 22, 13, 33, 29, 81, 57, 10, 46, 50, 12, 53, 17, 82, 63, 77, 83, 1, 58, 84, 68, 76, 4, 67, 38, 64, 9, 51, 40, 5, 18, 54, 21, 65, 71, 56, 37, 34, 2, 45, 3, 42, 23, 32, 30, 15, 6]) rfl (by norm_num) (by decide +kernel)

theorem base_E8_8_66 : Extended 8 66 (2 * 66 - 4) :=
  extended_of_check (L := [111, 17, 95, 31, 24, 1, 13, 116, 19, 71, 112, 72, 45, 2, 8, 102, 70, 9, 97, 93, 5, 104, 68, 28, 25, 85, 20, 4, 44, 6, 37, 51, 66, 41, 73, 83, 55, 77, 78, 29, 48, 61, 67, 18, 12, 10, 38, 46, 52, 3, 74, 50, 47, 53, 22, 40, 49, 56, 21, 62, 32, 58, 11, 15, 7, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_17 : Hooked 8 17 :=
  hooked_of_check (L := [18, 20, 2, 14, 16, 8, 3, 4, 11, 6, 15, 5, 10, 1, 13, 9, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_18 : Hooked 8 18 :=
  hooked_of_check (L := [23, 5, 6, 17, 8, 21, 18, 15, 9, 2, 11, 3, 7, 12, 4, 1, 13, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_21 : Hooked 8 21 :=
  hooked_of_check (L := [2, 4, 27, 23, 9, 26, 8, 20, 14, 11, 18, 5, 12, 19, 3, 15, 7, 16, 17, 6, 1]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_22 : Hooked 8 22 :=
  hooked_of_check (L := [11, 36, 8, 9, 3, 27, 25, 22, 12, 21, 14, 23, 6, 13, 2, 7, 17, 10, 5, 16, 1, 4]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_25 : Hooked 8 25 :=
  hooked_of_check (L := [29, 40, 6, 9, 18, 11, 33, 36, 25, 2, 5, 27, 14, 7, 22, 8, 21, 1, 12, 15, 4, 10, 13, 17, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_26 : Hooked 8 26 :=
  hooked_of_check (L := [2, 41, 25, 28, 1, 3, 29, 33, 22, 4, 24, 18, 12, 5, 8, 11, 27, 6, 20, 9, 19, 15, 23, 14, 17, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_29 : Hooked 8 29 :=
  hooked_of_check (L := [23, 47, 40, 48, 26, 33, 11, 2, 35, 1, 4, 5, 21, 6, 32, 7, 10, 12, 16, 28, 29, 15, 13, 8, 20, 3, 19, 14, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_30 : Hooked 8 30 :=
  hooked_of_check (L := [10, 50, 9, 29, 49, 1, 42, 13, 27, 5, 33, 4, 25, 17, 30, 31, 11, 32, 15, 21, 8, 26, 16, 6, 2, 20, 24, 12, 3, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_33 : Hooked 8 33 :=
  hooked_of_check (L := [1, 6, 45, 46, 20, 50, 8, 16, 14, 48, 49, 21, 39, 33, 38, 4, 12, 17, 18, 26, 7, 5, 11, 25, 19, 29, 24, 2, 28, 10, 23, 13, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_34 : Hooked 8 34 :=
  hooked_of_check (L := [57, 16, 49, 6, 20, 9, 7, 8, 39, 44, 12, 18, 40, 48, 34, 1, 29, 41, 26, 27, 14, 38, 33, 31, 3, 13, 2, 15, 28, 10, 5, 19, 11, 4]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_37 : Hooked 8 37 :=
  hooked_of_check (L := [63, 52, 4, 57, 5, 21, 9, 55, 10, 39, 25, 48, 31, 12, 44, 22, 40, 3, 27, 11, 47, 1, 6, 18, 37, 32, 7, 15, 24, 35, 8, 19, 2, 13, 20, 16, 29]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_38 : Hooked 8 38 :=
  hooked_of_check (L := [11, 60, 34, 53, 31, 5, 12, 47, 4, 7, 50, 51, 8, 33, 52, 2, 41, 15, 49, 9, 27, 10, 42, 6, 45, 13, 23, 32, 30, 1, 35, 17, 21, 22, 29, 16, 14, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_41 : Hooked 8 41 :=
  hooked_of_check (L := [13, 15, 71, 62, 29, 59, 60, 43, 52, 1, 19, 61, 56, 25, 33, 11, 7, 54, 23, 9, 14, 3, 53, 47, 35, 6, 4, 40, 8, 28, 10, 12, 17, 22, 27, 2, 26, 5, 20, 30, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_42 : Hooked 8 42 :=
  hooked_of_check (L := [75, 2, 61, 14, 16, 38, 20, 57, 24, 4, 58, 50, 59, 12, 7, 54, 32, 53, 5, 10, 35, 19, 52, 49, 42, 22, 9, 30, 3, 36, 8, 6, 41, 44, 26, 27, 23, 17, 1, 13, 18, 15]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_45 : Hooked 8 45 :=
  hooked_of_check (L := [71, 78, 13, 17, 70, 5, 60, 76, 50, 68, 7, 19, 63, 22, 29, 58, 24, 8, 39, 10, 26, 30, 15, 57, 14, 34, 55, 6, 4, 32, 35, 47, 12, 36, 42, 1, 20, 11, 16, 2, 27, 31, 3, 21, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_46 : Hooked 8 46 :=
  hooked_of_check (L := [74, 9, 11, 78, 72, 55, 5, 65, 17, 14, 7, 20, 16, 37, 40, 6, 10, 51, 44, 66, 32, 57, 12, 30, 45, 50, 41, 56, 2, 27, 49, 24, 48, 13, 43, 47, 35, 1, 23, 26, 4, 22, 3, 8, 15, 28]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_49 : Hooked 8 49 :=
  hooked_of_check (L := [76, 57, 5, 31, 1, 23, 12, 82, 83, 74, 9, 43, 8, 11, 72, 38, 53, 4, 39, 59, 41, 56, 3, 21, 64, 7, 37, 45, 54, 18, 49, 19, 6, 48, 50, 35, 51, 2, 14, 20, 22, 44, 25, 30, 16, 10, 34, 24, 17]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_50 : Hooked 8 50 :=
  hooked_of_check (L := [64, 62, 1, 19, 5, 77, 18, 22, 75, 4, 6, 80, 67, 2, 59, 63, 10, 43, 14, 47, 25, 27, 65, 48, 3, 61, 20, 7, 60, 39, 50, 16, 45, 41, 28, 46, 8, 13, 51, 26, 9, 29, 33, 15, 49, 31, 44, 38, 36, 12]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_53 : Hooked 8 53 :=
  hooked_of_check (L := [27, 79, 1, 82, 75, 23, 7, 10, 14, 9, 73, 80, 48, 56, 81, 71, 65, 67, 15, 5, 6, 33, 66, 39, 18, 31, 12, 2, 38, 61, 22, 3, 43, 44, 17, 57, 8, 45, 51, 54, 24, 20, 13, 53, 55, 49, 4, 40, 28, 29, 47, 19, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_54 : Hooked 8 54 :=
  hooked_of_check (L := [45, 5, 48, 98, 3, 6, 92, 8, 22, 90, 7, 11, 59, 16, 62, 68, 80, 44, 77, 67, 43, 64, 70, 29, 18, 9, 12, 47, 65, 17, 2, 49, 55, 61, 32, 33, 13, 52, 26, 31, 41, 56, 1, 36, 34, 20, 21, 28, 10, 24, 27, 4, 39, 35]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_57 : Hooked 8 57 :=
  hooked_of_check (L := [7, 4, 84, 1, 100, 27, 57, 93, 20, 86, 10, 92, 78, 35, 24, 74, 83, 41, 26, 16, 54, 73, 59, 3, 19, 9, 76, 33, 77, 48, 63, 70, 29, 38, 64, 22, 11, 30, 14, 25, 2, 47, 17, 37, 6, 8, 45, 49, 39, 5, 32, 21, 31, 44, 53, 18, 23]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_58 : Hooked 8 58 :=
  hooked_of_check (L := [88, 94, 6, 101, 9, 22, 15, 17, 75, 76, 99, 14, 25, 2, 70, 55, 83, 80, 74, 11, 81, 20, 43, 26, 53, 19, 5, 71, 41, 27, 10, 40, 68, 31, 44, 59, 69, 37, 12, 4, 42, 18, 54, 46, 62, 13, 56, 8, 28, 3, 7, 30, 1, 34, 36, 24, 47, 50]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_61 : Hooked 8 61 :=
  hooked_of_check (L := [107, 83, 95, 7, 108, 6, 77, 103, 85, 104, 12, 97, 93, 14, 88, 45, 5, 48, 41, 4, 78, 28, 20, 8, 66, 43, 24, 25, 17, 72, 81, 40, 34, 61, 13, 16, 36, 44, 38, 15, 27, 22, 2, 49, 42, 1, 9, 10, 26, 33, 11, 64, 51, 56, 37, 23, 32, 47, 21, 3, 46]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_62 : Hooked 8 62 :=
  hooked_of_check (L := [96, 7, 58, 99, 3, 4, 13, 98, 26, 88, 14, 44, 80, 95, 11, 86, 6, 18, 23, 10, 75, 73, 78, 8, 60, 46, 20, 21, 34, 52, 53, 72, 5, 41, 9, 77, 81, 40, 61, 71, 19, 74, 62, 25, 38, 31, 12, 2, 65, 36, 64, 47, 59, 22, 55, 24, 50, 29, 35, 48, 1, 28]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_65 : Hooked 8 65 :=
  hooked_of_check (L := [87, 106, 121, 10, 12, 71, 111, 2, 96, 22, 49, 66, 20, 14, 104, 94, 81, 19, 1, 41, 75, 98, 72, 33, 13, 90, 28, 26, 82, 18, 8, 11, 80, 52, 5, 79, 9, 31, 70, 7, 60, 25, 38, 48, 58, 36, 29, 4, 73, 57, 34, 65, 37, 16, 51, 56, 43, 63, 3, 42, 23, 32, 30, 15, 6]) rfl (by norm_num) (by decide +kernel)

theorem base_H_8_66 : Hooked 8 66 :=
  hooked_of_check (L := [110, 33, 98, 44, 12, 1, 97, 115, 117, 30, 76, 20, 101, 2, 19, 80, 22, 95, 93, 4, 36, 73, 38, 75, 72, 66, 37, 5, 13, 6, 78, 26, 8, 18, 84, 53, 85, 9, 63, 77, 83, 25, 17, 56, 10, 70, 28, 35, 69, 3, 34, 29, 45, 52, 50, 51, 27, 57, 21, 61, 32, 58, 11, 15, 7, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_P_8_15 : Perfect 8 15 :=
  perfect_of_check (L := [9, 12, 14, 15, 10, 5, 2, 13, 3, 6, 11, 1, 7, 4, 8]) rfl (by decide +kernel)

theorem base_P_8_19 : Perfect 8 19 :=
  perfect_of_check (L := [3, 23, 7, 8, 21, 22, 6, 13, 15, 12, 18, 5, 10, 4, 16, 14, 2, 9, 1]) rfl (by decide +kernel)

theorem base_P_8_23 : Perfect 8 23 :=
  perfect_of_check (L := [7, 5, 35, 8, 31, 26, 24, 12, 20, 13, 23, 6, 17, 1, 11, 21, 4, 9, 16, 2, 18, 3, 10]) rfl (by decide +kernel)

theorem base_P_8_27 : Perfect 8 27 :=
  perfect_of_check (L := [39, 43, 10, 5, 14, 2, 34, 31, 11, 24, 3, 30, 25, 29, 18, 12, 13, 19, 6, 1, 8, 4, 23, 7, 22, 9, 17]) rfl (by decide +kernel)

theorem base_P_8_31 : Perfect 8 31 :=
  perfect_of_check (L := [46, 51, 6, 10, 36, 14, 8, 3, 7, 2, 17, 25, 32, 28, 33, 24, 38, 34, 31, 26, 12, 29, 11, 30, 13, 4, 9, 15, 20, 5, 1]) rfl (by decide +kernel)

theorem base_P_8_35 : Perfect 8 35 :=
  perfect_of_check (L := [59, 12, 44, 13, 4, 56, 46, 8, 10, 53, 45, 6, 17, 19, 20, 38, 28, 22, 36, 31, 5, 35, 27, 3, 9, 18, 14, 30, 32, 29, 1, 11, 15, 2, 7]) rfl (by decide +kernel)

theorem base_P_8_39 : Perfect 8 39 :=
  perfect_of_check (L := [65, 14, 39, 48, 12, 57, 1, 3, 5, 51, 9, 53, 41, 34, 56, 40, 11, 6, 50, 19, 38, 4, 17, 36, 26, 10, 20, 7, 28, 8, 22, 13, 37, 30, 2, 32, 25, 29, 16]) rfl (by decide +kernel)

theorem base_P_8_43 : Perfect 8 43 :=
  perfect_of_check (L := [17, 67, 65, 74, 1, 37, 63, 16, 3, 64, 61, 52, 10, 6, 51, 36, 48, 44, 8, 14, 28, 11, 24, 29, 15, 2, 4, 22, 26, 9, 42, 45, 18, 12, 7, 43, 39, 21, 32, 23, 20, 33, 5]) rfl (by decide +kernel)

theorem base_P_8_47 : Perfect 8 47 :=
  perfect_of_check (L := [23, 18, 83, 70, 12, 64, 22, 76, 13, 72, 14, 60, 74, 5, 21, 17, 66, 37, 35, 48, 41, 58, 55, 53, 20, 6, 8, 47, 56, 34, 30, 15, 25, 3, 9, 45, 2, 4, 11, 33, 38, 1, 28, 16, 7, 10, 19]) rfl (by decide +kernel)

theorem base_P_8_51 : Perfect 8 51 :=
  perfect_of_check (L := [81, 78, 85, 80, 64, 14, 11, 31, 10, 77, 34, 1, 9, 72, 47, 22, 13, 57, 66, 28, 8, 59, 43, 4, 7, 51, 67, 3, 32, 5, 33, 24, 58, 56, 19, 40, 16, 17, 54, 6, 2, 41, 49, 23, 44, 12, 48, 15, 30, 18, 21]) rfl (by decide +kernel)

theorem base_P_8_55 : Perfect 8 55 :=
  perfect_of_check (L := [87, 19, 92, 7, 56, 93, 39, 86, 6, 81, 20, 21, 90, 51, 1, 84, 46, 4, 62, 8, 80, 76, 61, 58, 15, 33, 31, 48, 14, 5, 25, 2, 54, 34, 10, 12, 60, 26, 32, 17, 37, 30, 49, 45, 57, 24, 13, 27, 3, 43, 16, 44, 9, 36, 11]) rfl (by decide +kernel)

theorem base_P_8_59 : Perfect 8 59 :=
  perfect_of_check (L := [14, 76, 63, 107, 18, 4, 10, 99, 70, 94, 11, 89, 51, 81, 28, 19, 88, 2, 91, 69, 75, 9, 74, 21, 8, 33, 34, 6, 31, 25, 16, 56, 3, 49, 35, 72, 48, 55, 59, 36, 12, 64, 7, 46, 32, 45, 39, 61, 53, 1, 20, 23, 5, 26, 44, 47, 37, 15, 13]) rfl (by decide +kernel)

theorem base_H_15_30 : Hooked 15 30 :=
  hooked_of_check (L := [23, 20, 24, 17, 31, 22, 19, 26, 34, 5, 8, 6, 1, 27, 30, 9, 18, 15, 4, 11, 21, 25, 7, 13, 14, 12, 2, 16, 3, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_31 : Hooked 15 31 :=
  hooked_of_check (L := [15, 23, 17, 24, 25, 1, 19, 16, 29, 9, 31, 35, 32, 13, 26, 28, 22, 4, 14, 12, 2, 27, 20, 7, 11, 3, 8, 18, 5, 10, 6]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_34 : Hooked 15 34 :=
  hooked_of_check (L := [10, 46, 38, 11, 30, 28, 37, 39, 12, 36, 16, 19, 26, 4, 14, 3, 13, 2, 18, 23, 5, 31, 27, 21, 15, 7, 1, 8, 20, 22, 24, 6, 9, 17]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_35 : Hooked 15 35 :=
  hooked_of_check (L := [38, 13, 39, 25, 36, 24, 9, 23, 37, 8, 46, 42, 1, 20, 2, 34, 21, 3, 7, 17, 27, 33, 4, 16, 11, 26, 6, 15, 22, 5, 18, 12, 14, 19, 10]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_38 : Hooked 15 38 :=
  hooked_of_check (L := [46, 8, 9, 51, 18, 12, 6, 21, 39, 44, 52, 28, 23, 31, 34, 11, 35, 17, 38, 14, 30, 4, 36, 19, 3, 7, 33, 13, 2, 16, 22, 29, 25, 10, 15, 20, 5, 1]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_39 : Hooked 15 39 :=
  hooked_of_check (L := [28, 5, 60, 39, 10, 14, 49, 33, 9, 26, 6, 48, 37, 41, 42, 16, 4, 15, 18, 11, 38, 36, 17, 24, 40, 25, 12, 2, 20, 23, 30, 22, 19, 13, 27, 8, 1, 7, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_42 : Hooked 15 42 :=
  hooked_of_check (L := [4, 61, 9, 48, 8, 51, 58, 12, 14, 35, 43, 20, 45, 24, 36, 23, 29, 49, 47, 21, 6, 3, 33, 16, 5, 10, 1, 40, 13, 30, 17, 32, 38, 28, 18, 25, 22, 31, 11, 15, 2, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_43 : Hooked 15 43 :=
  hooked_of_check (L := [12, 25, 64, 5, 65, 53, 24, 28, 13, 30, 60, 49, 39, 7, 11, 48, 2, 14, 18, 38, 22, 47, 37, 42, 43, 31, 3, 10, 34, 26, 16, 21, 9, 15, 19, 29, 4, 17, 6, 8, 32, 20, 1]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_46 : Hooked 15 46 :=
  hooked_of_check (L := [4, 49, 60, 2, 70, 3, 22, 58, 62, 55, 21, 28, 7, 50, 45, 31, 17, 52, 5, 39, 12, 1, 32, 18, 25, 13, 41, 15, 40, 42, 6, 26, 24, 27, 44, 9, 30, 35, 10, 14, 36, 11, 33, 8, 29, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_47 : Hooked 15 47 :=
  hooked_of_check (L := [71, 76, 47, 54, 19, 68, 16, 9, 10, 18, 44, 59, 62, 7, 34, 23, 5, 49, 15, 12, 4, 29, 58, 45, 43, 27, 52, 28, 41, 30, 21, 11, 3, 13, 6, 1, 40, 8, 25, 2, 20, 24, 22, 32, 14, 17, 26]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_50 : Hooked 15 50 :=
  hooked_of_check (L := [13, 64, 73, 12, 67, 22, 32, 4, 6, 77, 21, 1, 52, 19, 58, 48, 62, 9, 51, 61, 63, 36, 39, 50, 15, 31, 18, 7, 38, 16, 11, 43, 45, 35, 17, 25, 23, 3, 44, 37, 2, 14, 8, 10, 40, 34, 24, 20, 33, 5]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_51 : Hooked 15 51 :=
  hooked_of_check (L := [16, 17, 78, 3, 55, 18, 66, 10, 63, 22, 2, 77, 34, 11, 69, 24, 36, 13, 40, 59, 53, 56, 60, 14, 19, 41, 35, 48, 57, 5, 6, 37, 42, 23, 47, 44, 50, 30, 26, 8, 20, 43, 28, 12, 25, 4, 7, 29, 9, 1, 15]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_54 : Hooked 15 54 :=
  hooked_of_check (L := [94, 70, 40, 81, 7, 16, 74, 2, 32, 44, 46, 13, 3, 35, 4, 22, 75, 9, 12, 64, 49, 67, 1, 23, 62, 50, 56, 54, 29, 47, 15, 59, 42, 31, 17, 8, 34, 48, 51, 53, 37, 20, 21, 25, 43, 5, 27, 11, 6, 18, 28, 14, 10, 19]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_55 : Hooked 15 55 :=
  hooked_of_check (L := [14, 74, 9, 39, 2, 7, 66, 78, 62, 58, 70, 16, 53, 77, 1, 5, 33, 40, 4, 49, 34, 18, 6, 68, 12, 67, 60, 56, 65, 31, 10, 47, 50, 41, 3, 59, 20, 11, 8, 25, 44, 46, 19, 15, 45, 36, 23, 32, 48, 28, 38, 22, 24, 13, 17]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_58 : Hooked 15 58 :=
  hooked_of_check (L := [33, 91, 14, 19, 75, 83, 78, 32, 3, 88, 71, 35, 9, 57, 16, 79, 11, 81, 65, 6, 23, 2, 7, 28, 53, 55, 43, 63, 27, 20, 69, 4, 59, 24, 68, 10, 39, 49, 51, 56, 25, 46, 29, 15, 52, 17, 1, 5, 34, 12, 22, 8, 41, 47, 13, 30, 18, 21]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_59 : Hooked 15 59 :=
  hooked_of_check (L := [88, 33, 83, 4, 93, 82, 8, 18, 19, 12, 5, 72, 92, 6, 80, 13, 70, 64, 26, 16, 60, 58, 44, 47, 45, 77, 14, 66, 28, 24, 61, 23, 15, 39, 25, 57, 35, 52, 3, 37, 10, 17, 48, 21, 51, 54, 2, 53, 27, 11, 32, 1, 9, 31, 20, 46, 7, 41, 38]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_62 : Hooked 15 62 :=
  hooked_of_check (L := [7, 4, 19, 71, 2, 92, 102, 6, 31, 95, 53, 65, 23, 17, 70, 9, 56, 68, 10, 83, 32, 12, 51, 82, 18, 76, 77, 42, 58, 8, 16, 40, 59, 37, 44, 63, 60, 69, 62, 1, 25, 47, 15, 64, 66, 14, 29, 11, 33, 46, 49, 13, 41, 26, 38, 34, 27, 3, 24, 35, 30, 5]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_63 : Hooked 15 63 :=
  hooked_of_check (L := [107, 97, 30, 100, 20, 99, 102, 69, 101, 42, 15, 7, 21, 10, 88, 65, 27, 93, 72, 3, 76, 28, 44, 77, 57, 63, 5, 32, 67, 24, 59, 16, 45, 41, 6, 34, 9, 1, 22, 31, 18, 50, 23, 25, 2, 11, 17, 54, 51, 56, 43, 4, 19, 26, 29, 12, 8, 49, 36, 13, 52, 14, 35]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_66 : Hooked 15 66 :=
  hooked_of_check (L := [43, 97, 12, 22, 92, 107, 27, 17, 100, 85, 31, 25, 104, 91, 5, 88, 1, 36, 24, 28, 30, 81, 61, 14, 67, 76, 9, 21, 83, 84, 45, 55, 23, 11, 26, 72, 78, 69, 77, 79, 53, 46, 3, 41, 66, 4, 44, 33, 49, 7, 38, 54, 19, 6, 18, 10, 2, 42, 16, 8, 35, 20, 47, 37, 15, 13]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_67 : Hooked 15 67 :=
  hooked_of_check (L := [2, 95, 86, 15, 81, 72, 75, 3, 35, 97, 22, 28, 105, 11, 83, 4, 14, 85, 37, 9, 38, 74, 13, 89, 68, 84, 94, 7, 1, 21, 6, 87, 41, 31, 42, 32, 71, 5, 60, 23, 63, 64, 10, 48, 19, 56, 69, 66, 46, 16, 61, 53, 62, 8, 30, 55, 52, 59, 20, 40, 29, 26, 24, 12, 36, 18, 27]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_70 : Hooked 15 70 :=
  hooked_of_check (L := [16, 87, 99, 93, 96, 13, 24, 21, 18, 27, 104, 88, 29, 7, 26, 98, 89, 30, 1, 100, 92, 101, 95, 11, 58, 12, 68, 19, 38, 74, 8, 71, 22, 59, 17, 80, 84, 25, 20, 72, 5, 83, 48, 64, 65, 78, 15, 44, 28, 67, 37, 4, 23, 57, 6, 9, 39, 40, 46, 47, 10, 32, 36, 63, 3, 14, 42, 54, 50, 2]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_71 : Hooked 15 71 :=
  hooked_of_check (L := [113, 35, 99, 111, 115, 26, 106, 80, 100, 9, 94, 1, 110, 39, 68, 18, 5, 52, 16, 98, 21, 95, 101, 17, 73, 19, 83, 11, 31, 63, 20, 47, 24, 10, 28, 4, 34, 88, 50, 79, 86, 13, 3, 72, 62, 32, 44, 25, 12, 14, 57, 15, 29, 8, 22, 66, 37, 45, 70, 61, 64, 38, 43, 40, 30, 2, 23, 7, 42, 6, 41]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_74 : Hooked 15 74 :=
  hooked_of_check (L := [90, 127, 38, 27, 4, 21, 126, 71, 16, 110, 10, 7, 29, 111, 109, 114, 20, 42, 103, 46, 107, 86, 63, 5, 67, 101, 36, 87, 75, 34, 83, 2, 37, 60, 3, 11, 82, 47, 96, 66, 24, 9, 19, 88, 22, 64, 30, 32, 62, 73, 54, 6, 50, 1, 44, 53, 59, 68, 12, 57, 70, 13, 58, 17, 25, 18, 40, 15, 49, 8, 31, 26, 28, 14]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_75 : Hooked 15 75 :=
  hooked_of_check (L := [22, 120, 36, 11, 121, 109, 110, 26, 94, 114, 91, 4, 32, 98, 106, 3, 39, 17, 111, 88, 6, 54, 50, 85, 80, 16, 23, 18, 96, 35, 103, 21, 100, 65, 14, 5, 83, 34, 74, 61, 27, 1, 92, 44, 46, 15, 38, 42, 69, 31, 7, 71, 51, 77, 9, 58, 2, 25, 8, 10, 76, 13, 66, 68, 45, 62, 12, 19, 24, 28, 40, 47, 43, 20, 52]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_78 : Hooked 15 78 :=
  hooked_of_check (L := [121, 88, 115, 2, 3, 6, 24, 133, 13, 52, 61, 116, 46, 92, 40, 51, 98, 122, 8, 110, 28, 113, 19, 12, 33, 101, 111, 5, 114, 9, 89, 82, 10, 97, 91, 15, 17, 67, 95, 29, 62, 31, 55, 60, 66, 34, 32, 23, 21, 79, 58, 37, 80, 59, 70, 38, 35, 78, 4, 1, 71, 54, 30, 27, 74, 16, 18, 44, 7, 25, 39, 14, 64, 49, 42, 48, 11, 43]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_79 : Hooked 15 79 :=
  hooked_of_check (L := [133, 143, 123, 134, 18, 19, 76, 16, 60, 3, 119, 125, 127, 1, 100, 116, 111, 106, 20, 10, 56, 103, 11, 66, 62, 7, 68, 108, 72, 93, 57, 5, 40, 21, 58, 13, 28, 43, 12, 32, 34, 74, 2, 41, 54, 75, 33, 22, 15, 50, 88, 52, 64, 77, 23, 71, 25, 85, 8, 6, 49, 45, 55, 4, 26, 42, 9, 67, 73, 14, 70, 61, 30, 24, 31, 46, 35, 36, 17]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_82 : Hooked 15 82 :=
  hooked_of_check (L := [60, 7, 122, 11, 125, 128, 134, 37, 8, 97, 41, 14, 100, 104, 19, 115, 3, 103, 118, 95, 1, 16, 119, 47, 78, 10, 79, 27, 24, 45, 114, 17, 116, 90, 57, 81, 21, 25, 107, 4, 110, 74, 84, 94, 12, 2, 88, 39, 49, 76, 18, 32, 20, 56, 42, 26, 38, 82, 35, 6, 30, 86, 22, 55, 13, 33, 61, 44, 64, 9, 73, 5, 15, 65, 68, 46, 70, 51, 53, 43, 28, 54]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_83 : Hooked 15 83 :=
  hooked_of_check (L := [39, 126, 129, 23, 15, 141, 119, 108, 22, 38, 68, 110, 30, 116, 104, 49, 132, 40, 89, 125, 112, 92, 24, 4, 96, 27, 123, 1, 20, 6, 111, 99, 8, 5, 25, 70, 83, 106, 65, 28, 98, 13, 7, 19, 101, 91, 78, 105, 52, 33, 29, 36, 47, 35, 88, 11, 14, 18, 2, 12, 9, 73, 66, 76, 48, 37, 26, 80, 17, 3, 10, 51, 44, 21, 32, 58, 59, 46, 31, 71, 60, 56, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_86 : Hooked 15 86 :=
  hooked_of_check (L := [30, 3, 58, 150, 141, 86, 1, 147, 126, 7, 146, 36, 137, 42, 107, 20, 123, 87, 5, 132, 76, 121, 44, 29, 69, 40, 93, 128, 49, 2, 113, 127, 97, 114, 112, 27, 33, 79, 65, 68, 4, 103, 53, 15, 104, 14, 78, 10, 39, 71, 34, 54, 98, 23, 13, 24, 12, 95, 28, 11, 21, 41, 32, 47, 9, 63, 8, 18, 57, 6, 66, 43, 55, 17, 26, 48, 61, 64, 37, 51, 60, 52, 56, 35, 25, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_87 : Hooked 15 87 :=
  hooked_of_check (L := [23, 139, 126, 1, 141, 12, 5, 125, 33, 111, 41, 123, 40, 52, 28, 116, 3, 37, 10, 120, 137, 131, 136, 75, 130, 8, 44, 76, 29, 51, 4, 104, 101, 25, 91, 109, 13, 47, 105, 14, 42, 63, 96, 103, 112, 84, 71, 60, 65, 98, 27, 24, 89, 61, 31, 11, 93, 36, 21, 53, 2, 30, 6, 9, 55, 86, 7, 39, 50, 54, 78, 79, 15, 82, 35, 20, 16, 59, 22, 58, 62, 46, 17, 70, 18, 45, 74]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_90 : Hooked 15 90 :=
  hooked_of_check (L := [161, 2, 126, 152, 44, 38, 19, 33, 122, 8, 95, 3, 7, 22, 113, 105, 20, 35, 14, 76, 17, 114, 112, 10, 53, 111, 136, 127, 91, 128, 21, 94, 119, 73, 124, 28, 9, 45, 36, 99, 86, 13, 4, 123, 39, 107, 23, 25, 75, 54, 6, 96, 72, 11, 102, 74, 77, 88, 101, 43, 82, 103, 16, 90, 27, 57, 49, 81, 64, 31, 80, 30, 68, 70, 42, 85, 41, 12, 15, 65, 83, 37, 59, 56, 1, 46, 24, 62, 26, 5]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_91 : Hooked 15 91 :=
  hooked_of_check (L := [126, 96, 115, 110, 36, 117, 18, 131, 145, 6, 7, 11, 45, 10, 42, 148, 140, 134, 86, 147, 19, 27, 138, 5, 81, 26, 133, 17, 8, 108, 76, 130, 20, 2, 13, 73, 24, 12, 97, 109, 102, 99, 103, 33, 118, 83, 28, 31, 88, 80, 35, 4, 106, 56, 92, 41, 3, 29, 52, 40, 9, 14, 95, 87, 15, 25, 58, 98, 46, 85, 82, 21, 49, 47, 53, 68, 22, 78, 34, 65, 69, 60, 57, 48, 23, 16, 61, 77, 1, 79, 44]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_94 : Hooked 15 94 :=
  hooked_of_check (L := [11, 9, 168, 162, 121, 60, 41, 149, 108, 63, 57, 18, 16, 7, 155, 146, 96, 150, 20, 152, 66, 34, 83, 145, 142, 124, 33, 39, 6, 8, 134, 23, 17, 59, 104, 125, 24, 122, 98, 85, 1, 88, 130, 109, 54, 77, 30, 97, 15, 3, 105, 37, 93, 50, 89, 45, 92, 84, 116, 2, 94, 10, 95, 65, 68, 22, 38, 46, 29, 73, 14, 28, 79, 90, 21, 51, 47, 31, 40, 42, 5, 36, 32, 13, 55, 48, 72, 4, 58, 61, 12, 71, 19, 27]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_95 : Hooked 15 95 :=
  hooked_of_check (L := [30, 144, 29, 107, 14, 38, 36, 128, 8, 145, 26, 110, 140, 20, 142, 155, 148, 134, 22, 124, 7, 32, 23, 6, 17, 143, 147, 34, 98, 3, 61, 83, 39, 138, 35, 43, 88, 81, 109, 120, 19, 16, 89, 79, 11, 113, 4, 49, 115, 40, 62, 121, 101, 27, 63, 105, 85, 119, 91, 75, 102, 54, 37, 53, 18, 71, 103, 90, 69, 24, 2, 77, 67, 92, 10, 28, 5, 73, 66, 41, 94, 80, 15, 25, 1, 82, 52, 59, 78, 12, 21, 64, 50, 9, 13]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_98 : Hooked 15 98 :=
  hooked_of_check (L := [149, 17, 2, 160, 6, 43, 76, 131, 22, 165, 21, 143, 71, 145, 141, 103, 148, 82, 9, 50, 155, 138, 18, 124, 20, 96, 52, 38, 11, 26, 49, 1, 36, 8, 110, 122, 146, 23, 132, 86, 111, 4, 72, 29, 68, 77, 119, 3, 28, 130, 117, 125, 35, 5, 78, 15, 115, 121, 32, 89, 81, 108, 39, 57, 41, 112, 90, 24, 40, 99, 67, 95, 101, 12, 79, 44, 16, 62, 58, 10, 31, 13, 53, 30, 88, 61, 66, 74, 92, 14, 37, 7, 51, 69, 48, 34, 64, 27]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_99 : Hooked 15 99 :=
  hooked_of_check (L := [147, 141, 23, 18, 47, 149, 22, 12, 5, 25, 13, 1, 8, 54, 166, 161, 14, 61, 48, 148, 115, 158, 143, 6, 112, 125, 33, 155, 3, 83, 63, 70, 4, 130, 19, 110, 88, 85, 89, 21, 131, 30, 120, 29, 55, 42, 111, 11, 104, 69, 56, 109, 97, 58, 124, 119, 128, 57, 17, 71, 101, 62, 96, 76, 92, 107, 72, 31, 91, 10, 37, 20, 59, 80, 103, 50, 53, 98, 95, 65, 41, 100, 2, 7, 64, 32, 84, 15, 78, 52, 79, 77, 16, 26, 9, 60, 24, 67, 39]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_102 : Hooked 15 102 :=
  hooked_of_check (L := [54, 110, 176, 164, 183, 12, 16, 108, 166, 155, 18, 27, 30, 11, 156, 15, 42, 154, 158, 135, 80, 161, 35, 99, 107, 8, 84, 19, 70, 124, 142, 101, 36, 150, 152, 88, 13, 24, 120, 106, 31, 6, 55, 134, 98, 14, 116, 109, 4, 136, 28, 29, 111, 60, 10, 22, 104, 9, 41, 49, 7, 68, 63, 118, 105, 51, 89, 117, 20, 121, 2, 102, 40, 71, 1, 91, 5, 75, 50, 59, 56, 26, 3, 21, 33, 65, 94, 78, 46, 44, 34, 97, 38, 66, 85, 23, 52, 17, 77, 58, 47, 25]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_103 : Hooked 15 103 :=
  hooked_of_check (L := [28, 158, 177, 175, 30, 140, 42, 181, 36, 20, 29, 25, 23, 24, 115, 68, 152, 130, 12, 166, 99, 37, 2, 163, 168, 109, 14, 125, 128, 17, 35, 19, 1, 156, 116, 120, 97, 107, 82, 91, 9, 108, 133, 4, 95, 72, 90, 110, 136, 74, 11, 34, 22, 3, 6, 126, 60, 101, 33, 104, 38, 77, 66, 5, 112, 96, 105, 123, 56, 58, 117, 69, 93, 81, 57, 31, 46, 10, 18, 88, 32, 7, 21, 16, 86, 92, 94, 27, 47, 85, 79, 13, 40, 53, 15, 78, 87, 67, 84, 8, 26, 41, 70]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_106 : Hooked 15 106 :=
  hooked_of_check (L := [189, 32, 168, 124, 3, 171, 159, 13, 187, 116, 182, 160, 23, 174, 39, 49, 28, 11, 128, 91, 176, 114, 25, 15, 67, 166, 121, 55, 155, 46, 163, 5, 19, 86, 47, 147, 130, 24, 131, 111, 144, 27, 148, 135, 61, 42, 44, 151, 82, 119, 74, 41, 31, 88, 6, 103, 14, 38, 16, 34, 115, 57, 1, 2, 117, 58, 72, 127, 81, 8, 56, 9, 101, 87, 54, 33, 45, 17, 64, 10, 77, 30, 70, 20, 71, 69, 94, 99, 100, 18, 7, 52, 93, 29, 4, 84, 21, 65, 36, 40, 37, 63, 12, 60, 73, 26]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_107 : Hooked 15 107 :=
  hooked_of_check (L := [89, 97, 189, 187, 46, 1, 85, 30, 28, 7, 168, 184, 177, 4, 170, 173, 164, 111, 12, 166, 161, 27, 160, 20, 141, 154, 69, 24, 78, 148, 146, 18, 37, 59, 98, 136, 100, 15, 9, 6, 152, 36, 133, 76, 72, 56, 137, 47, 139, 94, 8, 135, 118, 23, 10, 11, 96, 40, 29, 34, 80, 14, 101, 105, 49, 132, 68, 99, 86, 54, 74, 44, 38, 88, 53, 123, 124, 82, 2, 33, 22, 48, 17, 77, 41, 19, 71, 61, 26, 16, 83, 50, 75, 103, 70, 55, 39, 3, 13, 57, 42, 93, 5, 35, 43, 25, 87]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_110 : Hooked 15 110 :=
  hooked_of_check (L := [197, 24, 35, 187, 171, 8, 180, 33, 169, 88, 39, 59, 168, 1, 106, 143, 19, 38, 58, 162, 184, 115, 17, 9, 56, 141, 57, 160, 76, 21, 161, 120, 128, 150, 164, 117, 10, 134, 20, 156, 136, 67, 89, 13, 86, 37, 142, 138, 109, 14, 129, 92, 63, 131, 11, 26, 105, 113, 148, 27, 25, 5, 2, 69, 139, 83, 12, 22, 4, 127, 72, 36, 23, 45, 32, 126, 46, 48, 124, 60, 75, 6, 82, 16, 108, 7, 15, 30, 41, 111, 99, 43, 18, 74, 84, 49, 103, 77, 42, 94, 3, 62, 66, 34, 90, 68, 44, 31, 51, 53]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_111 : Hooked 15 111 :=
  hooked_of_check (L := [45, 200, 51, 48, 134, 184, 191, 27, 163, 182, 180, 26, 193, 63, 156, 14, 9, 137, 24, 154, 20, 129, 6, 4, 131, 21, 13, 98, 74, 64, 97, 1, 119, 162, 172, 173, 147, 155, 59, 8, 120, 102, 157, 19, 122, 127, 46, 115, 88, 72, 144, 23, 16, 35, 37, 22, 28, 76, 138, 105, 143, 2, 33, 125, 70, 5, 86, 53, 67, 118, 15, 104, 41, 80, 82, 34, 126, 3, 90, 39, 65, 101, 81, 18, 93, 30, 10, 87, 71, 109, 94, 113, 7, 56, 12, 31, 50, 11, 32, 25, 17, 36, 29, 58, 96, 75, 38, 79, 73, 84, 69]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_114 : Hooked 15 114 :=
  hooked_of_check (L := [22, 148, 52, 178, 17, 175, 160, 11, 147, 39, 165, 151, 20, 38, 16, 74, 10, 29, 141, 152, 57, 185, 3, 138, 49, 44, 132, 64, 97, 135, 168, 2, 13, 169, 150, 154, 25, 155, 163, 172, 1, 137, 5, 103, 14, 167, 157, 43, 129, 95, 12, 153, 8, 121, 31, 53, 71, 90, 6, 134, 34, 15, 50, 24, 70, 59, 131, 98, 42, 30, 81, 120, 58, 136, 93, 32, 19, 23, 51, 108, 35, 133, 94, 112, 27, 46, 113, 26, 55, 107, 83, 18, 116, 9, 85, 99, 7, 86, 87, 111, 4, 68, 54, 65, 82, 67, 101, 21, 80, 96, 72, 89, 78, 28]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_115 : Hooked 15 115 :=
  hooked_of_check (L := [183, 202, 18, 173, 25, 179, 53, 12, 40, 176, 80, 167, 161, 187, 31, 182, 42, 5, 175, 55, 41, 171, 28, 20, 78, 156, 11, 57, 163, 84, 43, 45, 178, 174, 143, 170, 86, 157, 168, 147, 97, 160, 62, 13, 138, 94, 49, 10, 32, 165, 148, 50, 67, 22, 14, 120, 155, 145, 68, 56, 136, 77, 118, 36, 79, 92, 70, 121, 101, 47, 48, 29, 26, 139, 4, 6, 9, 102, 135, 87, 30, 8, 108, 106, 51, 24, 61, 38, 66, 81, 54, 23, 112, 1, 2, 16, 33, 15, 64, 75, 17, 7, 69, 46, 3, 103, 59, 27, 19, 107, 21, 98, 39, 82, 85]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_118 : Hooked 15 118 :=
  hooked_of_check (L := [171, 191, 14, 196, 199, 190, 187, 181, 73, 209, 113, 123, 5, 22, 86, 37, 167, 30, 16, 182, 24, 38, 56, 102, 65, 116, 41, 10, 183, 53, 168, 101, 13, 172, 6, 21, 25, 179, 58, 26, 36, 169, 9, 164, 146, 39, 114, 159, 47, 155, 100, 12, 17, 161, 135, 11, 103, 106, 120, 158, 77, 126, 134, 75, 118, 27, 44, 1, 129, 139, 72, 94, 137, 7, 128, 46, 51, 145, 70, 15, 89, 45, 34, 90, 23, 48, 133, 98, 63, 40, 68, 18, 87, 19, 3, 85, 117, 42, 79, 121, 28, 35, 2, 88, 108, 57, 64, 54, 92, 8, 105, 4, 43, 61, 33, 20, 29, 69]) rfl (by norm_num) (by decide +kernel)

theorem base_H_15_119 : Hooked 15 119 :=
  hooked_of_check (L := [181, 89, 22, 170, 150, 187, 132, 182, 193, 53, 60, 14, 51, 15, 4, 6, 95, 202, 30, 161, 142, 1, 42, 70, 194, 29, 167, 46, 23, 50, 11, 21, 124, 17, 172, 180, 163, 48, 175, 156, 164, 147, 166, 24, 5, 162, 112, 25, 28, 19, 135, 143, 146, 90, 168, 49, 81, 2, 145, 116, 32, 144, 41, 55, 44, 96, 97, 58, 72, 45, 141, 20, 73, 137, 122, 101, 13, 109, 138, 121, 102, 52, 34, 12, 99, 136, 134, 47, 76, 26, 54, 8, 98, 7, 75, 117, 16, 27, 61, 71, 84, 9, 3, 10, 113, 86, 68, 35, 31, 59, 92, 103, 38, 111, 57, 62, 93, 80, 18]) rfl (by norm_num) (by decide +kernel)

theorem base_P_15_29 : Perfect 15 29 :=
  perfect_of_check (L := [27, 25, 22, 12, 21, 15, 29, 9, 26, 13, 23, 10, 6, 28, 3, 8, 24, 2, 19, 20, 11, 17, 14, 7, 5, 18, 16, 1, 4]) rfl (by decide +kernel)

theorem base_P_15_33 : Perfect 15 33 :=
  perfect_of_check (L := [19, 8, 26, 37, 3, 28, 18, 10, 29, 36, 33, 31, 38, 14, 6, 11, 20, 12, 23, 30, 5, 13, 25, 15, 27, 21, 9, 4, 16, 1, 2, 17, 7]) rfl (by decide +kernel)

theorem base_P_15_37 : Perfect 15 37 :=
  perfect_of_check (L := [24, 44, 8, 10, 46, 11, 17, 13, 43, 6, 22, 41, 42, 34, 4, 27, 21, 40, 18, 36, 14, 37, 26, 16, 29, 19, 15, 32, 2, 20, 5, 9, 1, 23, 12, 3, 7]) rfl (by decide +kernel)

theorem base_P_15_41 : Perfect 15 41 :=
  perfect_of_check (L := [10, 16, 18, 5, 54, 43, 19, 49, 55, 38, 9, 42, 50, 48, 24, 7, 8, 28, 47, 27, 21, 22, 33, 36, 6, 12, 41, 2, 26, 13, 1, 29, 17, 3, 30, 31, 15, 20, 14, 11, 4]) rfl (by decide +kernel)

theorem base_P_15_45 : Perfect 15 45 :=
  perfect_of_check (L := [13, 61, 69, 5, 10, 68, 6, 30, 56, 51, 24, 47, 33, 25, 11, 18, 58, 35, 38, 31, 9, 45, 2, 8, 37, 19, 43, 41, 7, 20, 12, 34, 16, 42, 36, 4, 15, 22, 17, 1, 32, 26, 21, 14, 3]) rfl (by decide +kernel)

theorem base_P_15_49 : Perfect 15 49 :=
  perfect_of_check (L := [45, 82, 73, 69, 33, 23, 29, 25, 63, 6, 12, 57, 5, 68, 2, 4, 40, 59, 39, 61, 54, 19, 42, 3, 10, 16, 7, 22, 51, 44, 20, 21, 11, 27, 28, 35, 46, 1, 9, 38, 26, 14, 36, 8, 17, 24, 13, 18, 15]) rfl (by decide +kernel)

theorem base_P_15_53 : Perfect 15 53 :=
  perfect_of_check (L := [75, 32, 74, 21, 17, 73, 14, 83, 4, 62, 16, 18, 38, 1, 50, 25, 71, 24, 67, 8, 19, 60, 3, 61, 49, 63, 43, 5, 34, 53, 31, 20, 45, 46, 57, 51, 7, 52, 11, 33, 30, 12, 2, 22, 23, 9, 37, 10, 26, 6, 13, 15, 28]) rfl (by decide +kernel)

theorem base_P_15_57 : Perfect 15 57 :=
  perfect_of_check (L := [1, 23, 82, 78, 84, 85, 10, 33, 81, 8, 76, 17, 73, 69, 57, 18, 29, 70, 62, 27, 75, 5, 9, 30, 52, 58, 4, 22, 24, 6, 11, 26, 47, 3, 14, 40, 20, 35, 21, 59, 37, 53, 54, 7, 34, 19, 28, 15, 25, 2, 49, 42, 13, 44, 38, 36, 12]) rfl (by decide +kernel)

theorem base_P_15_61 : Perfect 15 61 :=
  perfect_of_check (L := [10, 85, 102, 6, 33, 69, 26, 7, 72, 97, 12, 18, 16, 86, 76, 82, 23, 74, 17, 70, 46, 9, 78, 3, 57, 13, 21, 51, 73, 59, 42, 34, 36, 15, 19, 40, 58, 55, 64, 38, 11, 5, 65, 30, 49, 60, 14, 56, 48, 20, 2, 28, 31, 32, 22, 1, 8, 27, 4, 39, 35]) rfl (by decide +kernel)

theorem base_P_15_65 : Perfect 15 65 :=
  perfect_of_check (L := [75, 104, 15, 3, 10, 102, 97, 35, 2, 67, 49, 30, 80, 100, 85, 14, 9, 11, 54, 17, 86, 83, 18, 7, 59, 76, 23, 52, 65, 27, 79, 69, 6, 63, 77, 16, 62, 78, 28, 34, 48, 37, 1, 31, 46, 13, 38, 8, 60, 4, 19, 61, 5, 41, 26, 12, 39, 20, 33, 22, 42, 36, 24, 47, 50]) rfl (by decide +kernel)

theorem base_P_15_69 : Perfect 15 69 :=
  perfect_of_check (L := [21, 84, 90, 114, 116, 103, 101, 112, 94, 13, 56, 3, 42, 6, 98, 11, 9, 19, 30, 12, 25, 72, 50, 14, 97, 88, 27, 96, 61, 22, 86, 33, 58, 78, 24, 59, 31, 43, 4, 20, 65, 54, 49, 18, 5, 15, 32, 71, 62, 38, 2, 23, 70, 45, 8, 10, 53, 47, 26, 17, 55, 16, 44, 7, 39, 35, 48, 1, 28]) rfl (by decide +kernel)

theorem base_P_15_73 : Perfect 15 73 :=
  perfect_of_check (L := [18, 22, 14, 25, 118, 24, 36, 100, 3, 4, 108, 32, 10, 12, 6, 80, 85, 65, 39, 98, 19, 78, 91, 104, 105, 15, 61, 84, 96, 86, 90, 48, 68, 34, 92, 20, 50, 79, 60, 75, 62, 8, 66, 30, 17, 29, 77, 1, 46, 5, 47, 53, 73, 56, 42, 51, 74, 9, 52, 13, 71, 67, 59, 21, 41, 27, 2, 45, 23, 11, 49, 7, 16]) rfl (by decide +kernel)

theorem base_P_15_77 : Perfect 15 77 :=
  perfect_of_check (L := [120, 109, 24, 129, 17, 96, 107, 101, 57, 112, 113, 45, 103, 3, 8, 12, 28, 82, 6, 108, 32, 110, 19, 25, 16, 111, 7, 106, 84, 18, 60, 20, 14, 51, 43, 65, 47, 2, 40, 22, 23, 81, 74, 46, 94, 90, 34, 26, 69, 9, 5, 77, 85, 86, 72, 79, 50, 30, 10, 1, 64, 13, 68, 44, 21, 11, 52, 15, 4, 33, 49, 58, 53, 38, 35, 29, 27]) rfl (by decide +kernel)

theorem base_P_15_81 : Perfect 15 81 :=
  perfect_of_check (L := [21, 18, 133, 138, 130, 137, 33, 129, 30, 80, 15, 17, 20, 82, 56, 132, 27, 112, 32, 74, 72, 105, 63, 3, 114, 120, 10, 117, 35, 75, 91, 52, 23, 113, 24, 14, 83, 103, 99, 89, 13, 6, 61, 19, 38, 46, 84, 5, 59, 22, 81, 88, 26, 90, 71, 55, 8, 44, 66, 37, 1, 39, 50, 69, 49, 16, 45, 12, 4, 25, 57, 9, 48, 60, 42, 2, 11, 29, 31, 7, 28]) rfl (by decide +kernel)

theorem base_P_15_85 : Perfect 15 85 :=
  perfect_of_check (L := [26, 32, 19, 10, 142, 117, 113, 146, 29, 34, 8, 124, 11, 90, 110, 98, 105, 71, 24, 122, 21, 129, 16, 25, 1, 119, 13, 27, 4, 6, 67, 18, 100, 35, 77, 75, 115, 22, 78, 73, 17, 88, 51, 93, 37, 80, 91, 59, 43, 45, 104, 2, 86, 94, 79, 87, 89, 61, 97, 42, 66, 62, 81, 76, 84, 5, 39, 20, 12, 65, 82, 49, 14, 44, 3, 55, 23, 7, 30, 70, 60, 15, 46, 9, 31]) rfl (by decide +kernel)

theorem base_P_15_89 : Perfect 15 89 :=
  perfect_of_check (L := [146, 101, 127, 151, 32, 139, 15, 149, 26, 141, 108, 106, 8, 119, 95, 126, 54, 123, 92, 130, 34, 1, 115, 104, 44, 57, 41, 10, 24, 14, 25, 56, 17, 50, 22, 12, 99, 9, 113, 5, 21, 121, 3, 7, 13, 116, 29, 110, 112, 114, 31, 77, 33, 63, 20, 11, 87, 91, 30, 93, 73, 18, 28, 42, 74, 4, 48, 75, 45, 78, 53, 2, 86, 23, 46, 80, 27, 68, 16, 43, 79, 38, 39, 47, 55, 40, 6, 66, 19]) rfl (by decide +kernel)

theorem base_P_15_93 : Perfect 15 93 :=
  perfect_of_check (L := [162, 8, 17, 142, 159, 42, 146, 22, 13, 79, 21, 106, 145, 11, 128, 28, 138, 147, 14, 139, 15, 115, 77, 38, 109, 26, 16, 119, 69, 141, 105, 124, 31, 4, 133, 72, 51, 88, 101, 67, 27, 29, 108, 71, 1, 63, 55, 94, 2, 53, 30, 23, 3, 5, 111, 98, 92, 80, 61, 90, 18, 99, 54, 59, 41, 33, 19, 9, 83, 74, 96, 40, 10, 37, 64, 86, 45, 35, 56, 49, 12, 75, 7, 20, 87, 84, 43, 81, 32, 6, 25, 68, 48]) rfl (by decide +kernel)

theorem base_P_15_97 : Perfect 15 97 :=
  perfect_of_check (L := [175, 4, 162, 96, 23, 21, 22, 145, 32, 165, 102, 27, 97, 67, 79, 109, 29, 91, 154, 116, 131, 155, 144, 87, 34, 6, 13, 51, 1, 3, 12, 146, 136, 26, 100, 83, 24, 117, 16, 14, 86, 10, 106, 7, 126, 99, 110, 2, 8, 130, 111, 112, 18, 52, 101, 58, 61, 9, 78, 119, 15, 80, 84, 104, 105, 88, 76, 70, 94, 89, 37, 35, 31, 25, 49, 17, 62, 11, 5, 92, 77, 19, 45, 39, 30, 48, 33, 56, 40, 36, 59, 82, 28, 72, 38, 50, 63]) rfl (by decide +kernel)

theorem base_P_15_101 : Perfect 15 101 :=
  perfect_of_check (L := [160, 155, 180, 170, 159, 42, 50, 157, 142, 36, 30, 151, 10, 156, 79, 152, 136, 3, 1, 54, 158, 128, 32, 138, 27, 13, 52, 81, 5, 118, 102, 28, 45, 98, 47, 113, 33, 89, 19, 49, 25, 20, 7, 68, 124, 57, 140, 11, 91, 40, 131, 12, 105, 101, 26, 130, 4, 120, 112, 121, 127, 38, 17, 65, 119, 2, 29, 15, 61, 107, 109, 43, 100, 46, 77, 58, 59, 14, 6, 21, 86, 39, 56, 70, 90, 16, 85, 9, 22, 41, 44, 67, 83, 31, 23, 51, 63, 87, 24, 8, 18]) rfl (by decide +kernel)

theorem base_P_15_105 : Perfect 15 105 :=
  perfect_of_check (L := [10, 71, 91, 47, 16, 165, 159, 27, 144, 109, 162, 19, 57, 142, 173, 11, 28, 20, 9, 172, 102, 17, 154, 12, 121, 135, 149, 147, 3, 60, 112, 39, 34, 7, 14, 129, 101, 126, 143, 64, 146, 24, 1, 150, 138, 134, 120, 15, 23, 107, 140, 62, 29, 21, 13, 98, 44, 94, 6, 48, 123, 37, 54, 105, 76, 68, 93, 8, 78, 92, 31, 38, 69, 75, 36, 114, 119, 117, 43, 51, 97, 73, 33, 5, 100, 95, 106, 56, 61, 99, 72, 26, 4, 2, 18, 83, 30, 88, 40, 74, 67, 70, 22, 66, 32]) rfl (by decide +kernel)

theorem base_P_15_109 : Perfect 15 109 :=
  perfect_of_check (L := [46, 6, 34, 21, 152, 91, 143, 159, 147, 148, 168, 31, 188, 12, 24, 38, 18, 50, 169, 142, 60, 16, 7, 178, 165, 145, 121, 166, 155, 146, 62, 37, 156, 158, 138, 15, 98, 11, 14, 73, 70, 105, 33, 154, 137, 41, 47, 135, 76, 2, 58, 84, 133, 112, 88, 114, 9, 13, 55, 26, 4, 28, 1, 113, 27, 119, 136, 129, 35, 5, 8, 115, 86, 87, 116, 54, 43, 30, 102, 92, 25, 36, 77, 69, 32, 17, 109, 75, 23, 56, 48, 103, 3, 71, 42, 20, 81, 29, 94, 10, 99, 97, 72, 45, 64, 74, 19, 96, 59]) rfl (by decide +kernel)

theorem base_P_15_113 : Perfect 15 113 :=
  perfect_of_check (L := [174, 15, 192, 119, 73, 37, 194, 173, 26, 152, 60, 28, 191, 72, 27, 120, 21, 170, 179, 25, 58, 75, 11, 163, 169, 171, 182, 96, 12, 178, 36, 147, 167, 30, 168, 40, 46, 19, 144, 13, 148, 66, 127, 129, 121, 20, 99, 134, 43, 6, 38, 29, 159, 153, 86, 62, 149, 84, 16, 24, 141, 34, 69, 108, 128, 118, 124, 23, 94, 126, 32, 1, 4, 125, 130, 76, 63, 41, 68, 42, 104, 47, 65, 44, 8, 88, 64, 33, 9, 102, 53, 79, 83, 7, 74, 3, 5, 2, 10, 17, 109, 35, 22, 39, 45, 61, 51, 82, 77, 101, 50, 14, 18]) rfl (by decide +kernel)

theorem base_H_16_33 : Hooked 16 33 :=
  hooked_of_check (L := [27, 23, 38, 22, 25, 12, 20, 36, 31, 1, 13, 5, 29, 24, 7, 34, 28, 2, 16, 14, 10, 30, 6, 19, 8, 11, 21, 4, 18, 9, 15, 17, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_34 : Hooked 16 34 :=
  hooked_of_check (L := [32, 46, 21, 15, 5, 12, 29, 31, 18, 35, 27, 37, 13, 14, 8, 28, 4, 11, 6, 23, 19, 20, 24, 30, 10, 26, 3, 9, 22, 16, 1, 2, 17, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_37 : Hooked 16 37 :=
  hooked_of_check (L := [31, 36, 22, 24, 5, 30, 12, 45, 32, 33, 3, 44, 39, 46, 8, 42, 27, 2, 15, 20, 1, 4, 10, 18, 23, 11, 28, 17, 6, 21, 26, 7, 16, 13, 19, 14, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_38 : Hooked 16 38 :=
  hooked_of_check (L := [2, 21, 51, 48, 20, 25, 30, 39, 13, 22, 6, 26, 49, 14, 15, 27, 4, 31, 41, 33, 35, 5, 19, 11, 34, 29, 24, 1, 28, 16, 8, 9, 17, 10, 23, 12, 3, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_41 : Hooked 16 41 :=
  hooked_of_check (L := [65, 47, 62, 51, 43, 8, 11, 18, 26, 20, 27, 44, 14, 2, 28, 4, 37, 19, 23, 5, 24, 9, 10, 15, 38, 36, 32, 12, 39, 34, 30, 25, 1, 17, 6, 16, 21, 22, 7, 13, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_42 : Hooked 16 42 :=
  hooked_of_check (L := [51, 13, 53, 17, 40, 49, 61, 34, 11, 8, 6, 27, 50, 45, 12, 16, 9, 46, 4, 28, 23, 21, 1, 43, 37, 44, 10, 29, 18, 24, 2, 19, 25, 31, 15, 5, 3, 22, 14, 26, 20, 7]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_45 : Hooked 16 45 :=
  hooked_of_check (L := [9, 70, 65, 1, 48, 55, 45, 8, 35, 49, 13, 44, 15, 17, 22, 47, 26, 21, 50, 3, 36, 4, 2, 18, 51, 23, 19, 34, 42, 11, 7, 32, 33, 24, 30, 37, 14, 10, 28, 5, 6, 12, 27, 16, 29]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_46 : Hooked 16 46 :=
  hooked_of_check (L := [65, 10, 70, 60, 8, 2, 71, 31, 19, 48, 29, 51, 22, 40, 38, 11, 45, 25, 5, 24, 13, 53, 6, 7, 16, 35, 41, 18, 47, 30, 36, 20, 4, 37, 12, 15, 33, 34, 9, 17, 1, 32, 26, 21, 14, 3]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_49 : Hooked 16 49 :=
  hooked_of_check (L := [8, 40, 70, 78, 62, 53, 13, 25, 72, 4, 45, 1, 5, 18, 60, 52, 14, 31, 50, 56, 51, 39, 6, 19, 41, 20, 12, 22, 11, 34, 3, 38, 21, 26, 9, 15, 43, 36, 23, 37, 17, 42, 10, 27, 7, 2, 32, 30, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_50 : Hooked 16 50 :=
  hooked_of_check (L := [65, 79, 2, 25, 72, 6, 66, 5, 51, 64, 19, 26, 69, 30, 37, 31, 16, 23, 1, 38, 10, 40, 57, 39, 58, 11, 49, 42, 17, 9, 14, 3, 7, 34, 21, 33, 22, 41, 47, 32, 43, 36, 12, 4, 8, 29, 24, 13, 18, 15]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_53 : Hooked 16 53 :=
  hooked_of_check (L := [33, 83, 87, 24, 19, 82, 70, 13, 2, 76, 28, 59, 18, 67, 31, 62, 75, 4, 35, 56, 14, 10, 22, 25, 12, 40, 15, 51, 34, 20, 53, 27, 32, 17, 48, 38, 3, 5, 41, 42, 29, 11, 44, 45, 30, 23, 1, 16, 8, 6, 7, 21, 9]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_54 : Hooked 16 54 :=
  hooked_of_check (L := [76, 79, 2, 70, 9, 18, 31, 86, 40, 73, 10, 11, 17, 74, 58, 35, 22, 67, 59, 52, 27, 5, 47, 30, 37, 16, 7, 8, 62, 3, 14, 43, 56, 32, 55, 50, 19, 46, 21, 23, 12, 4, 24, 25, 34, 41, 33, 44, 1, 26, 6, 13, 15, 28]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_57 : Hooked 16 57 :=
  hooked_of_check (L := [52, 79, 92, 80, 55, 6, 19, 84, 7, 4, 87, 37, 73, 15, 85, 74, 8, 36, 43, 46, 22, 51, 12, 26, 71, 20, 18, 33, 34, 67, 3, 35, 5, 54, 48, 11, 56, 13, 9, 47, 1, 2, 14, 45, 10, 25, 38, 30, 42, 32, 28, 16, 23, 21, 39, 24, 17]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_58 : Hooked 16 58 :=
  hooked_of_check (L := [25, 6, 83, 88, 15, 32, 8, 72, 89, 87, 60, 10, 76, 19, 17, 66, 1, 22, 34, 71, 56, 63, 58, 54, 21, 28, 49, 59, 2, 70, 29, 64, 3, 45, 7, 52, 27, 31, 24, 43, 18, 5, 9, 40, 20, 4, 11, 14, 26, 16, 39, 50, 42, 13, 44, 38, 36, 12]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_61 : Hooked 16 61 :=
  hooked_of_check (L := [25, 11, 87, 24, 88, 95, 91, 14, 69, 86, 18, 3, 70, 51, 53, 5, 1, 79, 73, 15, 74, 63, 21, 9, 64, 49, 20, 42, 2, 32, 71, 31, 58, 17, 7, 45, 13, 22, 60, 26, 12, 27, 39, 61, 55, 38, 56, 4, 8, 54, 23, 34, 35, 40, 6, 52, 10, 29, 47, 19, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_62 : Hooked 16 62 :=
  hooked_of_check (L := [15, 16, 86, 100, 21, 9, 92, 17, 28, 63, 6, 56, 46, 94, 95, 5, 45, 87, 25, 20, 53, 73, 80, 37, 7, 3, 71, 18, 65, 23, 57, 60, 48, 62, 66, 70, 54, 49, 13, 42, 29, 34, 50, 58, 38, 8, 43, 1, 11, 19, 12, 14, 22, 24, 2, 51, 10, 26, 27, 4, 39, 35]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_65 : Hooked 16 65 :=
  hooked_of_check (L := [113, 16, 94, 95, 81, 30, 89, 37, 100, 83, 99, 35, 98, 12, 79, 15, 10, 69, 25, 93, 20, 11, 67, 76, 66, 36, 1, 4, 38, 13, 3, 26, 24, 61, 7, 45, 34, 21, 68, 64, 28, 14, 27, 32, 63, 29, 54, 2, 6, 39, 22, 8, 19, 52, 50, 9, 55, 5, 44, 17, 31, 40, 53, 18, 23]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_66 : Hooked 16 66 :=
  hooked_of_check (L := [9, 12, 10, 99, 85, 6, 91, 14, 93, 26, 107, 88, 97, 23, 38, 53, 98, 61, 74, 4, 92, 42, 8, 67, 30, 41, 59, 57, 5, 44, 2, 19, 78, 60, 62, 71, 64, 43, 11, 20, 17, 63, 22, 31, 35, 15, 7, 18, 55, 58, 21, 16, 56, 33, 40, 1, 32, 13, 3, 54, 45, 34, 36, 24, 47, 50]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_69 : Hooked 16 69 :=
  hooked_of_check (L := [121, 78, 30, 107, 97, 104, 111, 22, 96, 24, 12, 31, 9, 13, 59, 83, 81, 29, 84, 16, 28, 15, 94, 71, 82, 88, 2, 25, 54, 79, 63, 53, 7, 85, 23, 40, 5, 14, 6, 76, 18, 70, 35, 80, 17, 4, 10, 56, 11, 43, 33, 34, 1, 66, 36, 19, 20, 50, 41, 61, 26, 39, 27, 8, 32, 47, 21, 3, 46]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_70 : Hooked 16 70 :=
  hooked_of_check (L := [17, 101, 109, 13, 14, 90, 9, 24, 95, 112, 99, 18, 40, 27, 98, 105, 43, 91, 96, 11, 74, 84, 51, 100, 22, 67, 80, 38, 10, 41, 20, 29, 93, 8, 3, 21, 25, 61, 50, 71, 60, 12, 49, 6, 23, 36, 30, 52, 42, 73, 37, 15, 2, 19, 64, 58, 63, 5, 59, 4, 26, 55, 16, 44, 7, 39, 35, 48, 1, 28]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_73 : Hooked 16 73 :=
  hooked_of_check (L := [41, 14, 106, 34, 20, 113, 13, 22, 25, 97, 18, 11, 19, 107, 82, 98, 16, 77, 9, 33, 80, 5, 26, 99, 101, 85, 83, 84, 96, 76, 29, 32, 63, 90, 12, 10, 4, 66, 39, 60, 67, 78, 86, 58, 71, 81, 46, 70, 50, 23, 54, 37, 1, 59, 21, 24, 2, 72, 73, 55, 27, 28, 65, 30, 52, 8, 36, 17, 3, 7, 51, 15, 6]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_74 : Hooked 16 74 :=
  hooked_of_check (L := [27, 22, 98, 32, 24, 15, 111, 6, 13, 31, 9, 112, 87, 34, 90, 109, 75, 91, 4, 5, 106, 81, 33, 80, 86, 47, 103, 14, 25, 10, 64, 76, 96, 19, 99, 42, 94, 77, 8, 92, 28, 45, 21, 66, 18, 73, 70, 65, 50, 52, 17, 46, 67, 58, 61, 72, 2, 48, 30, 26, 53, 12, 60, 3, 20, 41, 59, 54, 1, 23, 11, 49, 7, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_77 : Hooked 16 77 :=
  hooked_of_check (L := [38, 106, 116, 119, 109, 18, 30, 32, 124, 108, 78, 100, 19, 11, 113, 25, 4, 28, 105, 90, 110, 112, 35, 83, 62, 2, 51, 22, 41, 87, 94, 27, 33, 95, 20, 17, 76, 99, 3, 42, 7, 96, 6, 91, 29, 5, 13, 14, 71, 15, 49, 31, 69, 86, 37, 8, 10, 48, 46, 9, 50, 53, 67, 72, 12, 60, 21, 59, 34, 16, 45, 1, 23, 58, 24, 26, 44]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_78 : Hooked 16 78 :=
  hooked_of_check (L := [123, 88, 23, 133, 125, 40, 118, 99, 127, 119, 10, 108, 85, 54, 104, 112, 7, 30, 114, 16, 102, 8, 17, 98, 56, 52, 22, 48, 15, 1, 11, 26, 33, 80, 67, 60, 103, 21, 70, 13, 19, 20, 43, 94, 12, 18, 87, 69, 42, 89, 31, 90, 24, 2, 14, 44, 37, 3, 4, 25, 65, 5, 32, 28, 6, 50, 34, 47, 66, 62, 9, 49, 58, 53, 38, 35, 29, 27]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_81 : Hooked 16 81 :=
  hooked_of_check (L := [133, 115, 8, 121, 102, 24, 32, 124, 112, 135, 113, 118, 9, 127, 38, 16, 93, 105, 28, 128, 74, 22, 4, 27, 55, 3, 41, 86, 87, 7, 109, 17, 1, 50, 15, 29, 46, 90, 2, 30, 35, 69, 34, 89, 43, 76, 13, 14, 18, 39, 48, 94, 51, 73, 81, 70, 58, 11, 33, 31, 78, 67, 10, 71, 79, 53, 19, 40, 36, 12, 72, 21, 23, 57, 6, 61, 25, 60, 63, 5, 20]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_82 : Hooked 16 82 :=
  hooked_of_check (L := [8, 84, 117, 30, 127, 36, 112, 23, 19, 137, 118, 13, 53, 38, 116, 109, 3, 4, 44, 128, 34, 102, 18, 20, 68, 69, 12, 105, 107, 96, 2, 111, 15, 1, 93, 64, 9, 85, 41, 74, 89, 22, 91, 21, 99, 16, 60, 97, 90, 87, 17, 33, 62, 25, 51, 27, 52, 58, 45, 39, 10, 65, 72, 82, 76, 55, 71, 5, 73, 47, 6, 26, 32, 66, 75, 42, 14, 11, 29, 31, 7, 28]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_85 : Hooked 16 85 :=
  hooked_of_check (L := [39, 123, 5, 115, 15, 41, 114, 30, 16, 105, 117, 4, 19, 127, 101, 133, 54, 112, 118, 73, 45, 113, 110, 120, 18, 85, 9, 20, 38, 96, 24, 3, 121, 22, 33, 27, 99, 72, 12, 21, 8, 90, 88, 95, 102, 26, 103, 14, 36, 106, 97, 1, 7, 60, 10, 84, 32, 65, 48, 93, 43, 67, 89, 49, 11, 17, 29, 74, 25, 52, 6, 79, 28, 46, 34, 69, 2, 56, 13, 37, 57, 42, 44, 59, 61]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_86 : Hooked 16 86 :=
  hooked_of_check (L := [137, 133, 146, 35, 10, 120, 121, 101, 95, 39, 126, 127, 114, 61, 8, 34, 42, 103, 2, 135, 11, 22, 5, 13, 100, 17, 56, 1, 26, 115, 33, 110, 91, 99, 111, 15, 104, 24, 6, 63, 12, 25, 107, 75, 69, 105, 16, 62, 87, 27, 14, 41, 45, 20, 93, 73, 40, 23, 97, 53, 18, 85, 28, 7, 51, 3, 48, 19, 4, 37, 72, 81, 29, 49, 83, 32, 67, 76, 55, 21, 71, 50, 57, 46, 9, 31]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_89 : Hooked 16 89 :=
  hooked_of_check (L := [5, 81, 132, 158, 110, 127, 32, 145, 29, 141, 13, 11, 6, 125, 126, 24, 17, 64, 137, 15, 22, 43, 111, 123, 136, 10, 27, 30, 70, 107, 119, 25, 83, 14, 85, 35, 108, 94, 75, 16, 36, 61, 95, 1, 41, 48, 4, 33, 103, 57, 62, 9, 47, 90, 104, 31, 89, 99, 68, 2, 67, 23, 91, 78, 93, 74, 82, 87, 40, 3, 65, 52, 46, 44, 56, 26, 28, 45, 19, 84, 79, 8, 18, 7, 12, 20, 42, 37, 59]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_90 : Hooked 16 90 :=
  hooked_of_check (L := [25, 134, 125, 8, 140, 100, 13, 14, 33, 3, 126, 150, 117, 138, 26, 21, 114, 62, 24, 83, 32, 90, 137, 30, 51, 5, 18, 77, 129, 104, 98, 7, 36, 45, 11, 108, 1, 113, 65, 9, 112, 23, 123, 17, 12, 50, 102, 93, 42, 22, 70, 105, 63, 88, 101, 4, 86, 43, 89, 103, 71, 20, 96, 49, 55, 29, 73, 82, 78, 47, 67, 74, 81, 10, 2, 31, 15, 40, 85, 59, 34, 79, 44, 16, 48, 38, 39, 6, 66, 19]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_93 : Hooked 16 93 :=
  hooked_of_check (L := [20, 156, 167, 162, 30, 131, 26, 19, 100, 27, 138, 90, 143, 132, 116, 96, 33, 56, 141, 137, 78, 3, 85, 21, 4, 6, 126, 29, 1, 125, 134, 130, 31, 95, 17, 118, 16, 8, 74, 15, 83, 7, 87, 12, 103, 94, 22, 73, 37, 113, 10, 55, 80, 24, 49, 58, 102, 35, 23, 32, 77, 28, 82, 63, 86, 54, 38, 66, 99, 25, 5, 34, 88, 98, 92, 18, 59, 13, 39, 62, 69, 57, 14, 41, 11, 46, 2, 81, 75, 53, 9, 43, 51]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_94 : Hooked 16 94 :=
  hooked_of_check (L := [163, 11, 52, 42, 62, 78, 138, 14, 147, 161, 140, 4, 38, 120, 53, 3, 8, 69, 143, 10, 89, 128, 118, 131, 7, 19, 122, 1, 104, 39, 126, 30, 141, 101, 130, 12, 13, 115, 124, 80, 55, 127, 109, 123, 27, 98, 35, 33, 29, 43, 24, 107, 85, 67, 9, 5, 41, 56, 36, 71, 58, 75, 91, 21, 95, 73, 51, 20, 22, 54, 2, 57, 74, 92, 15, 23, 50, 94, 64, 26, 59, 86, 18, 46, 17, 72, 49, 16, 81, 32, 6, 25, 68, 48]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_97 : Hooked 16 97 :=
  hooked_of_check (L := [20, 6, 24, 25, 59, 19, 5, 88, 13, 170, 154, 14, 157, 120, 15, 153, 107, 104, 121, 56, 138, 1, 134, 119, 112, 29, 39, 9, 7, 145, 21, 109, 28, 143, 116, 74, 8, 130, 115, 63, 73, 102, 135, 26, 86, 47, 4, 124, 84, 33, 48, 77, 35, 18, 101, 57, 106, 68, 22, 30, 110, 100, 58, 54, 17, 46, 50, 10, 78, 65, 90, 92, 94, 75, 83, 49, 71, 95, 32, 80, 3, 64, 53, 69, 31, 16, 89, 62, 43, 55, 61, 82, 34, 72, 12, 2, 11]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_98 : Hooked 16 98 :=
  hooked_of_check (L := [179, 37, 38, 173, 7, 138, 139, 171, 33, 10, 22, 127, 141, 31, 151, 99, 155, 144, 106, 29, 4, 137, 47, 32, 11, 46, 107, 122, 21, 23, 28, 43, 55, 3, 136, 117, 131, 93, 110, 24, 102, 61, 39, 94, 75, 19, 98, 6, 86, 12, 109, 17, 95, 124, 62, 49, 1, 83, 108, 59, 5, 111, 119, 91, 53, 15, 66, 101, 44, 82, 105, 70, 16, 89, 76, 30, 8, 20, 58, 34, 18, 88, 92, 26, 42, 25, 45, 13, 41, 67, 9, 36, 72, 14, 2, 78, 50, 63]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_101 : Hooked 16 101 :=
  hooked_of_check (L := [25, 136, 179, 157, 16, 110, 167, 10, 13, 140, 50, 85, 29, 149, 169, 170, 148, 1, 128, 30, 27, 154, 133, 32, 19, 115, 79, 5, 124, 145, 146, 69, 12, 123, 22, 58, 52, 17, 43, 127, 64, 18, 56, 23, 84, 134, 88, 89, 119, 129, 118, 11, 87, 4, 7, 80, 24, 28, 39, 106, 62, 45, 21, 38, 55, 9, 95, 81, 53, 6, 44, 15, 100, 98, 103, 2, 94, 105, 67, 108, 51, 35, 68, 40, 42, 74, 83, 8, 3, 54, 20, 66, 92, 49, 86, 14, 31, 61, 46, 26, 47]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_102 : Hooked 16 102 :=
  hooked_of_check (L := [43, 183, 128, 148, 168, 117, 158, 81, 150, 129, 35, 144, 149, 16, 36, 165, 33, 170, 20, 21, 169, 76, 164, 121, 111, 132, 7, 32, 11, 26, 4, 1, 85, 39, 137, 29, 5, 145, 44, 42, 14, 125, 68, 34, 13, 130, 38, 27, 91, 19, 28, 53, 74, 109, 86, 123, 118, 6, 40, 106, 110, 95, 115, 10, 12, 62, 77, 102, 47, 112, 17, 108, 96, 72, 46, 25, 30, 64, 105, 58, 3, 69, 9, 2, 52, 78, 60, 37, 15, 22, 41, 82, 67, 83, 31, 23, 51, 63, 87, 24, 8, 18]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_105 : Hooked 16 105 :=
  hooked_of_check (L := [144, 13, 29, 189, 166, 124, 182, 11, 17, 19, 180, 26, 134, 164, 170, 28, 105, 10, 97, 5, 80, 20, 31, 133, 37, 158, 159, 18, 8, 151, 111, 143, 139, 114, 50, 27, 3, 156, 22, 68, 96, 49, 64, 36, 135, 42, 32, 62, 112, 119, 107, 21, 24, 60, 128, 140, 82, 14, 72, 117, 101, 108, 70, 89, 75, 45, 71, 58, 1, 6, 63, 15, 83, 38, 113, 39, 23, 86, 67, 79, 54, 81, 104, 98, 9, 46, 65, 35, 90, 16, 4, 84, 99, 33, 73, 25, 93, 7, 74, 66, 2, 48, 51, 56, 12]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_106 : Hooked 16 106 :=
  hooked_of_check (L := [171, 176, 28, 6, 72, 35, 173, 85, 167, 163, 8, 11, 12, 161, 31, 144, 172, 19, 90, 143, 145, 159, 22, 94, 37, 45, 135, 136, 26, 157, 55, 27, 165, 16, 18, 134, 151, 79, 140, 137, 53, 127, 1, 48, 4, 51, 121, 54, 75, 15, 88, 39, 114, 84, 141, 129, 96, 3, 81, 41, 73, 14, 47, 118, 50, 69, 123, 83, 42, 20, 9, 23, 82, 100, 29, 57, 10, 71, 113, 33, 62, 7, 58, 21, 99, 30, 13, 49, 97, 103, 63, 67, 78, 2, 36, 87, 98, 93, 66, 32, 44, 5, 24, 43, 89, 17]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_109 : Hooked 16 109 :=
  hooked_of_check (L := [157, 52, 28, 178, 160, 187, 183, 192, 51, 188, 175, 21, 54, 143, 23, 164, 24, 181, 70, 120, 19, 5, 111, 4, 179, 33, 41, 16, 57, 2, 145, 31, 68, 12, 80, 133, 96, 156, 85, 162, 113, 153, 15, 88, 152, 18, 123, 107, 65, 1, 97, 58, 121, 36, 14, 119, 9, 62, 124, 17, 13, 49, 64, 67, 102, 87, 35, 94, 90, 10, 45, 72, 20, 118, 112, 76, 7, 29, 77, 109, 98, 106, 39, 100, 93, 110, 114, 103, 32, 71, 60, 27, 30, 91, 86, 50, 3, 37, 40, 26, 11, 34, 22, 25, 38, 44, 6, 63, 8]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_110 : Hooked 16 110 :=
  hooked_of_check (L := [180, 187, 36, 81, 23, 179, 2, 6, 13, 188, 165, 118, 150, 161, 156, 10, 44, 47, 185, 16, 21, 158, 12, 39, 35, 140, 77, 22, 11, 53, 153, 85, 15, 143, 113, 160, 19, 124, 52, 56, 60, 148, 112, 8, 114, 157, 107, 9, 103, 79, 127, 27, 133, 141, 32, 68, 137, 1, 64, 18, 86, 95, 90, 26, 91, 121, 33, 120, 5, 130, 131, 48, 40, 58, 104, 82, 30, 83, 70, 14, 46, 28, 61, 108, 66, 88, 110, 49, 25, 92, 69, 101, 38, 73, 45, 87, 42, 4, 20, 34, 7, 99, 96, 17, 31, 62, 84, 3, 97, 59]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_113 : Hooked 16 113 :=
  hooked_of_check (L := [28, 31, 42, 127, 202, 163, 46, 192, 197, 20, 21, 191, 30, 36, 149, 164, 5, 53, 155, 34, 13, 162, 3, 134, 111, 98, 175, 101, 35, 174, 119, 23, 172, 7, 97, 150, 89, 157, 24, 90, 59, 19, 55, 26, 12, 110, 105, 130, 18, 43, 159, 131, 9, 15, 112, 66, 124, 132, 153, 83, 140, 99, 10, 135, 123, 126, 74, 95, 25, 29, 104, 94, 4, 17, 133, 120, 50, 93, 2, 33, 116, 32, 87, 107, 54, 51, 16, 67, 39, 63, 11, 14, 100, 57, 103, 27, 71, 81, 73, 62, 64, 52, 91, 6, 40, 1, 102, 38, 80, 75, 22, 61, 8]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_114 : Hooked 16 114 :=
  hooked_of_check (L := [27, 196, 151, 9, 192, 168, 200, 170, 154, 22, 184, 12, 90, 172, 173, 25, 191, 152, 21, 37, 98, 5, 176, 48, 30, 140, 26, 164, 175, 105, 32, 96, 31, 100, 3, 165, 23, 76, 113, 16, 33, 161, 153, 139, 20, 4, 19, 123, 24, 46, 54, 104, 59, 126, 135, 128, 60, 85, 38, 63, 141, 7, 15, 67, 57, 2, 73, 107, 49, 1, 6, 110, 29, 99, 58, 91, 52, 94, 121, 36, 64, 66, 106, 95, 62, 119, 34, 11, 122, 74, 102, 8, 17, 116, 35, 69, 97, 44, 10, 41, 108, 13, 103, 40, 109, 45, 61, 51, 82, 77, 101, 50, 14, 18]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_117 : Hooked 16 117 :=
  hooked_of_check (L := [48, 193, 36, 118, 177, 26, 144, 15, 29, 25, 49, 19, 30, 204, 9, 35, 84, 40, 23, 155, 173, 188, 51, 179, 5, 194, 189, 37, 176, 158, 17, 72, 4, 115, 12, 147, 135, 142, 107, 146, 21, 157, 44, 32, 93, 18, 150, 34, 117, 165, 103, 33, 20, 42, 8, 120, 82, 99, 101, 138, 87, 123, 127, 105, 139, 145, 133, 140, 86, 126, 74, 69, 95, 7, 112, 41, 59, 124, 28, 129, 71, 110, 130, 14, 68, 131, 83, 3, 55, 94, 65, 67, 6, 43, 76, 81, 104, 108, 22, 10, 27, 61, 90, 2, 109, 85, 60, 11, 56, 24, 70, 1, 13, 98, 92, 31, 16]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_118 : Hooked 16 118 :=
  hooked_of_check (L := [165, 183, 213, 105, 48, 185, 194, 36, 167, 39, 202, 203, 55, 37, 23, 196, 26, 30, 195, 46, 35, 198, 161, 123, 94, 122, 145, 60, 188, 133, 75, 25, 44, 40, 159, 6, 160, 17, 119, 182, 164, 115, 176, 8, 111, 27, 112, 144, 16, 4, 114, 151, 143, 9, 12, 20, 85, 3, 62, 142, 147, 49, 108, 87, 51, 109, 14, 101, 11, 15, 21, 135, 61, 41, 125, 7, 24, 132, 43, 34, 118, 31, 99, 127, 56, 54, 77, 86, 73, 33, 102, 97, 50, 1, 29, 2, 5, 120, 38, 106, 32, 93, 52, 74, 104, 84, 79, 18, 45, 28, 42, 65, 47, 90, 10, 19, 22, 13]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_121 : Hooked 16 121 :=
  hooked_of_check (L := [41, 165, 213, 189, 158, 26, 32, 49, 217, 155, 8, 185, 192, 62, 204, 139, 60, 42, 99, 202, 186, 27, 56, 128, 181, 55, 172, 193, 188, 5, 7, 12, 112, 152, 63, 122, 153, 157, 171, 65, 174, 134, 9, 116, 17, 15, 70, 166, 80, 163, 3, 4, 16, 154, 136, 156, 21, 117, 87, 73, 22, 28, 1, 118, 135, 44, 48, 58, 23, 30, 138, 2, 110, 106, 149, 68, 111, 10, 35, 45, 46, 24, 11, 25, 14, 86, 29, 74, 19, 102, 137, 20, 88, 36, 37, 83, 38, 6, 126, 85, 52, 82, 66, 90, 31, 97, 61, 39, 95, 51, 100, 108, 18, 40, 13, 33, 101, 78, 104, 81, 43]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_122 : Hooked 16 122 :=
  hooked_of_check (L := [73, 204, 105, 190, 100, 111, 10, 185, 195, 200, 5, 202, 24, 189, 41, 64, 65, 199, 26, 124, 23, 121, 197, 30, 8, 29, 42, 184, 179, 137, 188, 21, 6, 194, 3, 106, 56, 140, 160, 107, 115, 153, 16, 169, 25, 172, 113, 138, 181, 27, 14, 15, 170, 35, 7, 83, 38, 149, 94, 44, 136, 9, 139, 2, 116, 161, 63, 133, 156, 91, 151, 90, 11, 122, 96, 50, 33, 57, 112, 19, 117, 129, 4, 66, 46, 17, 128, 28, 22, 62, 67, 37, 34, 55, 20, 36, 43, 39, 127, 76, 47, 61, 87, 88, 72, 45, 13, 75, 79, 18, 98, 93, 103, 58, 109, 49, 51, 1, 40, 101, 12, 78]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_125 : Hooked 16 125 :=
  hooked_of_check (L := [150, 30, 78, 218, 227, 13, 176, 18, 225, 114, 57, 175, 178, 45, 33, 181, 130, 5, 19, 182, 99, 183, 177, 9, 196, 17, 199, 93, 157, 36, 10, 37, 159, 62, 1, 193, 40, 22, 191, 68, 54, 15, 3, 149, 169, 25, 172, 134, 187, 163, 52, 173, 65, 91, 67, 168, 116, 131, 161, 42, 27, 49, 89, 26, 143, 141, 156, 4, 31, 73, 127, 7, 107, 144, 100, 79, 108, 8, 95, 129, 28, 16, 24, 39, 55, 142, 77, 102, 106, 59, 46, 125, 66, 23, 82, 120, 97, 6, 112, 70, 35, 69, 128, 2, 60, 32, 43, 98, 21, 29, 20, 44, 12, 85, 64, 88, 71, 14, 50, 76, 80, 11, 104, 109, 90]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_126 : Hooked 16 126 :=
  hooked_of_check (L := [21, 184, 191, 97, 180, 100, 3, 181, 12, 41, 203, 172, 30, 17, 39, 61, 54, 182, 219, 150, 11, 188, 4, 207, 190, 186, 13, 167, 16, 177, 45, 51, 76, 179, 125, 5, 22, 15, 34, 168, 52, 84, 38, 139, 137, 153, 183, 93, 114, 10, 130, 90, 138, 83, 2, 165, 6, 50, 159, 166, 87, 173, 29, 40, 154, 18, 65, 20, 128, 155, 26, 129, 43, 162, 14, 146, 53, 9, 33, 118, 143, 64, 62, 77, 32, 57, 109, 67, 44, 133, 142, 19, 94, 135, 95, 63, 81, 105, 8, 49, 79, 23, 117, 73, 24, 110, 27, 28, 70, 101, 106, 120, 59, 7, 113, 111, 85, 1, 115, 89, 35, 71, 31, 82, 80, 48]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_129 : Hooked 16 129 :=
  hooked_of_check (L := [33, 134, 218, 43, 64, 25, 137, 210, 228, 89, 5, 220, 222, 30, 27, 37, 3, 206, 161, 48, 193, 135, 199, 16, 192, 36, 24, 67, 194, 112, 133, 34, 186, 182, 41, 158, 162, 29, 163, 187, 109, 139, 153, 20, 180, 94, 1, 190, 39, 181, 191, 11, 51, 99, 50, 76, 144, 23, 141, 70, 132, 18, 8, 170, 26, 17, 174, 122, 117, 128, 173, 53, 60, 13, 88, 160, 93, 105, 149, 21, 108, 72, 38, 156, 130, 22, 65, 138, 14, 71, 58, 90, 42, 2, 56, 32, 12, 113, 28, 74, 15, 4, 7, 129, 115, 6, 85, 52, 47, 100, 101, 97, 126, 92, 73, 69, 80, 44, 54, 19, 87, 9, 107, 45, 104, 61, 10, 40, 75]) rfl (by norm_num) (by decide +kernel)

theorem base_H_16_130 : Hooked 16 130 :=
  hooked_of_check (L := [190, 32, 237, 26, 209, 22, 214, 38, 18, 6, 224, 33, 12, 15, 36, 195, 156, 186, 34, 144, 27, 175, 24, 35, 138, 216, 9, 165, 10, 77, 108, 65, 37, 29, 161, 149, 52, 180, 2, 176, 187, 147, 41, 171, 64, 146, 191, 28, 87, 162, 130, 167, 3, 189, 103, 55, 174, 23, 67, 97, 69, 48, 75, 80, 1, 170, 123, 17, 76, 72, 127, 5, 106, 94, 95, 111, 25, 84, 134, 166, 163, 53, 83, 121, 20, 137, 143, 118, 128, 30, 116, 86, 11, 88, 58, 4, 129, 139, 140, 102, 131, 19, 105, 79, 90, 21, 93, 46, 132, 39, 7, 57, 73, 89, 114, 109, 107, 70, 14, 47, 113, 98, 110, 16, 59, 101, 50, 82, 8, 13]) rfl (by norm_num) (by decide +kernel)

theorem base_P_16_31 : Perfect 16 31 :=
  perfect_of_check (L := [27, 29, 31, 23, 30, 19, 15, 11, 12, 26, 6, 8, 13, 4, 22, 28, 7, 21, 24, 18, 25, 1, 9, 5, 17, 14, 20, 2, 16, 3, 10]) rfl (by decide +kernel)

theorem base_P_16_35 : Perfect 16 35 :=
  perfect_of_check (L := [39, 44, 30, 15, 42, 31, 7, 12, 19, 16, 10, 24, 28, 40, 2, 22, 5, 14, 4, 33, 13, 27, 21, 26, 20, 25, 8, 3, 1, 18, 11, 23, 6, 9, 17]) rfl (by decide +kernel)

theorem base_P_16_39 : Perfect 16 39 :=
  perfect_of_check (L := [41, 4, 53, 14, 17, 10, 46, 44, 40, 38, 26, 18, 6, 49, 35, 8, 19, 9, 16, 25, 12, 36, 24, 27, 3, 13, 28, 32, 15, 2, 30, 22, 29, 7, 11, 23, 20, 5, 1]) rfl (by decide +kernel)

theorem base_P_16_43 : Perfect 16 43 :=
  perfect_of_check (L := [5, 12, 27, 4, 18, 31, 51, 54, 11, 41, 24, 48, 58, 20, 42, 32, 53, 13, 10, 1, 47, 39, 43, 25, 30, 14, 40, 26, 16, 33, 34, 37, 9, 19, 17, 28, 22, 3, 8, 6, 15, 2, 7]) rfl (by decide +kernel)

theorem base_P_16_47 : Perfect 16 47 :=
  perfect_of_check (L := [9, 77, 58, 37, 61, 2, 21, 60, 50, 7, 26, 24, 45, 6, 57, 3, 53, 49, 4, 40, 30, 10, 46, 20, 31, 13, 22, 5, 44, 18, 19, 39, 41, 42, 12, 28, 15, 27, 1, 17, 14, 36, 11, 33, 8, 29, 16]) rfl (by decide +kernel)

theorem base_P_16_51 : Perfect 16 51 :=
  perfect_of_check (L := [64, 11, 42, 3, 6, 66, 10, 69, 15, 2, 21, 4, 53, 72, 35, 19, 45, 52, 12, 55, 34, 41, 38, 24, 54, 61, 25, 57, 49, 43, 37, 9, 51, 48, 18, 44, 7, 29, 8, 36, 40, 1, 16, 30, 13, 14, 17, 23, 20, 33, 5]) rfl (by decide +kernel)

theorem base_P_16_55 : Perfect 16 55 :=
  perfect_of_check (L := [20, 1, 68, 16, 25, 71, 72, 73, 23, 74, 84, 6, 22, 34, 30, 27, 51, 75, 56, 26, 13, 3, 31, 70, 8, 65, 12, 64, 2, 55, 59, 41, 32, 53, 43, 52, 39, 4, 44, 7, 29, 21, 9, 42, 37, 5, 15, 24, 17, 11, 38, 28, 14, 10, 19]) rfl (by decide +kernel)

theorem base_P_16_59 : Perfect 16 59 :=
  perfect_of_check (L := [83, 22, 1, 87, 55, 61, 6, 89, 2, 78, 17, 80, 29, 7, 85, 25, 72, 9, 10, 53, 58, 60, 33, 15, 5, 23, 24, 49, 67, 48, 63, 3, 20, 32, 27, 62, 34, 65, 51, 59, 40, 16, 11, 31, 14, 37, 46, 38, 52, 35, 4, 12, 8, 41, 47, 13, 30, 18, 21]) rfl (by decide +kernel)

theorem base_P_16_63 : Perfect 16 63 :=
  perfect_of_check (L := [92, 24, 94, 8, 97, 12, 18, 7, 98, 93, 100, 25, 87, 82, 23, 73, 56, 68, 80, 3, 29, 58, 32, 21, 34, 13, 61, 63, 46, 4, 45, 37, 16, 10, 31, 26, 5, 67, 55, 20, 15, 48, 66, 19, 39, 35, 14, 62, 22, 42, 17, 43, 1, 47, 2, 50, 51, 6, 28, 44, 9, 36, 11]) rfl (by decide +kernel)

theorem base_P_16_67 : Perfect 16 67 :=
  perfect_of_check (L := [114, 16, 104, 12, 38, 97, 99, 82, 109, 36, 27, 50, 87, 1, 101, 79, 102, 29, 73, 6, 28, 32, 5, 90, 60, 25, 4, 45, 11, 83, 17, 59, 65, 44, 7, 72, 51, 14, 40, 34, 24, 70, 18, 9, 21, 71, 49, 23, 10, 26, 19, 52, 56, 39, 22, 54, 48, 2, 42, 3, 8, 35, 20, 47, 37, 15, 13]) rfl (by decide +kernel)

theorem base_P_16_71 : Perfect 16 71 :=
  perfect_of_check (L := [20, 110, 123, 112, 28, 19, 25, 107, 37, 6, 89, 109, 18, 26, 15, 80, 12, 63, 1, 84, 64, 2, 21, 93, 102, 16, 41, 38, 51, 73, 74, 91, 42, 4, 67, 24, 62, 34, 70, 78, 49, 72, 43, 54, 8, 60, 66, 77, 71, 11, 22, 58, 69, 65, 9, 27, 50, 33, 52, 29, 32, 17, 7, 3, 23, 5, 10, 56, 13, 14, 30]) rfl (by decide +kernel)

theorem base_P_16_75 : Perfect 16 75 :=
  perfect_of_check (L := [29, 96, 121, 2, 5, 18, 64, 8, 120, 77, 89, 105, 6, 7, 26, 114, 3, 100, 38, 66, 16, 20, 13, 98, 44, 19, 11, 88, 90, 1, 65, 61, 22, 63, 74, 24, 27, 30, 92, 81, 85, 68, 69, 59, 43, 62, 67, 87, 78, 42, 82, 80, 58, 41, 73, 23, 4, 33, 17, 47, 40, 32, 71, 49, 50, 12, 37, 55, 15, 10, 54, 48, 9, 28, 14]) rfl (by decide +kernel)

theorem base_P_16_79 : Perfect 16 79 :=
  perfect_of_check (L := [15, 35, 124, 135, 81, 129, 23, 95, 8, 19, 3, 1, 75, 18, 113, 121, 6, 72, 17, 79, 120, 110, 20, 119, 85, 13, 55, 80, 24, 99, 84, 26, 30, 89, 62, 5, 63, 69, 53, 76, 4, 94, 91, 12, 33, 25, 34, 37, 70, 46, 21, 88, 41, 59, 66, 61, 74, 9, 83, 2, 40, 50, 67, 27, 10, 36, 16, 65, 57, 7, 22, 39, 14, 64, 49, 42, 48, 11, 43]) rfl (by decide +kernel)

theorem base_P_16_83 : Perfect 16 83 :=
  perfect_of_check (L := [134, 2, 7, 103, 116, 27, 129, 120, 137, 115, 87, 17, 105, 30, 111, 5, 100, 9, 11, 92, 123, 75, 109, 18, 86, 38, 16, 76, 34, 65, 10, 118, 108, 40, 22, 26, 29, 107, 6, 91, 24, 97, 4, 8, 71, 23, 33, 41, 35, 20, 69, 31, 94, 14, 32, 3, 52, 93, 47, 15, 88, 37, 39, 49, 50, 1, 73, 61, 12, 21, 63, 55, 13, 64, 68, 66, 46, 70, 51, 53, 43, 28, 54]) rfl (by decide +kernel)

theorem base_P_16_87 : Perfect 16 87 :=
  perfect_of_check (L := [32, 120, 143, 2, 20, 1, 119, 19, 4, 142, 101, 136, 10, 123, 14, 3, 62, 111, 66, 114, 109, 6, 64, 26, 31, 130, 96, 12, 5, 24, 124, 92, 39, 125, 57, 29, 79, 15, 78, 67, 50, 46, 47, 54, 112, 72, 11, 53, 98, 23, 93, 91, 61, 41, 76, 33, 81, 17, 74, 89, 7, 8, 95, 86, 37, 70, 58, 77, 84, 30, 13, 82, 9, 45, 18, 75, 36, 63, 27, 59, 51, 60, 52, 56, 35, 25, 16]) rfl (by decide +kernel)

theorem base_P_16_91 : Perfect 16 91 :=
  perfect_of_check (L := [104, 37, 163, 141, 14, 149, 140, 109, 15, 96, 31, 21, 151, 23, 137, 143, 146, 20, 33, 119, 2, 124, 27, 30, 32, 95, 122, 12, 19, 16, 123, 82, 40, 133, 42, 50, 128, 47, 76, 60, 3, 49, 118, 75, 113, 77, 83, 89, 7, 43, 84, 58, 22, 73, 8, 97, 85, 44, 79, 6, 36, 17, 99, 68, 11, 74, 25, 10, 87, 18, 28, 29, 70, 86, 45, 35, 80, 51, 4, 64, 9, 13, 41, 66, 56, 1, 46, 24, 62, 26, 5]) rfl (by decide +kernel)

theorem base_P_16_95 : Perfect 16 95 :=
  perfect_of_check (L := [53, 173, 16, 10, 44, 149, 24, 18, 121, 157, 154, 162, 153, 8, 1, 54, 156, 152, 135, 143, 74, 96, 73, 92, 51, 130, 124, 95, 15, 43, 76, 99, 139, 6, 90, 93, 120, 123, 9, 26, 56, 30, 7, 100, 126, 36, 103, 35, 25, 52, 118, 13, 68, 17, 39, 84, 11, 5, 94, 38, 107, 2, 49, 22, 45, 33, 60, 23, 21, 62, 75, 28, 70, 40, 14, 57, 42, 67, 47, 82, 20, 77, 66, 3, 32, 50, 48, 72, 4, 58, 61, 12, 71, 19, 27]) rfl (by decide +kernel)

theorem base_P_16_99 : Perfect 16 99 :=
  perfect_of_check (L := [168, 170, 172, 23, 176, 32, 121, 83, 15, 125, 31, 71, 152, 73, 22, 142, 134, 162, 11, 140, 156, 127, 133, 1, 149, 19, 123, 131, 104, 81, 24, 58, 8, 28, 107, 130, 36, 25, 13, 139, 10, 5, 95, 59, 101, 75, 96, 2, 55, 47, 122, 20, 18, 3, 68, 29, 17, 38, 80, 41, 79, 108, 91, 6, 4, 33, 35, 26, 44, 9, 46, 50, 63, 97, 93, 76, 43, 54, 99, 103, 49, 16, 12, 30, 82, 90, 61, 21, 74, 92, 14, 37, 7, 51, 69, 48, 34, 64, 27]) rfl (by decide +kernel)

theorem base_P_16_103 : Perfect 16 103 :=
  perfect_of_check (L := [136, 12, 69, 178, 35, 21, 148, 166, 15, 8, 41, 134, 144, 59, 155, 142, 19, 61, 68, 2, 124, 44, 18, 6, 154, 57, 7, 22, 127, 139, 110, 99, 133, 73, 4, 106, 86, 130, 36, 16, 150, 48, 14, 145, 3, 28, 13, 116, 118, 126, 132, 92, 32, 93, 70, 9, 129, 40, 125, 120, 101, 5, 26, 107, 43, 112, 46, 119, 27, 30, 114, 76, 79, 62, 1, 96, 83, 24, 74, 95, 53, 11, 60, 10, 103, 20, 78, 50, 84, 64, 31, 34, 97, 38, 66, 85, 23, 52, 17, 77, 58, 47, 25]) rfl (by decide +kernel)

theorem base_P_16_107 : Perfect 16 107 :=
  perfect_of_check (L := [36, 2, 24, 31, 173, 189, 161, 7, 8, 28, 91, 13, 87, 12, 4, 170, 78, 159, 74, 11, 131, 149, 175, 99, 174, 171, 104, 156, 49, 166, 142, 135, 64, 35, 147, 18, 48, 9, 133, 27, 16, 23, 56, 136, 116, 124, 98, 25, 144, 14, 57, 44, 128, 96, 139, 86, 55, 77, 126, 54, 67, 95, 103, 90, 39, 83, 43, 47, 120, 94, 59, 5, 1, 63, 68, 15, 76, 58, 61, 10, 107, 65, 109, 33, 102, 20, 38, 51, 101, 17, 85, 71, 29, 97, 3, 66, 6, 21, 70, 75, 37, 81, 45, 22, 60, 73, 26]) rfl (by decide +kernel)

theorem base_P_16_111 : Perfect 16 111 :=
  perfect_of_check (L := [86, 17, 37, 167, 175, 162, 69, 3, 178, 14, 163, 25, 38, 16, 54, 140, 159, 81, 59, 6, 180, 28, 97, 160, 148, 153, 2, 131, 4, 18, 98, 20, 35, 27, 150, 119, 166, 158, 23, 5, 24, 85, 106, 13, 112, 154, 61, 149, 11, 64, 107, 134, 151, 96, 117, 143, 10, 47, 78, 146, 132, 56, 126, 42, 116, 8, 103, 9, 46, 124, 50, 74, 40, 29, 79, 101, 49, 32, 109, 122, 43, 7, 58, 99, 15, 12, 111, 94, 33, 88, 21, 70, 73, 1, 100, 57, 95, 71, 108, 105, 90, 30, 87, 19, 62, 36, 68, 22, 31, 51, 53]) rfl (by decide +kernel)

theorem base_P_16_115 : Perfect 16 115 :=
  perfect_of_check (L := [45, 6, 170, 145, 178, 52, 168, 191, 161, 41, 171, 56, 176, 19, 25, 64, 7, 177, 186, 122, 172, 30, 174, 167, 111, 183, 81, 180, 115, 155, 36, 12, 127, 51, 26, 128, 1, 38, 4, 107, 14, 130, 13, 9, 77, 57, 154, 139, 62, 98, 21, 146, 34, 125, 43, 124, 147, 65, 156, 143, 29, 15, 131, 69, 24, 27, 47, 144, 117, 16, 142, 32, 22, 60, 94, 74, 11, 136, 3, 17, 86, 2, 35, 10, 40, 5, 33, 31, 85, 120, 44, 114, 88, 84, 116, 42, 20, 8, 46, 37, 50, 75, 63, 54, 49, 90, 93, 18, 79, 80, 96, 72, 89, 78, 28]) rfl (by decide +kernel)

theorem base_P_16_119 : Perfect 16 119 :=
  perfect_of_check (L := [189, 198, 82, 61, 194, 19, 191, 47, 175, 12, 71, 166, 32, 44, 118, 36, 174, 202, 35, 181, 15, 186, 126, 20, 25, 17, 22, 6, 141, 125, 161, 122, 144, 5, 182, 183, 167, 102, 146, 105, 153, 180, 115, 112, 46, 127, 128, 21, 52, 156, 137, 68, 89, 16, 8, 159, 154, 4, 66, 149, 11, 33, 158, 41, 27, 14, 1, 3, 30, 142, 91, 9, 43, 76, 72, 42, 53, 39, 56, 24, 38, 121, 31, 10, 13, 103, 136, 98, 74, 79, 57, 90, 88, 101, 123, 111, 26, 55, 117, 28, 23, 34, 29, 92, 108, 104, 2, 7, 93, 62, 94, 45, 48, 50, 99, 81, 63, 75, 18]) rfl (by decide +kernel)

theorem base_P_16_123 : Perfect 16 123 :=
  perfect_of_check (L := [122, 63, 31, 9, 169, 71, 190, 175, 163, 188, 217, 206, 166, 19, 42, 184, 30, 36, 196, 125, 183, 23, 180, 78, 186, 2, 46, 154, 127, 67, 77, 167, 56, 142, 25, 1, 18, 20, 54, 181, 8, 165, 149, 173, 74, 177, 6, 146, 38, 155, 34, 65, 131, 81, 161, 12, 14, 32, 55, 152, 61, 148, 164, 99, 94, 16, 158, 13, 7, 107, 15, 121, 5, 135, 53, 113, 27, 40, 24, 151, 89, 140, 141, 106, 3, 115, 22, 11, 130, 4, 66, 29, 37, 47, 90, 33, 35, 116, 87, 120, 10, 128, 84, 51, 39, 41, 17, 45, 79, 57, 95, 26, 82, 50, 98, 110, 44, 111, 59, 76, 21, 58, 85]) rfl (by decide +kernel)

end Alspach.Langford
