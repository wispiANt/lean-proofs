module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore

@[expose] public section

/-! Frozen w5-design blocks and checked side assignments for order 44. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 44) := [
  (1, 2, 32), (1, 3, 42), (1, 4, 30), (1, 5, 38), (1, 6, 33), (1, 7, 37), (1, 8, 19), (1, 9, 27), (1, 10, 17), (1,
  11, 12), (1, 13, 22), (1, 14, 29), (1, 15, 31), (1, 16, 35), (1, 18, 23), (1, 20, 43), (1, 21, 36), (1, 24, 41),
  (1, 25, 28), (1, 26, 39), (1, 34, 40), (2, 4, 6), (2, 5, 20), (2, 8, 18), (2, 9, 19), (2, 10, 21), (2, 11, 31),
  (2, 12, 43), (2, 13, 34), (2, 14, 30), (2, 15, 42), (2, 16, 25), (2, 17, 22), (2, 23, 24), (2, 26, 37), (2, 27,
  38), (2, 28, 40), (2, 29, 36), (2, 33, 39), (2, 35, 41), (3, 5, 39), (3, 6, 29), (3, 7, 22), (3, 8, 12), (3, 9,
  24), (3, 10, 28), (3, 11, 34), (3, 13, 27), (3, 14, 16), (3, 15, 40), (3, 17, 19), (3, 18, 41), (3, 20, 36), (3,
  21, 33), (3, 23, 32), (3, 25, 30), (3, 26, 43), (3, 31, 38), (3, 35, 37), (4, 7, 27), (4, 8, 26), (4, 9, 17),
  (4, 10, 13), (4, 11, 38), (4, 12, 39), (4, 14, 35), (4, 15, 20), (4, 16, 42), (4, 18, 21), (4, 19, 33), (4, 22,
  43), (4, 23, 31), (4, 24, 28), (4, 25, 32), (4, 29, 34), (4, 36, 40), (4, 37, 41), (5, 7, 24), (5, 8, 42), (5,
  9, 32), (5, 10, 40), (5, 11, 28), (5, 12, 22), (5, 13, 33), (5, 14, 37), (5, 15, 30), (5, 16, 27), (5, 17, 31),
  (5, 18, 25), (5, 19, 26), (5, 21, 35), (5, 23, 34), (5, 29, 43), (5, 36, 41), (6, 8, 17), (6, 9, 12), (6, 10,
  24), (6, 11, 43), (6, 13, 16), (6, 14, 39), (6, 15, 23), (6, 18, 20), (6, 19, 37), (6, 21, 25), (6, 22, 28), (6,
  26, 30), (6, 27, 40), (6, 31, 41), (6, 32, 36), (6, 34, 38), (6, 35, 42), (7, 8, 21), (7, 9, 43), (7, 10, 15),
  (7, 11, 36), (7, 12, 26), (7, 13, 17), (7, 14, 33), (7, 16, 23), (7, 18, 29), (7, 19, 42), (7, 20, 38), (7, 25,
  41), (7, 28, 34), (7, 30, 32), (7, 31, 39), (7, 35, 40), (8, 10, 34), (8, 13, 36), (8, 14, 32), (8, 15, 24), (8,
  16, 28), (8, 20, 37), (8, 22, 39), (8, 23, 38), (8, 25, 35), (8, 27, 30), (8, 29, 40), (8, 31, 43), (8, 33, 41),
  (9, 11, 22), (9, 13, 15), (9, 14, 18), (9, 16, 39), (9, 20, 41), (9, 21, 31), (9, 23, 35), (9, 25, 42), (9, 26,
  34), (9, 28, 36), (9, 29, 37), (9, 30, 38), (9, 33, 40), (10, 12, 19), (10, 14, 31), (10, 16, 32), (10, 18, 33),
  (10, 20, 35), (10, 22, 25), (10, 23, 26), (10, 27, 37), (10, 29, 42), (10, 30, 43), (10, 36, 38), (10, 39, 41),
  (11, 13, 19), (11, 14, 26), (11, 15, 18), (11, 16, 33), (11, 17, 35), (11, 20, 29), (11, 21, 39), (11, 23, 27),
  (11, 24, 42), (11, 25, 40), (11, 30, 41), (11, 32, 37), (12, 14, 27), (12, 16, 30), (12, 17, 38), (12, 18, 24),
  (12, 20, 32), (12, 21, 28), (12, 23, 41), (12, 25, 36), (12, 29, 35), (12, 31, 40), (12, 33, 37), (12, 34, 42),
  (13, 18, 38), (13, 20, 30), (13, 21, 37), (13, 23, 25), (13, 24, 39), (13, 26, 40), (13, 28, 35), (13, 29, 32),
  (13, 31, 42), (13, 41, 43), (14, 17, 25), (14, 19, 40), (14, 20, 42), (14, 21, 43), (14, 22, 36), (14, 23, 28),
  (14, 24, 38), (14, 34, 41), (15, 16, 26), (15, 17, 21), (15, 19, 34), (15, 22, 35), (15, 25, 29), (15, 27, 39),
  (15, 28, 41), (15, 32, 38), (15, 33, 36), (15, 37, 43), (16, 18, 36), (16, 20, 24), (16, 21, 41), (16, 22, 29),
  (16, 31, 37), (16, 34, 43), (16, 38, 40), (17, 20, 33), (17, 23, 36), (17, 24, 43), (17, 26, 41), (17, 27, 29),
  (17, 28, 32), (17, 30, 34), (17, 37, 39), (17, 40, 42), (18, 22, 31), (18, 26, 28), (18, 27, 35), (18, 30, 42),
  (18, 32, 43), (18, 34, 39), (18, 37, 40), (19, 20, 28), (19, 21, 38), (19, 22, 32), (19, 23, 43), (19, 24, 35),
  (19, 25, 39), (19, 27, 31), (19, 29, 41), (19, 30, 36), (20, 22, 26), (20, 25, 27), (20, 31, 34), (20, 39, 40),
  (21, 23, 40), (21, 24, 30), (21, 26, 29), (21, 27, 42), (21, 32, 34), (22, 24, 37), (22, 27, 34), (22, 30, 40),
  (22, 33, 42), (22, 38, 41), (23, 29, 39), (23, 30, 33), (23, 37, 42), (24, 26, 33), (24, 29, 31), (24, 32, 40),
  (24, 34, 36), (25, 31, 33), (25, 34, 37), (25, 38, 43), (26, 31, 32), (26, 35, 38), (26, 36, 42), (27, 28, 33),
  (27, 32, 41), (27, 36, 43), (28, 30, 37), (28, 38, 42), (28, 39, 43), (29, 33, 38), (30, 35, 39), (31, 35, 36),
  (32, 39, 42), (33, 35, 43), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (0, 12, 13), (0, 14, 15),
  (0, 16, 17), (0, 18, 19), (0, 20, 21), (0, 22, 23), (0, 24, 25), (0, 26, 27), (0, 28, 29), (0, 30, 31), (0, 32,
  33), (0, 34, 35), (0, 36, 37), (0, 38, 39), (0, 40, 41), (0, 42, 43)
]
private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_44 : NuLB 44 231 := by
  apply even_reduce 44 231 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 43 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 22 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 44 0 3520853127996
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3311) (v := 1) (target := 230)
      (s := 1617) (lam := 38) (w := ![31, 107, 114, 35, 11, 10])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 14279743095614
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 6579) (v := 2) (target := 230)
      (s := 4370) (lam := 103) (w := ![25, 103, 119, 40, 11, 10])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 4394607984396
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3225) (v := 1) (target := 230)
      (s := 456) (lam := 11) (w := ![20, 99, 123, 45, 12, 9])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 67108862
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 6235) (v := 2) (target := 230)
      (s := 3825) (lam := 94) (w := ![14, 94, 130, 49, 12, 9])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 3570188402748
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2967) (v := 1) (target := 230)
      (s := 5525) (lam := 134) (w := ![15, 81, 134, 57, 13, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 268435454
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 5547) (v := 2) (target := 230)
      (s := 81) (lam := 2) (w := ![8, 80, 136, 63, 13, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 1073741820
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2537) (v := 1) (target := 230)
      (s := 420) (lam := 11) (w := ![5, 77, 132, 73, 14, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 1073741822
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 4515) (v := 2) (target := 230)
      (s := 2639) (lam := 66) (w := ![4, 66, 136, 81, 14, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 4294967292
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1935) (v := 1) (target := 230)
      (s := 1885) (lam := 46) (w := ![3, 57, 138, 89, 15, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 4294967294
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3139) (v := 2) (target := 230)
      (s := 930) (lam := 23) (w := ![2, 48, 138, 99, 15, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 17179869180
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1161) (v := 1) (target := 230)
      (s := 1760) (lam := 43) (w := ![1, 43, 132, 111, 16, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 17179869182
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1419) (v := 2) (target := 230)
      (s := 165) (lam := 4) (w := ![0, 36, 128, 123, 16, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 44 0 68719476732
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 215) (v := 1) (target := 230)
      (s := 5049) (lam := 125) (w := ![0, 28, 125, 134, 17, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 22) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 43) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
