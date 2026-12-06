module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore

@[expose] public section

/-! Frozen w5-design blocks and checked side assignments for order 46. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 46) := [
  (1, 2, 12), (1, 3, 41), (1, 4, 31), (1, 5, 17), (1, 6, 11), (1, 7, 13), (1, 8, 32), (1, 9, 37), (1, 10, 29), (1,
  14, 36), (1, 15, 18), (1, 16, 35), (1, 19, 42), (1, 20, 43), (1, 21, 45), (1, 22, 28), (1, 23, 38), (1, 24, 34),
  (1, 25, 44), (1, 26, 39), (1, 27, 30), (1, 33, 40), (2, 5, 26), (2, 7, 40), (2, 9, 35), (2, 10, 18), (2, 11,
  19), (2, 13, 14), (2, 15, 39), (2, 16, 30), (2, 17, 45), (2, 20, 38), (2, 21, 37), (2, 22, 44), (2, 23, 34), (2,
  24, 33), (2, 25, 31), (2, 27, 42), (2, 28, 36), (2, 29, 32), (2, 41, 43), (3, 4, 37), (3, 5, 44), (3, 6, 24),
  (3, 7, 35), (3, 8, 19), (3, 10, 45), (3, 11, 31), (3, 12, 36), (3, 13, 42), (3, 14, 28), (3, 15, 38), (3, 16,
  18), (3, 17, 23), (3, 20, 29), (3, 21, 39), (3, 22, 26), (3, 25, 33), (3, 27, 34), (3, 30, 32), (3, 40, 43), (4,
  6, 22), (4, 7, 15), (4, 8, 44), (4, 9, 24), (4, 10, 20), (4, 11, 41), (4, 12, 23), (4, 13, 33), (4, 14, 19), (4,
  16, 25), (4, 17, 27), (4, 18, 43), (4, 21, 35), (4, 26, 32), (4, 28, 38), (4, 29, 39), (4, 30, 42), (4, 34, 40),
  (4, 36, 45), (5, 6, 37), (5, 8, 38), (5, 9, 16), (5, 10, 39), (5, 11, 15), (5, 12, 18), (5, 13, 31), (5, 14,
  24), (5, 19, 22), (5, 20, 27), (5, 21, 42), (5, 23, 40), (5, 25, 30), (5, 28, 45), (5, 29, 41), (5, 32, 35), (5,
  33, 36), (5, 34, 43), (6, 8, 15), (6, 9, 45), (6, 10, 44), (6, 12, 16), (6, 13, 28), (6, 14, 27), (6, 17, 33),
  (6, 18, 26), (6, 19, 40), (6, 20, 30), (6, 21, 38), (6, 23, 43), (6, 25, 36), (6, 29, 34), (6, 31, 42), (6, 32,
  41), (6, 35, 39), (7, 8, 21), (7, 9, 43), (7, 10, 33), (7, 11, 32), (7, 12, 30), (7, 14, 25), (7, 16, 36), (7,
  17, 41), (7, 18, 27), (7, 19, 45), (7, 20, 34), (7, 22, 24), (7, 23, 39), (7, 26, 42), (7, 28, 31), (7, 29, 37),
  (7, 38, 44), (8, 10, 31), (8, 11, 13), (8, 12, 22), (8, 14, 35), (8, 16, 28), (8, 17, 30), (8, 18, 40), (8, 20,
  39), (8, 23, 36), (8, 24, 29), (8, 25, 27), (8, 26, 41), (8, 33, 42), (8, 34, 45), (8, 37, 43), (9, 10, 19), (9,
  11, 33), (9, 12, 28), (9, 13, 41), (9, 14, 22), (9, 15, 27), (9, 17, 21), (9, 18, 31), (9, 20, 23), (9, 25, 40),
  (9, 26, 36), (9, 29, 44), (9, 30, 38), (9, 32, 42), (9, 34, 39), (10, 12, 14), (10, 15, 32), (10, 16, 22), (10,
  17, 35), (10, 21, 36), (10, 23, 26), (10, 24, 37), (10, 25, 28), (10, 27, 40), (10, 30, 43), (10, 34, 38), (10,
  41, 42), (11, 14, 44), (11, 16, 42), (11, 17, 29), (11, 18, 37), (11, 20, 26), (11, 21, 28), (11, 22, 27), (11,
  23, 30), (11, 24, 43), (11, 25, 38), (11, 34, 36), (11, 35, 40), (11, 39, 45), (12, 15, 43), (12, 17, 32), (12,
  19, 41), (12, 20, 44), (12, 21, 33), (12, 24, 39), (12, 25, 35), (12, 26, 31), (12, 27, 45), (12, 29, 38), (12,
  34, 42), (12, 37, 40), (13, 15, 26), (13, 16, 24), (13, 17, 40), (13, 18, 29), (13, 19, 25), (13, 20, 35), (13,
  21, 22), (13, 23, 45), (13, 27, 32), (13, 30, 34), (13, 36, 43), (13, 37, 38), (13, 39, 44), (14, 16, 34), (14,
  18, 20), (14, 21, 43), (14, 23, 41), (14, 26, 33), (14, 29, 31), (14, 30, 37), (14, 32, 40), (14, 38, 45), (14,
  39, 42), (15, 17, 31), (15, 19, 34), (15, 20, 28), (15, 21, 40), (15, 22, 41), (15, 23, 33), (15, 24, 36), (15,
  25, 42), (15, 29, 30), (15, 35, 45), (15, 37, 44), (16, 19, 37), (16, 20, 40), (16, 21, 29), (16, 23, 27), (16,
  26, 43), (16, 31, 39), (16, 32, 44), (16, 33, 38), (16, 41, 45), (17, 18, 42), (17, 19, 24), (17, 20, 22), (17,
  25, 34), (17, 26, 44), (17, 28, 37), (17, 36, 39), (17, 38, 43), (18, 22, 38), (18, 23, 28), (18, 24, 45), (18,
  25, 39), (18, 30, 41), (18, 32, 36), (18, 33, 34), (18, 35, 44), (19, 21, 27), (19, 23, 44), (19, 26, 28), (19,
  29, 43), (19, 30, 39), (19, 31, 36), (19, 32, 38), (19, 33, 35), (20, 24, 32), (20, 25, 45), (20, 31, 41), (20,
  33, 37), (20, 36, 42), (21, 23, 32), (21, 24, 31), (21, 25, 41), (21, 26, 34), (21, 30, 44), (22, 29, 42), (22,
  30, 36), (22, 31, 33), (22, 32, 34), (22, 35, 43), (22, 37, 39), (22, 40, 45), (23, 25, 29), (23, 31, 35), (23,
  37, 42), (24, 26, 40), (24, 27, 41), (24, 28, 44), (24, 30, 35), (24, 38, 42), (25, 26, 37), (25, 32, 43), (26,
  30, 45), (26, 35, 38), (27, 29, 35), (27, 31, 37), (27, 33, 44), (27, 36, 38), (27, 39, 43), (28, 30, 40), (28,
  32, 39), (28, 33, 43), (28, 34, 41), (28, 35, 42), (29, 33, 45), (29, 36, 40), (31, 34, 44), (31, 38, 40), (31,
  43, 45), (32, 37, 45), (33, 39, 41), (35, 37, 41), (36, 41, 44), (40, 42, 44), (0, 2, 3), (0, 4, 5), (0, 6, 7),
  (0, 8, 9), (0, 10, 11), (0, 12, 13), (0, 14, 15), (0, 16, 17), (0, 18, 19), (0, 20, 21), (0, 22, 23), (0, 24,
  25), (0, 26, 27), (0, 28, 29), (0, 30, 31), (0, 32, 33), (0, 34, 35), (0, 36, 37), (0, 38, 39), (0, 40, 41), (0,
  42, 43), (0, 44, 45)
]
private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_46 : NuLB 46 253 := by
  apply even_reduce 46 253 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 45 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 23 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 46 0 16702910696654
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3795) (v := 1) (target := 252)
      (s := 2783) (lam := 62) (w := ![34, 118, 124, 39, 11, 11])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 56285329355568
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 7545) (v := 2) (target := 252)
      (s := 2898) (lam := 65) (w := ![29, 112, 130, 44, 12, 10])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 16754465292302
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3705) (v := 1) (target := 252)
      (s := 2375) (lam := 54) (w := ![23, 108, 135, 49, 12, 10])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 4191032438796
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 7185) (v := 2) (target := 252)
      (s := 1235) (lam := 29) (w := ![21, 96, 145, 53, 13, 9])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 268435454
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3435) (v := 1) (target := 252)
      (s := 6318) (lam := 151) (w := ![15, 91, 151, 58, 13, 9])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 1073741820
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 6465) (v := 2) (target := 252)
      (s := 3808) (lam := 93) (w := ![9, 93, 145, 68, 14, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 1073741822
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2985) (v := 1) (target := 252)
      (s := 812) (lam := 19) (w := ![8, 80, 152, 75, 14, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 4294967292
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 5385) (v := 2) (target := 252)
      (s := 1575) (lam := 37) (w := ![6, 74, 150, 85, 15, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 4294967294
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2355) (v := 1) (target := 252)
      (s := 2170) (lam := 51) (w := ![5, 63, 153, 94, 15, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 17179869180
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3945) (v := 2) (target := 252)
      (s := 6448) (lam := 151) (w := ![3, 57, 151, 104, 16, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 17179869182
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1545) (v := 1) (target := 252)
      (s := 704) (lam := 17) (w := ![3, 45, 153, 114, 16, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 68719476732
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2145) (v := 2) (target := 252)
      (s := 6171) (lam := 146) (w := ![2, 40, 146, 127, 17, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 46 0 68719476734
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 555) (v := 1) (target := 252)
      (s := 2975) (lam := 72) (w := ![2, 30, 144, 139, 17, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 23) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 45) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
