module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore

@[expose] public section

/-! Frozen w5-design blocks and checked side assignments for order 48. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 48) := [
  (1, 2, 12), (1, 3, 36), (1, 4, 26), (1, 5, 34), (1, 6, 37), (1, 7, 20), (1, 8, 16), (1, 9, 33), (1, 10, 18), (1,
  11, 31), (1, 13, 27), (1, 14, 41), (1, 15, 28), (1, 17, 25), (1, 19, 45), (1, 21, 24), (1, 22, 43), (1, 23, 32),
  (1, 29, 42), (1, 30, 39), (1, 35, 47), (1, 38, 46), (1, 40, 44), (2, 4, 29), (2, 5, 47), (2, 6, 44), (2, 8, 38),
  (2, 9, 43), (2, 10, 14), (2, 11, 36), (2, 13, 35), (2, 15, 19), (2, 16, 20), (2, 17, 39), (2, 18, 26), (2, 21,
  45), (2, 22, 28), (2, 23, 42), (2, 24, 37), (2, 25, 27), (2, 30, 34), (2, 31, 46), (2, 32, 40), (2, 33, 41), (3,
  5, 30), (3, 6, 10), (3, 7, 21), (3, 8, 23), (3, 9, 46), (3, 11, 40), (3, 12, 45), (3, 13, 32), (3, 14, 31), (3,
  15, 17), (3, 16, 29), (3, 18, 20), (3, 19, 24), (3, 22, 25), (3, 26, 47), (3, 27, 44), (3, 28, 38), (3, 33, 43),
  (3, 34, 41), (3, 35, 37), (3, 39, 42), (4, 6, 28), (4, 7, 16), (4, 8, 15), (4, 9, 12), (4, 10, 35), (4, 11, 18),
  (4, 13, 22), (4, 14, 34), (4, 17, 24), (4, 19, 30), (4, 20, 39), (4, 21, 42), (4, 23, 36), (4, 25, 44), (4, 27,
  43), (4, 31, 38), (4, 32, 37), (4, 33, 47), (4, 40, 46), (4, 41, 45), (5, 7, 11), (5, 8, 27), (5, 9, 24), (5,
  10, 21), (5, 12, 28), (5, 13, 33), (5, 14, 37), (5, 15, 38), (5, 16, 35), (5, 17, 22), (5, 18, 43), (5, 19, 36),
  (5, 20, 29), (5, 23, 45), (5, 25, 31), (5, 26, 42), (5, 32, 41), (5, 39, 40), (5, 44, 46), (6, 8, 40), (6, 9,
  11), (6, 12, 42), (6, 13, 15), (6, 14, 47), (6, 16, 45), (6, 17, 19), (6, 18, 22), (6, 20, 24), (6, 21, 36), (6,
  23, 38), (6, 25, 43), (6, 26, 30), (6, 27, 46), (6, 29, 33), (6, 31, 41), (6, 32, 34), (6, 35, 39), (7, 8, 36),
  (7, 9, 15), (7, 10, 39), (7, 12, 46), (7, 13, 31), (7, 14, 17), (7, 18, 44), (7, 19, 38), (7, 22, 41), (7, 23,
  47), (7, 24, 30), (7, 25, 32), (7, 26, 33), (7, 27, 37), (7, 28, 35), (7, 29, 40), (7, 34, 43), (7, 42, 45), (8,
  10, 32), (8, 12, 34), (8, 13, 45), (8, 14, 25), (8, 17, 26), (8, 18, 39), (8, 19, 20), (8, 21, 37), (8, 22, 46),
  (8, 24, 29), (8, 28, 43), (8, 30, 42), (8, 31, 44), (8, 33, 35), (8, 41, 47), (9, 13, 34), (9, 14, 23), (9, 16,
  37), (9, 17, 38), (9, 18, 42), (9, 19, 22), (9, 20, 44), (9, 21, 47), (9, 25, 40), (9, 26, 31), (9, 27, 41), (9,
  28, 36), (9, 29, 35), (9, 30, 32), (9, 39, 45), (10, 12, 24), (10, 13, 44), (10, 15, 40), (10, 16, 43), (10, 17,
  33), (10, 19, 34), (10, 20, 42), (10, 22, 29), (10, 23, 31), (10, 25, 28), (10, 26, 38), (10, 27, 36), (10, 30,
  37), (10, 41, 46), (10, 45, 47), (11, 12, 47), (11, 13, 37), (11, 14, 42), (11, 15, 46), (11, 16, 44), (11, 17,
  28), (11, 19, 32), (11, 20, 27), (11, 21, 29), (11, 22, 34), (11, 23, 39), (11, 24, 35), (11, 25, 45), (11, 26,
  43), (11, 30, 33), (11, 38, 41), (12, 14, 35), (12, 16, 41), (12, 17, 32), (12, 18, 29), (12, 19, 26), (12, 20,
  38), (12, 21, 27), (12, 22, 30), (12, 23, 43), (12, 25, 36), (12, 31, 39), (12, 33, 44), (12, 37, 40), (13, 16,
  18), (13, 17, 42), (13, 19, 23), (13, 20, 25), (13, 21, 40), (13, 24, 47), (13, 26, 36), (13, 28, 46), (13, 29,
  38), (13, 30, 43), (13, 39, 41), (14, 16, 22), (14, 18, 33), (14, 19, 40), (14, 20, 28), (14, 21, 43), (14, 24,
  39), (14, 26, 45), (14, 27, 38), (14, 29, 46), (14, 30, 36), (14, 32, 44), (15, 16, 42), (15, 18, 37), (15, 20,
  33), (15, 21, 25), (15, 22, 24), (15, 23, 29), (15, 26, 34), (15, 27, 32), (15, 30, 45), (15, 31, 47), (15, 35,
  41), (15, 36, 44), (15, 39, 43), (16, 21, 39), (16, 23, 27), (16, 24, 26), (16, 25, 38), (16, 28, 33), (16, 30,
  47), (16, 31, 32), (16, 34, 46), (16, 36, 40), (17, 20, 43), (17, 21, 31), (17, 23, 37), (17, 27, 30), (17, 29,
  47), (17, 34, 44), (17, 35, 46), (17, 36, 41), (17, 40, 45), (18, 21, 41), (18, 23, 28), (18, 24, 32), (18, 25,
  30), (18, 27, 35), (18, 31, 45), (18, 34, 40), (18, 36, 46), (18, 38, 47), (19, 21, 35), (19, 25, 37), (19, 27,
  28), (19, 29, 31), (19, 33, 46), (19, 39, 44), (19, 41, 43), (19, 42, 47), (20, 22, 32), (20, 26, 41), (20, 30,
  40), (20, 31, 35), (20, 34, 45), (20, 36, 47), (20, 37, 46), (21, 23, 34), (21, 26, 32), (21, 28, 44), (21, 30,
  46), (21, 33, 38), (22, 26, 37), (22, 27, 47), (22, 31, 42), (22, 33, 39), (22, 35, 44), (22, 36, 45), (22, 38,
  40), (23, 24, 41), (23, 25, 35), (23, 26, 46), (23, 30, 44), (23, 33, 40), (24, 28, 34), (24, 31, 40), (24, 33,
  36), (24, 38, 45), (24, 42, 44), (24, 43, 46), (25, 29, 41), (25, 33, 42), (25, 34, 47), (25, 39, 46), (26, 28,
  39), (26, 29, 44), (26, 35, 40), (27, 29, 45), (27, 31, 33), (27, 34, 39), (27, 40, 42), (28, 30, 41), (28, 32,
  45), (28, 37, 42), (28, 40, 47), (29, 32, 39), (29, 34, 37), (29, 36, 43), (30, 35, 38), (31, 34, 36), (31, 37,
  43), (32, 36, 38), (32, 42, 46), (32, 43, 47), (33, 37, 45), (34, 38, 42), (35, 36, 42), (35, 43, 45), (37, 39,
  47), (37, 41, 44), (38, 43, 44), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (0, 12, 13), (0, 14,
  15), (0, 16, 17), (0, 18, 19), (0, 20, 21), (0, 22, 23), (0, 24, 25), (0, 26, 27), (0, 28, 29), (0, 30, 31), (0,
  32, 33), (0, 34, 35), (0, 36, 37), (0, 38, 39), (0, 40, 41), (0, 42, 43), (0, 44, 45), (0, 46, 47)
]
private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_48 : NuLB 48 276 := by
  apply even_reduce 48 276 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 47 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 24 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 48 0 215243356386240
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 4324) (v := 1) (target := 275)
      (s := 1587) (lam := 34) (w := ![37, 130, 136, 42, 12, 11])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 56954742586382
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 8601) (v := 2) (target := 275)
      (s := 3300) (lam := 71) (w := ![32, 123, 142, 48, 12, 11])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 16753811768256
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 4230) (v := 1) (target := 275)
      (s := 780) (lam := 17) (w := ![26, 119, 147, 53, 13, 10])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 17334421930814
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 8225) (v := 2) (target := 275)
      (s := 7020) (lam := 157) (w := ![23, 107, 157, 58, 13, 10])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 1073741820
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3948) (v := 1) (target := 275)
      (s := 133) (lam := 3) (w := ![17, 103, 162, 63, 14, 9])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 1073741822
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 7473) (v := 2) (target := 275)
      (s := 7308) (lam := 163) (w := ![13, 97, 163, 72, 14, 9])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 4294967292
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3478) (v := 1) (target := 275)
      (s := 85) (lam := 2) (w := ![13, 81, 174, 77, 15, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 4294967294
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 6345) (v := 2) (target := 275)
      (s := 1240) (lam := 29) (w := ![10, 74, 174, 87, 15, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 17179869180
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2820) (v := 1) (target := 275)
      (s := 1240) (lam := 29) (w := ![9, 65, 174, 97, 16, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 17179869182
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 4841) (v := 2) (target := 275)
      (s := 3696) (lam := 85) (w := ![6, 60, 170, 109, 16, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 68719476732
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1974) (v := 1) (target := 275)
      (s := 429) (lam := 10) (w := ![5, 51, 170, 119, 17, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 68719476734
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2961) (v := 2) (target := 275)
      (s := 476) (lam := 11) (w := ![3, 45, 165, 132, 17, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 274877906940
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 940) (v := 1) (target := 275)
      (s := 693) (lam := 16) (w := ![3, 37, 160, 145, 18, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 48 0 274877906942
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 705) (v := 2) (target := 275)
      (s := 6660) (lam := 151) (w := ![1, 33, 151, 160, 18, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 24) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 47) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
