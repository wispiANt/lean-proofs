module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore

@[expose] public section

/-! Frozen w5-design blocks and checked side assignments for order 52. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 52) := [
  (1, 2, 17), (1, 3, 50), (1, 4, 15), (1, 5, 30), (1, 6, 28), (1, 7, 24), (1, 8, 31), (1, 9, 40), (1, 10, 32), (1,
  11, 20), (1, 12, 37), (1, 13, 21), (1, 14, 49), (1, 16, 27), (1, 18, 41), (1, 19, 22), (1, 23, 39), (1, 25, 33),
  (1, 26, 46), (1, 29, 48), (1, 34, 42), (1, 35, 38), (1, 36, 45), (1, 43, 47), (1, 44, 51), (2, 5, 20), (2, 7,
  30), (2, 9, 38), (2, 10, 24), (2, 11, 29), (2, 12, 34), (2, 13, 46), (2, 14, 21), (2, 15, 16), (2, 18, 26), (2,
  19, 44), (2, 22, 35), (2, 23, 33), (2, 25, 48), (2, 27, 28), (2, 31, 36), (2, 32, 50), (2, 37, 42), (2, 39, 43),
  (2, 40, 49), (2, 41, 47), (2, 45, 51), (3, 4, 30), (3, 5, 47), (3, 6, 21), (3, 7, 13), (3, 8, 28), (3, 10, 25),
  (3, 11, 32), (3, 12, 20), (3, 14, 24), (3, 15, 44), (3, 16, 38), (3, 17, 39), (3, 18, 35), (3, 19, 41), (3, 22,
  42), (3, 23, 27), (3, 26, 29), (3, 31, 40), (3, 33, 45), (3, 34, 46), (3, 36, 51), (3, 37, 48), (3, 43, 49), (4,
  6, 43), (4, 7, 32), (4, 8, 27), (4, 9, 48), (4, 10, 23), (4, 11, 24), (4, 12, 29), (4, 13, 42), (4, 14, 51), (4,
  16, 20), (4, 17, 38), (4, 18, 50), (4, 19, 36), (4, 21, 44), (4, 22, 45), (4, 25, 39), (4, 26, 35), (4, 28, 34),
  (4, 31, 33), (4, 37, 49), (4, 40, 47), (4, 41, 46), (5, 6, 13), (5, 8, 45), (5, 9, 34), (5, 10, 37), (5, 11,
  27), (5, 12, 14), (5, 15, 28), (5, 16, 24), (5, 17, 49), (5, 18, 38), (5, 19, 26), (5, 21, 23), (5, 22, 40), (5,
  25, 29), (5, 31, 39), (5, 32, 42), (5, 33, 44), (5, 35, 46), (5, 36, 50), (5, 41, 48), (5, 43, 51), (6, 8, 19),
  (6, 9, 39), (6, 10, 17), (6, 11, 31), (6, 12, 44), (6, 14, 26), (6, 15, 45), (6, 16, 49), (6, 18, 37), (6, 20,
  35), (6, 22, 46), (6, 23, 40), (6, 24, 34), (6, 25, 27), (6, 29, 32), (6, 30, 38), (6, 33, 48), (6, 36, 41), (6,
  42, 51), (6, 47, 50), (7, 8, 38), (7, 9, 33), (7, 10, 44), (7, 11, 46), (7, 12, 50), (7, 14, 17), (7, 15, 48),
  (7, 16, 42), (7, 18, 40), (7, 19, 51), (7, 20, 34), (7, 21, 41), (7, 22, 36), (7, 23, 47), (7, 25, 28), (7, 26,
  31), (7, 27, 29), (7, 35, 37), (7, 39, 49), (7, 43, 45), (8, 10, 22), (8, 11, 17), (8, 12, 42), (8, 13, 39), (8,
  14, 50), (8, 15, 49), (8, 16, 25), (8, 18, 36), (8, 20, 41), (8, 21, 24), (8, 23, 43), (8, 26, 51), (8, 29, 44),
  (8, 30, 32), (8, 33, 35), (8, 34, 40), (8, 37, 47), (8, 46, 48), (9, 10, 50), (9, 11, 14), (9, 12, 32), (9, 13,
  43), (9, 15, 41), (9, 16, 23), (9, 17, 26), (9, 18, 27), (9, 19, 30), (9, 20, 36), (9, 21, 28), (9, 22, 51), (9,
  24, 44), (9, 25, 35), (9, 29, 37), (9, 31, 45), (9, 42, 46), (9, 47, 49), (10, 12, 41), (10, 13, 33), (10, 14,
  40), (10, 16, 26), (10, 18, 51), (10, 19, 27), (10, 20, 45), (10, 21, 31), (10, 28, 48), (10, 29, 47), (10, 30,
  43), (10, 34, 39), (10, 35, 36), (10, 38, 46), (10, 42, 49), (11, 13, 22), (11, 15, 21), (11, 16, 36), (11, 18,
  49), (11, 19, 48), (11, 23, 51), (11, 25, 40), (11, 26, 50), (11, 28, 44), (11, 30, 33), (11, 34, 43), (11, 35,
  42), (11, 37, 39), (11, 38, 47), (11, 41, 45), (12, 15, 17), (12, 16, 48), (12, 18, 33), (12, 19, 46), (12, 21,
  51), (12, 22, 30), (12, 23, 25), (12, 24, 47), (12, 26, 40), (12, 27, 36), (12, 28, 43), (12, 31, 38), (12, 35,
  49), (12, 39, 45), (13, 15, 24), (13, 16, 50), (13, 17, 37), (13, 18, 31), (13, 19, 28), (13, 20, 47), (13, 23,
  35), (13, 25, 45), (13, 26, 32), (13, 27, 34), (13, 29, 36), (13, 30, 49), (13, 38, 51), (13, 40, 48), (13, 41,
  44), (14, 16, 44), (14, 18, 43), (14, 19, 34), (14, 20, 38), (14, 22, 37), (14, 23, 45), (14, 25, 31), (14, 27,
  39), (14, 28, 36), (14, 29, 42), (14, 30, 35), (14, 32, 41), (14, 33, 46), (14, 47, 48), (15, 18, 29), (15, 19,
  47), (15, 20, 33), (15, 22, 27), (15, 23, 36), (15, 25, 30), (15, 26, 34), (15, 31, 51), (15, 32, 37), (15, 35,
  43), (15, 38, 50), (15, 39, 42), (15, 40, 46), (16, 18, 46), (16, 21, 37), (16, 22, 34), (16, 28, 33), (16, 29,
  43), (16, 30, 47), (16, 31, 41), (16, 32, 45), (16, 35, 51), (16, 39, 40), (17, 19, 40), (17, 20, 51), (17, 21,
  25), (17, 22, 24), (17, 23, 48), (17, 27, 30), (17, 28, 47), (17, 29, 45), (17, 31, 32), (17, 33, 43), (17, 34,
  36), (17, 35, 41), (17, 42, 44), (17, 46, 50), (18, 20, 42), (18, 21, 47), (18, 22, 25), (18, 23, 34), (18, 24,
  32), (18, 28, 45), (18, 30, 48), (18, 39, 44), (19, 20, 31), (19, 21, 33), (19, 23, 49), (19, 24, 35), (19, 25,
  42), (19, 29, 50), (19, 32, 39), (19, 37, 43), (19, 38, 45), (20, 22, 43), (20, 24, 30), (20, 25, 49), (20, 26,
  44), (20, 27, 46), (20, 28, 37), (20, 29, 39), (20, 32, 48), (20, 40, 50), (21, 26, 43), (21, 27, 50), (21, 29,
  46), (21, 30, 42), (21, 32, 34), (21, 35, 45), (21, 36, 49), (21, 38, 40), (21, 39, 48), (22, 26, 28), (22, 29,
  31), (22, 32, 38), (22, 33, 49), (22, 39, 47), (22, 41, 50), (22, 44, 48), (23, 24, 29), (23, 26, 37), (23, 28,
  41), (23, 30, 50), (23, 31, 42), (23, 32, 46), (23, 38, 44), (24, 26, 39), (24, 28, 50), (24, 31, 48), (24, 33,
  36), (24, 37, 41), (24, 38, 43), (24, 40, 42), (24, 45, 49), (24, 46, 51), (25, 32, 47), (25, 34, 38), (25, 36,
  46), (25, 37, 51), (25, 41, 43), (25, 44, 50), (26, 30, 36), (26, 33, 41), (26, 38, 49), (26, 42, 48), (26, 45,
  47), (27, 31, 49), (27, 32, 44), (27, 33, 42), (27, 35, 47), (27, 37, 45), (27, 38, 41), (27, 40, 51), (27, 43,
  48), (28, 30, 51), (28, 32, 40), (28, 35, 39), (28, 38, 42), (28, 46, 49), (29, 33, 38), (29, 34, 51), (29, 35,
  40), (29, 41, 49), (30, 34, 41), (30, 37, 44), (30, 39, 46), (30, 40, 45), (31, 34, 47), (31, 35, 44), (31, 37,
  46), (31, 43, 50), (32, 36, 43), (32, 49, 51), (33, 37, 40), (33, 39, 50), (33, 47, 51), (34, 37, 50), (34, 44,
  49), (34, 45, 48), (35, 48, 50), (36, 38, 48), (36, 40, 44), (36, 42, 47), (39, 41, 51), (42, 45, 50), (43, 44,
  46), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (0, 12, 13), (0, 14, 15), (0, 16, 17), (0, 18,
  19), (0, 20, 21), (0, 22, 23), (0, 24, 25), (0, 26, 27), (0, 28, 29), (0, 30, 31), (0, 32, 33), (0, 34, 35), (0,
  36, 37), (0, 38, 39), (0, 40, 41), (0, 42, 43), (0, 44, 45), (0, 46, 47), (0, 48, 49), (0, 50, 51)
]
private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_52 : NuLB 52 325 := by
  apply even_reduce 52 325 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 51 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 26 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 52 0 1059670642126908
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 5525) (v := 1) (target := 324)
      (s := 1625) (lam := 32) (w := ![45, 153, 160, 50, 13, 12])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 1069604750479298
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 10999) (v := 2) (target := 324)
      (s := 4212) (lam := 83) (w := ![39, 146, 166, 57, 13, 12])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 911443397643312
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 5423) (v := 1) (target := 324)
      (s := 3542) (lam := 71) (w := ![32, 142, 172, 62, 14, 11])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 3602876521577534
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 10591) (v := 2) (target := 324)
      (s := 6699) (lam := 134) (w := ![28, 134, 176, 70, 14, 11])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 4294967292
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 5117) (v := 1) (target := 324)
      (s := 630) (lam := 13) (w := ![20, 130, 185, 73, 15, 10])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 4294967294
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 9775) (v := 2) (target := 324)
      (s := 1178) (lam := 25) (w := ![15, 125, 185, 83, 15, 10])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 17179869180
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 4607) (v := 1) (target := 324)
      (s := 4712) (lam := 97) (w := ![15, 109, 194, 90, 16, 9])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 17179869182
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 8551) (v := 2) (target := 324)
      (s := 5049) (lam := 106) (w := ![10, 106, 190, 102, 16, 9])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 68719476732
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3893) (v := 1) (target := 324)
      (s := 9537) (lam := 196) (w := ![9, 93, 196, 110, 17, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 68719476734
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 6919) (v := 2) (target := 324)
      (s := 2100) (lam := 43) (w := ![6, 86, 194, 122, 17, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 274877906940
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2975) (v := 1) (target := 324)
      (s := 540) (lam := 11) (w := ![5, 77, 192, 134, 18, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 274877906942
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 4879) (v := 2) (target := 324)
      (s := 3367) (lam := 69) (w := ![3, 69, 189, 147, 18, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 1099511627772
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1853) (v := 1) (target := 324)
      (s := 9139) (lam := 193) (w := ![4, 54, 193, 157, 19, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 1099511627774
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2431) (v := 2) (target := 324)
      (s := 1482) (lam := 31) (w := ![2, 48, 186, 172, 19, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 52 0 4398046511100
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 527) (v := 1) (target := 324)
      (s := 165) (lam := 4) (w := ![4, 34, 185, 185, 20, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 26) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 51) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
