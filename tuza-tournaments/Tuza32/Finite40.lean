module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore

@[expose] public section

/-! Frozen w5-design blocks and checked side assignments for order 40. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 40) := [
  (1, 2, 38), (1, 3, 14), (1, 4, 27), (1, 5, 35), (1, 6, 32), (1, 7, 28), (1, 8, 11), (1, 9, 30), (1, 10, 20), (1,
  12, 21), (1, 13, 25), (1, 15, 22), (1, 16, 29), (1, 17, 24), (1, 18, 23), (1, 19, 36), (1, 26, 39), (1, 31, 34),
  (1, 33, 37), (2, 5, 18), (2, 7, 20), (2, 9, 25), (2, 10, 23), (2, 11, 19), (2, 12, 35), (2, 13, 31), (2, 14,
  33), (2, 15, 27), (2, 16, 22), (2, 17, 34), (2, 21, 36), (2, 24, 30), (2, 26, 29), (2, 28, 39), (2, 32, 37), (3,
  4, 35), (3, 5, 29), (3, 6, 8), (3, 7, 17), (3, 10, 36), (3, 11, 13), (3, 12, 26), (3, 15, 18), (3, 16, 38), (3,
  19, 39), (3, 20, 31), (3, 21, 28), (3, 22, 30), (3, 23, 37), (3, 24, 33), (3, 25, 34), (3, 27, 32), (4, 6, 15),
  (4, 7, 30), (4, 8, 26), (4, 9, 36), (4, 10, 38), (4, 11, 29), (4, 12, 23), (4, 13, 28), (4, 14, 34), (4, 16,
  21), (4, 17, 37), (4, 18, 39), (4, 19, 20), (4, 22, 32), (4, 24, 31), (4, 25, 33), (5, 6, 31), (5, 8, 17), (5,
  9, 11), (5, 10, 24), (5, 12, 33), (5, 13, 15), (5, 14, 36), (5, 16, 28), (5, 19, 22), (5, 20, 34), (5, 21, 39),
  (5, 23, 26), (5, 25, 32), (5, 27, 38), (5, 30, 37), (6, 9, 16), (6, 10, 29), (6, 11, 27), (6, 12, 17), (6, 13,
  23), (6, 14, 19), (6, 18, 26), (6, 20, 30), (6, 21, 24), (6, 22, 37), (6, 25, 36), (6, 28, 35), (6, 33, 39), (6,
  34, 38), (7, 8, 39), (7, 9, 35), (7, 10, 26), (7, 11, 14), (7, 12, 32), (7, 13, 33), (7, 15, 23), (7, 16, 24),
  (7, 18, 36), (7, 19, 38), (7, 21, 29), (7, 22, 34), (7, 25, 37), (7, 27, 31), (8, 10, 25), (8, 12, 24), (8, 13,
  16), (8, 14, 21), (8, 15, 31), (8, 18, 29), (8, 19, 32), (8, 20, 37), (8, 22, 27), (8, 23, 35), (8, 28, 34), (8,
  30, 33), (8, 36, 38), (9, 10, 37), (9, 12, 29), (9, 13, 18), (9, 14, 17), (9, 15, 24), (9, 19, 23), (9, 20, 39),
  (9, 21, 27), (9, 22, 31), (9, 26, 28), (9, 32, 34), (9, 33, 38), (10, 12, 22), (10, 13, 35), (10, 14, 28), (10,
  16, 32), (10, 17, 30), (10, 18, 34), (10, 19, 31), (10, 21, 33), (10, 27, 39), (11, 15, 37), (11, 16, 34), (11,
  17, 39), (11, 18, 38), (11, 20, 35), (11, 21, 23), (11, 22, 33), (11, 24, 26), (11, 25, 28), (11, 30, 36), (11,
  31, 32), (12, 14, 20), (12, 15, 36), (12, 16, 37), (12, 18, 31), (12, 19, 28), (12, 25, 27), (12, 30, 38), (12,
  34, 39), (13, 17, 32), (13, 19, 26), (13, 20, 24), (13, 21, 34), (13, 22, 38), (13, 27, 36), (13, 29, 37), (13,
  30, 39), (14, 16, 27), (14, 18, 30), (14, 22, 39), (14, 23, 25), (14, 24, 35), (14, 26, 38), (14, 29, 32), (14,
  31, 37), (15, 16, 39), (15, 17, 35), (15, 19, 33), (15, 20, 28), (15, 21, 32), (15, 25, 30), (15, 26, 34), (15,
  29, 38), (16, 18, 25), (16, 20, 26), (16, 23, 36), (16, 30, 35), (16, 31, 33), (17, 19, 27), (17, 20, 36), (17,
  21, 25), (17, 22, 29), (17, 23, 31), (17, 26, 33), (17, 28, 38), (18, 20, 27), (18, 21, 37), (18, 22, 35), (18,
  24, 32), (18, 28, 33), (19, 21, 30), (19, 24, 29), (19, 25, 35), (19, 34, 37), (20, 22, 25), (20, 29, 33), (20,
  32, 38), (21, 26, 31), (21, 35, 38), (22, 24, 28), (22, 26, 36), (23, 24, 38), (23, 27, 33), (23, 28, 30), (23,
  29, 34), (23, 32, 39), (24, 34, 36), (24, 37, 39), (25, 29, 39), (25, 31, 38), (26, 30, 32), (26, 35, 37), (27,
  28, 37), (27, 29, 35), (27, 30, 34), (28, 32, 36), (29, 31, 36), (31, 35, 39), (33, 35, 36), (0, 2, 3), (0, 4,
  5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (0, 12, 13), (0, 14, 15), (0, 16, 17), (0, 18, 19), (0, 20, 21), (0, 22,
  23), (0, 24, 25), (0, 26, 27), (0, 28, 29), (0, 30, 31), (0, 32, 33), (0, 34, 35), (0, 36, 37), (0, 38, 39)
]
private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_40 : NuLB 40 190 := by
  apply even_reduce 40 190 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 39 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 20 ≤ a at ha
  interval_cases a
  · let lab0 := maskLabels 40 0 67851045948
    let lab1 := maskLabels 40 0 260982426828
    refine two_loss_case hT hx blocks edgesOK lab0 lab1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (k₀ := 1) (k₁ := 3)
      (C := 2470) (v := 1) (target := 189)
      (s := 1805) (lam := 187) (w := ![98, 352, 374, 112, 40, 36])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 258758357054
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 4901) (v := 2) (target := 189)
      (s := 270) (lam := 7) (w := ![20, 83, 98, 33, 10, 9])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 16374304752
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2392) (v := 1) (target := 189)
      (s := 187) (lam := 5) (w := ![15, 80, 101, 38, 11, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 1034822087486
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 4589) (v := 2) (target := 189)
      (s := 184) (lam := 5) (w := ![11, 75, 105, 43, 11, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 1095484293360
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2158) (v := 1) (target := 189)
      (s := 460) (lam := 13) (w := ![11, 60, 117, 46, 12, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 67108862
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3965) (v := 2) (target := 189)
      (s := 1400) (lam := 41) (w := ![9, 51, 123, 51, 12, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 268435452
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1768) (v := 1) (target := 189)
      (s := 4225) (lam := 121) (w := ![6, 48, 121, 59, 13, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 268435454
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3029) (v := 2) (target := 189)
      (s := 351) (lam := 10) (w := ![4, 42, 120, 68, 13, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 1073741820
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1222) (v := 1) (target := 189)
      (s := 594) (lam := 17) (w := ![4, 34, 119, 77, 14, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 1073741822
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1781) (v := 2) (target := 189)
      (s := 2030) (lam := 57) (w := ![2, 30, 114, 88, 14, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 4294967292
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 520) (v := 1) (target := 189)
      (s := 3915) (lam := 113) (w := ![2, 22, 113, 97, 15, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 40 0 4294967294
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 221) (v := 2) (target := 189)
      (s := 3720) (lam := 107) (w := ![1, 17, 107, 109, 15, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 20) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 39) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
