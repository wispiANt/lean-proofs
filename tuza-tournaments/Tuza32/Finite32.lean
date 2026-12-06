module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore

@[expose] public section

/-! Frozen w5-design blocks and checked side assignments for order 32. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 32) := [
  (1, 2, 26), (1, 3, 23), (1, 4, 11), (1, 5, 15), (1, 6, 13), (1, 7, 9), (1, 8, 12), (1, 10, 19), (1, 14, 25), (1,
  16, 31), (1, 17, 24), (1, 18, 30), (1, 20, 27), (1, 21, 28), (1, 22, 29), (2, 4, 30), (2, 5, 17), (2, 6, 16),
  (2, 8, 18), (2, 9, 25), (2, 10, 31), (2, 11, 21), (2, 12, 19), (2, 13, 27), (2, 14, 20), (2, 15, 28), (2, 22,
  24), (2, 23, 29), (3, 5, 10), (3, 6, 30), (3, 7, 27), (3, 8, 29), (3, 9, 31), (3, 11, 26), (3, 12, 22), (3, 13,
  25), (3, 14, 17), (3, 15, 20), (3, 16, 21), (3, 18, 24), (3, 19, 28), (4, 6, 27), (4, 7, 13), (4, 8, 28), (4, 9,
  21), (4, 10, 16), (4, 12, 25), (4, 14, 18), (4, 15, 22), (4, 17, 29), (4, 19, 20), (4, 23, 26), (4, 24, 31), (5,
  7, 29), (5, 8, 13), (5, 9, 19), (5, 11, 28), (5, 12, 18), (5, 14, 23), (5, 16, 24), (5, 20, 30), (5, 21, 27),
  (5, 22, 25), (5, 26, 31), (6, 8, 17), (6, 9, 11), (6, 10, 14), (6, 12, 20), (6, 15, 21), (6, 18, 26), (6, 19,
  25), (6, 22, 31), (6, 23, 28), (6, 24, 29), (7, 8, 26), (7, 10, 18), (7, 11, 30), (7, 12, 16), (7, 14, 31), (7,
  15, 19), (7, 17, 21), (7, 20, 22), (7, 23, 24), (7, 25, 28), (8, 10, 20), (8, 14, 24), (8, 15, 16), (8, 19, 22),
  (8, 21, 31), (8, 23, 27), (8, 25, 30), (9, 12, 14), (9, 13, 23), (9, 15, 24), (9, 16, 28), (9, 17, 30), (9, 18,
  22), (9, 20, 26), (9, 27, 29), (10, 12, 29), (10, 13, 24), (10, 15, 23), (10, 17, 22), (10, 21, 26), (10, 25,
  27), (10, 28, 30), (11, 12, 31), (11, 13, 22), (11, 14, 19), (11, 15, 25), (11, 16, 29), (11, 17, 23), (11, 18,
  27), (11, 20, 24), (12, 17, 26), (12, 21, 23), (12, 24, 30), (12, 27, 28), (13, 15, 17), (13, 16, 30), (13, 18,
  28), (13, 19, 26), (13, 20, 31), (13, 21, 29), (14, 16, 27), (14, 21, 30), (14, 22, 28), (14, 26, 29), (15, 18,
  29), (15, 26, 30), (15, 27, 31), (16, 18, 20), (16, 22, 26), (16, 23, 25), (17, 19, 27), (17, 20, 28), (17, 25,
  31), (18, 21, 25), (18, 23, 31), (19, 21, 24), (19, 23, 30), (19, 29, 31), (20, 25, 29), (22, 27, 30), (24, 26,
  28), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (0, 12, 13), (0, 14, 15), (0, 16, 17), (0, 18,
  19), (0, 20, 21), (0, 22, 23), (0, 24, 25), (0, 26, 27), (0, 28, 29), (0, 30, 31)
]
private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_32 : NuLB 32 120 := by
  apply even_reduce 32 120 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 31 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 16 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 32 0 3425959104
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1240) (v := 1) (target := 119)
      (s := 1800) (lam := 59) (w := ![14, 55, 59, 17, 8, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 32 0 3288087746
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2449) (v := 2) (target := 119)
      (s := 272) (lam := 9) (w := ![11, 50, 63, 21, 8, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 32 0 1048572
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1178) (v := 1) (target := 119)
      (s := 663) (lam := 23) (w := ![6, 48, 69, 22, 9, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 32 0 1048574
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2201) (v := 2) (target := 119)
      (s := 418) (lam := 15) (w := ![3, 45, 69, 28, 9, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 32 0 4194300
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 992) (v := 1) (target := 119)
      (s := 1045) (lam := 36) (w := ![3, 37, 72, 33, 10, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 32 0 4194302
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1705) (v := 2) (target := 119)
      (s := 1050) (lam := 37) (w := ![2, 30, 74, 39, 10, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 32 0 16777212
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 682) (v := 1) (target := 119)
      (s := 2079) (lam := 74) (w := ![1, 25, 74, 45, 11, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 32 0 16777214
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 961) (v := 2) (target := 119)
      (s := 2024) (lam := 75) (w := ![1, 17, 75, 52, 11, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 32 0 67108860
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 248) (v := 1) (target := 119)
      (s := 1932) (lam := 67) (w := ![0, 16, 67, 62, 12, 3])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 16) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 31) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
