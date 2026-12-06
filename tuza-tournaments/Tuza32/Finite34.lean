module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore

@[expose] public section

/-! Frozen w5-design blocks and checked side assignments for order 34. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 34) := [
  (1, 2, 22), (1, 3, 28), (1, 4, 30), (1, 5, 20), (1, 6, 13), (1, 7, 15), (1, 8, 14), (1, 9, 10), (1, 11, 29), (1,
  12, 24), (1, 16, 31), (1, 17, 21), (1, 18, 26), (1, 19, 32), (1, 23, 27), (1, 25, 33), (2, 5, 25), (2, 7, 33),
  (2, 9, 16), (2, 10, 15), (2, 11, 26), (2, 12, 14), (2, 13, 28), (2, 17, 29), (2, 18, 31), (2, 19, 23), (2, 20,
  24), (2, 21, 30), (2, 27, 32), (3, 4, 10), (3, 5, 19), (3, 6, 12), (3, 7, 30), (3, 8, 31), (3, 11, 25), (3, 13,
  22), (3, 14, 33), (3, 15, 24), (3, 16, 18), (3, 17, 27), (3, 20, 23), (3, 21, 29), (3, 26, 32), (4, 6, 25), (4,
  7, 17), (4, 8, 15), (4, 9, 11), (4, 12, 31), (4, 13, 14), (4, 16, 22), (4, 18, 24), (4, 19, 21), (4, 20, 27),
  (4, 23, 29), (4, 26, 33), (4, 28, 32), (5, 6, 23), (5, 8, 10), (5, 9, 18), (5, 11, 14), (5, 12, 16), (5, 13,
  29), (5, 15, 26), (5, 17, 33), (5, 21, 28), (5, 22, 31), (5, 24, 27), (5, 30, 32), (6, 8, 30), (6, 9, 20), (6,
  10, 14), (6, 11, 16), (6, 15, 22), (6, 17, 24), (6, 18, 29), (6, 19, 26), (6, 21, 32), (6, 27, 33), (6, 28, 31),
  (7, 8, 29), (7, 9, 24), (7, 10, 28), (7, 11, 27), (7, 12, 32), (7, 13, 16), (7, 14, 18), (7, 19, 31), (7, 20,
  22), (7, 21, 25), (7, 23, 26), (8, 11, 19), (8, 12, 18), (8, 13, 23), (8, 16, 27), (8, 17, 28), (8, 20, 33), (8,
  21, 22), (8, 24, 26), (8, 25, 32), (9, 12, 29), (9, 13, 32), (9, 14, 31), (9, 15, 28), (9, 17, 25), (9, 19, 33),
  (9, 21, 23), (9, 22, 26), (9, 27, 30), (10, 12, 21), (10, 16, 33), (10, 17, 32), (10, 18, 22), (10, 19, 27),
  (10, 20, 29), (10, 23, 30), (10, 24, 31), (10, 25, 26), (11, 13, 33), (11, 15, 20), (11, 17, 23), (11, 18, 30),
  (11, 21, 31), (11, 22, 32), (11, 24, 28), (12, 15, 23), (12, 17, 20), (12, 19, 28), (12, 22, 33), (12, 25, 27),
  (12, 26, 30), (13, 15, 25), (13, 17, 19), (13, 18, 27), (13, 20, 31), (13, 21, 26), (13, 24, 30), (14, 16, 23),
  (14, 19, 25), (14, 20, 26), (14, 21, 27), (14, 22, 28), (14, 24, 32), (14, 29, 30), (15, 17, 18), (15, 19, 30),
  (15, 21, 33), (15, 27, 31), (15, 29, 32), (16, 19, 29), (16, 20, 32), (16, 21, 24), (16, 25, 30), (16, 26, 28),
  (17, 22, 30), (17, 26, 31), (18, 20, 25), (18, 23, 32), (18, 28, 33), (19, 22, 24), (20, 28, 30), (22, 27, 29),
  (23, 25, 28), (23, 31, 33), (24, 29, 33), (25, 29, 31), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11),
  (0, 12, 13), (0, 14, 15), (0, 16, 17), (0, 18, 19), (0, 20, 21), (0, 22, 23), (0, 24, 25), (0, 26, 27), (0, 28,
  29), (0, 30, 31), (0, 32, 33)
]
private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_34 : NuLB 34 136 := by
  apply even_reduce 34 136 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 33 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 17 ≤ a at ha
  interval_cases a
  · let lab0 := maskLabels 34 0 13703639102
    let lab1 := maskLabels 34 0 13703778098
    refine two_loss_case hT hx blocks edgesOK lab0 lab1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (k₀ := 1) (k₁ := 3)
      (C := 1496) (v := 1) (target := 135)
      (s := 204) (lam := 25) (w := ![65, 250, 262, 83, 32, 32])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 34 0 16927411212
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2959) (v := 2) (target := 135)
      (s := 2295) (lam := 71) (w := ![13, 58, 71, 23, 9, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 34 0 13894745906
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1430) (v := 1) (target := 135)
      (s := 1729) (lam := 54) (w := ![9, 54, 74, 28, 9, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 34 0 13895725836
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2695) (v := 2) (target := 135)
      (s := 520) (lam := 17) (w := ![6, 51, 76, 32, 10, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 34 0 4194302
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1232) (v := 1) (target := 135)
      (s := 840) (lam := 29) (w := ![5, 39, 87, 34, 10, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 34 0 16777212
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2167) (v := 2) (target := 135)
      (s := 2541) (lam := 83) (w := ![3, 37, 83, 42, 11, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 34 0 16777214
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 902) (v := 1) (target := 135)
      (s := 1265) (lam := 42) (w := ![2, 30, 84, 49, 11, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 34 0 67108860
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1375) (v := 2) (target := 135)
      (s := 216) (lam := 7) (w := ![0, 28, 80, 57, 12, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 34 0 67108862
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 440) (v := 1) (target := 135)
      (s := 30) (lam := 1) (w := ![0, 20, 80, 65, 12, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 34 0 268435452
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 319) (v := 2) (target := 135)
      (s := 2275) (lam := 74) (w := ![0, 16, 74, 75, 13, 3])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 17) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 33) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
