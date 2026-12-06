module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore

@[expose] public section

/-! Frozen w5-design blocks and checked side assignments for order 36. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 36) := [
  (1, 2, 21), (1, 3, 17), (1, 4, 33), (1, 5, 27), (1, 6, 30), (1, 7, 34), (1, 8, 19), (1, 9, 16), (1, 10, 13), (1,
  11, 32), (1, 12, 20), (1, 14, 22), (1, 15, 24), (1, 18, 25), (1, 23, 29), (1, 26, 28), (1, 31, 35), (2, 4, 10),
  (2, 5, 23), (2, 6, 15), (2, 8, 13), (2, 9, 12), (2, 11, 34), (2, 14, 31), (2, 16, 20), (2, 17, 28), (2, 18, 27),
  (2, 19, 22), (2, 24, 26), (2, 25, 35), (2, 29, 33), (2, 30, 32), (3, 5, 19), (3, 6, 13), (3, 7, 12), (3, 8, 18),
  (3, 9, 35), (3, 10, 28), (3, 11, 25), (3, 14, 24), (3, 15, 26), (3, 16, 34), (3, 20, 29), (3, 21, 23), (3, 22,
  30), (3, 27, 33), (3, 31, 32), (4, 6, 25), (4, 7, 18), (4, 8, 15), (4, 9, 19), (4, 11, 28), (4, 12, 16), (4, 13,
  21), (4, 14, 30), (4, 17, 35), (4, 20, 31), (4, 22, 26), (4, 23, 32), (4, 24, 34), (4, 27, 29), (5, 7, 33), (5,
  8, 35), (5, 9, 13), (5, 10, 12), (5, 11, 30), (5, 14, 18), (5, 15, 31), (5, 16, 26), (5, 17, 24), (5, 20, 32),
  (5, 21, 29), (5, 22, 34), (5, 25, 28), (6, 8, 24), (6, 9, 29), (6, 10, 23), (6, 11, 22), (6, 12, 33), (6, 14,
  35), (6, 16, 27), (6, 17, 21), (6, 18, 26), (6, 19, 31), (6, 20, 34), (6, 28, 32), (7, 8, 20), (7, 9, 26), (7,
  10, 29), (7, 11, 15), (7, 13, 24), (7, 14, 23), (7, 16, 25), (7, 17, 27), (7, 19, 32), (7, 21, 28), (7, 22, 31),
  (7, 30, 35), (8, 10, 25), (8, 12, 29), (8, 14, 33), (8, 16, 32), (8, 17, 31), (8, 21, 26), (8, 22, 27), (8, 23,
  34), (8, 28, 30), (9, 11, 21), (9, 14, 25), (9, 15, 32), (9, 17, 23), (9, 18, 20), (9, 22, 33), (9, 24, 30), (9,
  27, 28), (9, 31, 34), (10, 14, 32), (10, 15, 19), (10, 16, 33), (10, 17, 34), (10, 18, 22), (10, 20, 24), (10,
  21, 30), (10, 26, 31), (10, 27, 35), (11, 12, 23), (11, 13, 31), (11, 14, 16), (11, 17, 29), (11, 18, 33), (11,
  19, 24), (11, 20, 27), (11, 26, 35), (12, 14, 28), (12, 17, 25), (12, 18, 30), (12, 19, 21), (12, 22, 35), (12,
  24, 31), (12, 26, 32), (12, 27, 34), (13, 15, 22), (13, 16, 35), (13, 17, 30), (13, 18, 34), (13, 19, 29), (13,
  20, 25), (13, 23, 26), (13, 27, 32), (13, 28, 33), (14, 17, 20), (14, 19, 27), (14, 21, 34), (14, 26, 29), (15,
  16, 28), (15, 17, 33), (15, 18, 29), (15, 20, 30), (15, 21, 35), (15, 23, 27), (15, 25, 34), (16, 18, 21), (16,
  22, 24), (16, 23, 30), (16, 29, 31), (17, 19, 26), (17, 22, 32), (18, 23, 31), (18, 24, 32), (18, 28, 35), (19,
  20, 35), (19, 23, 25), (19, 28, 34), (19, 30, 33), (20, 22, 28), (20, 26, 33), (21, 24, 33), (21, 25, 32), (21,
  27, 31), (22, 25, 29), (23, 24, 28), (23, 33, 35), (24, 29, 35), (25, 27, 30), (25, 31, 33), (26, 30, 34), (29,
  32, 34), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (0, 12, 13), (0, 14, 15), (0, 16, 17), (0, 18,
  19), (0, 20, 21), (0, 22, 23), (0, 24, 25), (0, 26, 27), (0, 28, 29), (0, 30, 31), (0, 32, 33), (0, 34, 35)
]
private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_36 : NuLB 36 153 := by
  apply even_reduce 36 153 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 35 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 18 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 36 0 52408077552
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1785) (v := 1) (target := 152)
      (s := 2448) (lam := 71) (w := ![19, 71, 74, 23, 9, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 859831346
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3535) (v := 2) (target := 152)
      (s := 2280) (lam := 67) (w := ![14, 67, 80, 26, 9, 8])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 68703694896
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1715) (v := 1) (target := 152)
      (s := 100) (lam := 3) (w := ![10, 63, 85, 29, 10, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 4194302
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 3255) (v := 2) (target := 152)
      (s := 735) (lam := 23) (w := ![8, 54, 92, 33, 10, 7])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 16777212
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1505) (v := 1) (target := 152)
      (s := 429) (lam := 14) (w := ![7, 45, 98, 37, 11, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 16777214
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 2695) (v := 2) (target := 152)
      (s := 92) (lam := 3) (w := ![5, 39, 99, 44, 11, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 67108860
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1155) (v := 1) (target := 152)
      (s := 3036) (lam := 97) (w := ![4, 34, 97, 52, 12, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 67108862
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1855) (v := 2) (target := 152)
      (s := 1500) (lam := 47) (w := ![2, 30, 94, 61, 12, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 268435452
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 665) (v := 1) (target := 152)
      (s := 585) (lam := 19) (w := ![2, 22, 95, 68, 13, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 268435454
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 735) (v := 2) (target := 152)
      (s := 216) (lam := 7) (w := ![1, 17, 91, 78, 13, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 36 0 1073741820
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 35) (v := 1) (target := 152)
      (s := 63) (lam := 2) (w := ![1, 13, 84, 89, 14, 3])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 18) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 35) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
