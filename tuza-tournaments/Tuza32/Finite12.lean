module

public import Tuza32.FiniteCases

@[expose] public section

/-! Frozen w3 anchored designs for order 12. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks6 : List (Block 12) := [
  (0, 2, 4), (4, 6, 10), (2, 5, 8), (1, 2, 10), (0, 3, 6), (1, 3, 9), (5, 6, 9), (2, 7, 9), (1, 4, 7), (3, 4, 8),
  (0, 5, 7), (7, 8, 10), (1, 6, 8), (3, 5, 10), (0, 9, 10), (0, 1, 11), (2, 3, 11), (4, 5, 11), (6, 7, 11), (8, 9,
  11)
]
private theorem edgesOK6 : edgeCheck blocks6 = true := by decide +kernel

private def blocks7 : List (Block 12) := [
  (0, 2, 8), (2, 4, 10), (2, 5, 9), (1, 3, 5), (0, 3, 7), (2, 6, 7), (1, 4, 6), (0, 4, 9), (5, 7, 10), (0, 5, 6),
  (3, 4, 8), (6, 8, 9), (1, 7, 9), (1, 8, 10), (3, 6, 10), (0, 1, 11), (2, 3, 11), (4, 5, 11), (7, 8, 11), (9, 10,
  11)
]
private theorem edgesOK7 : edgeCheck blocks7 = true := by decide +kernel

private def blocks8 : List (Block 12) := [
  (2, 4, 7), (0, 2, 10), (2, 5, 8), (3, 5, 10), (2, 6, 9), (0, 3, 9), (4, 8, 10), (1, 3, 8), (1, 4, 9), (3, 4, 6),
  (0, 5, 6), (1, 5, 7), (7, 9, 10), (1, 6, 10), (0, 7, 8), (0, 1, 11), (2, 3, 11), (4, 5, 11), (6, 7, 11), (8, 9,
  11)
]
private theorem edgesOK8 : edgeCheck blocks8 = true := by decide +kernel

private def blocks9 : List (Block 12) := [
  (2, 4, 8), (2, 5, 7), (1, 2, 10), (0, 3, 5), (2, 6, 9), (1, 3, 8), (1, 4, 7), (0, 4, 10), (5, 8, 9), (1, 5, 6),
  (3, 4, 9), (7, 8, 10), (0, 6, 8), (0, 7, 9), (3, 6, 10), (0, 1, 11), (2, 3, 11), (4, 5, 11), (6, 7, 11), (9, 10,
  11)
]
private theorem edgesOK9 : edgeCheck blocks9 = true := by decide +kernel

private def blocks10 : List (Block 12) := [
  (2, 4, 7), (1, 2, 6), (0, 2, 9), (4, 6, 10), (2, 5, 8), (1, 3, 5), (0, 3, 10), (5, 6, 9), (0, 4, 8), (1, 4, 9),
  (0, 5, 7), (7, 9, 10), (3, 6, 8), (1, 8, 10), (0, 1, 11), (2, 3, 11), (4, 5, 11), (6, 7, 11), (8, 9, 11)
]
private theorem edgesOK10 : edgeCheck blocks10 = true := by decide +kernel

private def blocks11 : List (Block 12) := [
  (1, 2, 4), (0, 2, 5), (4, 6, 10), (4, 7, 9), (0, 3, 7), (2, 6, 9), (1, 3, 10), (2, 8, 10), (5, 7, 10), (1, 5,
  6), (3, 4, 8), (0, 6, 8), (3, 5, 9), (1, 7, 8), (0, 9, 10), (0, 1, 11), (2, 3, 11), (4, 5, 11), (6, 7, 11), (8,
  9, 11)
]
private theorem edgesOK11 : edgeCheck blocks11 = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_12 : NuLB 12 15 := by
  apply maxCycle_reduce 12 15 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 11 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 6 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 12 11 63
    refine loss_case hT hx blocks6 edgesOK6 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 105) (v := 2) (target := 14)
      (s := 75) (lam := 8) (w := ![1, 5, 8, 1, 3, 2])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 12) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 12 11 127
    refine loss_case hT hx blocks7 edgesOK7 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 105) (v := 2) (target := 14)
      (s := 21) (lam := 2) (w := ![0, 4, 8, 3, 3, 2])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 12) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 12 11 255
    refine loss_case hT hx blocks8 edgesOK8 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 105) (v := 2) (target := 14)
      (s := 28) (lam := 3) (w := ![0, 2, 9, 4, 4, 1])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 12) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 12 11 511
    refine loss_case hT hx blocks9 edgesOK9 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 105) (v := 2) (target := 14)
      (s := 9) (lam := 1) (w := ![0, 0, 8, 7, 4, 1])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 12) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 12 11 1023
    refine loss_case hT hx blocks10 edgesOK10 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 105) (v := 2) (target := 14)
      (s := 45) (lam := 4) (w := ![0, 0, 4, 10, 5, 0])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 12) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 12 11 2047
    refine loss_case hT hx blocks11 edgesOK11 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 105) (v := 2) (target := 14)
      (s := 11) (lam := 1) (w := ![0, 0, 0, 15, 5, 0])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 12) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith


end Tuza32.Finite
