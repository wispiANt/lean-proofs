module

public import Tuza32.FiniteCases

@[expose] public section

/-! Frozen w3 anchored designs for order 16. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks8 : List (Block 16) := [
  (6, 10, 14), (1, 8, 13), (3, 4, 8), (1, 9, 12), (0, 11, 14), (7, 9, 14), (7, 10, 12), (1, 2, 14), (4, 13, 14),
  (2, 4, 9), (0, 3, 12), (3, 5, 14), (1, 3, 6), (2, 5, 7), (0, 4, 10), (8, 12, 14), (1, 4, 7), (3, 7, 11), (0, 5,
  8), (9, 11, 13), (2, 6, 13), (5, 9, 10), (0, 6, 9), (1, 5, 11), (3, 10, 13), (2, 8, 10), (0, 7, 13), (6, 8, 11),
  (4, 6, 12), (2, 11, 12), (0, 1, 15), (2, 3, 15), (4, 5, 15), (6, 7, 15), (8, 9, 15), (10, 11, 15), (12, 13, 15)
]
private theorem edgesOK8 : edgeCheck blocks8 = true := by decide +kernel

private def blocks9 : List (Block 16) := [
  (4, 7, 14), (4, 8, 9), (0, 10, 14), (0, 2, 12), (3, 4, 12), (1, 10, 13), (1, 2, 4), (1, 11, 14), (0, 3, 7), (1,
  3, 5), (7, 11, 13), (3, 6, 10), (5, 6, 11), (0, 4, 11), (1, 7, 9), (5, 7, 10), (8, 10, 12), (0, 5, 9), (3, 8,
  13), (5, 8, 14), (0, 6, 8), (2, 7, 8), (2, 6, 14), (9, 12, 14), (3, 9, 11), (5, 12, 13), (1, 6, 12), (2, 9, 13),
  (4, 6, 13), (2, 10, 11), (0, 1, 15), (2, 3, 15), (4, 5, 15), (6, 7, 15), (9, 10, 15), (11, 12, 15), (13, 14, 15)
]
private theorem edgesOK9 : edgeCheck blocks9 = true := by decide +kernel

private def blocks10 : List (Block 16) := [
  (2, 12, 14), (0, 2, 5), (4, 9, 10), (1, 10, 14), (3, 5, 6), (7, 9, 12), (4, 11, 12), (2, 4, 8), (0, 3, 12), (7,
  11, 13), (0, 4, 7), (1, 3, 9), (3, 7, 8), (1, 4, 13), (5, 8, 14), (2, 6, 13), (1, 5, 7), (5, 9, 13), (2, 7, 10),
  (0, 6, 11), (5, 10, 12), (3, 10, 13), (3, 11, 14), (6, 8, 10), (1, 6, 12), (2, 9, 11), (0, 8, 13), (4, 6, 14),
  (1, 8, 11), (0, 9, 14), (0, 1, 15), (2, 3, 15), (4, 5, 15), (6, 7, 15), (8, 9, 15), (10, 11, 15), (12, 13, 15)
]
private theorem edgesOK10 : edgeCheck blocks10 = true := by decide +kernel

private def blocks11 : List (Block 16) := [
  (3, 4, 7), (0, 2, 8), (1, 9, 12), (4, 9, 14), (1, 10, 14), (7, 9, 13), (1, 2, 11), (3, 5, 11), (0, 3, 12), (2,
  4, 12), (7, 12, 14), (1, 3, 8), (0, 4, 10), (5, 7, 8), (2, 5, 9), (3, 6, 14), (8, 11, 14), (8, 12, 13), (1, 4,
  13), (2, 6, 13), (0, 5, 14), (0, 6, 9), (1, 5, 6), (2, 7, 10), (3, 9, 10), (5, 10, 12), (10, 11, 13), (0, 7,
  11), (6, 8, 10), (4, 6, 11), (0, 1, 15), (2, 3, 15), (4, 5, 15), (6, 7, 15), (8, 9, 15), (11, 12, 15), (13, 14,
  15)
]
private theorem edgesOK11 : edgeCheck blocks11 = true := by decide +kernel

private def blocks12 : List (Block 16) := [
  (0, 2, 4), (0, 10, 14), (1, 9, 12), (4, 8, 13), (7, 8, 10), (3, 4, 11), (1, 11, 13), (1, 2, 8), (0, 3, 8), (1,
  3, 7), (7, 13, 14), (3, 6, 13), (2, 5, 7), (5, 6, 14), (5, 8, 11), (2, 6, 9), (0, 5, 12), (9, 11, 14), (1, 4,
  14), (3, 9, 10), (5, 9, 13), (0, 6, 11), (1, 5, 10), (0, 7, 9), (3, 12, 14), (6, 8, 12), (4, 6, 10), (2, 10,
  13), (2, 11, 12), (4, 7, 12), (0, 1, 15), (2, 3, 15), (4, 5, 15), (6, 7, 15), (8, 9, 15), (10, 11, 15), (12, 13,
  15)
]
private theorem edgesOK12 : edgeCheck blocks12 = true := by decide +kernel

private def blocks13 : List (Block 16) := [
  (4, 7, 14), (0, 10, 13), (1, 9, 12), (4, 8, 13), (4, 9, 10), (1, 2, 4), (0, 2, 14), (0, 3, 4), (1, 11, 14), (3,
  5, 9), (4, 11, 12), (7, 11, 13), (3, 6, 11), (1, 3, 13), (2, 5, 10), (0, 5, 6), (3, 7, 12), (6, 8, 14), (5, 8,
  11), (3, 8, 10), (2, 6, 12), (1, 5, 7), (2, 7, 8), (10, 12, 14), (0, 7, 9), (5, 12, 13), (1, 6, 10), (2, 9, 11),
  (0, 8, 12), (6, 9, 13), (0, 1, 15), (2, 3, 15), (4, 5, 15), (6, 7, 15), (8, 9, 15), (10, 11, 15), (13, 14, 15)
]
private theorem edgesOK13 : edgeCheck blocks13 = true := by decide +kernel

private def blocks14 : List (Block 16) := [
  (0, 11, 12), (6, 12, 14), (4, 8, 14), (3, 4, 10), (4, 9, 11), (7, 8, 11), (0, 2, 14), (7, 9, 13), (1, 13, 14),
  (0, 3, 9), (2, 4, 6), (1, 2, 11), (7, 10, 14), (3, 5, 13), (5, 6, 10), (1, 3, 7), (3, 6, 11), (2, 5, 9), (0, 4,
  13), (0, 5, 7), (9, 10, 12), (3, 8, 12), (1, 4, 12), (1, 5, 8), (2, 7, 12), (5, 11, 14), (1, 6, 9), (0, 8, 10),
  (6, 8, 13), (2, 10, 13), (0, 1, 15), (2, 3, 15), (4, 5, 15), (6, 7, 15), (8, 9, 15), (10, 11, 15), (12, 13, 15)
]
private theorem edgesOK14 : edgeCheck blocks14 = true := by decide +kernel

private def blocks15 : List (Block 16) := [
  (0, 2, 11), (4, 9, 12), (1, 10, 13), (1, 2, 5), (3, 4, 14), (7, 9, 11), (1, 12, 14), (3, 5, 8), (7, 8, 13), (2,
  4, 7), (7, 10, 14), (0, 3, 12), (5, 6, 10), (1, 3, 7), (0, 4, 8), (3, 6, 11), (8, 11, 12), (5, 7, 12), (2, 6,
  9), (1, 4, 11), (0, 5, 13), (3, 9, 13), (5, 9, 14), (11, 13, 14), (0, 6, 14), (1, 6, 8), (2, 8, 14), (4, 6, 13),
  (2, 10, 12), (0, 9, 10), (0, 1, 15), (2, 3, 15), (4, 5, 15), (6, 7, 15), (8, 9, 15), (10, 11, 15), (12, 13, 15)
]
private theorem edgesOK15 : edgeCheck blocks15 = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at this order. -/
theorem nuLB_16 : NuLB 16 28 := by
  apply maxCycle_reduce 16 28 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 15 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 8 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 16 15 255
    refine loss_case hT hx blocks8 edgesOK8 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 273) (v := 2) (target := 27)
      (s := 14) (lam := 1) (w := ![2, 12, 13, 3, 4, 3])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 16) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 16 15 511
    refine loss_case hT hx blocks9 edgesOK9 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 273) (v := 2) (target := 27)
      (s := 72) (lam := 5) (w := ![1, 9, 15, 5, 4, 3])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 16) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 16 15 1023
    refine loss_case hT hx blocks10 edgesOK10 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 273) (v := 2) (target := 27)
      (s := 225) (lam := 16) (w := ![0, 7, 16, 7, 5, 2])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 16) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 16 15 2047
    refine loss_case hT hx blocks11 edgesOK11 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 273) (v := 2) (target := 27)
      (s := 44) (lam := 3) (w := ![0, 4, 15, 11, 5, 2])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 16) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 16 15 4095
    refine loss_case hT hx blocks12 edgesOK12 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 273) (v := 2) (target := 27)
      (s := 99) (lam := 7) (w := ![0, 2, 14, 14, 6, 1])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 16) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 16 15 8191
    refine loss_case hT hx blocks13 edgesOK13 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 273) (v := 2) (target := 27)
      (s := 156) (lam := 11) (w := ![0, 0, 11, 19, 6, 1])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 16) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 16 15 16383
    refine loss_case hT hx blocks14 edgesOK14 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 273) (v := 2) (target := 27)
      (s := 91) (lam := 6) (w := ![0, 0, 6, 24, 7, 0])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 16) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 16 15 32767
    refine loss_case hT hx blocks15 edgesOK15 lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 273) (v := 2) (target := 27)
      (s := 91) (lam := 6) (w := ![0, 0, 0, 30, 7, 0])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := ybound hT hanchor (by decide)
    rw [tMin_even (n := 16) (by decide)] at hY
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [Nat.choose] at hY ⊢
    linarith


end Tuza32.Finite
