module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore
public import Tuza32.Witness

@[expose] public section

/-! Order 28: the explicit filler with anchor-pair triangles, checked at each score. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 28) :=
  Witness.w28.map (fun (i, j, k) => (Fin.ofNat 28 i, Fin.ofNat 28 j, Fin.ofNat 28 k)) ++
    (List.range 13).map (fun i => (0, Fin.ofNat 28 (2*i+2), Fin.ofNat 28 (2*i+3)))

private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at order 28. -/
theorem nuLB_28 : NuLB 28 91 := by
  apply even_reduce 28 91 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 27 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 14 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 28 0 204673008
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 819) (v := 1) (target := 90)
      (s := 1092) (lam := 41) (w := ![10, 41, 44, 13, 7, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 28 0 53689406
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1611) (v := 2) (target := 90)
      (s := 105) (lam := 4) (w := ![8, 36, 48, 16, 7, 6])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 28 0 204685296
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 765) (v := 1) (target := 90)
      (s := 132) (lam := 5) (w := ![6, 32, 50, 20, 8, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 28 0 214122482
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 1395) (v := 2) (target := 90)
      (s := 80) (lam := 3) (w := ![4, 28, 51, 25, 8, 5])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 28 0 53739504
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 603) (v := 1) (target := 90)
      (s := 1377) (lam := 53) (w := ![3, 23, 53, 29, 9, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 28 0 218042354
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 963) (v := 2) (target := 90)
      (s := 342) (lam := 13) (w := ![1, 20, 52, 35, 9, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 28 0 54525936
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 333) (v := 1) (target := 90)
      (s := 1330) (lam := 51) (w := ![1, 15, 51, 41, 10, 3])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 28 0 204734462
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 315) (v := 2) (target := 90)
      (s := 105) (lam := 4) (w := ![0, 12, 48, 48, 10, 3])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 14) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 27) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
