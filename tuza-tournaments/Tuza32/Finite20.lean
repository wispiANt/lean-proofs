module

public import Tuza32.FiniteCases
public import Tuza32.FiniteScore
public import Tuza32.Witness

@[expose] public section

/-! Order 20: the explicit filler with anchor-pair triangles, checked at each score. -/

open Finset
namespace Tuza32.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 20) :=
  Witness.w20.map (fun (i, j, k) => (Fin.ofNat 20 i, Fin.ofNat 20 j, Fin.ofNat 20 k)) ++
    (List.range 9).map (fun i => (0, Fin.ofNat 20 (2*i+2), Fin.ofNat 20 (2*i+3)))

private theorem edgesOK : edgeCheck blocks = true := by decide +kernel

open scoped Classical

/-- The finite packing bound at order 20. -/
theorem nuLB_20 : NuLB 20 45 := by
  apply even_reduce 20 45 (by decide) (by decide)
  intro adj hT x hanchor ha
  have ht : outdeg adj x ≤ 19 := by have := outdeg_rev hT x; omega
  generalize hx : outdeg adj x = a at ha ht
  change 10 ≤ a at ha
  interval_cases a
  · let lab := maskLabels 20 0 246588
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 285) (v := 1) (target := 44)
      (s := 18) (lam := 1) (w := ![4, 20, 21, 6, 5, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 20 0 249614
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 551) (v := 2) (target := 44)
      (s := 308) (lam := 17) (w := ![2, 17, 24, 8, 5, 4])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 20 0 999180
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 247) (v := 1) (target := 44)
      (s := 231) (lam := 13) (w := ![1, 14, 26, 10, 6, 3])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 20 0 261902
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 399) (v := 2) (target := 44)
      (s := 195) (lam := 11) (w := ![0, 11, 26, 14, 6, 3])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 20 0 212988
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 133) (v := 1) (target := 44)
      (s := 35) (lam := 2) (w := ![0, 8, 25, 18, 7, 2])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · let lab := maskLabels 20 0 212990
    refine loss_case hT hx blocks edgesOK lab (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (C := 95) (v := 2) (target := 44)
      (s := 35) (lam := 2) (w := ![0, 4, 24, 23, 7, 2])
      (by decide +kernel) ?_ (by decide +kernel)
    have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY ⊢
    linarith
  · have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hY := even_y_score hT (q := 10) (by decide) hx (by decide) hanchor
    rw [tMin_odd (n := 19) (by decide)] at hY
    norm_num [Nat.choose] at hY
    have hZ : (0 : ℚ) ≤ ∑ j : Fin 4, (yA adj x j : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith


end Tuza32.Finite
