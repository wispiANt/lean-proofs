module

public import Tuza32.FiniteOddCases

@[expose] public section

/-! Order 23: a checked five-block design and the balanced anchored extension. -/
open Finset
namespace Tuza32.Finite
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private def blocks : List (Block 23) := [
  (1, 2, 12), (1, 3, 10), (1, 4, 19), (1, 5, 18), (1, 6, 21), (1, 7, 11), (1, 8, 14), (1, 9, 17), (1, 13, 15), (1,
  16, 20), (2, 5, 14), (2, 7, 20), (2, 9, 18), (2, 10, 17), (2, 11, 21), (2, 13, 16), (2, 15, 19), (3, 4, 17), (3,
  5, 12), (3, 6, 18), (3, 7, 8), (3, 11, 15), (3, 13, 21), (3, 14, 20), (3, 16, 19), (4, 6, 15), (4, 7, 16), (4,
  8, 21), (4, 9, 12), (4, 10, 18), (4, 11, 20), (4, 13, 14), (5, 6, 19), (5, 8, 13), (5, 9, 15), (5, 10, 20), (5,
  11, 17), (5, 16, 21), (6, 8, 20), (6, 9, 10), (6, 11, 14), (6, 12, 16), (6, 13, 17), (7, 9, 21), (7, 10, 15),
  (7, 12, 14), (7, 13, 19), (7, 17, 18), (8, 10, 16), (8, 11, 19), (8, 12, 18), (8, 15, 17), (9, 11, 16), (9, 13,
  20), (9, 14, 19), (10, 12, 19), (10, 14, 21), (11, 13, 18), (12, 15, 21), (12, 17, 20), (14, 16, 18), (15, 18,
  20), (17, 19, 21), (2, 4, 22), (5, 7, 22), (9, 3, 22), (11, 12, 22), (13, 10, 22), (15, 16, 22), (17, 14, 22),
  (19, 20, 22), (21, 18, 22), (0, 2, 3), (0, 4, 5), (0, 6, 7), (0, 8, 9), (0, 10, 11), (0, 12, 13), (0, 14, 15),
  (0, 16, 17), (0, 18, 19), (0, 20, 21), (0, 1, 22)
]
private theorem edgesOK : edgeCheck blocks = true := by decide +kernel
private def k5 : Finset (Fin 23) := {0, 1, 2, 3, 4}
private def k5blocks : List (Block 23) := [
  (0, 5, 16), (0, 6, 21), (0, 7, 15), (0, 8, 10), (0, 9, 14), (0, 11, 18), (0, 12, 17), (0, 13, 22), (0, 19, 20),
  (1, 5, 14), (1, 6, 11), (1, 7, 22), (1, 8, 16), (1, 9, 15), (1, 10, 20), (1, 12, 19), (1, 13, 17), (1, 18, 21),
  (2, 5, 12), (2, 6, 9), (2, 7, 10), (2, 8, 11), (2, 13, 15), (2, 14, 19), (2, 16, 20), (2, 17, 21), (2, 18, 22),
  (3, 5, 22), (3, 6, 16), (3, 7, 21), (3, 8, 12), (3, 9, 18), (3, 10, 15), (3, 11, 20), (3, 13, 19), (3, 14, 17),
  (4, 5, 10), (4, 6, 15), (4, 7, 8), (4, 9, 11), (4, 12, 14), (4, 13, 21), (4, 16, 18), (4, 17, 20), (4, 19, 22),
  (5, 6, 8), (5, 7, 20), (5, 9, 17), (5, 11, 13), (5, 15, 21), (5, 18, 19), (6, 7, 14), (6, 10, 22), (6, 12, 13),
  (6, 17, 19), (6, 18, 20), (7, 9, 12), (7, 11, 19), (7, 13, 18), (7, 16, 17), (8, 9, 13), (8, 14, 18), (8, 15,
  20), (8, 17, 22), (8, 19, 21), (9, 10, 19), (9, 16, 22), (9, 20, 21), (10, 11, 12), (10, 13, 16), (10, 14, 21),
  (10, 17, 18), (11, 14, 16), (11, 15, 17), (11, 21, 22), (12, 15, 18), (12, 16, 21), (12, 20, 22), (13, 14, 20),
  (14, 15, 22), (15, 16, 19)
]
private theorem k5OK : edgeCheck k5blocks = true := by decide +kernel

open scoped Classical

theorem nuLB_23 : NuLB 23 61 := by
  intro adj hT
  by_cases hr : (regular adj 11).card < 17
  · obtain ⟨P, hp, hP⟩ := five_block_bound hT k5 (by decide +kernel) k5blocks k5OK (by decide +kernel)
    have hS := odd_score hT (q := 11) (by decide)
    rw [tMin_odd (n := 23) (by decide)] at hS
    have hr' : ((regular adj 11).card : ℚ) ≤ 16 := by exact_mod_cast (show (regular adj 11).card ≤ 16 by omega)
    norm_num [show k5blocks.length = 81 by decide +kernel, Nat.choose] at hS hP
    have h : (60 : ℚ) < (P.card : ℚ) := by linarith
    have h' : 60 < P.card := by exact_mod_cast h
    exact ⟨P, hp, by omega⟩
  · have hR : 17 ≤ (regular adj 11).card := by omega
    obtain ⟨x, hx, hy⟩ := odd_cycle_cap hT (q := 11) (cut := 17) (base := 506)
      (C := 316201) (v := 680) (by decide)
      (by rw [tMin_odd (n := 23) (by decide)]; norm_num [Nat.choose]) (by decide) (by decide)
      (by decide +kernel) hR
    let lab0 := maskLabels 23 0 16370
    let lab1 := maskLabels 23 0 8372236
    exact odd_mixed_case hT (by decide) hx blocks edgesOK lab0 lab1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (target := 60)
      (s := 605) (lam := 58) (w := ![14, 58, 58, 14, 10, 10])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hy (by decide +kernel)


end Tuza32.Finite
