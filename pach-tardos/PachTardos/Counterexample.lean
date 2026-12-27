module

public import PachTardos.Definitions
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PT
open Finset

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private lemma massA : mass exampleP exampleA = 1757/2000 := by
  have h : exampleA =
      {{0,1},{0,2},{0,3},{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} := by decide
  rw [h]
  simp (disch := decide) only [mass, sum_insert, sum_singleton, Fin.prod_univ_four]
  norm_num [exampleP, Fin.ext_iff]

private lemma starValue : G exampleP 1 0 = 17/20 := by
  have h : cut (first 4 1) 0 =
      {{0},{0,1},{0,2},{0,3},{0,1,2},{0,1,3},{0,2,3},{0,1,2,3}} := by decide
  change mass exampleP (cut (first 4 1) 0) = _
  rw [h]
  simp (disch := decide) only [mass, sum_insert, sum_singleton, Fin.prod_univ_four]
  norm_num [exampleP, Fin.ext_iff]

private lemma majorityValue : G exampleP 1 1 = 847/1000 := by
  have h : cut (first 4 3) 1 =
      {{0,1},{0,2},{1,2},{0,1,2},{0,1,3},{0,2,3},{1,2,3},{0,1,2,3}} := by decide
  change mass exampleP (cut (first 4 3) 1) = _
  rw [h]
  simp (disch := decide) only [mass, sum_insert, sum_singleton, Fin.prod_univ_four]
  norm_num [exampleP, Fin.ext_iff]

theorem aboveHalf_proof : AboveHalf := by
  refine ⟨?_, ?_, ?_, massA, ?_⟩
  · intro i j hij
    by_cases h : j = 0
    · have hi : i = 0 := by omega
      simp [h,hi]
    · simp only [exampleP, if_neg h]
      split <;> norm_num
  · intro i
    unfold exampleP
    split <;> norm_num
  · unfold cross
    decide
  · intro s hs
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · rw [massA, starValue]
      norm_num
    · rw [massA, majorityValue]
      norm_num

end PT
