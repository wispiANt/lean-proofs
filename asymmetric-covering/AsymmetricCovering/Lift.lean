module
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! The distinct-syndrome count in Liu's Claim 3.1 with arbitrary sets of
reachable labels. Empty sets are allowed, as needed at an all-ones block. -/
public section
namespace AsymmetricCovering
open Matrix Finset

theorem syndrome_count {R : ℕ} {K : Type} [CommRing K] [DecidableEq K]
    (v base : Fin R → K) (U : Fin R → Finset K)
    (hv : ∀ i j, i < j → IsUnit (v j - v i)) :
    ((Fintype.piFinset U).image (fun x => base + x ᵥ* vandermonde v)).card =
      ∏ i, (U i).card := by
  have hu : IsUnit (vandermonde v) := by
    rw [isUnit_iff_isUnit_det, det_vandermonde, IsUnit.prod_univ_iff]
    intro i
    rw [IsUnit.prod_iff]
    exact fun j hj => hv i j (mem_Ioi.mp hj)
  rw [card_image_of_injective, Fintype.card_piFinset]
  exact fun _ _ h => vecMul_injective_of_isUnit hu (add_left_cancel h)

theorem missing_product {I : Type} (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 1) (S : Finset I) :
    1 - ∏ i ∈ S, p i ≤ ∑ i ∈ S, (1 - p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have h : ∏ j ∈ S, p j ≤ 1 := by
      clear ih hi
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j T hj ht =>
        rw [prod_insert hj]
        exact (mul_le_of_le_one_left (prod_nonneg (fun w _ => hp w)) (hp' j)).trans ht
    linarith [mul_nonneg (sub_nonneg.mpr (hp' i)) (sub_nonneg.mpr h)]

/-- A witness may depend on the word. The right side has no dependence on
which parity correction was chosen. -/
theorem missing_all {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 1) (S : Finset I) :
    1 - ∏ i ∈ S, p i ≤ ∑ i, (1 - p i) :=
  (missing_product p hp hp' S).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sub_nonneg.mpr (hp' i)))

end AsymmetricCovering
