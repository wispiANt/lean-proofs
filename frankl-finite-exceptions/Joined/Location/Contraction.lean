module

public import Mathlib.Order.Fin.Basic
public import Joined.Location.RegressionFinite
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset LastTools

noncomputable section

private theorem insertion_complement {M : ℕ} (x : Fin (M+1)) :
    (Finset.univ : Row M).map x.succAboveEmb = (Finset.univ : Row (M+1)).erase x := by
  ext y
  rw [Finset.mem_map]
  simp only [Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  change y ∈ Set.range x.succAbove ↔ y ≠ x
  rw [Fin.range_succAbove]
  rfl

private theorem insertion_slice {M : ℕ} (x : Fin (M+1)) (d : ℕ) :
    (slice M d).map (Finset.mapEmbedding x.succAboveEmb).toEmbedding =
      ((Finset.univ : Row (M+1)).erase x).powersetCard d := by
  rw [← insertion_complement]
  exact (Finset.powersetCard_map x.succAboveEmb d Finset.univ).symm

theorem insertion_score_mean {M : ℕ} (x : Fin (M+1)) (d : ℕ)
    (g : Test (M+1)) :
    expectation (slice M d) (fun Y => g (Y.map x.succAboveEmb)) =
      smean ((Finset.univ : Row (M+1)).erase x) d g := by
  rw [smean_eq]
  unfold expectation
  rw [← insertion_slice x]
  simp [Finset.sum_map, Finset.card_powersetCard, slice]

/-- Inserting a zero at a uniformly chosen position in a prescribed
nonempty prefix of the original word. -/
def prefixContraction {M : ℕ} (I : Finset (Fin (M+1))) (g : Test (M+1)) :
    Test M := fun Y => (∑ i ∈ I, g (Y.map i.succAboveEmb))/I.card

/-- The left end of Lemma 19.7, with the insertion implemented on finite
rows and exactly the conditional regression gain in the paper. -/
theorem prefix_contraction_gain {M d : ℕ} (hd : 0 < d) (hdM : d ≤ M)
    (I : Finset (Fin (M+1))) (hI : I.Nonempty) (g : Test (M+1)) :
    let p : ℝ := (d : ℝ)/((M : ℝ)+1)
    Real.sqrt (2*Real.pi) *
      (expectation (slice M d) (prefixContraction I g) - expectation (slice (M+1) d) g) =
      -(p/(1-p)) * ((∑ i ∈ I, _root_.Location.regressionCoeff Finset.univ d g i) / I.card) := by
  intro p
  have hcast : ((Finset.univ : Row (M+1)).card : ℝ) = (M : ℝ)+1 := by simp
  have h := _root_.Location.average_absence_gain (Finset.univ : Row (M+1)) I d hd
    (by simp; omega) g (subset_univ I) hI
  dsimp only at h
  rw [hcast] at h
  change _ = -(p/(1-p))*_ at h
  have hmean : expectation (slice M d) (prefixContraction I g) =
      (∑ i ∈ I, expectation (slice M d) (fun Y => g (Y.map i.succAboveEmb)))/I.card := by
    unfold prefixContraction expectation
    simp_rw [← sum_div]
    rw [sum_comm, div_div, div_div, mul_comm (I.card : ℝ)]
  have hmean' : expectation (slice (M+1) d) g =
      smean (Finset.univ : Row (M+1)) d g := by
    rw [smean_eq]
    simp [expectation,slice]
  rw [hmean,hmean']
  simp_rw [insertion_score_mean]
  exact h

end
end Window.Location
