module

public import Joined.Location.CellTest

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- The rank count is unchanged by every cell permutation when the
interval is a union of cells. -/
theorem cell_union_rank_invariant {L : ℕ} (A : Row L) (cell : Fin L → ℕ)
    (hA : ∀ x y, cell x = cell y → (x ∈ A ↔ y ∈ A))
    (π : Equiv.Perm (Fin L)) (hπ : π ∈ cellPermutations cell) (X : Row L) :
    ((X.map π.toEmbedding) ∩ A).card = (X ∩ A).card := by
  have hp := (mem_filter.mp hπ).2
  have he : A.map π.toEmbedding = A := by
    ext x
    simp only [mem_map_equiv]
    simpa using (hA (π.symm x) x (by simpa using (hp (π.symm x)).symm))
  conv_lhs => arg 1; arg 2; rw [← he]
  rw [← map_inter,card_map]

/-- The covariance between the test and an end rank equals the end
average of the cell-averaged regression, with its finite scale factor. -/
theorem end_covariance_regression {L d : ℕ} (hd : 0 < d) (hdL : d < L)
    (A : Row L) (hA₀ : A.Nonempty) (cell : Fin L → ℕ)
    (hA : ∀ x y, cell x = cell y → (x ∈ A ↔ y ∈ A)) (f : Test L) :
    let p := (d:ℝ)/L
    let J (X : Row L) := ((X ∩ A).card:ℝ)
    let E := smean (univ : Row L) d
    Real.sqrt (2*Real.pi) * (E (fun X => f X*J X)-E f*(p*A.card)) =
      (p*A.card) * (∑ i ∈ A,
        _root_.Location.regressionCoeff (univ : Row L) d (cellAverageTest cell f) i)/A.card := by
  intro p J E
  let w (x : Fin L) := if x ∈ A then (1:ℝ) else 0
  have hJ (X : Row L) : ∑ x ∈ X, w x = J X := by
    unfold w J
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp only [filter_mem_eq_inter]
  have ht := _root_.Location.regression_pairing (univ : Row L) d hd (by simpa using hdL)
    (cellAverageTest cell f) w
  simp only [card_univ,Fintype.card_fin] at ht
  simp_rw [hJ] at ht
  change Real.sqrt (2*Real.pi) * (E (fun X => cellAverageTest cell f X*J X) -
    E (cellAverageTest cell f)*(p * J univ)) =
      p * ∑ i : Fin L, _root_.Location.regressionCoeff univ d (cellAverageTest cell f) i*w i at ht
  have h₁ : E (cellAverageTest cell f) = E f := by
    have hh := @cell_average_integrate L d cell f (fun _ => 1) (fun _ => 0) (by simp)
    simpa only [one_mul,add_zero] using hh
  have h₂ : E (fun X => cellAverageTest cell f X * J X) = E (fun X => f X*J X) := by
    have hh := @cell_average_integrate L d cell f J (fun _ => 0)
      (fun π hπ X => by dsimp [J]; rw [cell_union_rank_invariant A cell hA π hπ X])
    simpa only [add_zero,mul_comm] using hh
  have h₃ : J univ = (A.card:ℝ) := by simp [J]
  have h₄ : (∑ i : Fin L, _root_.Location.regressionCoeff univ d (cellAverageTest cell f) i*w i) =
      ∑ i ∈ A, _root_.Location.regressionCoeff univ d (cellAverageTest cell f) i := by
    simp only [w,mul_ite,mul_one,mul_zero,← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter]
  rw [h₁,h₂,h₃,h₄] at ht
  rw [ht]
  have : (A.card:ℝ) ≠ 0 := by exact_mod_cast hA₀.card_ne_zero
  field_simp

end Window.Location
