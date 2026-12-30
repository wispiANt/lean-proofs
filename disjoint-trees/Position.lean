module
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section
namespace Shore
open Module
variable {Y : Type*} [Finite Y]

/-- Give each column a vector such that every ordered choice of K distinct
columns is a basis. This works also for K = 1. -/
theorem general_position (Y : Type*) [Finite Y] (K : ℕ) :
    ∃ v : Y → Fin K → ℚ, ∀ f : Fin K ↪ Y,
      ∃ b : Basis (Fin K) ℚ (Fin K → ℚ), ∀ i, b i = v (f i) := by
  let _ := Fintype.ofFinite Y
  let t : Y → ℚ := fun y => ((Fintype.equivFin Y y).val : ℚ)
  have ht : Function.Injective t := fun _ _ h =>
    (Fintype.equivFin Y).injective (Fin.ext (Nat.cast_injective (R := ℚ) h))
  refine ⟨fun y i => t y ^ i.val,fun f => ?_⟩
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero
    (Matrix.det_vandermonde_ne_zero_iff.mpr (ht.comp f.injective))
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hi (finrank_pi ℚ).symm,fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

end Shore
