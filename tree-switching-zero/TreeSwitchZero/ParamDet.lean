module

public import TreeSwitchZero.LinearRows

@[expose] public section


/-! A nonzero coefficient determinant is equivalent to spanning the
space of linear forms. Only the chosen column ordering enters here. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J ι V : Type}

open Substitution Matrix
variable [Fintype V] [DecidableEq V]

lemma linMatrix_independent (r : V) (p : Slot r → Pol V) (hp : ∀ i, p i ∈ Lin V ℝ) :
    LinearIndependent ℝ (linMatrix r p).row ↔ LinearIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  have eq (c : Slot r → ℝ) (j : Slot r) :
      (∑ i, c i • (linMatrix r p).row i) j = unitCoeff (∑ i, c i • p i) (column r j) := by
    simp [linMatrix,Matrix.row,unitCoeff,smul_eq_C_mul]
  constructor
  · intro h c hc
    apply h c
    funext j
    rw [eq,hc]
    simp [unitCoeff]
  · intro h c hc
    apply h c
    have hz (k : V) : unitCoeff (∑ i, c i • p i) k = 0 := by
      obtain ⟨j,hj⟩ := (columnEquiv r).surjective k
      change column r j = k at hj
      rw [← hj,← eq,hc]
      rfl
    have hs : (∑ i, c i • p i) ∈ Lin V ℝ :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hp i))
    apply IsFractionRing.injective (Pol V) (RatFun V)
    change inc _ = inc 0
    rw [← (linear_rows hs).1]
    simp only [hz,scalar,map_zero,zero_mul,sum_const_zero]

lemma linDet_iff (r : V) (p : Slot r → Pol V) (hp : ∀ i, p i ∈ Lin V ℝ) :
    linDet r p ≠ 0 ↔ Lin V ℝ ≤ Submodule.span ℝ (Set.range p) := by
  rw [linDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit, linMatrix_independent r p hp,
    linearIndependent_iff_card_eq_finrank_span, Fintype.card_congr (columnEquiv r),
    ← lin_finrank (K := ℝ) (V := V)]
  have hs : Submodule.span ℝ (Set.range p) ≤ Lin V ℝ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hp i
  have : Module.Finite ℝ (Lin V ℝ) := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  constructor
  · intro h
    exact (Submodule.eq_of_le_of_finrank_le hs h.le).ge
  · intro h
    rw [le_antisymm h hs]
    rfl

end
end TreeSwitchZero.Residue.Forms
