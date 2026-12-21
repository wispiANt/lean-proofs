module

public import TreeSwitchZero.BasisRatio

@[expose] public section


/-! The paired specialization of the period identity (Wu and Yang 2.4)
implies the exact scalar identity by clearing the labelled basis fractions. -/
namespace TreeSwitchZero.Residue
noncomputable section
open Finset MvPolynomial
variable {I : Type} [Fintype I] [DecidableEq I]

def ratio (A : Paired I) (j : Col I) : RatFun (Col I) := inc (row A j.1) / inc (X j)

omit [DecidableEq I] in
theorem ratio_prod (A : Paired I) :
    ∏ j, ratio A j = (inc (rows A))^2 / inc (coord I) := by
  unfold ratio rows coord
  rw [prod_div_distrib, map_prod, map_prod]
  congr 1
  rw [Fintype.prod_prod_type, ← prod_pow]
  simp [sq]

def Period : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : Paired I),
    (∀ i b, A i (i,b) ≠ 0) →
    ∃ (z : RatFun (Col I)) (u : Vector (Col I)), InSpan A z ∧
      1 - (∏ j, ratio A j) * z = divergence 0 u

theorem rational_of_period (p : Period) : RationalIdentity := by
  intro I _ _ A ha c P
  have em : monomial c (1 : ℝ) = coord I := by
    simpa only [c, coord, pow_one] using (prod_X_pow (R := ℝ) (fun _ : Col I => 1) univ).symm
  change ∃ (H : Pol (Col I)) (u : Vector (Col I)), 1 - inc (H * rows A) / inc (monomial c 1) = ∑ i, logDeriv i (u i)
  rw [em]
  cases isEmpty_or_nonempty I with
  | inl h =>
    refine ⟨1,0,?_⟩
    simp [rows, coord]
  | inr h =>
    obtain ⟨z,u,hz,hu⟩ := p A ha
    obtain ⟨H,e⟩ := clear_span A ha hz
    refine ⟨H,u,?_⟩
    rw [ratio_prod, div_mul_eq_mul_div, sq, mul_assoc, e, mul_comm (inc (rows A)), ← map_mul] at hu
    simpa [divergence, op] using hu

end
end TreeSwitchZero.Residue
