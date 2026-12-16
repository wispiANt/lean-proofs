module

public import Duchi.Templates

@[expose] public section

/-! Rational parametrization of unit vectors. The decimal bounds below are
exact rationals in ℝ. Every two- and three-position assignment is checked. -/

noncomputable section
namespace Duchi
open scoped RealInnerProductSpace

def circle (x : ℝ) := vec ((1-x^2)/(1+x^2)) (2*x/(1+x^2))
lemma unitCircle (x : ℝ) : ‖circle x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, circle, dot]
  field_simp
  ring

lemma circleDot (x y : ℝ) :
    ⟪circle x,circle y⟫ = 1-2*(x-y)^2/((1+x^2)*(1+y^2)) := by
  rw [circle,circle,dot]
  field_simp
  ring

def linesP : Fin 4 → Plane := circle ∘ ![-5/1000,-3/1000,3/1000,5/1000]
def linesW : Fin 4 → Plane := circle ∘ ![-2/1000,-1/1000,1/1000,2/1000]
def weightsW : Fin 4 → ℝ := ![1,99999/100000,99999/100000,1]
def certP : Bounds :=
  ⟨![0.9999921,0.9999841,0.9999921,0.9999841,0.9999761,0.9999841,0.9999921],
   ![0.9999201,0.9999121,0.9999201,0.9997921,0.9999121,0.9999201],0.999912⟩
def certW : Bounds :=
  ⟨![0.9999881,0.9999861,0.9999781,0.9999861,0.9999741,0.9999761,0.9999881],
   ![0.9999701,0.9999581,0.9999601,0.9999521,0.9999581,0.9999701],0.999968⟩

set_option maxHeartbeats 10000000
lemma checkP : Template linesP (fun _ => 1) certP where
  unit _ := unitCircle _
  wt i := by fin_cases i <;> norm_num [weightsW]
  pp i := by fin_cases i <;> norm_num [certP]
  tp i := by fin_cases i <;> norm_num [certP]
  dp := by norm_num [certP]
  two i j h := by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [Two, Q, linesP, unitCircle, circleDot, certP]
  three i j k h g r := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (h rfl).elim | exact (g rfl).elim | exact (r rfl).elim |
        norm_num [Three, Q, linesP, unitCircle, circleDot, certP]
  four := by norm_num [Q, linesP, unitCircle, circleDot, certP]

lemma checkW : Template linesW weightsW certW where
  unit _ := unitCircle _
  wt i := by fin_cases i <;> norm_num [weightsW]
  pp i := by fin_cases i <;> norm_num [certW]
  tp i := by fin_cases i <;> norm_num [certW]
  dp := by norm_num [certW]
  two i j h := by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [Two, Q, linesW, weightsW, unitCircle, circleDot, certW]
  three i j k h g r := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (h rfl).elim | exact (g rfl).elim | exact (r rfl).elim |
        norm_num [Three, Q, linesW, weightsW, unitCircle, circleDot, certW]
  four := by norm_num [Q, linesW, weightsW, unitCircle, circleDot, certW]

end Duchi
