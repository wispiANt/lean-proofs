module

public import Chord.ChordNegativeCurvature
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The pointwise algebra in the negative-half integration-by-parts
calculation for the curvature integrand. -/

namespace Chord.AnalyticKernel

theorem negativeCurvature_jthDerivative_algebra {Q Y m δ κ : ℝ} (hY : 0 < Y) :
    let R := Q*Y
    let W := 1-δ*Y
    let j := Q*W
    let θ := 1/2-j
    let j' := ((1-2*Q+(2-m)*R)/Y)*W-δ*Q*(1-Y)
    (κ+j)*(1-j)+R*j' =
      1+κ/2-(2-κ)*θ-Q^2*(3-(3*δ+2-m)*Y+δ*(δ+1-m)*Y^2) := by
  intro R W j θ j'
  dsimp only [R,W,j,θ,j']
  field_simp [hY.ne']
  ring

end Chord.AnalyticKernel
