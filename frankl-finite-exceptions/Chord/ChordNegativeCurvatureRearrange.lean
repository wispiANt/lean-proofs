module

public import Chord.ChordNegativeCurvatureAlgebra
public import Chord.ChordNegativeJDerivative

@[expose] public section

/-! The pointwise identity that combines the three zero-integral
correction terms in the negative curvature estimate. -/

namespace Chord.AnalyticKernel

theorem negativeCurvature_parts_rearrange
    {m δ a c κ A₀ A₁ b₀ b₂ w : ℝ} (ha : 0 < a) :
    let z := a-c
    let Y := 1-Real.exp (-a)
    let j := curveJ m δ (-a)
    let ρ := negativeRatio m a
    let Q := negativeKernelQuotient m a
    let ρ' := 1+(1-m)*ρ-Q
    let j' := negativeJDerivative m δ a
    let F := b₀+b₂*a^2
    let F' := 2*b₂*a
    let A := A₀+A₁*a
    let φ := (κ+j)*z-ρ
    let U := w*φ-(z*((κ+j)*(1-j)+ρ*j')+ρ*(κ+2*j-1-ρ'))
    let P := z*(F*(w-1+j)-ρ*F')-ρ*F
    let R := a*A*(w-1+j)-(A₀+2*A₁*a)*ρ
    let K₁ := (κ+2*j-1)*ρ-ρ*ρ'+a*A*(w-1+j)-(A₀+2*A₁*a+F)*ρ
    let K₂ := F*(w-1+j)-ρ*F'-(2-κ)*(1/2-j)-
      Q^2*(3-(3*δ+2-m)*Y+δ*(δ+1-m)*Y^2)
    w*φ-U+P+R = K₁+z*K₂+(1+κ/2)*z := by
  intro z Y j ρ Q ρ' j' F F' A φ U P R K₁ K₂
  have hY : 0 < Y := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hρ : Q*Y = ρ := div_mul_cancel₀ _ hY.ne'
  have hj : j = Q*(1-δ*Y) := by
    unfold j
    rw [curveJ_neg_eq_quotient m δ ha]
  have hJ' : j' = ((1-2*Q+(2-m)*ρ)/Y)*(1-δ*Y)-δ*Q*(1-Y) := rfl
  have h := negativeCurvature_jthDerivative_algebra (Q := Q) (m := m) (δ := δ) (κ := κ) hY
  dsimp only at h
  rw [hρ,← hj,← hJ'] at h
  have he : w*φ-U+P+R-(K₁+z*K₂+(1+κ/2)*z) =
      z*(((κ+j)*(1-j)+ρ*j')-(1+κ/2-(2-κ)*(1/2-j)-
        Q^2*(3-(3*δ+2-m)*Y+δ*(δ+1-m)*Y^2))) := by
    dsimp only [U,P,R,K₁,K₂]
    ring
  rw [h,sub_self,mul_zero] at he
  exact sub_eq_zero.mp he

end Chord.AnalyticKernel
