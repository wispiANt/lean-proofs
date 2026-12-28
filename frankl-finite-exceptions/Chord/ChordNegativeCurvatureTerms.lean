module

public import Chord.ChordNegativeCurvatureRearrange
public import Chord.ChordNegativeMomentMeasure

@[expose] public section

/-! The two terms of the negative curvature comparison, and the
moments needed to integrate them. -/

namespace Chord.AnalyticKernel

structure NegativeCurvatureData where
  κ : ℝ
  A₀ : ℝ
  A₁ : ℝ
  b₀ : ℝ
  b₂ : ℝ

namespace NegativeCurvatureData

noncomputable def correction (c : NegativeCurvatureData) (a : ℝ) : ℝ := c.A₀+c.A₁*a
noncomputable def parabola (c : NegativeCurvatureData) (a : ℝ) : ℝ := c.b₀+c.b₂*a^2

noncomputable def first (c : NegativeCurvatureData) (d : ℕ) (p : CurveParameters) (a : ℝ) : ℝ :=
  let j := curveJ p.1 p.2.1 (-a)
  let w := curveW d p.1 p.2.2 (-a)
  let ρ := negativeRatio p.1 a
  let ρ' := 1+(1-p.1)*ρ-negativeKernelQuotient p.1 a
  (c.κ+2*j-1)*ρ-ρ*ρ'+a*c.correction a*(w-1+j)-(c.A₀+2*c.A₁*a+c.parabola a)*ρ

noncomputable def second (c : NegativeCurvatureData) (d : ℕ) (p : CurveParameters) (a : ℝ) : ℝ :=
  let j := curveJ p.1 p.2.1 (-a)
  let w := curveW d p.1 p.2.2 (-a)
  let ρ := negativeRatio p.1 a
  let Q := negativeKernelQuotient p.1 a
  let Y := 1-Real.exp (-a)
  let δ := p.2.1
  c.parabola a*(w-1+j)-ρ*(2*c.b₂*a)-(2-c.κ)*(1/2-j)-
    Q^2*(3-(3*δ+2-p.1)*Y+δ*(δ+1-p.1)*Y^2)

noncomputable def finite (m : ℝ) : NegativeCurvatureData :=
  ⟨8/5-(6/25)*m,3061/10000-(3335/10000)*m,116/10000-(57/10000)*m,
    625/10000+(717/10000)*m,106/10000+(104/10000)*m⟩

end NegativeCurvatureData

end Chord.AnalyticKernel
