module

public import Chord.ChordNegativeCurvatureTerms
public import Chord.KernelCurvatureSecond
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Differentiation of the second negative-half curvature integrand. -/

open Set

namespace Chord.AnalyticKernel

noncomputable def NegativeCurvatureData.secondSlope
    (c : NegativeCurvatureData) (d : ℕ) (p : CurveParameters) (a : ℝ) : ℝ :=
  let m := p.1
  let δ := p.2.1
  let V := p.2.2
  let Y := 1-Real.exp (-a)
  let Q := negativeKernelQuotient m a
  let R := negativeRatio m a
  let Q' := (1-2*Q+(2-m)*R)/Y
  let R' := 1+(1-m)*R-Q
  let j := curveJ m δ (-a)
  let j' := negativeJDerivative m δ a
  let w := curveW d m V (-a)
  let w' := (1+1/(d : ℝ))*V*(-integrand m (-a))/(curveDenominator d m V (-a))^2
  let H := 3-(3*δ+2-m)*Y+δ*(δ+1-m)*Y^2
  let H' := 2*Q*Q'*H+Q^2*(-(3*δ+2-m)+2*δ*(δ+1-m)*Y)*(1-Y)
  let F := c.parabola a
  let F' := 2*c.b₂*a
  F'*(w-1+j)+F*(w'+j')-H'+(2-c.κ)*j'-R'*F'-R*(2*c.b₂)

theorem NegativeCurvatureData.hasDerivAt_second (c : NegativeCurvatureData)
    {d : ℕ} {p : CurveParameters} {a : ℝ} (hV : 0 ≤ p.2.2) (ha : 0 < a) :
    HasDerivAt (c.second d p) (c.secondSlope d p a) a := by
  let Y (t : ℝ) := 1-Real.exp (-t)
  let A := 3*p.2.1+2-p.1
  let B := p.2.1*(p.2.1+1-p.1)
  have hY : HasDerivAt Y (1-Y a) a := by
    simpa only [Y, sub_sub_cancel, Pi.neg_apply, id_eq, mul_neg, mul_one, neg_neg] using
      (((hasDerivAt_id a).neg).exp).const_sub 1
  have hH := (((hY.const_mul A).const_sub 3).add ((hY.fun_pow 2).const_mul B))
  have hZ := ((hasDerivAt_negativeKernelQuotient p.1 ha).fun_pow 2).mul hH
  have hF := (((hasDerivAt_id a).fun_pow 2).const_mul c.b₂).const_add c.b₀
  have hR := hasDerivAt_negativeRatio p.1 ha
  have hJ := hasDerivAt_curveJ_negative (m := p.1) (δ := p.2.1) ha
  have hW := hasDerivAt_curveW_neg (d := d) (a := a) p.1 hV
  have h := (((hF.mul ((hW.sub_const 1).add hJ)).sub
    (hR.mul ((hasDerivAt_id a).const_mul (2*c.b₂)))).sub
      ((hJ.const_sub (1/2)).const_mul (2-c.κ))).sub hZ
  convert h using 1
  · funext t
    simp only [NegativeCurvatureData.second, NegativeCurvatureData.parabola, Y, A, B,
      id_eq, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  · simp only [NegativeCurvatureData.secondSlope, NegativeCurvatureData.parabola, Y, A, B, id_eq,
      Pi.add_apply, Pi.mul_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
    ring

theorem NegativeCurvatureData.monotoneOn_second_of_slope (c : NegativeCurvatureData)
    {d : ℕ} {p : CurveParameters} (hV : 0 ≤ p.2.2)
    (hSlope : ∀ a > 0, 0 ≤ c.secondSlope d p a) :
    MonotoneOn (c.second d p) (Ioi (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun a ha => (c.hasDerivAt_second hV (mem_Ioi.mp ha)).continuousAt.continuousWithinAt
  · exact fun a ha => (c.hasDerivAt_second hV (mem_Ioi.mp (interior_subset ha))).differentiableAt.differentiableWithinAt
  · intro a ha
    have h := mem_Ioi.mp (interior_subset ha)
    rw [(c.hasDerivAt_second hV h).deriv]
    exact hSlope a h

end Chord.AnalyticKernel
