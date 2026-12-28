module

public import Chord.ChordCurveSlopeBound
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

@[expose] public section

/-! The differential of the finite chord weight in the mean, deficit,
and total variance coordinates. -/

namespace Chord.AnalyticKernel

abbrev CurveParameters := ℝ × ℝ × ℝ

noncomputable def meanCoordinate : CurveParameters →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

noncomputable def deficitCoordinate : CurveParameters →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

noncomputable def varianceCoordinate : CurveParameters →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private theorem meanCoordinate_apply (p : CurveParameters) : meanCoordinate p = p.1 := rfl
private theorem deficitCoordinate_apply (p : CurveParameters) : deficitCoordinate p = p.2.1 := rfl
private theorem varianceCoordinate_apply (p : CurveParameters) : varianceCoordinate p = p.2.2 := rfl

noncomputable def curveDifferential (d : ℕ) (p : CurveParameters) (s : ℝ) :
    CurveParameters →L[ℝ] ℝ :=
  curveSlope d p.1 p.2.1 p.2.2 1 0 0 s • meanCoordinate +
    curveSlope d p.1 p.2.1 p.2.2 0 1 0 s • deficitCoordinate +
    curveSlope d p.1 p.2.1 p.2.2 0 0 1 s • varianceCoordinate

theorem curveDifferential_apply (d : ℕ) (p h : CurveParameters) (s : ℝ) :
    curveDifferential d p s h = curveSlope d p.1 p.2.1 p.2.2 h.1 h.2.1 h.2.2 s := by
  simp only [curveDifferential,meanCoordinate_apply,deficitCoordinate_apply,varianceCoordinate_apply,
    add_apply,smul_apply,smul_eq_mul,curveSlope]
  ring

theorem hasFDerivAt_curveWeight {d : ℕ} (hd : 0 < d) (p : CurveParameters) (s : ℝ)
    (hV : 0 ≤ p.2.2) :
    HasFDerivAt (fun x : CurveParameters => curveWeight d x.1 x.2.1 x.2.2 s)
      (curveDifferential d p s) p := by
  let N (x : CurveParameters) := curveDenominator d x.1 x.2.2 s
  let T (x : CurveParameters) := curveWeight d x.1 x.2.1 x.2.2 s
  have hNp : 0 < N p := curveDenominator_pos d p.1 s hV
  have hg : DifferentiableAt ℝ (fun x : CurveParameters => g x.1 s) p :=
    (hasDerivAt_g_mean p.1 s).differentiableAt.comp p
      meanCoordinate.hasFDerivAt.differentiableAt
  have hm : DifferentiableAt ℝ (fun x : CurveParameters => x.1) p :=
    meanCoordinate.hasFDerivAt.differentiableAt
  have hδ : DifferentiableAt ℝ (fun x : CurveParameters => x.2.1) p :=
    deficitCoordinate.hasFDerivAt.differentiableAt
  have hv : DifferentiableAt ℝ (fun x : CurveParameters => x.2.2) p :=
    varianceCoordinate.hasFDerivAt.differentiableAt
  have hN : DifferentiableAt ℝ N p := by
    unfold N curveDenominator
    exact ((hv.mul_const ((d : ℝ)⁻¹)).mul hg).const_add 1
  have hE : DifferentiableAt ℝ (fun x : CurveParameters => Real.exp ((1-x.1-x.2.1)*s)) p :=
    (((hm.const_sub 1).sub hδ).mul_const s).exp
  have hi : DifferentiableAt ℝ (fun x : CurveParameters => (N x^(d+1))⁻¹) p :=
    (hasDerivAt_inv (pow_ne_zero (d+1) hNp.ne')).differentiableAt.comp p (hN.pow _)
  have hT : DifferentiableAt ℝ T p := hE.mul hi
  have hEq : fderiv ℝ T p = curveDifferential d p s := by
    apply ContinuousLinearMap.ext
    intro h
    rw [curveDifferential_apply]
    have hF := hT.hasFDerivAt.hasLineDerivAt h
    have h' := hasDerivAt_curveWeight_parameters hd.ne' (s := s) (t := 0)
      (((hasDerivAt_id (0 : ℝ)).mul_const h.1).const_add p.1)
      (((hasDerivAt_id (0 : ℝ)).mul_const h.2.1).const_add p.2.1)
      (((hasDerivAt_id (0 : ℝ)).mul_const h.2.2).const_add p.2.2)
      (by simpa only [id_eq,zero_mul,add_zero] using hV)
    have hLine : HasDerivAt (fun r : ℝ => curveWeight d (p.1+r*h.1) (p.2.1+r*h.2.1) (p.2.2+r*h.2.2) s)
        (fderiv ℝ T p h) 0 := hF
    exact hLine.unique (by simpa only [curveSlope,id_eq,one_mul,zero_mul,add_zero] using h')
  exact hEq ▸ hT.hasFDerivAt

theorem norm_curveDifferential_le {d : ℕ} (hd : 0 < d) (p : CurveParameters) (s : ℝ)
    (hV : 0 < p.2.2) :
    ‖curveDifferential d p s‖ ≤ curveWeight d p.1 p.2.1 p.2.2 s *
      (((d : ℝ)+3)*|s|+((d : ℝ)+1)/p.2.2) := by
  have hT := (curveWeight_pos d p.1 p.2.1 s hV.le).le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  have h₁ : |h.1| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le h
  have h₂ : |h.2.1| ≤ ‖h‖ := by
    have hh := (norm_fst_le h.2).trans (norm_snd_le h)
    simpa only [Real.norm_eq_abs] using hh
  have h₃ : |h.2.2| ≤ ‖h‖ := by
    have hh := (norm_snd_le h.2).trans (norm_snd_le h)
    simpa only [Real.norm_eq_abs] using hh
  rw [Real.norm_eq_abs, curveDifferential_apply]
  refine (abs_curveSlope_le hd p.1 p.2.1 h.1 h.2.1 h.2.2 s hV).trans ?_
  have hdR : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hC₁ := mul_le_mul_of_nonneg_right
    (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (d : ℝ)+2))) (abs_nonneg s)
  have hC₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (d : ℝ)+1)) hV.le
  calc
    _ ≤ curveWeight d p.1 p.2.1 p.2.2 s *
      ((‖h‖+((d : ℝ)+2)*‖h‖)*|s|+((d : ℝ)+1)*‖h‖/p.2.2) :=
        mul_le_mul_of_nonneg_left (add_le_add hC₁ hC₂) hT
    _ = _ := by ring

end Chord.AnalyticKernel
