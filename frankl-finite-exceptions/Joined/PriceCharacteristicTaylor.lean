module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Joined.BridgeDirections

@[expose] public section

/-! A uniform Taylor estimate for all centered laws on the unit ball. -/

open Set Filter MeasureTheory ProbabilityTheory Complex Finset
open scoped Topology RealInnerProductSpace
noncomputable section

namespace Diffuse

private theorem price_exp_imaginary_taylor (x : ℝ) :
    ‖Complex.exp (↑x*I) - (1+↑x*I-((x^2/2 : ℝ) : ℂ))‖ ≤ |x|^3*Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (↑x*I) 3
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at h
  convert h using 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,div_one,
    mul_pow,Complex.I_sq,mul_neg_one,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

def priceSecondMoment {n : ℕ} (μ : Measure (Vec n)) (t : Vec n) : ℝ :=
  ∫ x, ⟪x,t⟫^2 ∂μ

set_option maxHeartbeats 850000 in
theorem price_charFun_taylor {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ]
    (hB : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) (hm : ∫ x, x ∂μ = 0) (t : Vec n) :
    let Q := priceSecondMoment μ t
    0 ≤ Q ∧ Q ≤ ‖t‖^2 ∧
    ‖charFun μ t - (1-↑(Q/2))‖ ≤ ‖t‖^3*Real.exp ‖t‖ := by
  intro Q
  let L := innerSL ℝ t
  let B := ‖t‖
  have hL : ∀ᵐ x ∂μ, |L x| ≤ B := by
    filter_upwards [hB] with x hx
    exact (abs_real_inner_le_norm t x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have hLI : Integrable (fun x => L x) μ := (integrable_const B).mono'
    L.continuous.aestronglyMeasurable (hL.mono fun x h => by simpa only [Real.norm_eq_abs] using h)
  have hGI : Integrable (fun x : Vec n => x) μ :=
    (integrable_const (1:ℝ)).mono' continuous_id.aestronglyMeasurable hB
  have hL0 : ∫ x, L x ∂μ = 0 := by rw [L.integral_comp_comm hGI,hm,map_zero]
  have hL2 : Integrable (fun x => L x^2) μ := by
    refine (integrable_const (B^2)).mono' (L.continuous.pow 2).aestronglyMeasurable ?_
    filter_upwards [hL] with x hx
    change ‖L x^2‖ ≤ B^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ = |L x|^2 := (sq_abs (L x)).symm
      _ ≤ B^2 := pow_le_pow_left₀ (abs_nonneg (L x)) hx 2
  have hQ : Q = ∫ x, L x^2 ∂μ := by
    unfold Q priceSecondMoment
    apply integral_congr_ae
    exact ae_of_all _ fun x => by change ⟪x,t⟫^2 = ⟪t,x⟫^2; rw [real_inner_comm x t]
  refine ⟨by rw [hQ]; exact integral_nonneg fun _ => sq_nonneg _,?_,?_⟩
  · rw [hQ]
    have h := integral_mono_ae hL2 (integrable_const (B^2)) <| hL.mono fun x hx => by
      change L x^2 ≤ B^2
      rw [← sq_abs (L x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using h
  let f (x : Vec n) := Complex.exp (↑(L x)*I)
  let g (x : Vec n) := 1+(L x:ℂ)*I-((L x)^2/2:ℝ)
  have hf : Integrable f μ := (integrable_const (1:ℝ)).mono' (by unfold f; fun_prop)
    (ae_of_all _ fun x => by change ‖Complex.exp (↑(L x)*I)‖ ≤ 1; rw [Complex.norm_exp]; simp)
  have hg : Integrable g μ := (integrable_const (1:ℂ) |>.add (hLI.ofReal.mul_const I)).sub
    ((hL2.div_const 2).ofReal)
  have hfi : charFun μ t = ∫ x, f x ∂μ := by
    rw [charFun_apply]
    exact integral_congr_ae (ae_of_all _ fun x => by
      change Complex.exp (↑⟪x,t⟫*I) = Complex.exp (↑⟪t,x⟫*I)
      rw [real_inner_comm x t])
  have hgi : (∫ x, g x ∂μ) = 1-↑(Q/2) := by
    have hA : Integrable (fun x => (1:ℂ)+(L x:ℂ)*I) μ :=
      (integrable_const (1:ℂ)).add (hLI.ofReal.mul_const I)
    have hB : Integrable (fun x => ((L x^2/2:ℝ):ℂ)) μ := (hL2.div_const 2).ofReal
    have h := integral_sub hA hB
    change (∫ x, g x ∂μ) = (∫ x, (1:ℂ)+(L x:ℂ)*I ∂μ) - ∫ x, ((L x^2/2:ℝ):ℂ) ∂μ at h
    have hPlus := integral_add (integrable_const (1:ℂ)) (hLI.ofReal.mul_const I)
    change (∫ x, (1:ℂ)+(L x:ℂ)*I ∂μ) = _ at hPlus
    rw [h,hPlus,integral_mul_const]
    have hReal : (∫ x, ((L x : ℝ):ℂ) ∂μ) = 0 := by
      rw [integral_complex_ofReal,hL0,Complex.ofReal_zero]
    have hQuad : (∫ x, ((L x^2/2:ℝ):ℂ) ∂μ) = ↑(Q/2) := by
      rw [integral_complex_ofReal,integral_div,← hQ]
    simp only [hReal,hQuad,zero_mul,add_zero]
    simp
    exact hReal
  rw [hfi,← hgi,← integral_sub hf hg]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := integral_mono_ae ((hf.sub hg).norm) (integrable_const (B^3*Real.exp B)) ?_
  · simpa only [Pi.sub_apply,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,B] using h
  · filter_upwards [hL] with x hx
    change ‖f x-g x‖ ≤ _
    apply (price_exp_imaginary_taylor (L x)).trans
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx _) (Real.exp_le_exp.mpr hx)
      (Real.exp_nonneg _) (by unfold B; positivity)

theorem price_powers_difference (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ n*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : z^(n+1)-w^(n+1) = z*(z^n-w^n)+(z-w)*w^n := by
      rw [pow_succ',pow_succ']
      ring
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow, Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

end Diffuse
