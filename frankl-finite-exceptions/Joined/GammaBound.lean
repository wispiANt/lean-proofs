module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Joined.GammaWeight

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace Diffuse

def gammaTail (a x : ℝ) : ℝ :=
  (∫ z in Set.Ioi x, z ^ (a - 1) * Real.exp (-z)) / Real.Gamma a

private def gammaKernel (ρ b y : ℝ) := gammaBase b y * Real.exp (-ρ * gammaPhase y)

private theorem gammaKernel_integrable {ρ b : ℝ} (hρ : 0 ≤ ρ) (hb : 0 < b) :
    IntegrableOn (gammaKernel ρ b) (Ioi 0) := by
  have hc : ContinuousOn (gammaKernel ρ b) (Ioi 0) := by
    intro x hx
    have hphase : ContinuousAt gammaPhase x := by
      unfold gammaPhase
      exact (continuous_id.continuousAt.sub continuousAt_const).sub
        (Real.continuousAt_log (mem_Ioi.mp hx).ne')
    exact (Real.continuous_exp.continuousAt.comp (continuous_id.continuousAt.const_mul (-b)) |>.mul
      (Real.continuous_exp.continuousAt.comp (hphase.const_mul (-ρ)))).continuousWithinAt
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  unfold gammaKernel gammaBase
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (Real.exp_nonneg _)
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ)
    (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx))

private theorem gammaKernel_right_lt_left {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ y in Ioi 1, gammaKernel ρ (Real.log 2) y) <
      ∫ y in Ioo 0 1, gammaKernel ρ (Real.log 2) y := by
  let b := Real.log 2
  let g := gammaKernel ρ b
  have hi := gammaKernel_integrable hρ.le (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  change (∫ y in Ioi 1, g y) < ∫ y in Ioo 0 1, g y
  rw [gammaAfter_integral, gammaBefore_integral, ← sub_neg]
  rw [← integral_sub (gammaAfter_integrable (hi.mono_set (Ioi_subset_Ioi zero_le_one)))
    (gammaBefore_integrable (hi.mono_set Ioo_subset_Ioi_self))]
  refine lt_of_eq_of_lt (setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_))
    (gammaWeight_single_crossing hρ)
  dsimp [gammaAfter, gammaBefore, gammaKernel, gammaWeight, gammaDifference, g, b]
  rw [gammaPhase_pair hx]
  ring

private theorem gamma_scaled_integral {ρ b a : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (ha : 0 ≤ a) :
    (∫ z in Ioi ((ρ + b) * a), z ^ ρ * Real.exp (-z)) =
      ((ρ + b) * (ρ + b) ^ ρ * Real.exp (-ρ)) *
        ∫ y in Ioi a, gammaKernel ρ b y := by
  have hp : 0 < ρ + b := add_pos hρ hb
  rw [← integral_comp_mul_left_Ioi' (fun z : ℝ => z ^ ρ * Real.exp (-z)) a hp, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy₀ : 0 < y := ha.trans_lt hy
  dsimp only
  rw [Real.mul_rpow hp.le hy₀.le]
  unfold gammaKernel gammaBase gammaPhase
  rw [Real.rpow_def_of_pos hy₀]
  conv_rhs => rw [← Real.exp_add]
  have h : (-ρ) + (-b * y + -ρ * (y - 1 - Real.log y)) =
      ρ * Real.log y + -((ρ + b) * y) := by ring
  calc
    _ = (ρ + b) * (ρ + b) ^ ρ * Real.exp (ρ * Real.log y + -((ρ + b) * y)) := by
      rw [Real.exp_add]; ring
    _ = _ := by rw [← h, Real.exp_add]; ring

private theorem gamma_euler_tail {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ z in Ioi (ρ + Real.log 2), z ^ ρ * Real.exp (-z)) < Real.Gamma (ρ + 1) / 2 := by
  let b := Real.log 2
  let C := (ρ + b) * (ρ + b) ^ ρ * Real.exp (-ρ)
  let g := gammaKernel ρ b
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have hi := gammaKernel_integrable hρ.le hb
  have hpart : (∫ y in Ioi (0 : ℝ), g y) = (∫ y in Ioo 0 1, g y) + ∫ y in Ioi 1, g y := by
    rw [← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one))
  have hmedian := gammaKernel_right_lt_left hρ
  have hhalf : (∫ y in Ioi 1, g y) < (∫ y in Ioi 0, g y) / 2 := by
    rw [hpart]
    linarith
  rw [Real.Gamma_eq_integral (by positivity : 0 < ρ + 1)]
  simp only [add_sub_cancel_right, mul_comm (Real.exp _)]
  have h₁ := gamma_scaled_integral hρ hb (show (0 : ℝ) ≤ 1 by norm_num)
  have h₀ := gamma_scaled_integral hρ hb (show (0 : ℝ) ≤ 0 by norm_num)
  rw [mul_one] at h₁
  rw [mul_zero] at h₀
  change (∫ z in Ioi (ρ + b), z ^ ρ * Real.exp (-z)) <
    (∫ z in Ioi (0 : ℝ), z ^ ρ * Real.exp (-z)) / 2
  rw [h₁, h₀, mul_div_assoc]
  exact mul_lt_mul_of_pos_left hhalf hC

private theorem gamma_euler_integrable {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun z : ℝ => z ^ ρ * Real.exp (-z)) (Ioi 0) := by
  simpa [mul_comm, add_sub_cancel_right] using
    (Real.GammaIntegral_convergent (show 0 < ρ + 1 by positivity))

private theorem gamma_translate_integral (f : ℝ → ℝ) (a : ℝ) :
    (∫ z in Ioi a, f z) = ∫ t in Ioi 0, f (t + a) := by
  have hi : (fun t : ℝ => t + a) '' Ioi 0 = Ioi a := by rw [image_add_const_Ioi, zero_add]
  have hj := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun t : ℝ => t + a) measurableSet_Ioi
    (fun x _ => ((hasDerivAt_id x).add_const a).hasDerivWithinAt)
    (fun _ _ _ _ h => add_right_cancel h) f
  simpa [hi] using hj

private theorem gamma_translate_integrable {f : ℝ → ℝ} {a : ℝ} (h : IntegrableOn f (Ioi a)) :
    IntegrableOn (fun t => f (t + a)) (Ioi 0) := by
  have hi : (fun t : ℝ => t + a) '' Ioi 0 = Ioi a := by rw [image_add_const_Ioi, zero_add]
  have hj := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun t : ℝ => t + a) measurableSet_Ioi
    (fun x _ => ((hasDerivAt_id x).add_const a).hasDerivWithinAt)
    (fun _ _ _ _ h => add_right_cancel h) f
  rw [hi] at hj
  simpa using hj.mp h

private theorem gamma_scaled_tail_mono {ρ d b : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (hdb : d ≤ b) :
    Real.exp d * (∫ z in Ioi (ρ + d), z ^ ρ * Real.exp (-z)) ≤
      Real.exp b * ∫ z in Ioi (ρ + b), z ^ ρ * Real.exp (-z) := by
  let f (z : ℝ) := z ^ ρ * Real.exp (-z)
  have hi (v : ℝ) (hv : 0 ≤ v) : IntegrableOn f (Ioi (ρ + v)) :=
    (gamma_euler_integrable hρ).mono_set (Ioi_subset_Ioi (by linarith))
  change Real.exp d * (∫ z in Ioi (ρ + d), f z) ≤ Real.exp b * ∫ z in Ioi (ρ + b), f z
  rw [gamma_translate_integral f (ρ + d), gamma_translate_integral f (ρ + b),
    ← integral_const_mul, ← integral_const_mul]
  have hi' (v : ℝ) (hv : 0 ≤ v) :
      IntegrableOn (fun t : ℝ => Real.exp v * f (t + (ρ + v))) (Ioi 0) :=
    (gamma_translate_integrable (hi v hv)).const_mul (Real.exp v)
  apply setIntegral_mono_on (hi' d hd) (hi' b (hd.trans hdb)) measurableSet_Ioi
  intro t ht
  have ht₀ : 0 < t := ht
  have hf (v : ℝ) : Real.exp v * f (t + (ρ + v)) =
      (t + (ρ + v)) ^ ρ * Real.exp (-(t + ρ)) := by
    dsimp [f]
    rw [mul_left_comm, ← Real.exp_add, show v + -(t + (ρ + v)) = -(t + ρ) by ring]
  change Real.exp d * f (t + (ρ + d)) ≤ Real.exp b * f (t + (ρ + b))
  rw [hf d, hf b]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith)
    (by linarith) hρ.le) (Real.exp_nonneg _)


theorem gamma_bound (ρ d : ℝ) (hρ : 0 < ρ) (hd : 0 < d) (hb : d ≤ Real.log 2) :
    gammaTail (ρ + 1) (ρ + d) < Real.exp (-d) := by
  unfold gammaTail
  rw [add_sub_cancel_right, div_lt_iff₀ (Real.Gamma_pos_of_pos (by positivity)),
    Real.exp_neg, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos d)]
  have h := gamma_scaled_tail_mono hρ hd.le hb
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  rw [mul_comm]
  exact h.trans_lt (by linarith only [gamma_euler_tail hρ])

end Diffuse
