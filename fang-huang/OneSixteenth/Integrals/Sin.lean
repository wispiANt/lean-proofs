module
public import OneSixteenth.Integrals.Period
public import OneSixteenth.SmallGap.Dirichlet

@[expose] public section

/-! Step 2, real form, and `SinSqIntegral`. -/

open Real Set Filter Topology MeasureTheory
open scoped ENNReal

namespace FangHuang.SG.Int

theorem periodize_real {g : ℝ → ℝ} (hm : Measurable g) (hpos : ∀ x, 0 ≤ g x)
    (hper : ∀ x, g (x + π) = g x) (hrefl : ∀ x, g (π - x) = g x)
    (hint : IntegrableOn (fun x => g x / Real.sin x ^ 2) (Ioo 0 π)) :
    IntegrableOn (fun t => g t / t ^ 2) (Ioi 0) ∧
      ∫ t in Ioi 0, g t / t ^ 2 = (∫ x in Ioo 0 π, g x / Real.sin x ^ 2) / 2 := by
  have H := periodize hm hpos hper hrefl
  set I := ∫ x in Ioo 0 π, g x / Real.sin x ^ 2
  have hI : ENNReal.ofReal I = ∫⁻ x in Ioo 0 π, ENNReal.ofReal (g x / Real.sin x ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => div_nonneg (hpos x) (sq_nonneg _))
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioo
    (fun x _ => div_nonneg (hpos x) (sq_nonneg _))
  have hL : ∫⁻ t in Ioi 0, ENNReal.ofReal (g t / t ^ 2) = ENNReal.ofReal (I / 2) := by
    have e : (2:ℝ≥0∞) * ENNReal.ofReal (I / 2) = ENNReal.ofReal I := by
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [← hI, ← e] at H
    exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp H
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => g t / t ^ 2 :=
    Filter.Eventually.of_forall fun x => div_nonneg (hpos x) (sq_nonneg _)
  have hmeas : Measurable fun t : ℝ => g t / t ^ 2 := hm.div (measurable_id.pow_const 2)
  refine ⟨⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩, ?_⟩
  · rw [hL]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable, hL,
      ENNReal.toReal_ofReal (by positivity)]

theorem sinSqIntegral : SinSqIntegral := by
  have hpi := Real.pi_pos
  have hint : IntegrableOn (fun x => Real.sin x ^ 2 / Real.sin x ^ 2) (Ioo 0 π) := by
    refine (integrableOn_const (C := (1:ℝ)) (by simp)).congr_fun (fun x hx => ?_)
      measurableSet_Ioo
    have := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    field_simp
  obtain ⟨h1, h2⟩ := periodize_real (g := fun t => Real.sin t ^ 2) (by fun_prop)
    (fun x => sq_nonneg _) (fun x => by simp [Real.sin_add_pi])
    (fun x => by simp [Real.sin_pi_sub]) hint
  refine ⟨h1, ?_⟩
  rw [h2]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1:ℝ)) (fun x hx => by
    have := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
    field_simp)]
  simp [hpi.le]

end FangHuang.SG.Int
