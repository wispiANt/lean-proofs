module

public import Joined.PricePolarDensity
public import Joined.PriceSpherePairRadius

@[expose] public section

/-! The sum of two spherical directions has an integrable density whose
square is also integrable. -/

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

def pricePairConstant (n : ℕ) : ℝ :=
  priceGaussianFactor^(n+1)*(priceRadialIntegral n).toReal

def pricePairProfile (n : ℕ) (r : ℝ) : ℝ :=
  if 0 < r ∧ r < 2 then
    (pricePairConstant n/pricePolarConstant (n+1)) *
      (Real.sqrt (1-r^2/4))^(n-2)/r else 0

theorem price_pairProfile_measurable (n : ℕ) : Measurable (pricePairProfile n) := by
  unfold pricePairProfile
  have h : MeasurableSet {r : ℝ | 0 < r ∧ r < 2} := measurableSet_Ioo
  exact Measurable.ite h (by fun_prop) measurable_const

theorem price_pairProfile_nonneg (n : ℕ) (r : ℝ) : 0 ≤ pricePairProfile n r := by
  unfold pricePairProfile
  split
  · rename_i hr
    have hC : 0 ≤ pricePairConstant n := by unfold pricePairConstant priceGaussianFactor; positivity
    exact div_nonneg (mul_nonneg (div_nonneg hC (price_polar_constant_pos _ (Nat.succ_pos _)).le)
      (pow_nonneg (Real.sqrt_nonneg _) _)) hr.1.le
  · exact le_rfl

theorem price_pairProfile_le (n : ℕ) (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 2) :
    pricePairProfile n r ≤ (pricePairConstant n/pricePolarConstant (n+1))/r := by
  unfold pricePairProfile
  rw [if_pos (show 0 < r ∧ r < 2 from hr)]
  have hS : Real.sqrt (1-r^2/4) ≤ 1 := by
    calc
      _ ≤ Real.sqrt (1:ℝ) := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg r])
      _ = 1 := Real.sqrt_one
  have hC : 0 ≤ pricePairConstant n := by unfold pricePairConstant priceGaussianFactor; positivity
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (div_nonneg hC (price_polar_constant_pos _ (Nat.succ_pos _)).le)
      (pow_le_one₀ (Real.sqrt_nonneg _) hS)) hr.1.le

set_option maxHeartbeats 850000 in
theorem price_pairProfile_integrable_pow (n m : ℕ) (hm₀ : m ≠ 0) (hm : m ≤ n) :
    Integrable (fun x : Vec (n+1) => (pricePairProfile n ‖x‖)^m) := by
  let U := Ioo (0:ℝ) 2
  let W := Ioi (0:ℝ)
  let C := pricePairConstant n/pricePolarConstant (n+1)
  let F (r : ℝ) := r^n*(pricePairProfile n r)^m
  let G (r : ℝ) := C^m*r^(n-m)
  letI : Nontrivial (Vec (n+1)) := ⟨⟨EuclideanSpace.single 0 1,0,by
    intro h
    have h := congrArg (fun x : Vec (n+1) => x 0) h
    simp at h⟩⟩
  apply (integrable_fun_norm_addHaar (volume : Measure (Vec (n+1)))
    (f := fun r => (pricePairProfile n r)^m)).mpr
  simp only [finrank_euclideanSpace_fin,Nat.add_sub_cancel,smul_eq_mul]
  change IntegrableOn F W
  have hg : IntegrableOn G U :=
    (show Continuous G from by unfold G; fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hf : IntegrableOn F U := by
    have hF : Measurable F := (measurable_id.pow_const n).mul ((price_pairProfile_measurable n).pow_const m)
    refine hg.mono' hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet U)] with r hr
    change ‖r^n*(pricePairProfile n r)^m‖ ≤ G r
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (pow_nonneg (price_pairProfile_nonneg _ _) _))]
    calc
      _ ≤ r^n*(C/r)^m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (price_pairProfile_nonneg _ _) (price_pairProfile_le n r hr) _) (pow_nonneg hr.1.le _)
      _ = G r := by
        unfold G
        rw [div_pow,show r^n = r^(n-m)*r^m by rw [← pow_add,Nat.sub_add_cancel hm]]
        field_simp [hr.1.ne']
  have hInd : Integrable (U.indicator F) (volume.restrict W) :=
    (integrable_indicator_iff (measurableSet_Ioo : MeasurableSet U)).mpr
      (by
        rw [IntegrableOn,Measure.restrict_restrict (measurableSet_Ioo : MeasurableSet U),
          Set.inter_eq_left.mpr (show U ⊆ W from fun _ h => h.1)]
        exact hf)
  refine hInd.congr (ae_of_all _ fun r => ?_)
  by_cases hr : r ∈ U
  · exact indicator_of_mem hr _
  · rw [indicator_of_notMem hr]
    change 0 = r^n*(pricePairProfile n r)^m
    rw [pricePairProfile,if_neg (show ¬(0 < r ∧ r < 2) from hr),zero_pow hm₀,mul_zero]

private theorem price_pairProfile_identity (n : ℕ) (hn : 2 ≤ n) (r : ℝ)
    (hr : r ∈ Ioo (0:ℝ) 2) :
    pricePolarConstant (n+1)*r^n*pricePairProfile n r =
      r*(priceGaussianFactor^(n+1)*
        (Real.sqrt (1-(priceRadiusInverse r)^2))^(n-2))*(priceRadialIntegral n).toReal := by
  rw [pricePairProfile,if_pos (show 0 < r ∧ r < 2 from hr)]
  have hR : 0 ≤ 1-r^2/4 := by nlinarith only [hr.1,hr.2,mul_nonneg (sub_nonneg.mpr hr.2.le) (add_nonneg hr.1.le (by norm_num : 0 ≤ (2:ℝ)))]
  have hD : Real.sqrt (1-(priceRadiusInverse r)^2) = r*Real.sqrt (1-r^2/4) := by
    unfold priceRadiusInverse
    rw [show 1-(r^2/2-1)^2 = r^2*(1-r^2/4) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.1.le]
  rw [hD,mul_pow,show r^n = r^(n-2)*r^2 by rw [← pow_add,Nat.sub_add_cancel hn]]
  unfold pricePairConstant
  field_simp [(price_polar_constant_pos _ (Nat.succ_pos _)).ne',hr.1.ne']

set_option maxHeartbeats 950000 in
theorem price_sphere_sum_density (n : ℕ) (hn : 2 ≤ n) :
    priceSphereSum (priceSphereLaw (n+1)) =
      (volume : Measure (Vec (n+1))).withDensity (fun x => ENNReal.ofReal (pricePairProfile n ‖x‖)) := by
  let μ := priceSphereSum (priceSphereLaw (n+1))
  let ν := (volume : Measure (Vec (n+1))).withDensity (fun x => ENNReal.ofReal (pricePairProfile n ‖x‖))
  have hG := price_pairProfile_measurable n
  have hI : Integrable (fun x : Vec (n+1) => pricePairProfile n ‖x‖) := by
    simpa only [pow_one] using price_pairProfile_integrable_pow n 1 one_ne_zero (by omega)
  haveI : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun x => price_pairProfile_nonneg n ‖x‖)]
    exact ENNReal.ofReal_lt_top
  apply price_radial_measure_ext (Nat.succ_pos n) μ ν (fun R => price_sphere_sum_invariant R) ?_ ?_
  · exact fun R => price_radial_withDensity_invariant _ hG.ennreal_ofReal R
  ext A hA
  change ((priceSphereSum (priceSphereLaw (n+1))).map norm) A = (ν.map norm) A
  rw [price_sphere_sum_radius_apply n hn A hA,
    price_map_radius_withDensity (Nat.succ_pos n) _ hG (price_pairProfile_nonneg n) hI,
    withDensity_apply _ hA,Set.inter_comm A (Ioo (0:ℝ) 2),← Measure.restrict_restrict measurableSet_Ioo,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  exact ae_of_all _ fun r => by
    change (Ioo (0:ℝ) 2).indicator _ r =
      (if 0 < r then ENNReal.ofReal (pricePolarConstant (n+1)*r^((n+1)-1)*pricePairProfile n r) else 0)
    by_cases hr : r ∈ Ioo (0:ℝ) 2
    · rw [indicator_of_mem hr,if_pos hr.1,Nat.add_sub_cancel,price_pairProfile_identity n hn r hr]
      let K := priceGaussianFactor^(n+1)*(Real.sqrt (1-(priceRadiusInverse r)^2))^(n-2)
      have hK : 0 ≤ K := by unfold K priceGaussianFactor; positivity
      change ENNReal.ofReal r*(ENNReal.ofReal K*priceRadialIntegral n) =
        ENNReal.ofReal (r*K*(priceRadialIntegral n).toReal)
      rw [← mul_assoc,← ENNReal.ofReal_mul hr.1.le,
        ENNReal.ofReal_mul (mul_nonneg hr.1.le hK),ENNReal.ofReal_toReal (price_radial_integral_lt_top n).ne]
    · rw [indicator_of_notMem hr]
      by_cases h : 0 < r
      · rw [if_pos h,pricePairProfile,if_neg (show ¬(0 < r ∧ r < 2) from hr),mul_zero,ENNReal.ofReal_zero]
      · rw [if_neg h]

end Diffuse
