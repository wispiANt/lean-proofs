module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Joined.PriceDifferenceProjection
public import Joined.PriceSpherePairDensity

@[expose] public section

/-! Uniform spectral gap, including the quadratic decrease near zero,
for any probability dominated by the uniform sphere. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Diffuse

theorem price_sphere_projection_cap (n : ℕ) (hn : 2 ≤ n)
    (e : Vec (n+1)) (he : ‖e‖ = 1) :
    (priceSphereLaw (n+1)).map (fun x => ⟪e,x⟫) ≤ ENNReal.ofReal (pricePairConstant n) • volume := by
  let u : Vec (n+1) := PiLp.single 2 0 (1:ℝ)
  have hu : ‖u‖ = 1 := by unfold u; rw [PiLp.norm_single]; norm_num
  have hu' (x : Vec (n+1)) : ⟪u,x⟫ = x 0 := by
    rw [PiLp.inner_apply]
    simp [u,PiLp.single_apply,Finset.sum_ite_eq']
  rw [priceSphereLaw_projection_eq e u (he.trans hu.symm)]
  simp_rw [hu']
  apply Measure.le_iff.mpr
  intro A hA
  rw [priceSphereLaw_coordinate_density n hn A hA]
  have hK : 0 ≤ priceGaussianFactor^(n+1) := by unfold priceGaussianFactor; positivity
  have h₀ (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
      ENNReal.ofReal (priceGaussianFactor^(n+1)*(Real.sqrt (1-t^2))^(n-2))*priceRadialIntegral n ≤
        ENNReal.ofReal (pricePairConstant n) := by
    have hS : Real.sqrt (1-t^2) ≤ 1 := (Real.sqrt_le_sqrt (show 1-t^2 ≤ 1 by nlinarith)).trans_eq Real.sqrt_one
    have hI := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hK
      (pow_le_one₀ (Real.sqrt_nonneg _) hS : (Real.sqrt (1-t^2))^(n-2) ≤ 1))
    have h : ENNReal.ofReal (priceGaussianFactor^(n+1)*(Real.sqrt (1-t^2))^(n-2))*priceRadialIntegral n ≤
        ENNReal.ofReal (priceGaussianFactor^(n+1))*priceRadialIntegral n := by gcongr
    refine h.trans_eq ?_
    unfold pricePairConstant
    rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_toReal (price_radial_integral_lt_top n).ne]
  calc
    _ ≤ ∫⁻ _t in A ∩ Ioo (-1:ℝ) 1, ENNReal.ofReal (pricePairConstant n) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hA.inter measurableSet_Ioo)] with t ht
      exact h₀ t ht.2
    _ ≤ (ENNReal.ofReal (pricePairConstant n) • volume) A := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,smul_apply,smul_eq_mul]
      gcongr
      exact Set.inter_subset_left

theorem price_sphere_characteristic_gap (n : ℕ) (hn : 2 ≤ n) (H : ℝ) (hH : 0 ≤ H) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ (μ : Measure (Vec (n+1))) [IsProbabilityMeasure μ],
      μ ≤ ENNReal.ofReal H • priceSphereLaw (n+1) →
      ∀ t, ‖charFun μ t‖^2 ≤ 1-c*min 1 ‖t‖^2 := by
  let B := H*pricePairConstant n
  have hB : 0 ≤ B := by unfold B pricePairConstant priceGaussianFactor; positivity
  obtain ⟨c,hc,h⟩ := price_cosine_gap B hB
  let b := min c 1
  refine ⟨b,lt_min hc zero_lt_one,min_le_right _ _,?_⟩
  intro μ _ hμ t
  by_cases ht : t = 0
  · simp [ht]
  let e := ‖t‖⁻¹ • t
  have he : ‖e‖ = 1 := norm_smul_inv_norm ht
  have ht' : ‖t‖ • e = t := by simp [e,smul_smul,norm_ne_zero_iff.mpr ht]
  let L (x : Vec (n+1)) := ⟪e,x⟫
  have hL : Measurable L := (innerSL ℝ e).continuous.measurable
  let ν := μ.map L
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  have hν : ν ≤ ENNReal.ofReal B • volume := by
    have hh := Measure.map_mono hμ hL
    rw [Measure.map_smul _ hL.aemeasurable] at hh
    refine hh.trans ?_
    have hCap := price_sphere_projection_cap n hn e he
    intro A
    change ENNReal.ofReal H*((priceSphereLaw (n+1)).map L) A ≤ ENNReal.ofReal B*volume A
    rw [show ENNReal.ofReal B = ENNReal.ofReal H*ENNReal.ofReal (pricePairConstant n) from ENNReal.ofReal_mul hH,
      mul_assoc]
    gcongr
    exact hCap A
  have hSupp : ν (Icc (-1:ℝ) 1)ᶜ = 0 := by
    have h := (Measure.absolutelyContinuous_of_le_smul hμ).ae_le (priceSphereLaw_ae_unit (Nat.succ_pos n))
    have hz : ∀ᵐ x ∂μ, L x ∈ Icc (-1:ℝ) 1 := by
      filter_upwards [h] with x hx
      have hb := abs_real_inner_le_norm e x
      rw [he,hx,one_mul] at hb
      exact abs_le.mp hb
    rw [show ν = μ.map L from rfl,Measure.map_apply hL measurableSet_Icc.compl,Set.preimage_compl]
    exact mem_ae_iff.mp hz
  have hCF : charFun μ t = charFun ν ‖t‖ := by
    rw [show ν = μ.map L from rfl,charFun_apply,charFun_apply_real,integral_map hL.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change Complex.exp (↑⟪x,t⟫*Complex.I) = Complex.exp (↑‖t‖*↑(L x)*Complex.I)
      have heq : ⟪x,t⟫ = ‖t‖*L x := by
        conv_lhs => rw [← ht',real_inner_smul_right]
        change ‖t‖*⟪x,e⟫ = ‖t‖*⟪e,x⟫
        rw [real_inner_comm x e]
      rw [heq]
      simp only [Complex.ofReal_mul]
  rw [hCF,price_charFun_sq_real]
  have hDist := price_difference_density_bound ν _ hν
  have hCos := h (priceDifferenceLaw ν) (price_difference_support ν hSupp)
    (fun A _ => hDist A) ‖t‖ (norm_nonneg _)
  exact hCos.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (sq_nonneg (min 1 ‖t‖))) _)

end Diffuse
