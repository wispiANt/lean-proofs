module

public import Joined.PriceCharacteristicTaylor
public import Joined.PriceScaledFourier

@[expose] public section

/-! The local characteristic-function powers approximate their Gaussian
surrogate uniformly over centered laws on the unit ball. -/

open Set Filter MeasureTheory ProbabilityTheory Complex Finset
open scoped Topology RealInnerProductSpace
noncomputable section

namespace Diffuse

theorem price_secondMoment_smul {n : ℕ} (μ : Measure (Vec n)) (a : ℝ) (t : Vec n) :
    priceSecondMoment μ (a • t) = a^2 * priceSecondMoment μ t := by
  unfold priceSecondMoment
  simp_rw [real_inner_smul_right,mul_pow,integral_const_mul]

set_option maxHeartbeats 1050000 in
theorem price_power_gaussian_approximation {n : ℕ} (μ : Measure (Vec n)) [IsProbabilityMeasure μ]
    (hB : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) (hMean : ∫ x, x ∂μ = 0)
    (R : ℝ) (hR : 0 ≤ R) (m : ℕ) (hm : 0 < m) (hmR : R^2 ≤ (m:ℝ))
    (t : Vec n) (ht : ‖t‖ ≤ R) :
    ‖(charFun μ (priceFourierScale m • t))^m -
      (Real.exp (-(priceSecondMoment μ t/2)) : ℂ)‖ ≤
      R^3*Real.exp R/Real.sqrt m + R^4/(m:ℝ) := by
  let a := priceFourierScale m
  let K := Real.sqrt (m:ℝ)
  let Q := priceSecondMoment μ t
  let u := Q/(2*(m:ℝ))
  have hM : 0 < (m:ℝ) := by exact_mod_cast hm
  have hM₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hK : 0 < K := Real.sqrt_pos.mpr hM
  have hK₁ : 1 ≤ K := Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hM₁)
  have ha : 0 < a := inv_pos.mpr hK
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ hK₁
  have hK₂ : K^2 = m := Real.sq_sqrt hM.le
  have ha₂ : a^2 = 1/(m:ℝ) := by unfold a priceFourierScale; rw [inv_pow,Real.sq_sqrt hM.le,one_div]
  obtain ⟨hQ,hQ₁,_⟩ := price_charFun_taylor μ hB hMean t
  change 0 ≤ Q at hQ
  change Q ≤ ‖t‖^2 at hQ₁
  have hQR := hQ₁.trans (pow_le_pow_left₀ (norm_nonneg _) ht 2)
  have hu : 0 ≤ u := div_nonneg hQ (by positivity)
  have huR : u ≤ R^2/(m:ℝ) := by
    unfold u
    rw [← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_self hQ (by norm_num : (1:ℝ) ≤ 2)).trans hQR) hM.le
  have hu₁ : u ≤ 1 := huR.trans ((div_le_iff₀ hM).mpr (by simpa only [one_mul] using hmR))
  have hP := (price_charFun_taylor μ hB hMean (a • t)).2.2
  have hQ₂ : priceSecondMoment μ (a • t)/2 = u := by
    rw [price_secondMoment_smul,ha₂]
    unfold u Q
    field_simp
  rw [hQ₂] at hP
  have hA : ‖a • t‖ ≤ R := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha₁).trans ht
  rw [norm_smul,Real.norm_of_nonneg ha.le] at hA
  have hT : ‖charFun μ (a • t)-(1-(u:ℂ))‖ ≤ a^3*(R^3*Real.exp R) := by
    refine hP.trans ?_
    rw [norm_smul,Real.norm_of_nonneg ha.le,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht 3) (Real.exp_le_exp.mpr hA)
        (Real.exp_nonneg _) (pow_nonneg hR _)) (pow_nonneg ha.le _)
  let w : ℂ := (Real.exp (-u):ℝ)
  have hw : ‖w‖ ≤ 1 := by
    rw [show w = (Real.exp (-u):ℝ) from rfl,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hE : ‖(1-(u:ℂ))-w‖ ≤ u^2 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := -u) (by
      rwa [Real.norm_eq_abs,abs_neg,abs_of_nonneg hu])
    have h' : ‖(1-(u:ℂ))-w‖ = ‖Real.exp (-u)-1-(-u)‖ := by
      rw [← Complex.ofReal_one,← Complex.ofReal_sub,show w = (Real.exp (-u):ℝ) from rfl,
        ← Complex.ofReal_sub,Complex.norm_real]
      rw [← norm_neg]
      congr 1
      ring
    rw [h',← neg_sq u]
    simpa only [Real.norm_eq_abs,sq_abs] using h
  have hD : ‖charFun μ (a • t)-w‖ ≤ a^3*(R^3*Real.exp R)+u^2 := by
    rw [← sub_add_sub_cancel (charFun μ (a • t)) (1-(u:ℂ)) w]
    exact (norm_add_le _ _).trans (add_le_add hT hE)
  have hwPow : w^m = (Real.exp (-Q/2):ℝ) := by
    unfold w
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    unfold u
    field_simp
  change ‖(charFun μ (a • t))^m - (Real.exp (-(Q/2)):ℝ)‖ ≤ _
  rw [show (Real.exp (-(Q/2)):ℝ) = Real.exp (-Q/2) by rw [neg_div],← hwPow]
  refine (price_powers_difference _ _ (norm_charFun_le_one _) hw m).trans ?_
  refine (mul_le_mul_of_nonneg_left hD hM.le).trans ?_
  rw [mul_add]
  have h₁ : (m:ℝ)*(a^3*(R^3*Real.exp R)) = R^3*Real.exp R/K := by
    rw [pow_succ,ha₂]
    unfold a priceFourierScale
    change _ = R^3*Real.exp R/Real.sqrt (m:ℝ)
    field_simp
  rw [h₁]
  apply add_le_add_right
  calc
    (m:ℝ)*u^2 ≤ (m:ℝ)*(R^2/(m:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huR 2) hM.le
    _ = R^4/(m:ℝ) := by field_simp

end Diffuse
