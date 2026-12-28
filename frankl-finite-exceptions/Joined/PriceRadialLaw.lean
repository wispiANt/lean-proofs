module

public import Joined.PriceDirectionSupport

@[expose] public section

/-! A rotation-invariant law is determined by its radius law. -/

open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology RealInnerProductSpace
noncomputable section

namespace Diffuse

theorem price_rotation_exists {n : ℕ} (v w : Vec n) (h : ‖v‖ = ‖w‖) :
    ∃ R : Vec n ≃ₗᵢ[ℝ] Vec n, R v = w := by
  by_cases he : v = w
  · exact ⟨LinearIsometryEquiv.refl ℝ _,he⟩
  let d := v-w
  let U := (Submodule.span ℝ ({d} : Set (Vec n))).reflection
  let R := U.trans (LinearIsometryEquiv.neg ℝ)
  have hd : d ≠ 0 := sub_ne_zero.mpr he
  have hnorm : 0 < ‖d‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd)
  have hprod : 2*inner ℝ d v = ‖d‖^2 := by
    dsimp [d]
    rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm w v,h]
    ring
  refine ⟨R,?_⟩
  change -(U v) = w
  rw [show U v = (Submodule.span ℝ ({d} : Set (Vec n))).reflection v from rfl,
    Submodule.reflection_singleton_apply,two_smul,← add_smul]
  have hf : 2 * (inner ℝ d v/‖d‖^2) = 1 := by
    rw [← mul_div_assoc,hprod,div_self hnorm.ne']
  rw [← two_mul]
  change -((2*(inner ℝ d v/‖d‖^2)) • d-v) = w
  rw [hf,one_smul]
  unfold d
  abel

theorem price_radial_charFun_eq {n : ℕ} (μ : Measure (Vec n))
    (hμ : ∀ R : Vec n ≃ₗᵢ[ℝ] Vec n, μ.map R = μ)
    (v w : Vec n) (h : ‖v‖ = ‖w‖) : charFun μ v = charFun μ w := by
  obtain ⟨R,hR⟩ := price_rotation_exists v w h
  have hmap : charFun μ w = ∫ x, Complex.exp (↑⟪R x,w⟫ * Complex.I) ∂μ := by
    conv_lhs => rw [← hμ R]
    rw [charFun_apply,integral_map R.continuous.measurable.aemeasurable (by fun_prop)]
  rw [hmap,charFun_apply]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change Complex.exp (↑⟪x,v⟫*Complex.I) = Complex.exp (↑⟪R x,w⟫*Complex.I)
    rw [← hR,R.inner_map_map]

private theorem price_radial_charFun_average {n : ℕ} (hn : 0 < n) (μ : Measure (Vec n))
    [IsFiniteMeasure μ] (hμ : ∀ R : Vec n ≃ₗᵢ[ℝ] Vec n, μ.map R = μ) (t : Vec n) :
    charFun μ t =
      ∫ x, ∫ e, Complex.exp (↑⟪x, ‖t‖ • e⟫ * Complex.I) ∂priceSphereLaw n ∂μ := by
  let σ := priceSphereLaw n
  let F (z : Vec n × Vec n) := Complex.exp (↑⟪z.1, ‖t‖ • z.2⟫ * Complex.I)
  have hF : Integrable F (μ.prod σ) := by
    apply (integrable_const (1:ℝ)).mono' (by unfold F; fun_prop)
    exact ae_of_all _ fun z => by
      unfold F
      rw [Complex.norm_exp]
      simp
  rw [← integral_prod F hF,integral_prod_symm F hF]
  have he : (∫ e, ∫ x, F (x,e) ∂μ ∂σ) = ∫ _e : Vec n, charFun μ t ∂σ := by
    apply integral_congr_ae
    filter_upwards [priceSphereLaw_ae_unit hn] with e he
    change charFun μ (‖t‖ • e) = charFun μ t
    apply price_radial_charFun_eq μ hμ
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg t),he,mul_one]
  rw [he]
  simp [σ]

theorem price_radial_measure_ext {n : ℕ} (hn : 0 < n) (μ ν : Measure (Vec n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ R : Vec n ≃ₗᵢ[ℝ] Vec n, μ.map R = μ)
    (hν : ∀ R : Vec n ≃ₗᵢ[ℝ] Vec n, ν.map R = ν)
    (hN : μ.map norm = ν.map norm) : μ = ν := by
  let i : Fin n := ⟨0,hn⟩
  let u : Vec n := EuclideanSpace.single i 1
  have hu : ‖u‖ = 1 := by simp [u]
  apply Measure.ext_of_charFun
  ext t
  rw [price_radial_charFun_average hn μ hμ,price_radial_charFun_average hn ν hν]
  let F (r : ℝ) := ∫ e, Complex.exp (↑⟪r • u, ‖t‖ • e⟫ * Complex.I) ∂priceSphereLaw n
  have hF : Measurable F := by
    have hm : Measurable (fun z : ℝ × Vec n =>
        Complex.exp (↑⟪z.1 • u, ‖t‖ • z.2⟫ * Complex.I)) := by fun_prop
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have he (x : Vec n) : (∫ e, Complex.exp (↑⟪x, ‖t‖ • e⟫ * Complex.I) ∂priceSphereLaw n) = F ‖x‖ := by
    let R₀ := ‖x‖ • u
    have hr : ‖R₀‖ = ‖x‖ := by rw [show R₀ = ‖x‖ • u from rfl,norm_smul,Real.norm_of_nonneg (norm_nonneg x),hu,mul_one]
    have hm := priceSphereLaw_projection_eq x R₀ hr.symm
    let H (y : ℝ) := Complex.exp (↑(‖t‖*y) * Complex.I)
    have hH : Measurable H := by unfold H; fun_prop
    have ht := congrArg (fun p : Measure ℝ => ∫ y, H y ∂p) hm
    rw [integral_map (by fun_prop) hH.aestronglyMeasurable,
      integral_map (by fun_prop) hH.aestronglyMeasurable] at ht
    simpa only [H,F,R₀,real_inner_smul_right] using ht
  simp_rw [he]
  rw [← integral_map continuous_norm.measurable.aemeasurable hF.aestronglyMeasurable,hN,
    integral_map continuous_norm.measurable.aemeasurable hF.aestronglyMeasurable]

end Diffuse
