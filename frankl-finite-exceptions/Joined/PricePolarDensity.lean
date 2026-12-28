module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Joined.PriceRadialLaw

@[expose] public section

/-! Radial densities and their exact pushforward to the radius. -/

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

def pricePolarConstant (n : ℕ) : ℝ :=
  n*(volume : Measure (Vec n)).real (ball 0 1)

theorem price_polar_constant_pos (n : ℕ) (hn : 0 < n) : 0 < pricePolarConstant n := by
  unfold pricePolarConstant
  have hB : 0 < (volume : Measure (Vec n)) (ball 0 1) :=
    isOpen_ball.measure_pos _ ⟨0,mem_ball_self one_pos⟩
  exact mul_pos (by exact_mod_cast hn) (ENNReal.toReal_pos hB.ne' measure_ball_lt_top.ne)

theorem price_radial_withDensity_invariant {n : ℕ} (G : ℝ → ℝ≥0∞)
    (hG : Measurable G) (R : Vec n ≃ₗᵢ[ℝ] Vec n) :
    ((volume : Measure (Vec n)).withDensity (G ∘ norm)).map R =
      (volume : Measure (Vec n)).withDensity (G ∘ norm) := by
  have hR := R.measurePreserving
  ext A hA
  rw [Measure.map_apply R.continuous.measurable hA,withDensity_apply _ (R.continuous.measurable hA),
    withDensity_apply _ hA,← lintegral_indicator (R.continuous.measurable hA),← lintegral_indicator hA]
  conv_rhs => rw [← hR.lintegral_comp_emb R.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding]
  apply lintegral_congr_ae
  exact ae_of_all _ fun x => by
    change (⇑R ⁻¹' A).indicator (G ∘ norm) x = A.indicator (G ∘ norm) (R x)
    by_cases hx : R x ∈ A
    · rw [indicator_of_mem hx,
        indicator_of_mem (show x ∈ R ⁻¹' A from hx)]
      simp only [Function.comp_apply,R.norm_map]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (show x ∉ R ⁻¹' A from hx)]

set_option maxHeartbeats 1000000 in
theorem price_map_radius_withDensity {n : ℕ} (hn : 0 < n) (G : ℝ → ℝ)
    (hG : Measurable G) (hG₀ : ∀ r, 0 ≤ G r)
    (hI : Integrable (fun x : Vec n => G ‖x‖)) :
    ((volume : Measure (Vec n)).withDensity (fun x => ENNReal.ofReal (G ‖x‖))).map norm =
      volume.withDensity (fun r => if 0 < r then
        ENNReal.ofReal (pricePolarConstant n*r^(n-1)*G r) else 0) := by
  haveI : Nontrivial (Vec n) := by
    let i : Fin n := ⟨0,hn⟩
    exact ⟨⟨EuclideanSpace.single i 1,0,by
      intro h
      have := congrArg (fun x : Vec n => x i) h
      simp at this⟩⟩
  let μ := (volume : Measure (Vec n))
  let P := pricePolarConstant n
  let I := (Ioi (0:ℝ))
  have hP : 0 < P := price_polar_constant_pos n hn
  have hR : IntegrableOn (fun r => r^(n-1)*G r) I := by
    have h := (integrable_fun_norm_addHaar μ).mp hI
    change IntegrableOn (fun r => r^(n-1)*G r) I
    simpa only [finrank_euclideanSpace_fin,smul_eq_mul] using h
  ext A hA
  rw [Measure.map_apply continuous_norm.measurable hA,
    withDensity_apply _ (continuous_norm.measurable hA),withDensity_apply _ hA]
  have hA' : MeasurableSet (norm ⁻¹' A : Set (Vec n)) := continuous_norm.measurable hA
  have hS := hA.inter (measurableSet_Ioi : MeasurableSet I)
  rw [← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ fun _ => hG₀ _),
    ← integral_indicator hA']
  have hEq : (norm ⁻¹' A : Set (Vec n)).indicator (fun x => G ‖x‖) =
      fun x : Vec n => A.indicator G ‖x‖ := by
    funext x
    by_cases h : ‖x‖ ∈ A
    · simp [h,indicator_of_mem (show x ∈ (norm ⁻¹' A : Set (Vec n)) from h)]
    · simp [h,indicator_of_notMem (show x ∉ (norm ⁻¹' A : Set (Vec n)) from h)]
  rw [hEq,integral_fun_norm_addHaar μ (A.indicator G)]
  simp only [finrank_euclideanSpace_fin,smul_eq_mul,nsmul_eq_mul,
    show (n:ℝ)*μ.real (ball 0 1) = P from rfl]
  have he (r : ℝ) : r^(n-1)*A.indicator G r = A.indicator (fun y => y^(n-1)*G y) r := by
    by_cases h : r ∈ A <;> simp [h]
  simp_rw [he]
  rw [integral_indicator hA,Measure.restrict_restrict hA,← integral_const_mul]
  have hi : IntegrableOn (fun y => P*(y^(n-1)*G y)) (A ∩ I) :=
    (hR.mono_set Set.inter_subset_right).const_mul _
  rw [← integral_const_mul]
  have hPull (y : ℝ) : (n:ℝ)*(μ.real (ball 0 1)*(y^(n-1)*G y)) = P*(y^(n-1)*G y) := by
    unfold P pricePolarConstant
    change _ = ((n:ℝ)*μ.real (ball 0 1))*(y^(n-1)*G y)
    ring
  simp_rw [hPull]
  rw [ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem hS] with y hy
    exact mul_nonneg hP.le (mul_nonneg (pow_nonneg hy.2.le _) (hG₀ _)))]
  have hs : ∫⁻ y in A ∩ I, ENNReal.ofReal (P*(y^(n-1)*G y)) =
      ∫⁻ y in A, if 0 < y then ENNReal.ofReal (P*y^(n-1)*G y) else 0 := by
    rw [Set.inter_comm A I,← Measure.restrict_restrict (measurableSet_Ioi : MeasurableSet I),
      ← lintegral_indicator (measurableSet_Ioi : MeasurableSet I)]
    apply lintegral_congr_ae
    exact ae_of_all _ fun y => by
      change I.indicator (fun z => ENNReal.ofReal (P*(z^(n-1)*G z))) y =
        (if 0 < y then ENNReal.ofReal (P*y^(n-1)*G y) else 0)
      by_cases hy : 0 < y
      · rw [indicator_of_mem (show y ∈ I from hy),if_pos hy,mul_assoc]
      · rw [indicator_of_notMem (show y ∉ I from hy),if_neg hy]
  exact hs

end Diffuse
